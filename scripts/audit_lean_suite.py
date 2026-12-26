# -*- coding: utf-8 -*-
"""Audit script for the Wave-8 Apex Lean 4 formalization suite.

Checks:
1. Zero forbidden constructs (sorry, admit, native_decide, decide +native,
   unsafe, partial, @[extern], @[implemented_by], custom axiom, maxHeartbeats)
   in every proof module (excluding Challenge.lean which holds intentional sorrys).
2. Challenge.lean size/line limits and 1-to-1 theorem coverage in Solution.lean.
3. Live `#print axioms` audit via `lake env lean VerifyAxioms.lean` strictly
   within {propext, Classical.choice, Quot.sound}.
4. Live Lean kernel negative tamper test verifying a false theorem is rejected.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("decide_plus_native", re.compile(r"\bdecide\s*\+native\b")),
    ("unsafe", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?unsafe\b")),
    ("partial", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?partial\b")),
    ("extern_attr", re.compile(r"@\[[^\]]*\bextern\b")),
    ("implemented_by_attr", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("custom_axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("maxHeartbeats_override", re.compile(r"\bset_option\s+maxHeartbeats\b")),
    ("maxRecDepth_override", re.compile(r"\bset_option\s+maxRecDepth\b")),
]


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments /- ... -/ (nested) and line comments -- ..."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                out.append(src[i])
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def find_lean_files(root: pathlib.Path) -> list[pathlib.Path]:
    files = []
    for p in sorted(root.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        files.append(p)
    return files


def scan_forbidden(root: pathlib.Path) -> dict:
    findings = []
    scanned = []
    total_lines = 0
    total_decls = 0
    decl_re = re.compile(
        r"(?m)^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+\S+"
    )
    for p in find_lean_files(root):
        rel = p.relative_to(root).as_posix()
        raw = p.read_text(encoding="utf-8")
        lines = raw.splitlines()
        total_lines += len(lines)
        code = strip_lean_comments(raw)
        if rel == "Challenge.lean":
            scanned.append({"file": rel, "lines": len(lines), "role": "challenge_spec"})
            continue
        decls = len(decl_re.findall(code))
        total_decls += decls
        scanned.append({"file": rel, "lines": len(lines), "decls": decls, "role": "proof_module"})
        for tag, pat in FORBIDDEN_PATTERNS:
            for m in pat.finditer(code):
                line_no = code[: m.start()].count("\n") + 1
                findings.append({"file": rel, "line": line_no, "rule": tag, "snippet": m.group(0)})
    return {
        "files_scanned": scanned,
        "total_lines": total_lines,
        "total_decls": total_decls,
        "forbidden_findings": findings,
    }


def check_challenge_solution_parity(root: pathlib.Path) -> dict:
    ch_path = root / "Challenge.lean"
    sol_path = root / "Solution.lean"
    ch_raw = ch_path.read_text(encoding="utf-8")
    sol_raw = sol_path.read_text(encoding="utf-8")
    ch_lines = len(ch_raw.splitlines())
    ch_bytes = len(ch_raw.encode("utf-8"))
    thm_re = re.compile(r"(?m)^theorem\s+(\w+)\b")
    ch_thms = thm_re.findall(strip_lean_comments(ch_raw))
    sol_thms = thm_re.findall(strip_lean_comments(sol_raw))
    missing = [t for t in ch_thms if t not in sol_thms]
    return {
        "challenge_lines": ch_lines,
        "challenge_bytes": ch_bytes,
        "within_palomar_limits": ch_lines <= 1000 and ch_bytes <= 102400,
        "challenge_theorems": ch_thms,
        "solution_theorems": sol_thms,
        "missing_in_solution": missing,
    }


def run_verify_axioms(root: pathlib.Path) -> dict:
    env = os.environ.copy()
    elan_bin = pathlib.Path.home() / ".elan" / "bin"
    if elan_bin.exists():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
    proc = subprocess.run(
        ["lake", "env", "lean", "VerifyAxioms.lean"],
        cwd=str(root),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    stdout = proc.stdout.replace("\r\n", "\n").strip()
    stderr = proc.stderr.replace("\r\n", "\n").strip()
    if proc.returncode != 0:
        return {"ok": False, "returncode": proc.returncode, "stdout": stdout, "stderr": stderr}
    audited = []
    disallowed = []
    # Join wrapped multi-line Lean `#print axioms` output before matching
    joined_lines: list[str] = []
    for ln in stdout.splitlines():
        ln_s = ln.strip()
        if not ln_s:
            continue
        if ln_s.startswith("'") or not joined_lines:
            joined_lines.append(ln_s)
        else:
            joined_lines[-1] = joined_lines[-1] + " " + ln_s
    line_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_ax_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    for ln_s in joined_lines:
        m = line_re.match(ln_s)
        if m:
            name = m.group(1)
            axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
            bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
            audited.append({"theorem": name, "axioms": axioms})
            if bad:
                disallowed.append({"theorem": name, "disallowed": bad})
        else:
            m0 = no_ax_re.match(ln_s)
            if m0:
                audited.append({"theorem": m0.group(1), "axioms": []})
            else:
                disallowed.append({"unexpected_line": ln_s})
    return {
        "ok": len(audited) >= 50 and len(disallowed) == 0,
        "count": len(audited),
        "disallowed": disallowed,
        "verbatim": stdout + "\n",
    }


def run_live_tamper_test(root: pathlib.Path) -> dict:
    env = os.environ.copy()
    elan_bin = pathlib.Path.home() / ".elan" / "bin"
    if elan_bin.exists():
        env["PATH"] = str(elan_bin) + os.pathsep + env.get("PATH", "")
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", encoding="utf-8", delete=False, dir=str(root)
    ) as tf:
        tf.write("theorem negative_tamper_must_fail : (1 : Nat) = 2 := by decide\n")
        tmp_path = pathlib.Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(root),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        rejected = proc.returncode != 0
        raw_out = (proc.stdout + proc.stderr).replace("\r\n", "\n").strip()
        sanitized = raw_out.replace(str(tmp_path), "<tamper_test.lean>").replace(
            str(root), "<repo>"
        )
        return {
            "ok": rejected,
            "returncode": proc.returncode,
            "stderr_snippet": sanitized[:240],
        }
    finally:
        if tmp_path.exists():
            tmp_path.unlink()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true", help="Write evidence files")
    args = ap.parse_args()
    root = pathlib.Path(__file__).resolve().parent.parent

    scan = scan_forbidden(root)
    parity = check_challenge_solution_parity(root)
    axioms = run_verify_axioms(root)
    tamper = run_live_tamper_test(root)

    report = {
        "scan": scan,
        "challenge_solution_parity": parity,
        "axioms_summary": {
            "ok": axioms["ok"],
            "count": axioms.get("count", 0),
            "disallowed": axioms.get("disallowed", []),
        },
        "live_tamper_test": tamper,
    }

    ok = (
        len(scan["forbidden_findings"]) == 0
        and parity["within_palomar_limits"]
        and len(parity["missing_in_solution"]) == 0
        and axioms["ok"]
        and tamper["ok"]
    )
    report["all_passed"] = ok

    if args.write:
        ev = root / "evidence"
        ev.mkdir(parents=True, exist_ok=True)
        if "verbatim" in axioms:
            (ev / "verify_axioms_verbatim.txt").write_bytes(
                axioms["verbatim"].replace("\r\n", "\n").encode("utf-8")
            )
        (ev / "lean_audit_report.json").write_bytes(
            (json.dumps(report, indent=2) + "\n").replace("\r\n", "\n").encode("utf-8")
        )

    print(
        json.dumps(
            {
                "all_passed": ok,
                "files": len(scan["files_scanned"]),
                "total_lines": scan["total_lines"],
                "total_decls": scan["total_decls"],
                "forbidden_count": len(scan["forbidden_findings"]),
                "challenge_targets": len(parity["challenge_theorems"]),
                "missing_in_solution": parity["missing_in_solution"],
                "audited_axioms_count": axioms.get("count", 0),
                "disallowed_axioms": axioms.get("disallowed", []),
                "tamper_rejected": tamper["ok"],
            },
            indent=2,
        )
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
