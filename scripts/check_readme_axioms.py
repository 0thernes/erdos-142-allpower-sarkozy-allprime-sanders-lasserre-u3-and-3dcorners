# -*- coding: utf-8 -*-
"""Verify that README.md contains the exact verbatim VerifyAxioms.lean output."""

from __future__ import annotations

import pathlib
import sys

START = "<!-- VERIFY_AXIOMS:START -->"
END = "<!-- VERIFY_AXIOMS:END -->"


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    ev = root / "evidence" / "verify_axioms_verbatim.txt"
    rd = root / "README.md"
    if not ev.exists():
        print("FAIL: evidence/verify_axioms_verbatim.txt missing", file=sys.stderr)
        return 1
    if not rd.exists():
        print("FAIL: README.md missing", file=sys.stderr)
        return 1
    expected = ev.read_text(encoding="utf-8").replace("\r\n", "\n").strip()
    readme = rd.read_text(encoding="utf-8").replace("\r\n", "\n")
    if START not in readme or END not in readme:
        print("FAIL: README.md missing VERIFY_AXIOMS markers", file=sys.stderr)
        return 1
    body = readme.split(START, 1)[1].split(END, 1)[0].strip()
    if body.startswith("```"):
        lines = body.splitlines()
        body = "\n".join(lines[1:-1]).strip()
    if body != expected:
        print("FAIL: README.md axiom block drifted from verify_axioms_verbatim.txt", file=sys.stderr)
        return 1
    print(f"PASS: README.md verbatim axiom block matches ({len(expected.splitlines())} declarations).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
