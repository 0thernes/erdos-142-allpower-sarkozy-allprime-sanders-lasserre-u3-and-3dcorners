# Zero-Mathlib Machine-Checked Pillars in Additive Combinatorics (`Wave8Apex` / `0TH-2026-108`)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](lean-toolchain)
[![Zero Mathlib](https://img.shields.io/badge/Mathlib-Zero%20Dependencies-brightgreen.svg)](lakefile.toml)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-informational.svg)](LICENSE)

- **Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **Affiliation:** Independent Researcher, Spokane, Washington, USA (`0_0@0thernes.art` · `https://0thernes.art`)
- **Archive Release ID / Results:** `0TH-2026-108` (`R374`–`R378`)
- **Peer-Review Status:** Not peer reviewed.
- **Open Parent Problem Status:** Erdős Problem #142 (\$10,000) remains **OPEN** worldwide (`0 / 1,900` grand Mega-Atlas open problems retired).

---

## Overview & Honest Epistemic Classification

This repository contains the self-contained, **zero-Mathlib Lean 4.36.0** formalization suite `Wave8Apex` (**19 Lean files, 30,761 lines, 912 declarations, 18 Palomar challenge specifications, 62 audited axiom footprints**) built strictly on Lean's core kernel (`autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`, `0 sorry` in proof modules, `0 admit`, `0 native_decide`, `0 maxHeartbeats`, `0` custom axioms). Every result is independently replayed by `lake env leanchecker --fresh Solution` and cross-checked by an AST-audited zero-float, zero-`ast.Div` exact integer/rational Python oracle (`scripts/verify_wave8_apex.py`).

To maintain strict epistemic transparency, classical theorems newly mechanized without Mathlib are explicitly separated from new structural and extremal theorems discovered and proved in this campaign:

| Result ID | Classification | Summary | Primary Lean Module |
|---|---|---|---|
| `R374` | `KNOWN_RESULT_FORMALIZED` (Class E) | **Pillar 1 — All-Power $k \ge 2$ Furstenberg–Sárközy over $\mathbb{Z}$:** Unconditional quantitative bound $\|A\|^{2^{k+2}} \lfloor\log_2 N\rfloor \le C_k N^{2^{k+2}}$ for all integer degrees $k \ge 2$, density-zero corollary, and explicit cubic ($E_3 = 32$) and quartic ($E_4 = 64$) corollaries via exact $\mathbb{Q}[i]$ Weyl differencing and major/minor arcs (zero real/complex analysis). | `Wave8Apex/AllPowerSarkozyCrown.lean` |
| `R375` | `KNOWN_RESULT_FORMALIZED` (Class E) | **Pillar 2 — All-Prime Sanders Bogolyubov–Ruzsa & Meshulam:** Unified all-prime ($p \ge 2$) $\mathbb{Q}[i]$ Fourier analysis over $\mathbb{F}_p^n$, Khintchine–Rudin, Chang's spectral theorem, Croot–Sisask almost-periodicity, Sanders's $O(\log^4(2/\alpha))$ Bogolyubov–Ruzsa lemma, and Meshulam's $r_3(\mathbb{F}_p^n) \le 2p^n/n$ ($p \ge 3$). | `Wave8Apex/AllPrimeSandersBogolyubov.lean`, `Wave8Apex/AllPrimeMeshulam.lean` |
| `R376` | `KNOWN_RESULT_FORMALIZED` (Class E) | **Pillar 3 — All-Prime Freiman–Ruzsa & $U^3$ Linearization:** All-prime ($p \ge 2$) Ruzsa triangle inequality, Petridis's lemma, Plünnecke–Ruzsa inequality, Ruzsa covering lemma, Sanders quasipolynomial Freiman–Ruzsa, quasipolynomial $U^3$ bracket linearization (`OP-13`), and odd-prime symmetric quadratic phase integration (with explicit $\mathbb{F}_5^n$ specialization). | `Wave8Apex/AllPrimeFreimanRuzsaAndU3.lean` |
| `R377` | `NEW_THEOREM` (Class B, **closes Blindspot `B23`**) | **Pillar 4 — Convex-Hierarchy Separation & Lasserre $\to$ Gowers $U^2$/$U^3$ Bridges:** For every $k \ge 3$ and prime $p > k$, $\mathrm{SA}_k(k,p) = \mathrm{LP}_1(k,p) = (k-1)/k$ whereas arbitrary non-symmetric degree-2 Lasserre achieves exact optimal $\mathrm{SOS}_2(k,p) = (p(k-2)+1)/(p(k-1))$ (strict gap $(p-k)/(pk(k-1)) > 0$). Plus all-prime $p \ge 5$ degree-3 4-AP SOS $\to U^2$ ($2\|A\| > p$) and degree-4 5-AP SOS $\to U^3$ ($2\|A\| \ge p+2$) bridges over $\mathbb{Z}/p\mathbb{Z}$. | `Wave8Apex/LasserreMomentU3Bridge.lean` |
| `R378` | `NEW_THEOREM` (Class B) | **Pillar 5 — All-$1\pmod 4$ $D=8$ Shannon Capacity & Universal Non-Abelian 3D Corners:** All 4 mod-16 residue classes of $n \equiv 1 \pmod 4$ ($n \ge 17$) yield explicit `Nodup` independent sets in $C_n^{\boxtimes 8}$ strictly beating Hales's fourth-power baseline (improved $C_{105}$ with $M=465{,}465$, size $56{,}577{,}561{,}665{,}625$, margin $+1{,}031{,}843{,}255{,}625$, and 7 consecutive records $C_{109}$–$C_{133}$). Plus universal non-Abelian 3D corners $3/4$ bound, five-corner mod-2 parity theorem ($4\|A\| < 3\|G\|^3$ for every non-exponent-2 group), pure-kernel $c_3(\mathbb{Z}/2\mathbb{Z})=6$ and $c_3(\mathbb{Z}/3\mathbb{Z})=18$, order-4 2D-tie vs. 3D-split ($c_2(\mathbb{Z}/4\mathbb{Z})=8=c_2(\mathbb{F}_2^2)$ vs. $42 \le c_3(\mathbb{Z}/4\mathbb{Z}) \le 47 < 48 = c_3(\mathbb{F}_2^2)$), and subgroup-coset density caps $2/3$ ($c_3(S_3) \le 144$) and $47/64$. | `Wave8Apex/All1Mod4ShannonAnd3DCorners.lean` |

See [`CLAIMS.md`](CLAIMS.md) and [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) for the line-by-line fidelity audit and anti-vacuity controls (`Wave8Apex/NonVacuityAndControls.lean`).

---

## Repository Structure

- `Wave8Apex/ExactRat.lean`, `RationalFourier.lean`, `RationalDFT.lean` — Shared zero-Mathlib exact $\mathbb{Q}$ and $\mathbb{Q}[i]$ Fourier engine.
- `Wave8Apex/WeylDifferencing.lean`, `AllPowerSarkozyZ.lean`, `AllPowerWeylArcs.lean`, `AllPowerSarkozyCrown.lean` — Pillar 1 (`R374`).
- `Wave8Apex/FpVectorSpace.lean`, `AllPrimeKhintchineChang.lean`, `AllPrimeSandersBogolyubov.lean`, `AllPrimeMeshulam.lean` — Pillar 2 (`R375`).
- `Wave8Apex/AllPrimeFreimanRuzsaAndU3.lean` — Pillar 3 (`R376`).
- `Wave8Apex/LasserreMomentU3Bridge.lean` — Pillar 4 (`R377`, closes `B23`).
- `Wave8Apex/All1Mod4ShannonAnd3DCorners.lean` — Pillar 5 (`R378`).
- `Wave8Apex/NonVacuityAndControls.lean` — Explicit non-vacuity witnesses, negative controls, and non-Abelian $S_3$ instantiation.
- `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `comparator.json`, `formalization.yaml` — Palomar comparator packaging (18 theorem specifications, 62 audited declarations).
- `scripts/audit_lean_suite.py`, `scripts/check_readme_axioms.py`, `scripts/verify_wave8_apex.py` — Independent Lean audit, README axiom-drift check, and AST-audited exact integer/rational Python oracle.
- `paper/main.tex`, `paper/references.bib`, `dist/Donahue_2026_Wave8_Apex_AllPower_Sarkozy_AllPrime_Sanders_Lasserre_3DCorners.pdf`, `dist/arxiv_submission.tar.gz` — 8-page, 0-warning AMS-LaTeX monograph and clean-room verified arXiv source bundle.
- `evidence/verify_axioms_verbatim.txt`, `evidence/lean_audit_report.json`, `evidence/python_oracle_report.json` — Machine-generated audit artifacts.
- `CHECKSUMS.sha256`, `CHECKSUMS.sha256.tsr` — Strict-LF SHA-256 manifest and DigiCert RFC 3161 cryptographic timestamp token.

---

## Independent Reproduction

Requires pinned [`leanprover/lean4:v4.36.0`](lean-toolchain) (via `elan`) and Python 3.9+:

```bash
# 1. Build all 19 Lean 4.36.0 modules from scratch (0 errors, 0 warnings)
lake build

# 2. Independent Lean kernel replay of all 18 Palomar specifications
lake env leanchecker --fresh Solution

# 3. Audit forbidden constructs, live #print axioms, and live Lean kernel tamper rejection
python3 scripts/audit_lean_suite.py

# 4. Verify README verbatim axiom block has zero drift from VerifyAxioms.lean
python3 scripts/check_readme_axioms.py

# 5. Run zero-float, zero-ast.Div exact Python oracle with tamper mutation check
python3 scripts/verify_wave8_apex.py --tamper-test

# 6. Verify strict-LF SHA-256 manifest
sha256sum -c CHECKSUMS.sha256
```

---

## Verbatim `#print axioms` Audit (`VerifyAxioms.lean`)

Every one of the 62 audited headline theorems, non-vacuity controls, and Palomar challenge specifications depends strictly on standard Lean axioms within `[propext, Classical.choice, Quot.sound]` (zero custom axioms, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`). Checked automatically in CI by `scripts/check_readme_axioms.py`:

<!-- VERIFY_AXIOMS:START -->
```text
'Wave8Apex.AllPowerSarkozyCrown.furstenberg_sarkozy_all_k_quantitative_Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.AllPowerSarkozyCrown.furstenberg_sarkozy_all_k_density_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.AllPowerSarkozyCrown.furstenberg_sarkozy_cubic_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.AllPowerSarkozyCrown.furstenberg_sarkozy_quartic_Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.AllPowerWeylArcs.weyl_all_k_minor_arc_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.AllPrimeSandersBogolyubov.sanders_quasipolynomial_bogolyubov_ruzsa_fp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.AllPrimeMeshulam.meshulam_1995_r3_fpn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.AllPrimeFreimanRuzsaAndU3.ruzsa_triangle_inequality_fp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.AllPrimeFreimanRuzsaAndU3.petridis_lemma_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.AllPrimeFreimanRuzsaAndU3.plunnecke_ruzsa_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.AllPrimeFreimanRuzsaAndU3.ruzsa_covering_lemma_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.AllPrimeFreimanRuzsaAndU3.sanders_quasipolynomial_freiman_ruzsa_fp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.AllPrimeFreimanRuzsaAndU3.op13_quasipolynomial_u3_linearization_fp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.AllPrimeFreimanRuzsaAndU3.op13_odd_prime_quadratic_phase_integration' depends on axioms: [propext,
 Quot.sound]
'Wave8Apex.AllPrimeFreimanRuzsaAndU3.op13_f5_u3_linearization_and_quadratic_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.lp1_kap_exact_all_k_all_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.sa_k_blindness_all_k_all_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.sos2_kap_upper_all_k_all_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.sos2_kap_exact_witness_all_k_all_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.convex_hierarchy_strict_separation_all_k_all_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.gowers_u2_le_u3_zp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.gvn_3pt_u2_zp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.gvn_4pt_u3_zp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.lasserre_deg3_4ap_forces_u2_zp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.LasserreMomentU3Bridge.lasserre_deg4_5ap_forces_u3_zp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.bohmanD8Code_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.shannon_d8_beats_hales_all_1mod4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.shannon_d8_c105_and_7_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.corners2d_le_half_sq_of_involution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_universal_three_quarters_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_five_corner_parity_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_subgroup_coset_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.exact_corners3d_z2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.exact_corners3d_z3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.order4_2d_tie_vs_3d_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_two_thirds_of_z3_subgroup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_47_64_of_z4_subgroup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.NonVacuityAndControls.control_p1_nonvacuous_cubic_and_quartic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.NonVacuityAndControls.control_p1_negative_cube_diff' does not depend on any axioms
'Wave8Apex.NonVacuityAndControls.control_p2_p3_nonvacuous_all_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.NonVacuityAndControls.control_p2_negative_3ap_f5' depends on axioms: [propext, Quot.sound]
'Wave8Apex.NonVacuityAndControls.control_p4_convex_separations_concrete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.NonVacuityAndControls.control_p4_lasserre_u2_u3_witnesses_and_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8Apex.NonVacuityAndControls.control_p5_s3_nonabelian_corners_and_shannon_4classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_furstenberg_sarkozy_all_k_quantitative_Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_furstenberg_sarkozy_all_k_density_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_furstenberg_sarkozy_cubic_and_quartic_Z' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_sanders_quasipolynomial_bogolyubov_ruzsa_fp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_meshulam_1995_r3_fpn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8ApexChallenge.spec_plunnecke_ruzsa_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8ApexChallenge.spec_sanders_quasipolynomial_freiman_ruzsa_fp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_op13_quasipolynomial_u3_linearization_fp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_op13_odd_prime_quadratic_phase_integration' depends on axioms: [propext, Quot.sound]
'Wave8ApexChallenge.spec_convex_hierarchy_strict_separation_all_k_all_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_gowers_u2_le_u3_and_gvn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8ApexChallenge.spec_lasserre_deg3_4ap_forces_u2_zp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8ApexChallenge.spec_lasserre_deg4_5ap_forces_u3_zp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8ApexChallenge.spec_shannon_d8_beats_hales_all_1mod4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8ApexChallenge.spec_shannon_d8_c105_and_7_records' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8ApexChallenge.spec_corners3d_five_corner_parity_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave8ApexChallenge.spec_exact_corners3d_z2_and_z3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave8ApexChallenge.spec_order4_2d_tie_vs_3d_split' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- VERIFY_AXIOMS:END -->

---

## AI-Assistance Disclosure & Dual Licensing

- **AI-Assistance Disclosure:** Alexander Stephen Donahue conceived the research program, selected the five pillars, defined the verification standards, and assumes full scholarly responsibility for all claims. AI coding and proof-engineering assistants (Google Antigravity / Gemini) assisted with Lean 4 formalization, algebraic verification, Python oracle authoring, and LaTeX typesetting; every theorem is independently verified by the Lean 4.36.0 kernel, `leanchecker --fresh`, and the AST-audited exact Python oracle.
- **Licenses:** Code (`Wave8Apex/`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `scripts/`, `.github/`) is licensed under [Apache-2.0](LICENSE); manuscripts, PDFs, and documentation (`paper/`, `dist/`, `README.md`, `CLAIMS.md`, `STATEMENT_FIDELITY.md`) are licensed under [CC-BY-4.0](LICENSE-DOCS).
