/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Solution

/-!
# Verbatim Axiom Footprint Audit (`VerifyAxioms.lean`)

Prints `#print axioms` for every headline theorem across all 5 Wave-8 Apex pillars,
all 18 Palomar `Solution` targets, and all non-vacuity / negative control theorems.
Every audited declaration must lie strictly within `[propext, Classical.choice, Quot.sound]`
with zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero custom axioms.
-/

-- Pillar 1: All-Power Furstenberg-Sarkozy over Z
#print axioms Wave8Apex.AllPowerSarkozyCrown.furstenberg_sarkozy_all_k_quantitative_Z
#print axioms Wave8Apex.AllPowerSarkozyCrown.furstenberg_sarkozy_all_k_density_zero
#print axioms Wave8Apex.AllPowerSarkozyCrown.furstenberg_sarkozy_cubic_Z
#print axioms Wave8Apex.AllPowerSarkozyCrown.furstenberg_sarkozy_quartic_Z
#print axioms Wave8Apex.AllPowerWeylArcs.weyl_all_k_minor_arc_bound

-- Pillar 2: All-Prime Sanders Quasipolynomial Bogolyubov-Ruzsa & Meshulam
#print axioms Wave8Apex.AllPrimeSandersBogolyubov.sanders_quasipolynomial_bogolyubov_ruzsa_fp
#print axioms Wave8Apex.AllPrimeMeshulam.meshulam_1995_r3_fpn

-- Pillar 3: All-Prime Plunnecke-Ruzsa, Sanders Freiman-Ruzsa & OP-13 U^3
#print axioms Wave8Apex.AllPrimeFreimanRuzsaAndU3.ruzsa_triangle_inequality_fp
#print axioms Wave8Apex.AllPrimeFreimanRuzsaAndU3.petridis_lemma_fp
#print axioms Wave8Apex.AllPrimeFreimanRuzsaAndU3.plunnecke_ruzsa_fp
#print axioms Wave8Apex.AllPrimeFreimanRuzsaAndU3.ruzsa_covering_lemma_fp
#print axioms Wave8Apex.AllPrimeFreimanRuzsaAndU3.sanders_quasipolynomial_freiman_ruzsa_fp
#print axioms Wave8Apex.AllPrimeFreimanRuzsaAndU3.op13_quasipolynomial_u3_linearization_fp
#print axioms Wave8Apex.AllPrimeFreimanRuzsaAndU3.op13_odd_prime_quadratic_phase_integration
#print axioms Wave8Apex.AllPrimeFreimanRuzsaAndU3.op13_f5_u3_linearization_and_quadratic_phase

-- Pillar 4 (B23): All-k All-Prime Convex Hierarchy Separation & Lasserre -> U^2 / U^3
#print axioms Wave8Apex.LasserreMomentU3Bridge.lp1_kap_exact_all_k_all_prime
#print axioms Wave8Apex.LasserreMomentU3Bridge.sa_k_blindness_all_k_all_prime
#print axioms Wave8Apex.LasserreMomentU3Bridge.sos2_kap_upper_all_k_all_prime
#print axioms Wave8Apex.LasserreMomentU3Bridge.sos2_kap_exact_witness_all_k_all_prime
#print axioms Wave8Apex.LasserreMomentU3Bridge.convex_hierarchy_strict_separation_all_k_all_prime
#print axioms Wave8Apex.LasserreMomentU3Bridge.gowers_u2_le_u3_zp
#print axioms Wave8Apex.LasserreMomentU3Bridge.gvn_3pt_u2_zp
#print axioms Wave8Apex.LasserreMomentU3Bridge.gvn_4pt_u3_zp
#print axioms Wave8Apex.LasserreMomentU3Bridge.lasserre_deg3_4ap_forces_u2_zp
#print axioms Wave8Apex.LasserreMomentU3Bridge.lasserre_deg4_5ap_forces_u3_zp

-- Pillar 5: All-1 (mod 4) D=8 Shannon Capacity & Universal 3D Corners
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.bohmanD8Code_valid
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.shannon_d8_beats_hales_all_1mod4
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.shannon_d8_c105_and_7_records
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.corners2d_le_half_sq_of_involution
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_universal_three_quarters_bound
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_five_corner_parity_obstruction
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_subgroup_coset_bound
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.exact_corners3d_z2
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.exact_corners3d_z3
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.order4_2d_tie_vs_3d_split
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_two_thirds_of_z3_subgroup
#print axioms Wave8Apex.All1Mod4ShannonAnd3DCorners.corners3d_47_64_of_z4_subgroup

-- Non-Vacuity & Adversarial Negative Controls
#print axioms Wave8Apex.NonVacuityAndControls.control_p1_nonvacuous_cubic_and_quartic
#print axioms Wave8Apex.NonVacuityAndControls.control_p1_negative_cube_diff
#print axioms Wave8Apex.NonVacuityAndControls.control_p2_p3_nonvacuous_all_primes
#print axioms Wave8Apex.NonVacuityAndControls.control_p2_negative_3ap_f5
#print axioms Wave8Apex.NonVacuityAndControls.control_p4_convex_separations_concrete
#print axioms Wave8Apex.NonVacuityAndControls.control_p4_lasserre_u2_u3_witnesses_and_negative
#print axioms Wave8Apex.NonVacuityAndControls.control_p5_s3_nonabelian_corners_and_shannon_4classes

-- Palomar Solution Targets (all 18)
#print axioms Wave8ApexChallenge.spec_furstenberg_sarkozy_all_k_quantitative_Z
#print axioms Wave8ApexChallenge.spec_furstenberg_sarkozy_all_k_density_zero
#print axioms Wave8ApexChallenge.spec_furstenberg_sarkozy_cubic_and_quartic_Z
#print axioms Wave8ApexChallenge.spec_sanders_quasipolynomial_bogolyubov_ruzsa_fp
#print axioms Wave8ApexChallenge.spec_meshulam_1995_r3_fpn
#print axioms Wave8ApexChallenge.spec_plunnecke_ruzsa_fp
#print axioms Wave8ApexChallenge.spec_sanders_quasipolynomial_freiman_ruzsa_fp
#print axioms Wave8ApexChallenge.spec_op13_quasipolynomial_u3_linearization_fp
#print axioms Wave8ApexChallenge.spec_op13_odd_prime_quadratic_phase_integration
#print axioms Wave8ApexChallenge.spec_convex_hierarchy_strict_separation_all_k_all_prime
#print axioms Wave8ApexChallenge.spec_gowers_u2_le_u3_and_gvn
#print axioms Wave8ApexChallenge.spec_lasserre_deg3_4ap_forces_u2_zp
#print axioms Wave8ApexChallenge.spec_lasserre_deg4_5ap_forces_u3_zp
#print axioms Wave8ApexChallenge.spec_shannon_d8_beats_hales_all_1mod4
#print axioms Wave8ApexChallenge.spec_shannon_d8_c105_and_7_records
#print axioms Wave8ApexChallenge.spec_corners3d_five_corner_parity_obstruction
#print axioms Wave8ApexChallenge.spec_exact_corners3d_z2_and_z3
#print axioms Wave8ApexChallenge.spec_order4_2d_tie_vs_3d_split
