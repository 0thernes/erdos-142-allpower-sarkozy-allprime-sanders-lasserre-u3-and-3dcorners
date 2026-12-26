/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Wave8Apex.AllPowerSarkozyCrown
import Wave8Apex.AllPrimeSandersBogolyubov
import Wave8Apex.AllPrimeMeshulam
import Wave8Apex.AllPrimeFreimanRuzsaAndU3
import Wave8Apex.LasserreMomentU3Bridge
import Wave8Apex.All1Mod4ShannonAnd3DCorners

/-!
# Non-Vacuity Witnesses & Negative Adversarial Controls for All 5 Wave-8 Apex Pillars

Proves that every hypothesis bundle across Pillars 1–5 is constructively non-vacuous
(with explicit concrete witnesses and sharp instantiations) AND that deliberately
weakened/invalid predicates fail (adversarial negative controls).
Zero Mathlib, zero `sorry`, zero `native_decide`, zero `maxHeartbeats` overrides.
-/

namespace Wave8Apex.NonVacuityAndControls

open Wave8Apex
open Wave8Apex.AllPowerSarkozyCrown
open Wave8Apex.FpVectorSpace
open Wave8Apex.AllPrimeKhintchineChang
open Wave8Apex.AllPrimeSandersBogolyubov
open Wave8Apex.AllPrimeMeshulam
open Wave8Apex.AllPrimeFreimanRuzsaAndU3
open Wave8Apex.LasserreMomentU3Bridge
open Wave8Apex.All1Mod4ShannonAnd3DCorners

/-! ### Helper Primality Witness `IsPrimeNat 7` -/

theorem isPrimeNat_seven : IsPrimeNat 7 :=
  ⟨by decide, fun d h1 h2 hd => by
    rcases hd with ⟨k, hk⟩
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩

/-! ### Pillar 1 Controls: All-Power Furstenberg–Sárközy over `ℤ` -/

/-- Non-vacuity witness: `{0, 2, 4, 6}` in `[0, 10)` is cube-difference-free (`k = 3`),
    fourth-power-free (`k = 4`), and instantiates both `furstenberg_sarkozy_cubic_Z` and
    `furstenberg_sarkozy_quartic_Z`. -/
theorem control_p1_nonvacuous_cubic_and_quartic :
    let A : Nat → Bool := fun x => x == 0 || x == 2 || x == 4 || x == 6
    IsPowerDiffFree 3 A 10 ∧
    IsPowerDiffFree 4 A 10 ∧
    countSet A 10 = 4 ∧
    (countSet A 10) ^ 32 * Nat.log2 10 ≤ C_FS_pow 3 * 10 ^ 32 ∧
    (countSet A 10) ^ 64 * Nat.log2 10 ≤ C_FS_pow 4 * 10 ^ 64 := by
  dsimp only
  let A : Nat → Bool := fun x => x == 0 || x == 2 || x == 4 || x == 6
  have h3 : IsPowerDiffFree 3 A 10 := by
    intro x y d hx hy hd hAx hAy hdiff
    have hcases : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
      simp only [A, Bool.or_eq_true, beq_iff_eq] at hAx; omega
    have hcasesy : y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6 := by
      simp only [A, Bool.or_eq_true, beq_iff_eq] at hAy; omega
    have hd2 : d = 1 ∨ 2 ≤ d := by omega
    rcases hd2 with rfl | hdge2
    · rcases hcases with rfl | rfl | rfl | rfl <;> rcases hcasesy with rfl | rfl | rfl | rfl <;> omega
    · have : 8 ≤ d ^ 3 := by
        have h1 : 2 * 2 ≤ d * d := Nat.mul_le_mul hdge2 hdge2
        have h2 : 2 * 2 * 2 ≤ d * d * d := Nat.mul_le_mul h1 hdge2
        simpa [Nat.pow_succ, Nat.pow_zero] using h2
      omega
  have h4 : IsPowerDiffFree 4 A 10 := by
    intro x y d hx hy hd hAx hAy hdiff
    have hcases : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
      simp only [A, Bool.or_eq_true, beq_iff_eq] at hAx; omega
    have hcasesy : y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6 := by
      simp only [A, Bool.or_eq_true, beq_iff_eq] at hAy; omega
    have hd2 : d = 1 ∨ 2 ≤ d := by omega
    rcases hd2 with rfl | hdge2
    · rcases hcases with rfl | rfl | rfl | rfl <;> rcases hcasesy with rfl | rfl | rfl | rfl <;> omega
    · have : 16 ≤ d ^ 4 := by
        have h1 : 2 * 2 ≤ d * d := Nat.mul_le_mul hdge2 hdge2
        have h2 : 4 * 4 ≤ (d * d) * (d * d) := Nat.mul_le_mul h1 h1
        simpa [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc] using h2
      omega
  exact ⟨h3, h4, by decide,
    furstenberg_sarkozy_cubic_Z 10 (by decide) A h3,
    furstenberg_sarkozy_quartic_Z 10 (by decide) A h4⟩

/-- Adversarial negative control: `{0, 8}` in `[0, 10)` is NOT cube-difference-free (`8 - 0 = 2^3`). -/
theorem control_p1_negative_cube_diff :
    ¬IsPowerDiffFree 3 (fun x => x == 0 || x == 8) 10 := by
  intro hfree
  exact hfree 0 8 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Pillars 2 & 3 Controls: All-Prime Sanders Bogolyubov–Ruzsa, Meshulam, Freiman–Ruzsa & OP-13 `U^3` -/

/-- Non-vacuity witness across `p = 2, 3, 5`: Sanders Bogolyubov–Ruzsa & Freiman–Ruzsa + Meshulam `r_3(𝔽_5^2)`. -/
theorem control_p2_p3_nonvacuous_all_primes :
    -- Sanders Bogolyubov–Ruzsa non-vacuous at p = 2, p = 3, and p = 5
    (∃ Λ : List Nat, Λ.length ≤ sandersCodimBoundFp (logInvDensityFp 5 1 (setCardFp 5 1 (fun x => x < 3))) ∧
      IsFpSubspace 5 1 (fpPerp 5 1 Λ) ∧
      ∀ v < 5 ^ 1, fpPerp 5 1 Λ v = true → In2Asub2AFp 5 1 (fun x => x < 3) v) ∧
    -- Meshulam non-vacuous at p = 5, n = 1, A = {0, 1} (exact max 3-AP-free set in 𝔽_5!)
    (Is3APFreeFp 5 1 (fun x => x == 0 || x == 1) ∧
      setCardFp 5 1 (fun x => x == 0 || x == 1) * 1 ≤ 2 * 5 ^ 1) ∧
    -- Sanders Quasipolynomial Freiman–Ruzsa non-vacuous on a doubling-1 subgroup `{0, 1, 2, 3, 4} = 𝔽_5`
    (∃ (W : Nat → Bool) (X : List Nat),
      IsFpSubspace 5 1 W ∧ X.length ≤ sandersFRCosetBound 5 1 ∧
      ∀ a < 5 ^ 1, (fun _ => true) a = true → ∃ x ∈ X, W (fpSub 5 1 a x) = true) := by
  have h5card : 0 < setCardFp 5 1 (fun x => x < 3) := by decide
  obtain ⟨Λ, _, hlen, hsub, _, hinc⟩ :=
    sanders_quasipolynomial_bogolyubov_ruzsa_fp isPrimeNat_five 1 (fun x => x < 3) h5card
  have h3ap : Is3APFreeFp 5 1 (fun x => x == 0 || x == 1) := by
    intro x y z hx hy hz hAx hAy hAz hadd
    have hEq : ∀ a b c : Fin 5,
        (a.val == 0 || a.val == 1) = true →
        (b.val == 0 || b.val == 1) = true →
        (c.val == 0 || c.val == 1) = true →
        fpAdd 5 1 a.val c.val = fpAdd 5 1 b.val b.val → a.val = b.val := by decide
    exact hEq ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hAx hAy hAz hadd
  have hmesh := meshulam_1995_r3_fpn isPrimeNat_five (by decide) 1 (by decide) _ h3ap
  have hfr_pos : 0 < setCardFp 5 1 (fun _ => true) := by decide
  have hfr_dbl : setCardFp 5 1 (fpSumset 5 1 (fun _ => true) (fun _ => true)) ≤ 1 * setCardFp 5 1 (fun _ => true) := by decide
  obtain ⟨W, X, hWsub, _, _, _, _, hXlen, hXcov⟩ :=
    sanders_quasipolynomial_freiman_ruzsa_fp (K := 1) isPrimeNat_five (fun _ => true) hfr_pos (by decide) hfr_dbl
  exact ⟨⟨Λ, hlen, hsub, hinc⟩, ⟨h3ap, hmesh⟩, ⟨W, X, hWsub, hXlen, hXcov⟩⟩

/-- Adversarial negative control: `{0, 1, 2}` in `𝔽_5^1` contains a 3-AP (`0 + 2 = 1 + 1`),
    so it fails `Is3APFreeFp 5 1`. -/
theorem control_p2_negative_3ap_f5 :
    ¬Is3APFreeFp 5 1 (fun x => x == 0 || x == 1 || x == 2) := by
  intro hfree
  have h01 := hfree 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

/-! ### Pillar 4 Controls (`B23`): Convex Hierarchy Separation & Degree-3/4 Lasserre `→ U^2/U^3` -/

/-- Non-vacuity witness for `convex_hierarchy_strict_separation_all_k_all_prime` at
    `(k, p) = (3, 5), (4, 5), (5, 7)`, proving exact strict separations
    `3/5 < 2/3` (gap `1/15`? wait: `(5*1+1)/(5*2) = 6/10 = 3/5 < 2/3`, gap `(5-3)/(5*3*2) = 2/30 = 1/15`),
    `11/15 < 3/4` (gap `1/60`), and `11/14 < 4/5` (gap `1/70`). -/
theorem control_p4_convex_separations_concrete :
    (QRat.mkPos 6 10 (by decide) < QRat.mkPos 2 3 (by decide) ∧
     QRat.mkPos 2 3 (by decide) - QRat.mkPos 6 10 (by decide) ≈q QRat.mkPos 2 30 (by decide)) ∧
    (QRat.mkPos 11 15 (by decide) < QRat.mkPos 3 4 (by decide) ∧
     QRat.mkPos 3 4 (by decide) - QRat.mkPos 11 15 (by decide) ≈q QRat.mkPos 1 60 (by decide)) ∧
    (QRat.mkPos 22 28 (by decide) < QRat.mkPos 4 5 (by decide) ∧
     QRat.mkPos 4 5 (by decide) - QRat.mkPos 22 28 (by decide) ≈q QRat.mkPos 2 140 (by decide)) := by
  have h35 := convex_hierarchy_strict_separation_all_k_all_prime (p := 5) (k := 3) isPrimeNat_five (by decide) (by decide)
  have h45 := convex_hierarchy_strict_separation_all_k_all_prime (p := 5) (k := 4) isPrimeNat_five (by decide) (by decide)
  have h57 := convex_hierarchy_strict_separation_all_k_all_prime (p := 7) (k := 5) isPrimeNat_seven (by decide) (by decide)
  exact ⟨⟨h35.1, h35.2.1⟩, ⟨h45.1, h45.2.1⟩, ⟨h57.1, h57.2.1⟩⟩

/-- Non-vacuity witness for BOTH Lasserre `→ U^2 / U^3` bridges on `ℤ/5ℤ`:
    - `A_4 = {0, 1, 2}` has `|A_4| = 3`, `2|A_4| = 6 > 5`, is 4-AP-free mod 5, and forces `0 < U^2_4(bal A_4)`!
    - `A_5 = {0, 1, 2, 3}` has `|A_5| = 4`, `2|A_5| = 8 ≥ 7`, is 5-AP-free mod 5, and forces `0 < U^3_8(bal A_5)`!
    - Adversarial negative control: `A_5 = {0, 1, 2, 3}` is NOT 4-AP-free mod 5! -/
theorem control_p4_lasserre_u2_u3_witnesses_and_negative :
    let A4 : Nat → Bool := fun x => x == 0 || x == 1 || x == 2
    let A5 : Nat → Bool := fun x => x == 0 || x == 1 || x == 2 || x == 3
    IsKapFreeZp 5 4 A4 ∧ 0 < u2Norm4Zp 5 (balZp 5 A4) ∧
    IsKapFreeZp 5 5 A5 ∧ 0 < u3Norm8Zp 5 (balZp 5 A5) ∧
    ¬IsKapFreeZp 5 4 A5 := by
  dsimp only
  let A4 : Nat → Bool := fun x => x == 0 || x == 1 || x == 2
  let A5 : Nat → Bool := fun x => x == 0 || x == 1 || x == 2 || x == 3
  have hA4_free : IsKapFreeZp 5 4 A4 := by
    intro x hx d hd1 hdp
    have hchk : ∀ xf df : Fin 5, 1 ≤ df.val →
        ∃ j : Fin 4, A4 ((xf.val + j.val * df.val) % 5) = false := by decide
    obtain ⟨j, hj⟩ := hchk ⟨x, hx⟩ ⟨d, hdp⟩ hd1
    exact ⟨j.val, j.isLt, hj⟩
  have hA4_dens : 5 < 2 * setCardZp 5 A4 := by decide
  have hU2 := (lasserre_deg3_4ap_forces_u2_zp isPrimeNat_five (by decide) A4 hA4_free hA4_dens).2.2.2
  have hA5_free : IsKapFreeZp 5 5 A5 := by
    intro x hx d hd1 hdp
    have hchk : ∀ xf df : Fin 5, 1 ≤ df.val →
        ∃ j : Fin 5, A5 ((xf.val + j.val * df.val) % 5) = false := by decide
    obtain ⟨j, hj⟩ := hchk ⟨x, hx⟩ ⟨d, hdp⟩ hd1
    exact ⟨j.val, j.isLt, hj⟩
  have hA5_dens : 5 + 2 ≤ 2 * setCardZp 5 A5 := by decide
  have hU3 := (lasserre_deg4_5ap_forces_u3_zp isPrimeNat_five (by decide) A5 hA5_free hA5_dens).2.2.2
  have hneg : ¬IsKapFreeZp 5 4 A5 := by
    intro hf
    obtain ⟨j, hj, hfalse⟩ := hf 0 (by decide) 1 (by decide) (by decide)
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [A5] at hfalse
  exact ⟨hA4_free, hU2, hA5_free, hU3, hneg⟩

/-! ### Pillar 5 Controls: All 4 Mod-16 Shannon Classes + Non-Abelian `S_3` 3D Corners Cap `≤ 144` -/

/-- Explicit non-Abelian symmetric group `S_3` of order 6 (`0=e, 1=(012), 2=(021), 3=(01), 4=(02), 5=(12)`). -/
def s3MulNat (a b : Nat) : Nat :=
  match a, b with
  | 0, b => b
  | a, 0 => a
  | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 4 | 1, 4 => 5 | 1, 5 => 3
  | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 5 | 2, 4 => 3 | 2, 5 => 4
  | 3, 1 => 5 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 1
  | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 2
  | 5, 1 => 4 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0
  | _, _ => 0

def s3InvNat (a : Nat) : Nat :=
  match a with
  | 1 => 2 | 2 => 1 | x => x

def groupS3 : FinGroup 6 where
  e := ⟨0, by decide⟩
  mul a b := ⟨s3MulNat a.val b.val % 6, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨s3InvNat a.val % 6, Nat.mod_lt _ (by decide)⟩
  mul_assoc := by decide
  e_mul := by decide
  mul_e := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Non-vacuity witness on non-Abelian `S_3` + all 4 base mod-16 Shannon cycles (`C_17, C_21, C_25, C_29`)
    + adversarial negative control showing a 3D corner in `(ℤ/2ℤ)^3` fails `IsCorner3DFree`:
    1. `groupS3` is strictly non-Abelian (`mul 3 1 = 5 ≠ 4 = mul 1 3`);
    2. Via our `ℤ/3ℤ` subgroup-coset theorem (`A_3 = {0, 1, 2} ≤ S_3`, index `2`), EVERY 3D
       right-right corner-free subset `A ⊆ S_3^3` satisfies `|A| ≤ 144 = (2/3) * 6^3` (beating `3/4` = `162`!);
    3. All 4 base mod-16 cycles `n ∈ {17, 21, 25, 29}` instantiate `shannon_d8_beats_hales_all_1mod4`;
    4. Negative control: `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}` fails `IsCorner3DFree (groupZmod 2 ...)`. -/
theorem control_p5_s3_nonabelian_corners_and_shannon_4classes :
    groupS3.mul ⟨3, by decide⟩ ⟨1, by decide⟩ ≠ groupS3.mul ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
    (∀ A, IsCorner3DFree groupS3 A → card3D A ≤ 144) ∧
    (∀ n ∈ [17, 21, 25, 29],
      ∃ S : List (Fin 8 → Nat),
        halesD2 n ^ 4 < S.length ∧ S.Nodup ∧
        (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
        (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v)) ∧
    ¬IsCorner3DFree (groupZmod 2 (by decide))
      (fun x y z => (x.val == 0 && y.val == 0 && z.val == 0) ||
                    (x.val == 1 && y.val == 0 && z.val == 0) ||
                    (x.val == 0 && y.val == 1 && z.val == 0) ||
                    (x.val == 0 && y.val == 0 && z.val == 1)) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro A hfree
    let ι : Fin 3 → Fin 6 := fun u => ⟨u.val, by omega⟩
    let T : List (Fin 6) := [⟨0, by decide⟩, ⟨3, by decide⟩]
    have hι_mul : ∀ u v : Fin 3, ι ((groupZmod 3 (by decide)).mul u v) = groupS3.mul (ι u) (ι v) := by decide
    have hι_inj : ∀ u v : Fin 3, ι u = ι v → u = v := by decide
    have hcover : ∀ x : Fin 6, ∃ t ∈ T, ∃ u : Fin 3, x = groupS3.mul t (ι u) := by decide
    have h := corners3d_two_thirds_of_z3_subgroup groupS3 ι hι_mul hι_inj T hcover A hfree
    simpa [T] using h
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    all_goals exact shannon_d8_beats_hales_all_1mod4 _ (by decide) (by decide)
  · intro hfree
    exact hfree ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      ⟨by decide, by decide, by decide, by decide⟩

end Wave8Apex.NonVacuityAndControls
