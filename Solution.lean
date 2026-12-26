/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Wave8Apex

/-!
# Palomar Complete Solution (`Wave8Apex`)

Discharges all 18 headline specifications in `Challenge.lean` with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `maxHeartbeats` overrides.
-/

namespace Wave8ApexChallenge

open Wave8Apex
open Wave8Apex.RationalDFT
open Wave8Apex.AllPowerSarkozyCrown
open Wave8Apex.FpVectorSpace
open Wave8Apex.AllPrimeKhintchineChang
open Wave8Apex.AllPrimeSandersBogolyubov
open Wave8Apex.AllPrimeMeshulam
open Wave8Apex.AllPrimeFreimanRuzsaAndU3
open Wave8Apex.LasserreMomentU3Bridge
open Wave8Apex.All1Mod4ShannonAnd3DCorners

/-! ### Pillar 1: Unconditional All-Power `k ≥ 2` Furstenberg–Sárközy over `ℤ` -/

theorem spec_furstenberg_sarkozy_all_k_quantitative_Z (k : Nat) (hk : 2 ≤ k) (N : Nat) (hN : 2 ≤ N)
    (A : Nat → Bool) (hfree : IsPowerDiffFree k A N) :
    (countSet A N) ^ (E_FS_pow k) * Nat.log2 N ≤ C_FS_pow k * N ^ (E_FS_pow k) :=
  furstenberg_sarkozy_all_k_quantitative_Z k hk N hN A hfree

theorem spec_furstenberg_sarkozy_all_k_density_zero (k : Nat) (hk : 2 ≤ k) (ε_den : Nat) (hε : 1 ≤ ε_den) :
    ∃ N0 : Nat, 2 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N → ∀ A : Nat → Bool,
      IsPowerDiffFree k A N → countSet A N * ε_den ≤ N :=
  furstenberg_sarkozy_all_k_density_zero k hk ε_den hε

theorem spec_furstenberg_sarkozy_cubic_and_quartic_Z (N : Nat) (hN : 2 ≤ N) :
    (∀ A : Nat → Bool, IsPowerDiffFree 3 A N → (countSet A N) ^ 32 * Nat.log2 N ≤ C_FS_pow 3 * N ^ 32) ∧
    (∀ A : Nat → Bool, IsPowerDiffFree 4 A N → (countSet A N) ^ 64 * Nat.log2 N ≤ C_FS_pow 4 * N ^ 64) :=
  ⟨fun A hf => furstenberg_sarkozy_cubic_Z N hN A hf,
   fun A hf => furstenberg_sarkozy_quartic_Z N hN A hf⟩

/-! ### Pillar 2: All-Prime Sanders Quasipolynomial Bogolyubov–Ruzsa & Meshulam `r_3(𝔽_p^n)` -/

theorem spec_sanders_quasipolynomial_bogolyubov_ruzsa_fp {p : Nat} (hp : IsPrimeNat p)
    (n : Nat) (A : Nat → Bool) (hA : 0 < setCardFp p n A) :
    let R := logInvDensityFp p n (setCardFp p n A)
    ∃ Λ : List Nat,
      (∀ γ ∈ Λ, γ < p ^ n) ∧
      Λ.length ≤ sandersCodimBoundFp R ∧
      IsFpSubspace p n (fpPerp p n Λ) ∧
      p ^ n ≤ p ^ Λ.length * setCardFp p n (fpPerp p n Λ) ∧
      ∀ v < p ^ n, fpPerp p n Λ v = true → In2Asub2AFp p n A v :=
  sanders_quasipolynomial_bogolyubov_ruzsa_fp hp n A hA

theorem spec_meshulam_1995_r3_fpn {p : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    ∀ (n : Nat), 1 ≤ n → ∀ (A : Nat → Bool), Is3APFreeFp p n A →
      setCardFp p n A * n ≤ 2 * p ^ n :=
  meshulam_1995_r3_fpn hp hp3

/-! ### Pillar 3: All-Prime Plünnecke–Ruzsa, Sanders Freiman–Ruzsa & OP-13 `U^3` Linearization -/

theorem spec_plunnecke_ruzsa_fp {p n K : Nat} (hp : 1 ≤ p) (A : Nat → Bool)
    (hA : 0 < setCardFp p n A) (hK : setCardFp p n (fpSumset p n A A) ≤ K * setCardFp p n A) :
    ∀ k l : Nat,
      setCardFp p n (fpDiffset p n (fpIterSum p n A k) (fpIterSum p n A l)) ≤
      K ^ (k + l) * setCardFp p n A :=
  plunnecke_ruzsa_fp hp A hA hK

theorem spec_sanders_quasipolynomial_freiman_ruzsa_fp {p n K : Nat} (hp : IsPrimeNat p)
    (A : Nat → Bool) (hA : 0 < setCardFp p n A) (hK1 : 1 ≤ K)
    (hK : setCardFp p n (fpSumset p n A A) ≤ K * setCardFp p n A) :
    ∃ (W : Nat → Bool) (X : List Nat),
      IsFpSubspace p n W ∧
      (∀ v < p ^ n, W v = true → In2Asub2AFp p n A v) ∧
      setCardFp p n W ≤ K ^ 4 * setCardFp p n A ∧
      X.Nodup ∧
      (∀ x ∈ X, x < p ^ n ∧ A x = true) ∧
      X.length ≤ sandersFRCosetBound p K ∧
      ∀ a < p ^ n, A a = true → ∃ x ∈ X, W (fpSub p n a x) = true :=
  sanders_quasipolynomial_freiman_ruzsa_fp hp A hA hK1 hK

theorem spec_op13_quasipolynomial_u3_linearization_fp {p n K : Nat} (hp : IsPrimeNat p)
    (H : Nat → Bool) (φ : Nat → Nat)
    (hH : 0 < setCardFp p n H) (hφ_lt : ∀ h < p ^ n, φ h < p ^ n) (hK1 : 1 ≤ K)
    (hΓ_double :
      let Γ : Nat → Bool := fun z => H (fpPairFst p n z) && (fpPairSnd p n z == φ (fpPairFst p n z))
      setCardFp p (2 * n) (fpSumset p (2 * n) Γ Γ) ≤ K * setCardFp p (2 * n) Γ) :
    ∃ (M : Nat → Nat) (c0 : Nat) (H' : Nat → Bool),
      c0 < p ^ n ∧
      (∀ x < p ^ n, M x < p ^ n) ∧
      (∀ x < p ^ n, ∀ y < p ^ n, M (fpAdd p n x y) = fpAdd p n (M x) (M y)) ∧
      (∀ c x, x < p ^ n → M (fpScale p n c x) = fpScale p n c (M x)) ∧
      (∀ h < p ^ n, H' h = true → H h = true ∧ φ h = fpAdd p n (M h) c0) ∧
      setCardFp p n H ≤ setCardFp p n H' * (K ^ 4 * sandersFRCosetBound p K * sandersFRCosetBound p K) :=
  op13_quasipolynomial_u3_linearization_fp hp H φ hH hφ_lt hK1 hΓ_double

theorem spec_op13_odd_prime_quadratic_phase_integration {p n : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p)
    (V : Nat → Bool) (hV : IsFpSubspace p n V)
    (M : Nat → Nat) (c0 : Nat)
    (hM_add : ∀ x < p ^ n, ∀ y < p ^ n, M (fpAdd p n x y) = fpAdd p n (M x) (M y))
    (hM_sym : ∀ u < p ^ n, ∀ v < p ^ n, V u = true → V v = true → fpDot p n (M u) v = fpDot p n u (M v)) :
    let inv2 := (p + 1) / 2
    let Q (x : Nat) : Nat := (inv2 * fpDot p n (M x) x + fpDot p n c0 x) % p
    (2 * inv2) % p = 1 ∧
    ∀ x < p ^ n, ∀ h < p ^ n, V x = true → V h = true →
      Q (fpAdd p n x h) = (Q x + fpDot p n (M h) x + Q h) % p :=
  op13_odd_prime_quadratic_phase_integration hp hp3 V hV M c0 hM_add hM_sym

/-! ### Pillar 4 (Closing Blindspot `B23`): Convex Hierarchy Separation & Lasserre `→ U^2 / U^3` Bridges -/

theorem spec_convex_hierarchy_strict_separation_all_k_all_prime {p k : Nat}
    (hp : IsPrimeNat p) (hk : 3 ≤ k) (hpk : k < p) :
    let val_SOS2 : QRat := QRat.mkPos ((p * (k - 2) + 1 : Nat) : Int) (p * (k - 1))
      (Nat.mul_pos (by have := hp.1; omega) (by omega))
    let val_SAk : QRat := QRat.mkPos ((k - 1 : Nat) : Int) k (by omega)
    let gap : QRat := QRat.mkPos ((p - k : Nat) : Int) (p * k * (k - 1))
      (Nat.mul_pos (Nat.mul_pos (by have := hp.1; omega) (by omega)) (by omega))
    val_SOS2 < val_SAk ∧
    val_SAk - val_SOS2 ≈q gap ∧
    (∀ x Y, ValidSOS2 p k x Y → rSum (List.range p) x ≤ QRat.ofNat p * val_SOS2) ∧
    (∃ x Y, ValidSOS2 p k x Y ∧ rSum (List.range p) x ≈q QRat.ofNat p * val_SOS2) ∧
    (∃ x y, ValidSAkLocal p k x y ∧ rSum (List.range p) x ≈q QRat.ofNat p * val_SAk) :=
  convex_hierarchy_strict_separation_all_k_all_prime hp hk hpk

theorem spec_gowers_u2_le_u3_and_gvn {p a b c : Nat} (hp : IsPrimeNat p)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < p)
    (f0 f1 f2 f3 : Nat → Int)
    (hf0 : ∀ x < p, -1 ≤ f0 x ∧ f0 x ≤ 1)
    (hf1 : ∀ x < p, -1 ≤ f1 x ∧ f1 x ≤ 1)
    (hf2 : ∀ x < p, -1 ≤ f2 x ∧ f2 x ≤ 1) :
    u2Norm4Zp p f3 * u2Norm4Zp p f3 ≤ (p : Int) * (p : Int) * u3Norm8Zp p f3 ∧
    (zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      f0 x * f1 ((x + a * d) % p) * f2 ((x + b * d) % p) * f3 ((x + c * d) % p)))) ^ 8 ≤
      (p : Int) ^ 12 * u3Norm8Zp p f3 :=
  ⟨gowers_u2_le_u3_zp (by have := hp.1; omega) f3,
   gvn_4pt_u3_zp hp ha hab hbc hc f0 f1 f2 f3 hf0 hf1 hf2⟩

theorem spec_lasserre_deg3_4ap_forces_u2_zp {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (A : Nat → Bool) (hfree : IsKapFreeZp p 4 A) (hdens : p < 2 * setCardZp p A) :
    let a : Int := (setCardZp p A : Int)
    let R : Int := (2 * a - (p : Int)) * (((p : Int) - a) * ((p : Int) - a) + a * a - (p : Int))
    let D12 : Int := a * a * a - (p : Int) * (tripleCountZp p 1 2 A + a)
    let D13 : Int := a * a * a - (p : Int) * (tripleCountZp p 1 3 A + a)
    0 < R ∧
    R ≤ 2 * D12 + 2 * D13 ∧
    R ^ 4 ≤ 256 * a ^ 5 * u2Norm4Zp p (balZp p A) ∧
    0 < u2Norm4Zp p (balZp p A) :=
  lasserre_deg3_4ap_forces_u2_zp hp hp5 A hfree hdens

theorem spec_lasserre_deg4_5ap_forces_u3_zp {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (A : Nat → Bool) (hfree : IsKapFreeZp p 5 A) (hdens : p + 2 ≤ 2 * setCardZp p A) :
    let a : Int := (setCardZp p A : Int)
    let R5 : Int := 5 * a * ((2 * a - (p : Int)) * (((p : Int) - a) * ((p : Int) - a) + a * a) - (p : Int) * (p : Int))
    let S3 : Int :=
      tripleCountZp p 1 2 A + tripleCountZp p 1 3 A + tripleCountZp p 1 4 A +
      tripleCountZp p 2 3 A + tripleCountZp p 2 4 A + tripleCountZp p 3 4 A +
      tripleCountZp p 1 2 A + tripleCountZp p 1 3 A + tripleCountZp p 2 3 A + tripleCountZp p 1 2 A
    let S4 : Int :=
      quadCountZp p 1 2 3 A + quadCountZp p 1 2 4 A + quadCountZp p 1 3 4 A +
      quadCountZp p 2 3 4 A + quadCountZp p 1 2 3 A
    let E3_dev : Int := (p : Int) * (S3 + 10 * a) - 10 * a * a * a
    let E4_dev : Int := 5 * a * a * a * a - (p : Int) * (p : Int) * (S4 + 5 * a)
    20 * a ≤ R5 ∧
    R5 ≤ 3 * (p : Int) * E3_dev + 4 * E4_dev ∧
    R5 ^ 8 ≤ (70 : Int) ^ 8 * (p : Int) ^ 20 * u3Norm8Zp p (balZp p A) ∧
    0 < u3Norm8Zp p (balZp p A) :=
  lasserre_deg4_5ap_forces_u3_zp hp hp5 A hfree hdens

/-! ### Pillar 5: All-`1 (mod 4)` `D = 8` Shannon Capacity & Universal 3D Corners -/

theorem spec_shannon_d8_beats_hales_all_1mod4 (n : Nat) (hn17 : 17 ≤ n) (hmod : n % 4 = 1) :
    ∃ S : List (Fin 8 → Nat),
      halesD2 n ^ 4 < S.length ∧
      S.Nodup ∧
      (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
      (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v) :=
  shannon_d8_beats_hales_all_1mod4 n hn17 hmod

theorem spec_shannon_d8_c105_and_7_records :
    (bohmanD8Code 105 465465 26 682 17739).length = 56577561665625 ∧
    (∀ u ∈ bohmanD8Code 105 465465 26 682 17739, ∀ v ∈ bohmanD8Code 105 465465 26 682 17739, ¬strongProd8Adj 105 u v) ∧
    (∀ n ∈ [109, 113, 117, 121, 125, 129, 133],
      ∃ S : List (Fin 8 → Nat),
        halesD2 n ^ 4 < S.length ∧ S.Nodup ∧
        (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
        (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v)) :=
  shannon_d8_c105_and_7_records

theorem spec_corners3d_five_corner_parity_obstruction {m : Nat} (G : FinGroup m)
    (g : Fin m) (hg1 : g ≠ G.e) (hg2 : G.mul g g ≠ G.e)
    (A : Fin m → Fin m → Fin m → Bool) (hfree : IsCorner3DFree G A) :
    4 * card3D A < 3 * (m * m * m) :=
  corners3d_five_corner_parity_obstruction G g hg1 hg2 A hfree

theorem spec_exact_corners3d_z2_and_z3 :
    (∀ A, IsCorner3DFree (groupZmod 2 (by decide)) A → card3D A ≤ 6) ∧
    (∃ A, IsCorner3DFree (groupZmod 2 (by decide)) A ∧ card3D A = 6) ∧
    (∀ A, IsCorner3DFree (groupZmod 3 (by decide)) A → card3D A ≤ 18) ∧
    (∃ A, IsCorner3DFree (groupZmod 3 (by decide)) A ∧ card3D A = 18) :=
  ⟨exact_corners3d_z2.1, exact_corners3d_z2.2, exact_corners3d_z3.1, exact_corners3d_z3.2⟩

theorem spec_order4_2d_tie_vs_3d_split :
    (∀ A, IsCorner2DFree (groupZmod 4 (by decide)) A → card2D A ≤ 8) ∧
    (∃ A, IsCorner2DFree (groupZmod 4 (by decide)) A ∧ card2D A = 8) ∧
    (∀ A, IsCorner2DFree groupF2Sq A → card2D A ≤ 8) ∧
    (∃ A, IsCorner2DFree groupF2Sq A ∧ card2D A = 8) ∧
    (∀ A, IsCorner3DFree groupF2Sq A → card3D A ≤ 48) ∧
    (∃ A, IsCorner3DFree groupF2Sq A ∧ card3D A = 48) ∧
    (∀ A, IsCorner3DFree (groupZmod 4 (by decide)) A → card3D A ≤ 47) ∧
    (∃ A, IsCorner3DFree (groupZmod 4 (by decide)) A ∧ card3D A = 42) :=
  order4_2d_tie_vs_3d_split

end Wave8ApexChallenge
