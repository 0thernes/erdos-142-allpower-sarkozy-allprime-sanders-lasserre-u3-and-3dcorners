import Wave8Apex.AllPrimeKhintchineChang

/-!
# All-Odd-Prime `p ≥ 3` Meshulam (1995) Theorem on `𝔽_p^n` (`|A| · n ≤ 2 · p^n`)

Zero-Mathlib, zero-`Real`, zero-`Complex`, zero-square-root proof of Roy Meshulam's (1995)
classic theorem for **EVERY odd prime `p ≥ 3`** and **EVERY dimension `n ≥ 1`**:
if `A ⊆ 𝔽_p^n` contains no nontrivial 3-term arithmetic progression (`x + z = 2y`, `x ≠ y`), then
`setCardFp p n A * n ≤ 2 * p ^ n`.

Proof architecture:
1. Exact 3-AP Fourier counting identity on `𝔽_p^n` using `γ ↦ fpScale p n (p - 2) γ` bijection
   for odd prime `p ≥ 3` (`fpInv p (p - 2)` exists cleanly!).
2. Zero-square-root Fourier bias extraction via `gSum_cauchy_schwarz` (Lagrange identity in `ℚ[i]`)
   and `fpDft_parseval_approx`.
3. Zero-`p`-loss hyperplane shift identity `|Â(γ_0)| ≤ p · c_max - |A| + O(1/E)` via `c_max - c_t ≥ 0`.
4. Induction on `n` via `hyperplane_3ap_reduction` (`𝔽_p^(n-1) ≃ H_t`) with strict integer gap `≥ 1`
   crushing all `O(1/E)` rational-root errors cleanly.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

namespace Wave8Apex.AllPrimeMeshulam

open Wave8Apex
open Wave8Apex.RationalFourier
open Wave8Apex.RationalDFT
open Wave8Apex.FpVectorSpace
open Wave8Apex.AllPrimeKhintchineChang

/-! ### Section 1: Exact Helpers (`n^2 ≤ 2 · 3^n`, `max` on `QRat`, `fpChi` 3-AP Character Product) -/

private theorem gauss_zero_mul_eqv (z : GaussRat) : GaussRat.zero * z ≈g GaussRat.zero :=
  GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (gauss_mul_zero_eqv z)

/-- Exact zero-square-root AM-GM identity in `ℚ[i]`:
    `K * |a - b|^2 ≤ (K + 1) * |b|^2 + K * (K + 1) * |a|^2`
    from `K |a - b|^2 + |K a + b|^2 = (K + 1) |b|^2 + K (K + 1) |a|^2`. -/
private theorem gauss_amgm_sub_le (K : Nat) (a b : GaussRat) :
    QRat.ofNat K * (a - b).normSq ≤
    QRat.ofNat (K + 1) * b.normSq + QRat.ofNat (K * (K + 1)) * a.normSq := by
  have hid : QRat.ofNat K * (a - b).normSq + (⟨QRat.ofNat K, QRat.zero⟩ * a + b).normSq ≈q
      QRat.ofNat (K + 1) * b.normSq + QRat.ofNat (K * (K + 1)) * a.normSq := by
    have hsub_ex : ∀ u v : QRat, QRat.ofNat K * ((u - v) * (u - v)) + (QRat.ofNat K * u + v) * (QRat.ofNat K * u + v) ≈q
        QRat.ofNat (K + 1) * (v * v) + QRat.ofNat (K * (K + 1)) * (u * u) := fun u v => by
      unfold QRat.eqv QRat.ofNat
      change (((K : Int) * ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int)))) *
          ((((1 * u.den) * v.den) * ((1 * u.den) * v.den) : Nat) : Int) +
        (((K : Int) * u.num * (v.den : Int) + v.num * ((1 * u.den : Nat) : Int)) *
          ((K : Int) * u.num * (v.den : Int) + v.num * ((1 * u.den : Nat) : Int))) * ((1 * ((u.den * v.den) * (u.den * v.den)) : Nat) : Int)) *
        (((1 * (v.den * v.den)) * (1 * (u.den * u.den)) : Nat) : Int) =
        ((((K + 1 : Nat) : Int) * (v.num * v.num)) * ((1 * (u.den * u.den) : Nat) : Int) +
          (((K * (K + 1) : Nat) : Int) * (u.num * u.num)) * ((1 * (v.den * v.den) : Nat) : Int)) *
        (((1 * ((u.den * v.den) * (u.den * v.den))) * (((1 * u.den) * v.den) * ((1 * u.den) * v.den)) : Nat) : Int)
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind
    have hKa : ⟨QRat.ofNat K, QRat.zero⟩ * a ≈g ⟨QRat.ofNat K * a.re, QRat.ofNat K * a.im⟩ := by
      constructor
      · unfold QRat.eqv QRat.ofNat QRat.zero
        change (((K : Int) * a.re.num) * ((1 * a.im.den : Nat) : Int) - (0 * a.im.num) * ((1 * a.re.den : Nat) : Int)) * ((1 * a.re.den : Nat) : Int) =
          ((K : Int) * a.re.num) * (((1 * a.re.den) * (1 * a.im.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      · unfold QRat.eqv QRat.ofNat QRat.zero
        change (((K : Int) * a.im.num) * ((1 * a.re.den : Nat) : Int) + (0 * a.re.num) * ((1 * a.im.den : Nat) : Int)) * ((1 * a.im.den : Nat) : Int) =
          ((K : Int) * a.im.num) * (((1 * a.im.den) * (1 * a.re.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hns_ka := GaussRat.normSq_eqv_congr (GaussRat.eqv_add_congr hKa (GaussRat.eqv_refl b))
    have hadd_rearr : ∀ p1 q1 r1 s1 : QRat, (p1 + q1) + (r1 + s1) ≈q (p1 + r1) + (q1 + s1) := fun p1 q1 r1 s1 => by
      unfold QRat.eqv
      change ((p1.num * (q1.den : Int) + q1.num * (p1.den : Int)) * ((r1.den * s1.den : Nat) : Int) +
          (r1.num * (s1.den : Int) + s1.num * (r1.den : Int)) * ((p1.den * q1.den : Nat) : Int)) * (((p1.den * r1.den) * (q1.den * s1.den) : Nat) : Int) =
        ((p1.num * (r1.den : Int) + r1.num * (p1.den : Int)) * ((q1.den * s1.den : Nat) : Int) +
          (q1.num * (s1.den : Int) + s1.num * (q1.den : Int)) * ((p1.den * r1.den : Nat) : Int)) * (((p1.den * q1.den) * (r1.den * s1.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.mul_add_eqv (QRat.ofNat K) _ _) hns_ka) ?_
    refine QRat.eqv_trans (hadd_rearr _ _ _ _) (QRat.eqv_trans (QRat.eqv_add_congr (hsub_ex a.re b.re) (hsub_ex a.im b.im)) ?_)
    exact QRat.eqv_trans (hadd_rearr _ _ _ _)
      (QRat.eqv_add_congr (QRat.eqv_symm (QRat.mul_add_eqv _ _ _)) (QRat.eqv_symm (QRat.mul_add_eqv _ _ _)))
  exact QRat.le_of_eqv_right
    (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
      (QRat.add_le_add (QRat.le_refl _) (GaussRat.normSq_nonneg _))) hid

private theorem sq_le_two_mul_three_pow (n : Nat) : n * n ≤ 2 * 3 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ j =>
        have h1 : (j + 3) * (j + 3) ≤ 3 * ((j + 2) * (j + 2)) := by
          have ha : 3 * ((j + 2) * (j + 2)) = 3 * (j * j) + 12 * j + 12 := by grind
          have hb : (j + 3) * (j + 3) = j * j + 6 * j + 9 := by grind
          omega
        have h2 : 3 * (2 * 3 ^ (j + 2)) = 2 * 3 ^ (j + 3) := by
          have : 3 ^ (j + 3) = 3 ^ (j + 2) * 3 := Nat.pow_succ 3 (j + 2)
          rw [this]; ac_rfl
        have h3 : 3 * ((j + 2) * (j + 2)) ≤ 3 * (2 * 3 ^ (j + 2)) := Nat.mul_le_mul_left 3 ih
        exact Nat.le_trans h1 (Nat.le_trans h3 (Nat.le_of_eq h2))

private theorem qrat_exists_max {α : Type} (l : List α) (f : α → QRat) (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by simp at hy; subst hy; exact QRat.le_refl _⟩
    | cons b t' =>
      obtain ⟨x, hx, hmax⟩ := ih (by simp)
      by_cases hax : f a ≤ f x
      · refine ⟨x, List.mem_cons_of_mem a hx, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hax
        · exact hmax y hy'
      · have hxa : f x ≤ f a := by
          change ¬ ((f a).num * ((f x).den : Int) ≤ (f x).num * ((f a).den : Int)) at hax
          change (f x).num * ((f a).den : Int) ≤ (f a).num * ((f x).den : Int); omega
        refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact QRat.le_refl _
        · exact QRat.le_trans (hmax y hy') hxa

private theorem nat_exists_max {α : Type} (l : List α) (f : α → Nat) (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
    | cons b t' =>
      obtain ⟨x, hx, hmax⟩ := ih (by simp)
      by_cases hax : f a ≤ f x
      · exact ⟨x, List.mem_cons_of_mem a hx, fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hax; exact hmax y hy'⟩
      · exact ⟨a, List.mem_cons_self .., fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact Nat.le_refl _; exact Nat.le_trans (hmax y hy') (by omega)⟩

/-- `Re(z) ≤ 1` whenever `z.normSq ≈q QRat.one`. -/
private theorem gauss_re_le_one_of_normSq_one {z : GaussRat} (h : z.normSq ≈q QRat.one) : z.re ≤ QRat.one := by
  have hsq : z.re * z.re ≤ QRat.one := by
    have h1 : z.re * z.re ≤ z.normSq :=
      QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
    exact QRat.le_of_eqv_right h1 h
  -- If z.re > 1 then z.re * z.re > 1, contradiction!
  by_cases hle : z.re ≤ QRat.one
  · exact hle
  · exfalso
    change ¬ (z.re.num * 1 ≤ 1 * (z.re.den : Int)) at hle
    have hgt : (z.re.den : Int) < z.re.num := by omega
    have hsq' : (z.re.den : Int) * (z.re.den : Int) < z.re.num * z.re.num := by
      have hd_pos : (0 : Int) < (z.re.den : Int) := Int.ofNat_lt.mpr z.re.den_pos
      have h1 : (z.re.den : Int) * (z.re.den : Int) < (z.re.den : Int) * z.re.num := Int.mul_lt_mul_of_pos_left hgt hd_pos
      have h2 : (z.re.den : Int) * z.re.num < z.re.num * z.re.num := Int.mul_lt_mul_of_pos_right hgt (by omega)
      omega
    change (z.re.num * z.re.num) * 1 ≤ 1 * ((z.re.den * z.re.den : Nat) : Int) at hsq
    simp only [Int.natCast_mul] at hsq; omega

/-- Triangle inequality in `ℚ[i]` for nonneg `Nat` weights and unit-norm `GaussRat`s:
    `|∑_{t ∈ l} a_t * z_t|^2 ≤ (∑_{t ∈ l} a_t)^2`! -/
private theorem normSq_weighted_unit_sum_le {α : Type} (l : List α) (a : α → Nat) (z : α → GaussRat)
    (hz : ∀ t ∈ l, (z t).normSq ≈q QRat.one) :
    (gSum l (fun t => ⟨QRat.ofNat (a t), QRat.zero⟩ * z t)).normSq ≤ QRat.ofNat ((sumNat l a) ^ 2) := by
  have hexp := normSq_gSum_expand l (fun t => ⟨QRat.ofNat (a t), QRat.zero⟩ * z t)
  have hpt : ∀ x ∈ l, ∀ y ∈ l,
      ((⟨QRat.ofNat (a x), QRat.zero⟩ * z x) * (⟨QRat.ofNat (a y), QRat.zero⟩ * z y).conj).re ≤
      QRat.ofNat (a x * a y) := by
    intro x hx y hy
    have hre : ((⟨QRat.ofNat (a x), QRat.zero⟩ * z x) * (⟨QRat.ofNat (a y), QRat.zero⟩ * z y).conj).re ≈q
        QRat.ofNat (a x * a y) * (z x * (z y).conj).re := by
      have h1 : (⟨QRat.ofNat (a x), QRat.zero⟩ * z x : GaussRat) ≈g ⟨QRat.ofNat (a x) * (z x).re, QRat.ofNat (a x) * (z x).im⟩ := by
        constructor
        · unfold QRat.eqv QRat.ofNat QRat.zero
          change (((a x : Int) * (z x).re.num) * ((1 * (z x).im.den : Nat) : Int) - (0 * (z x).im.num) * ((1 * (z x).re.den : Nat) : Int)) * ((1 * (z x).re.den : Nat) : Int) =
            ((a x : Int) * (z x).re.num) * (((1 * (z x).re.den) * (1 * (z x).im.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · unfold QRat.eqv QRat.ofNat QRat.zero
          change (((a x : Int) * (z x).im.num) * ((1 * (z x).re.den : Nat) : Int) + (0 * (z x).re.num) * ((1 * (z x).im.den : Nat) : Int)) * ((1 * (z x).im.den : Nat) : Int) =
            ((a x : Int) * (z x).im.num) * (((1 * (z x).im.den) * (1 * (z x).re.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h2 : (⟨QRat.ofNat (a y), QRat.zero⟩ * z y : GaussRat).conj ≈g ⟨QRat.ofNat (a y) * (z y).re, -(QRat.ofNat (a y) * (z y).im)⟩ := by
        have h2a : (⟨QRat.ofNat (a y), QRat.zero⟩ * z y : GaussRat) ≈g ⟨QRat.ofNat (a y) * (z y).re, QRat.ofNat (a y) * (z y).im⟩ := by
          constructor
          · unfold QRat.eqv QRat.ofNat QRat.zero
            change (((a y : Int) * (z y).re.num) * ((1 * (z y).im.den : Nat) : Int) - (0 * (z y).im.num) * ((1 * (z y).re.den : Nat) : Int)) * ((1 * (z y).re.den : Nat) : Int) =
              ((a y : Int) * (z y).re.num) * (((1 * (z y).re.den) * (1 * (z y).im.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          · unfold QRat.eqv QRat.ofNat QRat.zero
            change (((a y : Int) * (z y).im.num) * ((1 * (z y).re.den : Nat) : Int) + (0 * (z y).re.num) * ((1 * (z y).im.den : Nat) : Int)) * ((1 * (z y).im.den : Nat) : Int) =
              ((a y : Int) * (z y).im.num) * (((1 * (z y).im.den) * (1 * (z y).re.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact ⟨h2a.1, QRat.eqv_neg_congr h2a.2⟩
      have hprod := (GaussRat.eqv_mul_congr h1 h2).1
      refine QRat.eqv_trans hprod ?_
      unfold GaussRat.conj QRat.eqv QRat.ofNat
      let rx := (z x).re; let ix := (z x).im; let ry := (z y).re; let iy := (z y).im
      change (((a x : Int) * rx.num) * ((a y : Int) * ry.num) * (((1 * ix.den) * (1 * iy.den) : Nat) : Int) -
          ((a x : Int) * ix.num) * (-((a y : Int) * iy.num)) * (((1 * rx.den) * (1 * ry.den) : Nat) : Int)) *
          ((1 * ((rx.den * ry.den) * (ix.den * iy.den)) : Nat) : Int) =
        (((a x * a y : Nat) : Int) * (rx.num * ry.num * ((ix.den * iy.den : Nat) : Int) - ix.num * (-iy.num) * ((rx.den * ry.den : Nat) : Int))) *
          ((((1 * rx.den) * (1 * ry.den)) * ((1 * ix.den) * (1 * iy.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hns1 : (z x * (z y).conj).normSq ≈q QRat.one := by
      have hconj : (z y).conj.normSq ≈q (z y).normSq := by
        unfold GaussRat.conj GaussRat.normSq
        have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := fun q => by
          unfold QRat.eqv; change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int); grind
        exact QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)
      exact QRat.eqv_trans (normSq_mul (z x) (z y).conj)
        (QRat.eqv_trans (QRat.eqv_mul_congr (hz x hx) (QRat.eqv_trans hconj (hz y hy))) (by decide))
    exact QRat.le_of_eqv_left hre
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (gauss_re_le_one_of_normSq_one hns1)) (QRat.mul_one_eqv _))
  have hsum := rSum_le_rSum l (fun x hx => rSum_le_rSum l (fun y hy => hpt x hx y hy))
  refine QRat.le_of_eqv_left hexp (QRat.le_of_eqv_right hsum ?_)
  have hnat : ∀ (xs : List α) (f : α → Nat), rSum xs (fun x => QRat.ofNat (f x)) ≈q QRat.ofNat (sumNat xs f) := by
    intro xs f; induction xs with
    | nil => exact QRat.eqv_refl _
    | cons u ts ih =>
      simp only [rSum, sumNat]
      refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) ?_
      unfold QRat.eqv QRat.ofNat
      change ((f u : Int) * 1 + (sumNat ts f : Int) * 1) * 1 = ((f u + sumNat ts f : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_add]; grind
  have s1 := rSum_eqv_congr l fun x _ => hnat l (fun y => a x * a y)
  have s2 := hnat l (fun x => sumNat l (fun y => a x * a y))
  refine QRat.eqv_trans s1 (QRat.eqv_trans s2 ?_)
  have hsq : sumNat l (fun x => sumNat l (fun y => a x * a y)) = (sumNat l a) ^ 2 := by
    have h1 := sumNat_congr l (fun x => sumNat l (fun y => a x * a y)) (fun x => a x * sumNat l a) (fun x _ => sumNat_mul_left l (a x) a)
    rw [h1, sumNat_mul_right, Nat.pow_two]
  rw [hsq]; exact QRat.eqv_refl _

/-- 3-AP character product approximation:
    `|χ_γ(x) * χ_γ(z) * χ_{(p-2)γ}(y) - χ_γ(x + z - 2y)|² ≤ 16 * |ω^p - 1|²`! -/
private theorem fpChi_3ap_prod_approx {p n E : Nat} (_hp : IsPrimeNat p) (hp3 : 3 ≤ p)
    (R : FpRoot p E) (γ x y z : Nat) :
    QRat.ofNat (E * E) *
      (fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y -
       fpChi R.ω p n γ (fpSub p n (fpAdd p n x z) (fpAdd p n y y))).normSq ≤
    QRat.ofNat 4 := by
  have hp1 : 1 ≤ p := by omega
  have hdot : fpDot p n (fpScale p n (p - 2) γ) y = fpDot p n γ (fpNeg p n (fpAdd p n y y)) := by
    rw [fpDot_scale_left hp1, fpDot_neg_right hp1, fpDot_add_right hp1]
    have hd : fpDot p n γ y < p := fpDot_lt hp1 n γ y
    -- Show `((p - 2) * d) % p = (p - (d + d) % p) % p`!
    have hsum0 : ((fpDot p n γ y + fpDot p n γ y) % p + ((p - 2) * fpDot p n γ y) % p) % p = 0 := by
      rw [← Nat.add_mod, show fpDot p n γ y + fpDot p n γ y = 2 * fpDot p n γ y by omega,
          ← Nat.add_mul, show 2 + (p - 2) = p by omega, Nat.mul_mod_right]
    have h1 := Nat.div_add_mod ((fpDot p n γ y + fpDot p n γ y) % p + ((p - 2) * fpDot p n γ y) % p) p
    rw [hsum0, Nat.add_zero] at h1
    have ha : (fpDot p n γ y + fpDot p n γ y) % p < p := Nat.mod_lt _ (by omega)
    have hb : ((p - 2) * fpDot p n γ y) % p < p := Nat.mod_lt _ (by omega)
    by_cases ha0 : (fpDot p n γ y + fpDot p n γ y) % p = 0
    · rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt hb] at hsum0
      rw [ha0, Nat.sub_zero, Nat.mod_self, hsum0]
    · have hq0 : ((fpDot p n γ y + fpDot p n γ y) % p + ((p - 2) * fpDot p n γ y) % p) / p ≠ 0 := by
        intro hq; rw [hq, Nat.mul_zero] at h1; omega
      have hq2 : ((fpDot p n γ y + fpDot p n γ y) % p + ((p - 2) * fpDot p n γ y) % p) / p < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]; omega
      have hq1 : ((fpDot p n γ y + fpDot p n γ y) % p + ((p - 2) * fpDot p n γ y) % p) / p = 1 := by
        have := Nat.pos_of_ne_zero hq0; exact Nat.le_antisymm (Nat.lt_succ_iff.mp hq2) this
      rw [hq1, Nat.mul_one] at h1
      have hsub : ((p - 2) * fpDot p n γ y) % p = p - (fpDot p n γ y + fpDot p n γ y) % p := by omega
      have hltp : p - (fpDot p n γ y + fpDot p n γ y) % p < p := by omega
      rw [hsub]; exact (Nat.mod_eq_of_lt hltp).symm
  have hchi_y : fpChi R.ω p n (fpScale p n (p - 2) γ) y = fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) := by
    unfold fpChi; rw [hdot]
  rw [hchi_y]
  -- Two applications of `fpChi_add_approx`:
  let c1 := fpChi R.ω p n γ x * fpChi R.ω p n γ z - fpChi R.ω p n γ (fpAdd p n x z)
  let c2 := fpChi R.ω p n γ (fpAdd p n x z) * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) -
      fpChi R.ω p n γ (fpSub p n (fpAdd p n x z) (fpAdd p n y y))
  have hsp : fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) -
      fpChi R.ω p n γ (fpSub p n (fpAdd p n x z) (fpAdd p n y y)) ≈g
      c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) + c2 := by
    have htele : ∀ u v w : GaussRat, (u - v) + (v - w) ≈g u - w := fun u v w => by
      have hq : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := fun a b c => by
        unfold QRat.eqv
        change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
            (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
          (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨hq .., hq ..⟩
    have hc1 : c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) ≈g
        fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) -
        fpChi R.ω p n γ (fpAdd p n x z) * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) :=
      GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _)
        (GaussRat.eqv_trans (GaussRat.mul_sub_eqv _ _ _) (GaussRat.eqv_sub_congr (GaussRat.mul_comm_eqv _ _) (GaussRat.mul_comm_eqv _ _)))
    exact GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.eqv_add_congr hc1 (GaussRat.eqv_refl c2)) (htele ..))
  have hsymm_ns : ∀ a b : GaussRat, (a - b).normSq ≈q (b - a).normSq := fun a b => by
    have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := fun u v => by
      unfold QRat.eqv
      change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) * (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
        ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) * (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
  have hc1_le : QRat.ofNat (E * E) * (c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y))).normSq ≤ QRat.one := by
    have h1 := QRat.eqv_trans (normSq_mul c1 (fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y))))
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (fpChi_normSq R.unit p n γ _)) (QRat.mul_one_eqv _))
    exact QRat.le_trans
      (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_trans h1 (hsymm_ns _ _)))
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (fpChi_add_approx R.unit hp1 n γ x z)))
      R.pow_p_close
  have hc2_le : QRat.ofNat (E * E) * c2.normSq ≤ QRat.one := by
    exact QRat.le_trans
      (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (hsymm_ns _ _))
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (fpChi_add_approx R.unit hp1 n γ (fpAdd p n x z) (fpNeg p n (fpAdd p n y y)))))
      R.pow_p_close
  have htri := normSq_gSum_le_rSum [c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)), c2] id
  have htri2 : (c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) + c2).normSq ≤
      QRat.ofNat 2 * ((c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y))).normSq + c2.normSq) := by
    have hL : gSum [c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)), c2] id ≈g
        c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)) + c2 := by
      simp only [gSum, id]; exact GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.add_zero_eqv _)
    have hR : QRat.ofNat [c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)), c2].length *
        rSum [c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y)), c2] (fun x => (id x).normSq) ≈q
        QRat.ofNat 2 * ((c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y))).normSq + c2.normSq) := by
      simp only [List.length_cons, List.length_nil, rSum, id]
      exact QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _))
    exact QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm hL)) (QRat.le_of_eqv_right htri hR)
  have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) htri2)
  have hdist : QRat.ofNat (E * E) * (QRat.ofNat 2 * ((c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y))).normSq + c2.normSq)) ≈q
      QRat.ofNat 2 * (QRat.ofNat (E * E) * (c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y))).normSq + QRat.ofNat (E * E) * c2.normSq) := by
    let U := (c1 * fpChi R.ω p n γ (fpNeg p n (fpAdd p n y y))).normSq; let V := c2.normSq; unfold QRat.eqv QRat.ofNat
    change (((E * E : Nat) : Int) * (2 * (U.num * (V.den : Int) + V.num * (U.den : Int)))) * ((1 * ((1 * U.den) * (1 * V.den)) : Nat) : Int) =
      (2 * ((((E * E : Nat) : Int) * U.num) * ((1 * V.den : Nat) : Int) + (((E * E : Nat) : Int) * V.num) * ((1 * U.den : Nat) : Int))) *
        ((1 * (1 * (U.den * V.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_trans (QRat.le_of_eqv_right hmulE hdist)
    (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (QRat.add_le_add hc1_le hc2_le)) (by decide))

/-! ### Section 2: All-Odd-Prime `p ≥ 3` Meshulam (1995) Theorem -/

/-- Helper: 3-AP Fourier counting identity E^2 |S_3 - ⟨N*s, 0⟩|^2 ≤ 18 N^8. -/
private theorem meshulam_s3_approx {p n E : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p)
    (R : FpRoot p E) (A : Nat → Bool) (hfree : Is3APFreeFp p n A) :
    let N := p ^ n
    let s := setCardFp p n A
    let S3 : GaussRat := gSum (List.range N) (fun γ =>
      fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) (fpScale p n (p - 2) γ))
    QRat.ofNat (E * E) * (S3 - ⟨QRat.ofNat (N * s), QRat.zero⟩).normSq ≤ QRat.ofNat (18 * N ^ 8) := by
  intro N s S3
  have hp1 : 1 ≤ p := by omega
  -- Expand `S3 = ∑_{x, z, y ∈ A_list} ∑_{γ < N} fpChi γ x * fpChi γ z * fpChi ((p-2)γ) y`!
  let A_list := (List.range N).filter A
  have hAlen : A_list.length = s := rfl
  have hdft_filt : ∀ γ, fpDft R.ω p n (indG A) γ ≈g gSum A_list (fun x => fpChi R.ω p n γ x) := by
    intro γ; unfold fpDft; dsimp only [A_list]; generalize List.range N = l
    induction l with
    | nil => exact GaussRat.eqv_refl _
    | cons a ts ih =>
      simp only [gSum, List.filter_cons]
      cases ha : A a
      · simp only [indG, ha, Bool.false_eq_true, ↓reduceIte]
        exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (gauss_zero_mul_eqv _) ih) (GaussRat.zero_add_eqv _)
      · simp only [indG, ha, ↓reduceIte, gSum]
        exact GaussRat.eqv_add_congr (GaussRat.one_mul_eqv _) ih
  let T_term (x z y : Nat) : GaussRat :=
    gSum (List.range N) (fun γ => fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y)
  let diag_term (x z y : Nat) : GaussRat := if x = y && z = y then ⟨QRat.ofNat N, QRat.zero⟩ else GaussRat.zero
  have hsw : ∀ (l1 l2 : List Nat) (G : Nat → Nat → GaussRat),
      gSum l1 (fun a => gSum l2 (fun b => G a b)) ≈g gSum l2 (fun b => gSum l1 (fun a => G a b)) := by
    intro l1 l2 G
    have him : ∀ l (h : Nat → GaussRat), (gSum l h).im ≈q rSum l (fun z => (h z).im) := by
      intro l h; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
    refine ⟨QRat.eqv_trans (gSum_re_eqv _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => gSum_re_eqv _ _)
      (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (gSum_re_eqv _ _)) (QRat.eqv_symm (gSum_re_eqv _ _))))),
      QRat.eqv_trans (him _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => him _ _)
      (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (him _ _)) (QRat.eqv_symm (him _ _)))))⟩
  have hS3_exp : S3 ≈g gSum A_list (fun x => gSum A_list (fun z => gSum A_list (fun y => T_term x z y))) := by
    dsimp only [S3]
    have h1 := gSum_eqv_congr (List.range N) fun γ _ =>
      GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr (hdft_filt γ) (hdft_filt γ)) (hdft_filt (fpScale p n (p - 2) γ))
    have h2 := gSum_eqv_congr (List.range N) fun γ _ => by
      let sx := gSum A_list (fun x => fpChi R.ω p n γ x)
      let sy := gSum A_list (fun y => fpChi R.ω p n (fpScale p n (p - 2) γ) y)
      have p1 : sx * sx ≈g gSum A_list (fun x => gSum A_list (fun z => fpChi R.ω p n γ x * fpChi R.ω p n γ z)) :=
        GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_mul_right A_list (fun x => fpChi R.ω p n γ x) sx))
          (gSum_eqv_congr A_list fun x _ => GaussRat.eqv_symm (gSum_mul_left A_list (fpChi R.ω p n γ x) _))
      have p2 := GaussRat.eqv_trans (GaussRat.eqv_mul_congr p1 (GaussRat.eqv_refl sy))
        (GaussRat.eqv_symm (gSum_mul_right A_list _ sy))
      exact GaussRat.eqv_trans p2 (gSum_eqv_congr A_list fun x _ =>
        GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_mul_right A_list _ sy))
          (gSum_eqv_congr A_list fun z _ => GaussRat.eqv_symm (gSum_mul_left A_list _ _)))
    have h3 := GaussRat.eqv_trans h1 h2
    have h4 := hsw (List.range N) A_list (fun γ x => gSum A_list (fun z => gSum A_list (fun y => fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y)))
    have h5 := gSum_eqv_congr A_list fun x _ =>
      GaussRat.eqv_trans (hsw (List.range N) A_list (fun γ z => gSum A_list (fun y => fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y)))
        (gSum_eqv_congr A_list fun z _ => hsw (List.range N) A_list (fun γ y => fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y))
    exact GaussRat.eqv_trans h3 (GaussRat.eqv_trans h4 h5)
  have hdiag_sum : gSum A_list (fun x => gSum A_list (fun z => gSum A_list (fun y => diag_term x z y))) ≈g
      ⟨QRat.ofNat (N * s), QRat.zero⟩ := by
    have hnd_A : A_list.Nodup := by
      dsimp only [A_list]; have hnd : (List.range N).Nodup := List.nodup_range; generalize List.range N = l at hnd ⊢
      induction l with
      | nil => exact List.nodup_nil
      | cons a ts ih =>
        rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
        cases A a
        · exact ih hnd.2
        · simp only [↓reduceIte, List.nodup_cons]; exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
    -- For any `x ∈ A_list`, the inner double sum over `(z, y)` picks only `(z = x, y = x)` → `⟨N, 0⟩`!
    have hpick_list : ∀ (l : List Nat) (a : Nat) (w : GaussRat), l.Nodup → a ∈ l →
        gSum l (fun b => if a = b then w else GaussRat.zero) ≈g w := by
      intro l a w hnd hm; induction l with
      | nil => cases hm
      | cons u ts ih =>
        rw [List.nodup_cons] at hnd; simp only [gSum]
        rcases List.mem_cons.mp hm with rfl | ht
        · simp only [↓reduceIte]
          have hz : gSum ts (fun b => if a = b then w else GaussRat.zero) ≈g GaussRat.zero := by
            have hgen : ∀ (xs : List Nat), a ∉ xs → gSum xs (fun b => if a = b then w else GaussRat.zero) ≈g GaussRat.zero := by
              intro xs; induction xs with
              | nil => intro _; exact GaussRat.eqv_refl _
              | cons v vs ihv =>
                intro hnot; simp only [gSum, show a ≠ v from fun h => hnot (h ▸ List.mem_cons_self ..), ↓reduceIte]
                exact GaussRat.eqv_trans (GaussRat.zero_add_eqv _) (ihv (fun hv => hnot (List.mem_cons_of_mem v hv)))
            exact hgen ts hnd.1
          exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl w) hz) (GaussRat.add_zero_eqv w)
        · have hne : a ≠ u := fun h => hnd.1 (h ▸ ht)
          simp only [hne, ↓reduceIte]
          exact GaussRat.eqv_trans (GaussRat.zero_add_eqv _) (ih hnd.2 ht)
    have hinner_x : ∀ x ∈ A_list, gSum A_list (fun z => gSum A_list (fun y => diag_term x z y)) ≈g ⟨QRat.ofNat N, QRat.zero⟩ := by
      intro x hx
      have h1 := gSum_eqv_congr A_list fun z _ => by
        have hz_eq : gSum A_list (fun y => diag_term x z y) ≈g if x = z then ⟨QRat.ofNat N, QRat.zero⟩ else GaussRat.zero := by
          by_cases hxz : x = z
          · subst hxz; simp only [↓reduceIte]
            refine GaussRat.eqv_trans (gSum_eqv_congr A_list fun y _ => by dsimp only [diag_term]; by_cases hxy : x = y <;> simp [hxy] <;> exact GaussRat.eqv_refl _)
              (hpick_list A_list x ⟨QRat.ofNat N, QRat.zero⟩ hnd_A hx)
          · simp only [hxz, ↓reduceIte]
            have h0 : ∀ l : List Nat, gSum l (fun y => diag_term x z y) ≈g GaussRat.zero := by
              intro l; induction l with
              | nil => exact GaussRat.eqv_refl _
              | cons u ts ih =>
                simp only [gSum]; dsimp only [diag_term]
                have hbf : (decide (x = u) && decide (z = u)) = false := by
                  by_cases h1 : x = u
                  · subst h1; simp [Ne.symm hxz]
                  · simp [h1]
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                exact GaussRat.eqv_trans (GaussRat.zero_add_eqv _) ih
            exact h0 A_list
        exact hz_eq
      exact GaussRat.eqv_trans h1 (hpick_list A_list x ⟨QRat.ofNat N, QRat.zero⟩ hnd_A hx)
    refine GaussRat.eqv_trans (gSum_eqv_congr A_list hinner_x) ?_
    have hconst : ∀ (l : List Nat), gSum l (fun _ => (⟨QRat.ofNat N, QRat.zero⟩ : GaussRat)) ≈g ⟨QRat.ofNat (N * l.length), QRat.zero⟩ := by
      intro l; induction l with
      | nil => exact GaussRat.eqv_refl _
      | cons _ ts ih =>
        simp only [gSum, List.length_cons]
        refine GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih) ?_
        constructor
        · unfold QRat.eqv QRat.ofNat; rw [Nat.mul_succ]
          change ((N : Int) * 1 + ((N * ts.length : Nat) : Int) * 1) * 1 = ((N * ts.length + N : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_add]; omega
        · change QRat.zero + QRat.zero ≈q QRat.zero; decide
    exact hconst A_list
  -- Pointwise triple bound: for EVERY `x, z, y ∈ A_list`, `E^2 * |T_term x z y - diag_term x z y|^2 ≤ 18 * N^2`!
  have htriple_err : ∀ x ∈ A_list, ∀ z ∈ A_list, ∀ y ∈ A_list,
      QRat.ofNat (E * E) * (T_term x z y - diag_term x z y).normSq ≤ QRat.ofNat (18 * N * N) := by
    intro x hx z hz y hy
    have hx_lt := List.mem_range.mp (List.mem_filter.mp hx).1; have hAx := (List.mem_filter.mp hx).2
    have hz_lt := List.mem_range.mp (List.mem_filter.mp hz).1; have hAz := (List.mem_filter.mp hz).2
    have hy_lt := List.mem_range.mp (List.mem_filter.mp hy).1; have hAy := (List.mem_filter.mp hy).2
    let d_vec := fpSub p n (fpAdd p n x z) (fpAdd p n y y)
    let S_chi := gSum (List.range N) (fun γ => fpChi R.ω p n γ d_vec)
    have hT_chi : QRat.ofNat (E * E) * (T_term x z y - S_chi).normSq ≤ QRat.ofNat (4 * N * N) := by
      have hd := GaussRat.eqv_symm (gSum_sub (List.range N)
        (fun γ => fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y)
        (fun γ => fpChi R.ω p n γ d_vec))
      have hcs := normSq_gSum_le_rSum (List.range N) (fun γ => fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y - fpChi R.ω p n γ d_vec)
      rw [List.length_range] at hcs
      have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hd) hcs)
      have hpull : QRat.ofNat (E * E) * (QRat.ofNat N * rSum (List.range N) (fun γ => (fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y - fpChi R.ω p n γ d_vec).normSq)) ≈q
          QRat.ofNat N * rSum (List.range N) (fun γ => QRat.ofNat (E * E) * (fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y - fpChi R.ω p n γ d_vec).normSq) := by
        let U := rSum (List.range N) (fun γ => (fpChi R.ω p n γ x * fpChi R.ω p n γ z * fpChi R.ω p n (fpScale p n (p - 2) γ) y - fpChi R.ω p n γ d_vec).normSq)
        have hsw' : QRat.ofNat (E * E) * (QRat.ofNat N * U) ≈q QRat.ofNat N * (QRat.ofNat (E * E) * U) := by
          unfold QRat.eqv QRat.ofNat
          change (((E * E : Nat) : Int) * ((N : Int) * U.num)) * ((1 * (1 * U.den) : Nat) : Int) =
            ((N : Int) * (((E * E : Nat) : Int) * U.num)) * ((1 * (1 * U.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans hsw' (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_mul_left _ _ _)))
      have hsum := rSum_le_of_le_const (List.range N) (fun γ _ => fpChi_3ap_prod_approx (n := n) hp hp3 R γ x y z)
      rw [List.length_range] at hsum
      refine QRat.le_trans (QRat.le_of_eqv_right hmulE hpull)
        (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum) ?_)
      unfold QRat.ofNat; change ((N : Int) * ((N : Int) * 4)) * 1 ≤ ((4 * N * N : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    by_cases hd0 : d_vec = 0
    · -- Then `x + z = 2y`, so 3-AP-freeness forces `x = y` and `z = y`!
      have hap : fpAdd p n x z = fpAdd p n y y := by
        have := congrArg (fun u => fpAdd p n u (fpAdd p n y y)) hd0
        dsimp only [d_vec] at this
        rw [fpSub_add_cancel hp1 (fpAdd_lt hp1 n x z), fpZero_add hp1 (fpAdd_lt hp1 n y y)] at this
        exact this
      have hxy : x = y := hfree x y z hx_lt hy_lt hz_lt hAx hAy hAz hap
      have hzy : z = y := by
        rw [hxy] at hap
        have := congrArg (fun u => fpSub p n u y) hap
        rw [fpAdd_comm hp1 n y z, fpAdd_sub_cancel hp1 hz_lt, fpAdd_sub_cancel hp1 hy_lt] at this
        exact this
      have hdiag_eq : diag_term x z y = ⟨QRat.ofNat N, QRat.zero⟩ := by dsimp only [diag_term]; simp [hxy, hzy]
      have hS_eq : S_chi ≈g ⟨QRat.ofNat N, QRat.zero⟩ := by dsimp only [S_chi]; rw [hd0]; exact fpChi_orthog_zero R.ω p n
      rw [hdiag_eq]
      refine QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _)
        (GaussRat.normSq_eqv_congr (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) (GaussRat.eqv_symm hS_eq)))) hT_chi) ?_
      unfold QRat.ofNat; change ((4 * N * N : Nat) : Int) * 1 ≤ ((18 * N * N : Nat) : Int) * 1
      have : 4 * N * N ≤ 18 * N * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have := Int.ofNat_le.mpr this; omega
    · -- Then `d_vec ≠ 0`, so `¬ (x = y ∧ z = y)` (`diag_term = 0`) and `E^2 |S_chi|^2 ≤ N^2`!
      have hnot_eq : ¬ (x = y ∧ z = y) := by
        rintro ⟨hxy, hzy⟩; dsimp only [d_vec] at hd0; rw [hxy, hzy] at hd0
        exact hd0 (fpSub_self hp1 n (fpAdd p n y y))
      have hdiag0 : diag_term x z y = GaussRat.zero := by
        dsimp only [diag_term]
        by_cases h1 : x = y
        · have h2 : z ≠ y := fun h => hnot_eq ⟨h1, h⟩; simp [h1, h2]
        · simp [h1]
      rw [hdiag0]
      have horth := fpChi_orthog_ne hp R (fpSub_lt hp1 n (fpAdd p n x z) (fpAdd p n y y)) hd0
      have h2n : p ^ (2 * n) = N * N := by dsimp only [N]; rw [← Nat.pow_add, show n + n = 2 * n by omega]
      rw [h2n] at horth
      have hsp : T_term x z y - GaussRat.zero ≈g (T_term x z y - S_chi) + S_chi := by
        have hq : ∀ a b : QRat, a - QRat.zero ≈q (a - b) + b := fun a b => by
          unfold QRat.zero QRat.ofInt QRat.eqv
          change (a.num * 1 - 0 * (a.den : Int)) * (((a.den * b.den) * b.den : Nat) : Int) =
            ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (b.den : Int) + b.num * ((a.den * b.den : Nat) : Int)) * ((a.den * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact ⟨hq .., hq ..⟩
      have htri : ((T_term x z y - S_chi) + S_chi).normSq ≤ QRat.ofNat 2 * ((T_term x z y - S_chi).normSq + S_chi.normSq) := by
        have h1 := normSq_gSum_le_rSum [T_term x z y - S_chi, S_chi] id
        have hL : gSum [T_term x z y - S_chi, S_chi] id ≈g (T_term x z y - S_chi) + S_chi := by
          simp only [gSum, id]; exact GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.add_zero_eqv _)
        have hR : QRat.ofNat [T_term x z y - S_chi, S_chi].length * rSum [T_term x z y - S_chi, S_chi] (fun u => (id u).normSq) ≈q
            QRat.ofNat 2 * ((T_term x z y - S_chi).normSq + S_chi.normSq) := by
          simp only [List.length_cons, List.length_nil, rSum, id]
          exact QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _))
        exact QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm hL)) (QRat.le_of_eqv_right h1 hR)
      have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) htri)
      have hdist : QRat.ofNat (E * E) * (QRat.ofNat 2 * ((T_term x z y - S_chi).normSq + S_chi.normSq)) ≈q
          QRat.ofNat 2 * (QRat.ofNat (E * E) * (T_term x z y - S_chi).normSq + QRat.ofNat (E * E) * S_chi.normSq) := by
        let U := (T_term x z y - S_chi).normSq; let V := S_chi.normSq; unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * (2 * (U.num * (V.den : Int) + V.num * (U.den : Int)))) * ((1 * ((1 * U.den) * (1 * V.den)) : Nat) : Int) =
          (2 * ((((E * E : Nat) : Int) * U.num) * ((1 * V.den : Nat) : Int) + (((E * E : Nat) : Int) * V.num) * ((1 * U.den : Nat) : Int))) * ((1 * (1 * (U.den * V.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      refine QRat.le_trans (QRat.le_of_eqv_right hmulE hdist)
        (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (QRat.add_le_add hT_chi horth)) ?_)
      unfold QRat.ofNat
      change (2 * (((4 * N * N : Nat) : Int) * 1 + ((N * N : Nat) : Int) * 1)) * 1 ≤ ((18 * N * N : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      have hle18 : 2 * (4 * N * N + N * N) ≤ 18 * N * N := by
        have h1 : 4 * N * N + N * N = 5 * (N * N) := by rw [Nat.mul_assoc]; omega
        have h2 : 18 * N * N = 18 * (N * N) := Nat.mul_assoc ..
        omega
      have := Int.ofNat_le.mpr hle18; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this ⊢; grind
  -- Apply `normSq_gSum_le_rSum` three times over `A_list` (`|A_list| = s ≤ N`)!
  let D3 (x z y : Nat) : GaussRat := T_term x z y - diag_term x z y
  have hdiff3 : S3 - ⟨QRat.ofNat (N * s), QRat.zero⟩ ≈g gSum A_list (fun x => gSum A_list (fun z => gSum A_list (fun y => D3 x z y))) := by
    have s1 := GaussRat.eqv_trans (GaussRat.eqv_sub_congr hS3_exp (GaussRat.eqv_symm hdiag_sum)) (GaussRat.eqv_symm (gSum_sub A_list _ _))
    exact GaussRat.eqv_trans s1 (gSum_eqv_congr A_list fun x _ =>
      GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_sub A_list _ _)) (gSum_eqv_congr A_list fun z _ => GaussRat.eqv_symm (gSum_sub A_list _ _)))
  have hpull : ∀ (l : List Nat) (h : Nat → GaussRat),
      QRat.ofNat (E * E) * (gSum l h).normSq ≤ QRat.ofNat l.length * rSum l (fun u => QRat.ofNat (E * E) * (h u).normSq) := by
    intro l h
    have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) (normSq_gSum_le_rSum l h)
    have h2 : QRat.ofNat (E * E) * (QRat.ofNat l.length * rSum l (fun u => (h u).normSq)) ≈q
        QRat.ofNat l.length * rSum l (fun u => QRat.ofNat (E * E) * (h u).normSq) := by
      let U := rSum l (fun u => (h u).normSq)
      have hsw' : QRat.ofNat (E * E) * (QRat.ofNat l.length * U) ≈q QRat.ofNat l.length * (QRat.ofNat (E * E) * U) := by
        unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * ((l.length : Int) * U.num)) * ((1 * (1 * U.den) : Nat) : Int) =
          ((l.length : Int) * (((E * E : Nat) : Int) * U.num)) * ((1 * (1 * U.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans hsw' (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_mul_left l _ _)))
    exact QRat.le_of_eqv_right h1 h2
  have h1 := QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (GaussRat.normSq_eqv_congr hdiff3))
    (hpull A_list (fun x => gSum A_list (fun z => gSum A_list (fun y => D3 x z y))))
  have h2 : rSum A_list (fun x => QRat.ofNat (E * E) * (gSum A_list (fun z => gSum A_list (fun y => D3 x z y))).normSq) ≤
      QRat.ofNat A_list.length * (QRat.ofNat A_list.length * (QRat.ofNat A_list.length *
        (QRat.ofNat A_list.length * (QRat.ofNat A_list.length * QRat.ofNat (18 * N * N))))) :=
    rSum_le_of_le_const A_list (fun x hx => by
      refine QRat.le_trans (hpull A_list (fun z => gSum A_list (fun y => D3 x z y))) ?_
      have hz_sum : rSum A_list (fun z => QRat.ofNat (E * E) * (gSum A_list (fun y => D3 x z y)).normSq) ≤
          QRat.ofNat A_list.length * (QRat.ofNat A_list.length * (QRat.ofNat A_list.length * QRat.ofNat (18 * N * N))) :=
        rSum_le_of_le_const A_list (fun z hz => by
          refine QRat.le_trans (hpull A_list (fun y => D3 x z y)) ?_
          exact QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _)
            (rSum_le_of_le_const A_list (fun y hy => htriple_err x hx z hz y hy)))
      exact QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hz_sum)
  refine QRat.le_trans h1 (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) h2) ?_)
  rw [hAlen]
  have hs6 : s * (s * (s * (s * (s * (s * (18 * N * N)))))) ≤ 18 * N ^ 8 := by
    have hsN : s ≤ N := setCardFp_le p n A
    have h6 : s * (s * (s * (s * (s * s)))) ≤ N ^ 6 := by
      have h1' : s * (s * (s * (s * (s * s)))) = s ^ 6 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
      rw [h1']; exact Nat.pow_le_pow_left hsN 6
    calc s * (s * (s * (s * (s * (s * (18 * N * N))))))
        = (s * (s * (s * (s * (s * s))))) * (18 * N * N) := by ac_rfl
      _ ≤ N ^ 6 * (18 * N * N) := Nat.mul_le_mul_right _ h6
      _ = 18 * N ^ 8 := by rw [show N ^ 8 = N ^ 6 * N * N by rw [Nat.pow_succ, Nat.pow_succ]]; ac_rfl
  unfold QRat.ofNat
  change ((s : Int) * ((s : Int) * ((s : Int) * ((s : Int) * ((s : Int) * ((s : Int) * ((18 * N * N : Nat) : Int))))))) * 1 ≤
    ((18 * N ^ 8 : Nat) : Int) * ((1 * (1 * (1 * (1 * (1 * (1 * 1))))) : Nat) : Int)
  have := Int.ofNat_le.mpr hs6; simp only [Int.natCast_mul, Int.natCast_one] at this ⊢; grind

/-- Helper: Zero-p-loss hyperplane upper bound on |Â(γ0)|^2. -/
private theorem meshulam_hyperplane_ub {p n E : Nat} (hp : IsPrimeNat p) (hn : 1 ≤ n)
    (R : FpRoot p E) (A : Nat → Bool) (γ0 tmax : Nat)
    (hE_eq : E = 1024 * ((p ^ n) ^ 14 + 1))
    (htmax_max : ∀ y ∈ List.range p, ((List.range (p ^ n)).filter (fun x => A x && (fpDot p n γ0 x == y))).length ≤ ((List.range (p ^ n)).filter (fun x => A x && (fpDot p n γ0 x == tmax))).length)
    (hsum_c : sumNat (List.range p) (fun t => ((List.range (p ^ n)).filter (fun x => A x && (fpDot p n γ0 x == t))).length) = setCardFp p n A) :
    let N := p ^ n
    let s := setCardFp p n A
    let cmax := ((List.range N).filter (fun x => A x && (fpDot p n γ0 x == tmax))).length
    (fpDft R.ω p n (indG A) γ0).normSq ≤
      QRat.ofNat ((p * cmax - s) ^ 2) + QRat.mk 1 (64 * N ^ 8) (by have hN : 0 < N := Nat.one_le_pow n p (by have := hp.1; omega); have := Nat.pow_pos hN (n := 8); omega) := by
  intro N s cmax
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hN_pos : 0 < N := Nat.one_le_pow n p hp1
  let c (t : Nat) : Nat := ((List.range N).filter (fun x => A x && (fpDot p n γ0 x == t))).length
  -- Group `fpDft (indG A) γ0` by `t = fpDot p n γ0 x < p`!
  have hgroup : fpDft R.ω p n (indG A) γ0 ≈g
      gSum (List.range p) (fun t => ⟨QRat.ofNat (c t), QRat.zero⟩ * χ R.ω p t) := by
    -- Both equal `∑_{x < N} indG A x * ∑_{t < p} (if fpDot γ0 x = t then χ(t) else 0)`!
    have hpt : ∀ x ∈ List.range N,
        indG A x * fpChi R.ω p n γ0 x ≈g
        gSum (List.range p) (fun t => (if A x && (fpDot p n γ0 x == t) then GaussRat.one else GaussRat.zero) * χ R.ω p t) := by
      intro x _
      have hd_lt : fpDot p n γ0 x < p := fpDot_lt hp1 n γ0 x
      cases hAx : A x
      · simp only [indG, hAx, Bool.false_and]
        have h0L : GaussRat.zero * fpChi R.ω p n γ0 x ≈g GaussRat.zero := gauss_zero_mul_eqv _
        have h0R : gSum (List.range p) (fun t => GaussRat.zero * χ R.ω p t) ≈g GaussRat.zero := by
          generalize List.range p = l; induction l with
          | nil => exact GaussRat.eqv_refl _
          | cons u ts ih =>
            simp only [gSum]
            exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (gauss_zero_mul_eqv _) ih) (GaussRat.zero_add_eqv _)
        exact GaussRat.eqv_trans h0L (GaussRat.eqv_symm h0R)
      · simp only [indG, hAx, Bool.true_and]
        have hpick : ∀ k, fpDot p n γ0 x < k →
            gSum (List.range k) (fun t => (if fpDot p n γ0 x == t then GaussRat.one else GaussRat.zero) * χ R.ω p t) ≈g
            χ R.ω p (fpDot p n γ0 x) := by
          intro k; induction k with
          | zero => intro h; omega
          | succ u ihu =>
            intro hu; rw [List.range_succ]
            have ha := gSum_append (List.range u) [u] (fun t => (if fpDot p n γ0 x == t then GaussRat.one else GaussRat.zero) * χ R.ω p t)
            simp only [gSum] at ha
            by_cases he : fpDot p n γ0 x = u
            · rw [he] at ha ⊢; rw [beq_self_eq_true] at ha; simp only [↓reduceIte] at ha
              have h0 : gSum (List.range u) (fun t => (if u == t then GaussRat.one else GaussRat.zero) * χ R.ω p t) ≈g GaussRat.zero := by
                have hgen : ∀ l : List Nat, (∀ t ∈ l, t ≠ u) →
                    gSum l (fun t => (if u == t then GaussRat.one else GaussRat.zero) * χ R.ω p t) ≈g GaussRat.zero := by
                  intro l; induction l with
                  | nil => intro _; exact GaussRat.eqv_refl _
                  | cons a ts ih =>
                    intro hne; simp only [gSum]
                    have hbf : (u == a) = false := beq_false_of_ne (Ne.symm (hne a (List.mem_cons_self ..)))
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                    exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (gauss_zero_mul_eqv _) (ih (fun v hv => hne v (List.mem_cons_of_mem a hv)))) (GaussRat.zero_add_eqv _)
                exact hgen (List.range u) (fun t ht => by have := List.mem_range.mp ht; omega)
              exact GaussRat.eqv_trans ha (GaussRat.eqv_trans (GaussRat.eqv_add_congr h0
                (GaussRat.eqv_trans (GaussRat.add_zero_eqv _) (GaussRat.one_mul_eqv _))) (GaussRat.zero_add_eqv _))
            · have hbf : (fpDot p n γ0 x == u) = false := beq_false_of_ne he
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at ha
              exact GaussRat.eqv_trans ha (GaussRat.eqv_trans (GaussRat.eqv_add_congr (ihu (by omega))
                (GaussRat.eqv_trans (GaussRat.add_zero_eqv _) (gauss_zero_mul_eqv _))) (GaussRat.add_zero_eqv _))
        exact GaussRat.eqv_trans (GaussRat.one_mul_eqv _) (GaussRat.eqv_symm (hpick p hd_lt))
    have hsw : ∀ (l1 l2 : List Nat) (G : Nat → Nat → GaussRat),
        gSum l1 (fun a => gSum l2 (fun b => G a b)) ≈g gSum l2 (fun b => gSum l1 (fun a => G a b)) := by
      intro l1 l2 G
      have him : ∀ l (h : Nat → GaussRat), (gSum l h).im ≈q rSum l (fun z => (h z).im) := by
        intro l h; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
      refine ⟨QRat.eqv_trans (gSum_re_eqv _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => gSum_re_eqv _ _)
        (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (gSum_re_eqv _ _)) (QRat.eqv_symm (gSum_re_eqv _ _))))),
        QRat.eqv_trans (him _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => him _ _)
        (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (him _ _)) (QRat.eqv_symm (him _ _)))))⟩
    refine GaussRat.eqv_trans (gSum_eqv_congr (List.range N) hpt) (GaussRat.eqv_trans (hsw (List.range N) (List.range p) _) ?_)
    apply gSum_eqv_congr; intro t _
    refine GaussRat.eqv_trans (gSum_mul_right (List.range N) (fun x => if A x && (fpDot p n γ0 x == t) then GaussRat.one else GaussRat.zero) (χ R.ω p t)) ?_
    apply GaussRat.eqv_mul_congr _ (GaussRat.eqv_refl _)
    dsimp only [c]; generalize List.range N = l
    induction l with
    | nil => exact GaussRat.eqv_refl _
    | cons a ts ih =>
      simp only [gSum, List.filter_cons]
      cases h' : A a && (fpDot p n γ0 a == t)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact GaussRat.eqv_trans (GaussRat.zero_add_eqv _) ih
      · simp only [↓reduceIte, List.length_cons]
        refine GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih) ?_
        constructor
        · unfold GaussRat.one QRat.one QRat.ofInt QRat.ofNat QRat.eqv
          change (1 * 1 + ((List.filter (fun x => A x && (fpDot p n γ0 x == t)) ts).length : Int) * 1) * 1 =
            (((List.filter (fun x => A x && (fpDot p n γ0 x == t)) ts).length + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int); omega
        · change QRat.zero + QRat.zero ≈q QRat.zero; decide
  -- Write `∑ c_t χ(t) = cmax * (∑ χ(t)) - ∑ (cmax - c_t) χ(t)`!
  let W1 : GaussRat := ⟨QRat.ofNat cmax, QRat.zero⟩ * gSum (List.range p) (fun t => χ R.ω p t)
  let W2 : GaussRat := gSum (List.range p) (fun t => ⟨QRat.ofNat (cmax - c t), QRat.zero⟩ * χ R.ω p t)
  have hW_eq : fpDft R.ω p n (indG A) γ0 ≈g W1 - W2 := by
    have h1 : W1 ≈g gSum (List.range p) (fun t => ⟨QRat.ofNat cmax, QRat.zero⟩ * χ R.ω p t) :=
      GaussRat.eqv_symm (gSum_mul_left (List.range p) ⟨QRat.ofNat cmax, QRat.zero⟩ (fun t => χ R.ω p t))
    refine GaussRat.eqv_trans hgroup (GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.eqv_sub_congr h1 (GaussRat.eqv_refl W2))
      (GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_sub (List.range p) _ _)) (gSum_eqv_congr (List.range p) fun t ht => ?_))))
    have hct_le : c t ≤ cmax := htmax_max t ht
    have hsub_c : (⟨QRat.ofNat cmax, QRat.zero⟩ : GaussRat) - ⟨QRat.ofNat (cmax - c t), QRat.zero⟩ ≈g ⟨QRat.ofNat (c t), QRat.zero⟩ := by
      constructor
      · unfold QRat.eqv QRat.ofNat; change ((cmax : Int) * 1 - ((cmax - c t : Nat) : Int) * 1) * 1 = (c t : Int) * ((1 * 1 : Nat) : Int); omega
      · change QRat.zero - QRat.zero ≈q QRat.zero; decide
    exact GaussRat.eqv_trans (GaussRat.eqv_sub_congr (GaussRat.mul_comm_eqv _ _) (GaussRat.mul_comm_eqv _ _))
      (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_sub_eqv (χ R.ω p t) _ _))
        (GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (GaussRat.eqv_mul_congr hsub_c (GaussRat.eqv_refl _))))
  -- Bound `|W2|^2 ≤ (p * cmax - s)^2` and `|W1|^2 ≤ N^2 / E^2`!
  have hW2_le : W2.normSq ≤ QRat.ofNat ((p * cmax - s) ^ 2) := by
    have h1 := normSq_weighted_unit_sum_le (List.range p) (fun t => cmax - c t) (fun t => χ R.ω p t) (fun t _ => χ_normSq R.unit p t)
    have hsum_sub : sumNat (List.range p) (fun t => cmax - c t) = p * cmax - s := by
      have hadd : sumNat (List.range p) (fun t => cmax - c t) + sumNat (List.range p) c = sumNat (List.range p) (fun _ => cmax) := by
        rw [← sumNat_add]; apply sumNat_congr; intro t ht; have hle := htmax_max t ht; dsimp only [cmax, c, N]; omega
      rw [hsum_c, sumNat_const, List.length_range] at hadd; omega
    rwa [hsum_sub] at h1
  have hW1_le : QRat.ofNat (E * E) * W1.normSq ≤ QRat.ofNat (N * N) := by
    have hSp : QRat.ofNat (E * E) * (gSum (List.range p) (fun t => χ R.ω p t)).normSq ≤ QRat.one := by
      have h := R.orth_sum_close 1 (Nat.le_refl 1) (by have := hp.1; omega)
      have hrew : gSum (List.range p) (fun j => χ R.ω p (1 * j)) = gSum (List.range p) (fun j => χ R.ω p j) := by
        congr 1; funext j; rw [Nat.one_mul]
      rwa [hrew] at h
    have hcmax_le : cmax ≤ N := by
      dsimp only [cmax, c]; have := List.length_filter_le (fun x => A x && (fpDot p n γ0 x == tmax)) (List.range N); rwa [List.length_range] at this
    have hcm_ns : (⟨QRat.ofNat cmax, QRat.zero⟩ : GaussRat).normSq ≤ QRat.ofNat (N * N) := by
      unfold GaussRat.normSq QRat.ofNat QRat.zero
      change ((cmax : Int) * (cmax : Int) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 ≤
        ((N * N : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
      have := Int.ofNat_le.mpr (Nat.mul_le_mul hcmax_le hcmax_le); simp only [Int.natCast_mul, Int.natCast_one] at this ⊢; grind
    have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) (normSq_mul ⟨QRat.ofNat cmax, QRat.zero⟩ (gSum (List.range p) (fun t => χ R.ω p t)))
    have hcomm : QRat.ofNat (E * E) * ((⟨QRat.ofNat cmax, QRat.zero⟩ : GaussRat).normSq * (gSum (List.range p) (fun t => χ R.ω p t)).normSq) ≈q
        (⟨QRat.ofNat cmax, QRat.zero⟩ : GaussRat).normSq * (QRat.ofNat (E * E) * (gSum (List.range p) (fun t => χ R.ω p t)).normSq) := by
      let U := (⟨QRat.ofNat cmax, QRat.zero⟩ : GaussRat).normSq; let V := (gSum (List.range p) (fun t => χ R.ω p t)).normSq
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * (U.num * V.num)) * ((U.den * (1 * V.den) : Nat) : Int) =
        (U.num * (((E * E : Nat) : Int) * V.num)) * ((1 * (U.den * V.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm)
      (QRat.le_trans (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hSp) (QRat.mul_one_eqv _)) hcm_ns)
  -- Use `|W1 - W2|^2 = |W1|^2 + |W2|^2 - 2 Re(W1 W2^*) ≤ |W2|^2 + |W1|^2 + 2 |W1| |W2|`
  -- Wait: avoiding square roots cleanly with AM-GM: for any `δ > 0`, `|W1 - W2|^2 ≤ |W2|^2 + (1 + K) |W1|^2 + (1/K) |W2|^2`!
  -- Pick `K = 256 * N^12`!!
  let K : Nat := 256 * N ^ 12
  have hK_pos : 1 ≤ K := by dsimp only [K]; have := Nat.pow_pos hN_pos (n := 12); omega
  have hamgm : QRat.ofNat K * (W1 - W2).normSq ≤ QRat.ofNat (K + 1) * W2.normSq + QRat.ofNat (K * (K + 1)) * W1.normSq :=
    gauss_amgm_sub_le K W1 W2
  have hK_qpos : QRat.zero < QRat.ofNat K := by unfold QRat.zero QRat.ofInt QRat.ofNat; change 0 * 1 < (K : Int) * 1; omega
  apply qrat_le_of_mul_pos_left hK_qpos
  have hE2_pos : QRat.zero < QRat.ofNat (E * E) := by
    unfold QRat.zero QRat.ofInt QRat.ofNat; change 0 * 1 < ((E * E : Nat) : Int) * 1
    have := Nat.mul_pos (by omega : 0 < E) (by omega : 0 < E); omega
  have hW1_q : W1.normSq ≤ QRat.mk (N * N) (E * E) (Nat.mul_pos (by omega) (by omega)) := by
    apply qrat_le_of_mul_pos_left hE2_pos
    refine QRat.le_trans hW1_le ?_
    unfold QRat.ofNat; change ((N * N : Nat) : Int) * ((1 * (E * E) : Nat) : Int) ≤ (((E * E : Nat) : Int) * ((N * N : Nat) : Int)) * 1
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hbound := QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (GaussRat.normSq_eqv_congr hW_eq)) hamgm)
    (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (K + 1)) hW2_le)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (K * (K + 1))) hW1_q))
  refine QRat.le_trans hbound ?_
  -- Check `((p * cmax - s)^2) * E^2 * 8 * N^4 + K * (K + 1) * N^2 * 8 * N^4 ≤ K * E^2`!
  have hpcs_le : (p * cmax - s) ^ 2 ≤ N ^ 4 := by
    have hc_le : cmax ≤ N := by
      dsimp only [cmax, c]; have := List.length_filter_le (fun x => A x && (fpDot p n γ0 x == tmax)) (List.range N); rwa [List.length_range] at this
    have hp_le_N : p ≤ N := by have : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right hp1 (by omega); rwa [Nat.pow_one] at this
    have h1 : p * cmax - s ≤ N * N := Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul hp_le_N hc_le)
    calc (p * cmax - s) ^ 2 ≤ (N * N) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = N ^ 4 := by rw [← Nat.pow_two, ← Nat.pow_mul]
  have hK_check1 : (p * cmax - s) ^ 2 * (64 * N ^ 8) * (E * E) + K * (K + 1) * (N * N) * (64 * N ^ 8) ≤ K * (E * E) := by
    have hA1 : (p * cmax - s) ^ 2 * (64 * N ^ 8) ≤ 64 * N ^ 12 := by
      calc (p * cmax - s) ^ 2 * (64 * N ^ 8) ≤ N ^ 4 * (64 * N ^ 8) := Nat.mul_le_mul_right _ hpcs_le
        _ = 64 * (N ^ 4 * N ^ 8) := by ac_rfl
        _ = 64 * N ^ 12 := by rw [← Nat.pow_add]
    have hA1' : (p * cmax - s) ^ 2 * (64 * N ^ 8) * (E * E) ≤ (K / 4) * (E * E) := by
      have hK4 : 64 * N ^ 12 ≤ K / 4 := by dsimp only [K]; omega
      exact Nat.mul_le_mul_right _ (Nat.le_trans hA1 hK4)
    have hK_le_E : K + 1 ≤ 512 * (N ^ 14 + 1) := by
      have h12 : N ^ 12 ≤ N ^ 14 := Nat.pow_le_pow_right hN_pos (by omega)
      dsimp only [K]; omega
    have hA2 : (K + 1) * (N * N) * (64 * N ^ 8) ≤ E * E / 2 := by
      have hN10 : N * N * (64 * N ^ 8) = 64 * N ^ 10 := by rw [← Nat.pow_two, Nat.mul_left_comm, ← Nat.pow_add]
      have h10le14 : N ^ 10 ≤ N ^ 14 + 1 := Nat.le_trans (Nat.pow_le_pow_right hN_pos (by decide : 10 ≤ 14)) (Nat.le_succ _)
      have h1 : (K + 1) * (64 * N ^ 10) ≤ 32768 * (N ^ 14 + 1) * (N ^ 14 + 1) := by
        calc (K + 1) * (64 * N ^ 10) ≤ (512 * (N ^ 14 + 1)) * (64 * (N ^ 14 + 1)) :=
              Nat.mul_le_mul hK_le_E (Nat.mul_le_mul_left 64 h10le14)
          _ = (512 * 64) * (N ^ 14 + 1) * (N ^ 14 + 1) := by ac_rfl
          _ = 32768 * (N ^ 14 + 1) * (N ^ 14 + 1) := rfl
      have h2 : 32768 * (N ^ 14 + 1) * (N ^ 14 + 1) ≤ E * E / 2 := by
        rw [hE_eq]
        have hsqE : (1024 * (N ^ 14 + 1)) * (1024 * (N ^ 14 + 1)) = 2 * (524288 * (N ^ 14 + 1) * (N ^ 14 + 1)) := by
          calc (1024 * (N ^ 14 + 1)) * (1024 * (N ^ 14 + 1))
              = (1024 * 1024) * (N ^ 14 + 1) * (N ^ 14 + 1) := by ac_rfl
            _ = (2 * 524288) * (N ^ 14 + 1) * (N ^ 14 + 1) := rfl
            _ = 2 * (524288 * (N ^ 14 + 1) * (N ^ 14 + 1)) := by ac_rfl
        rw [hsqE, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 32768 ≤ 524288))
      rw [Nat.mul_assoc, hN10]; exact Nat.le_trans h1 h2
    have hA2' : K * (K + 1) * (N * N) * (64 * N ^ 8) ≤ K * (E * E / 2) := by
      rw [Nat.mul_assoc K, Nat.mul_assoc K]; exact Nat.mul_le_mul_left K hA2
    have hsum_step : (K / 4) * (E * E) + K * (E * E / 2) ≤ K * (E * E) := by
      have h4 : (K / 4) * (E * E) ≤ (K / 2) * (E * E) :=
        Nat.mul_le_mul_right _ (by dsimp only [K]; omega)
      have h2a : K * (E * E / 2) ≤ (K / 2) * (E * E) := by
        have hKe : K = 2 * (K / 2) := by dsimp only [K]; omega
        calc K * (E * E / 2) = (2 * (K / 2)) * (E * E / 2) := by rw [← hKe]
          _ = (K / 2) * (2 * (E * E / 2)) := by ac_rfl
          _ ≤ (K / 2) * (E * E) := Nat.mul_le_mul_left _ (Nat.mul_div_le (E * E) 2)
      have htot : (K / 2) * (E * E) + (K / 2) * (E * E) = K * (E * E) := by
        rw [← Nat.add_mul]; congr 1; dsimp only [K]; omega
      exact Nat.le_trans (Nat.add_le_add h4 h2a) (Nat.le_of_eq htot)
    exact Nat.le_trans (Nat.add_le_add hA1' hA2') hsum_step
  unfold QRat.ofNat
  let B0 := (p * cmax - s) ^ 2
  change ((((K + 1 : Nat) : Int) * (B0 : Int)) * ((1 * (E * E) : Nat) : Int) +
      (((K * (K + 1) : Nat) : Int) * ((N * N : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * ((1 * (1 * (64 * N ^ 8)) : Nat) : Int) ≤
    ((K : Int) * ((B0 : Int) * ((64 * N ^ 8 : Nat) : Int) + 1 * 1)) * (((1 * 1) * (1 * (E * E)) : Nat) : Int)
  have hci := Int.ofNat_le.mpr hK_check1
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hci ⊢; grind

/-- Helper: Parseval upper bound on nonzero frequencies. -/
private theorem meshulam_nz_parseval {p n E : Nat} (hp : IsPrimeNat p)
    (R : FpRoot p E) (A : Nat → Bool)
    (hE_eq : E = 1024 * ((p ^ n) ^ 14 + 1))
    (hdft0 : fpDft R.ω p n (indG A) 0 ≈g ⟨QRat.ofNat (setCardFp p n A), QRat.zero⟩) :
    let N := p ^ n
    let s := setCardFp p n A
    let nonZero := (List.range N).filter (fun γ => γ != 0)
    rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) ≤
      QRat.ofNat (N * s - s * s) + QRat.mk 1 (64 * N ^ 8) (by have hN : 0 < N := Nat.one_le_pow n p (by have := hp.1; omega); have := Nat.pow_pos hN (n := 8); omega) := by
  intro N s nonZero
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hN_pos : 0 < N := Nat.one_le_pow n p hp1
  have hs_lt_N : s ≤ N := setCardFp_le p n A
  have hp_A := (fpDft_parseval_approx (n := n) hp R (indG A) (by decide : QRat.zero ≤ QRat.one) (fun x _ => by unfold indG; cases A x <;> decide)).1
  have hrange_eq : List.range N = 0 :: nonZero := by
    have hrg : ∀ k, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      intro k; induction k with
      | zero => rfl
      | succ u ihu =>
        calc List.range (u + 2) = List.range (u + 1) ++ [u + 1] := List.range_succ
          _ = (0 :: (List.range u).map (· + 1)) ++ [u + 1] := by rw [ihu]
          _ = 0 :: ((List.range u).map (· + 1) ++ [u + 1]) := rfl
          _ = 0 :: (List.range u ++ [u]).map (· + 1) := by rw [List.map_append]; rfl
          _ = 0 :: (List.range (u + 1)).map (· + 1) := by rw [← List.range_succ]
    have hN_succ : N = (N - 1) + 1 := by omega
    dsimp only [nonZero]; rw [hN_succ, hrg (N - 1), List.filter_cons]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; congr 1
    have hfilt_all : ∀ l : List Nat, (l.map (· + 1)).filter (fun γ => γ != 0) = l.map (· + 1) := by
      intro l; induction l with | nil => rfl | cons u ts ih => simp [ih]
    exact (hfilt_all (List.range (N - 1))).symm
  have hA_l2 : rSum (List.range N) (fun x => (indG A x).normSq) ≈q QRat.ofNat s := by
    have h1 := rSum_eqv_congr (List.range N) fun x _ => (by unfold indG; cases A x <;> decide : (indG A x).normSq ≈q QRat.ofNat (if A x then 1 else 0))
    have h2 : ∀ (l : List Nat), rSum l (fun x => QRat.ofNat (if A x then 1 else 0)) ≈q QRat.ofNat (sumNat l (fun x => if A x then 1 else 0)) := by
      intro l; induction l with
      | nil => exact QRat.eqv_refl _
      | cons a ts ih =>
        simp only [rSum, sumNat]; refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) ?_
        unfold QRat.eqv QRat.ofNat
        change (((if A a then 1 else 0 : Nat) : Int) * 1 + (sumNat ts (fun x => if A x then 1 else 0) : Int) * 1) * 1 =
          (((if A a then 1 else 0) + sumNat ts (fun x => if A x then 1 else 0) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_add]; grind
    exact QRat.eqv_trans h1 (by rw [show s = setCardFp p n A from rfl, setCardFp_eq_sumNat]; exact h2 (List.range N))
  have h0_ns : (fpDft R.ω p n (indG A) 0).normSq ≈q QRat.ofNat (s * s) := by
    refine QRat.eqv_trans (GaussRat.normSq_eqv_congr hdft0) ?_
    unfold GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
    change ((s : Int) * (s : Int) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
      ((s * s : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hsum_sp : rSum (List.range N) (fun γ => (fpDft R.ω p n (indG A) γ).normSq) ≈q
      QRat.ofNat (s * s) + rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) := by
    rw [hrange_eq, rSum]; exact QRat.eqv_add_congr h0_ns (QRat.eqv_refl _)
  have hss_le_Ns : s * s ≤ N * s := Nat.mul_le_mul_right s (hs_lt_N)
  have hdiff_eq : rSum (List.range N) (fun γ => (fpDft R.ω p n (indG A) γ).normSq) -
      QRat.ofNat N * rSum (List.range N) (fun x => (indG A x).normSq) ≈q
      rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) - QRat.ofNat (N * s - s * s) := by
    refine QRat.eqv_trans (QRat.eqv_sub_congr hsum_sp (QRat.eqv_mul_congr (QRat.eqv_refl _) hA_l2)) ?_
    let Q := rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq)
    unfold QRat.eqv QRat.ofNat
    change ((((s * s : Nat) : Int) * (Q.den : Int) + Q.num * 1) * ((1 * 1 : Nat) : Int) -
        ((N : Int) * (s : Int)) * ((1 * Q.den : Nat) : Int)) * ((Q.den * 1 : Nat) : Int) =
      (Q.num * 1 - ((N * s - s * s : Nat) : Int) * (Q.den : Int)) * (((1 * Q.den) * (1 * 1) : Nat) : Int)
    have hsub_i : ((N * s - s * s : Nat) : Int) = (N : Int) * (s : Int) - (s : Int) * (s : Int) := by
      have := Int.ofNat_sub hss_le_Ns; simp only [Int.natCast_mul] at this; exact this
    rw [hsub_i]; simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hhp := QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hdiff_eq)) hp_A
  have h32N : 4 * p ^ (3 * n) * (64 * N ^ 8) ≤ E := by
    have h3n : p ^ (3 * n) = N ^ 3 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 3]
    rw [h3n]
    have h11 : N ^ 3 * N ^ 8 ≤ N ^ 14 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hN_pos (by omega)
    rw [hE_eq]
    calc 4 * N ^ 3 * (64 * N ^ 8) = (4 * 64) * (N ^ 3 * N ^ 8) := by ac_rfl
      _ = 256 * (N ^ 3 * N ^ 8) := rfl
      _ ≤ 256 * N ^ 14 := Nat.mul_le_mul_left 256 h11
      _ ≤ 1024 * (N ^ 14 + 1) := by omega
  let Q := rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq)
  unfold QRat.ofNat QRat.one QRat.ofInt at hhp
  unfold QRat.ofNat
  change ((E : Int) * (Q.num * 1 - ((N * s - s * s : Nat) : Int) * (Q.den : Int))) * ((1 * 1 : Nat) : Int) ≤
    (((4 * p ^ (3 * n) : Nat) : Int) * 1) * ((1 * (Q.den * 1) : Nat) : Int) at hhp
  change Q.num * ((1 * (64 * N ^ 8) : Nat) : Int) ≤
    (((N * s - s * s : Nat) : Int) * ((64 * N ^ 8 : Nat) : Int) + 1 * 1) * (Q.den : Int)
  have h32i := Int.ofNat_le.mpr h32N
  simp only [Int.natCast_mul, Int.natCast_one] at hhp h32i ⊢
  have hE_pos : (0 : Int) < (E : Int) := by omega
  have hgoal_E : (E : Int) * (Q.num * ((64 * N ^ 8 : Nat) : Int)) ≤
      (E : Int) * ((((N * s - s * s : Nat) : Int) * ((64 * N ^ 8 : Nat) : Int) + 1) * (Q.den : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hhp (Int.natCast_nonneg (64 * N ^ 8))
    have h2 := Int.mul_le_mul_of_nonneg_right h32i (Int.natCast_nonneg Q.den)
    simp only [Int.natCast_mul] at h1 h2 ⊢; grind
  have hres := Int.le_of_mul_le_mul_left hgoal_E hE_pos
  simp only [Int.natCast_mul] at hres ⊢; grind

/-- **CROWN THEOREM 2.5 (`R366b`, All-Odd-Prime `p ≥ 3` Meshulam 1995 Theorem on `𝔽_p^n`)**:
    For EVERY odd prime `p ≥ 3`, EVERY dimension `n ≥ 1`, and EVERY 3-AP-free subset `A ⊆ 𝔽_p^n`:
    `setCardFp p n A * n ≤ 2 * p ^ n`! -/
theorem meshulam_1995_r3_fpn {p : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    ∀ (n : Nat), 1 ≤ n → ∀ (A : Nat → Bool), Is3APFreeFp p n A →
      setCardFp p n A * n ≤ 2 * p ^ n := by
  have hp1 : 1 ≤ p := by omega
  intro n; induction n with
  | zero => intro h; omega
  | succ m ihm =>
    intro _ A hfree
    by_cases hm2 : m + 1 ≤ 2
    · have hle := setCardFp_le p (m + 1) A
      calc setCardFp p (m + 1) A * (m + 1) ≤ setCardFp p (m + 1) A * 2 := Nat.mul_le_mul_left _ hm2
        _ = 2 * setCardFp p (m + 1) A := Nat.mul_comm ..
        _ ≤ 2 * p ^ (m + 1) := Nat.mul_le_mul_left 2 hle
    · -- Induction step: `n = m + 1 ≥ 3` (`m ≥ 2`)!
      let n := m + 1
      let N := p ^ n
      let s := setCardFp p n A
      have hn3 : 3 ≤ n := by omega
      have hN_pos : 0 < N := Nat.one_le_pow n p hp1
      apply Classical.byContradiction; intro hgt
      have hsn : 2 * N + 1 ≤ s * n := by dsimp only [s, N, n]; omega
      -- Establish `n + 1 ≤ s < N` and `N < s * s`!
      have hn2_le : n * n ≤ 2 * N := by
        have h1 := sq_le_two_mul_three_pow n
        have h2 : 3 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp3 n
        omega
      have hs_gt_n : n + 1 ≤ s := by
        apply Classical.byContradiction; intro hle
        have h1 : s * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega
      have hs_lt_N : s < N := by
        apply Classical.byContradiction; intro hge
        have hle := setCardFp_le p n A
        have heq : s = N := by omega
        -- If `s = N`, every `x < N` has `A x = true`, contradicting 3-AP-freeness at `(0, 1, 2)`!
        have hall : ∀ x < N, A x = true := by
          intro x hx; apply Classical.byContradiction; intro hfx
          have hfalse : A x = false := by cases h' : A x; rfl; exact absurd h' hfx
          have hlt_s : sumNat (List.range N) (fun y => if A y then 1 else 0) < N := by
            have hgen : ∀ (l : List Nat), x ∈ l → sumNat l (fun y => if A y then 1 else 0) < l.length := by
              intro l; induction l with
              | nil => intro hm; cases hm
              | cons a t iht =>
                intro hm; simp only [sumNat_cons, List.length_cons]
                rcases List.mem_cons.mp hm with rfl | ht
                · simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                  have hle_t : sumNat t (fun y => if A y then 1 else 0) ≤ t.length := by
                    calc sumNat t (fun y => if A y then 1 else 0) ≤ sumNat t (fun _ => 1) :=
                          sumNat_le_sumNat t _ _ (fun y _ => by split <;> omega)
                      _ = t.length := by rw [sumNat_const, Nat.mul_one]
                  omega
                · have hrec := iht ht; have ha : (if A a then 1 else 0) ≤ 1 := by split <;> omega
                  omega
            simpa [List.length_range] using hgen (List.range N) (List.mem_range.mpr hx)
          rw [← setCardFp_eq_sumNat] at hlt_s; omega
        have h2ltN : 2 < N := by
          have : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right hp1 (by omega)
          rw [Nat.pow_one] at this; omega
        have hap : fpAdd p n 0 2 = fpAdd p n 1 1 := by
          apply fpVec_ext hp1 n (fpAdd_lt hp1 n 0 2) (fpAdd_lt hp1 n 1 1)
          intro i hi; rw [fpCoord_add hp1 hi, fpCoord_add hp1 hi]
          cases i with
          | zero =>
            unfold fpCoord; simp only [Nat.pow_zero, Nat.div_one, Nat.zero_mod, Nat.zero_add]
            rw [Nat.mod_eq_of_lt (by omega : 2 < p), Nat.mod_eq_of_lt (by omega : 1 < p)]
          | succ j =>
            have hlt1 : 1 < p ^ (j + 1) := by have : p ^ 1 ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp1 (by omega); rw [Nat.pow_one] at this; omega
            have hlt2 : 2 < p ^ (j + 1) := by have : p ^ 1 ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp1 (by omega); rw [Nat.pow_one] at this; omega
            unfold fpCoord; rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]; simp
        have h01 := hfree 0 1 2 hN_pos (by omega : 1 < N) h2ltN (hall 0 hN_pos) (hall 1 (by omega)) (hall 2 h2ltN) hap
        omega
      -- Choose precision `E` huge enough (polynomial in `N`, independent of `γ_0`)!
      let E : Nat := 1024 * (N ^ 14 + 1)
      have hE1 : 1 ≤ E := by dsimp only [E]; omega
      rcases exists_fpRoot p hp E hE1 with ⟨R⟩
      -- Nonzero frequencies `nonZero := (List.range N).filter (fun γ => γ != 0)` (nonempty since `1 < N`)!
      let nonZero := (List.range N).filter (fun γ => γ != 0)
      have hnz_ne : nonZero ≠ [] := by
        intro h
        have h1m : 1 ∈ nonZero := List.mem_filter.mpr ⟨List.mem_range.mpr (by have : p ^ 1 ≤ N := Nat.pow_le_pow_right hp1 (by omega); rw [Nat.pow_one] at this; omega), by decide⟩
        rw [h] at h1m; cases h1m
      obtain ⟨γ0, hγ0_nz, hγ0_max⟩ := qrat_exists_max nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) hnz_ne
      have hγ0_lt : γ0 < N := List.mem_range.mp (List.mem_filter.mp hγ0_nz).1
      have hγ0_ne : γ0 ≠ 0 := by
        have h := (List.mem_filter.mp hγ0_nz).2; simp only [bne_iff_ne] at h; exact h
      -- Hyperplane cardinalities `c_t = |{ x ∈ A : ⟨γ0, x⟩ = t }|` and maximum `c_max`!
      let c (t : Nat) : Nat := ((List.range N).filter (fun x => A x && (fpDot p n γ0 x == t))).length
      have hp_ne : List.range p ≠ [] := by intro h; have := List.length_range (n := p); rw [h, List.length_nil] at this; omega
      obtain ⟨tmax, htmax_m, htmax_max⟩ := nat_exists_max (List.range p) c hp_ne
      have htmax_lt : tmax < p := List.mem_range.mp htmax_m
      let cmax := c tmax
      -- By `hyperplane_3ap_reduction` + IH at `n - 1 = m`, `cmax * m ≤ 2 * p^m`, i.e. `p * cmax * (n - 1) ≤ 2 * N`!
      obtain ⟨A', hA'_free, hA'_card⟩ := hyperplane_3ap_reduction hp (by omega : 1 ≤ n) hγ0_lt hγ0_ne htmax_lt A hfree
      have hih_cmax : cmax * m ≤ 2 * p ^ m := by
        have h1 := ihm (by omega : 1 ≤ m) A' hA'_free
        have hce : setCardFp p m A' = cmax := by
          unfold setCardFp; dsimp only [cmax, c]
          rw [show m = n - 1 by omega]; exact hA'_card
        rwa [hce] at h1
      have hpcmax_le : p * cmax * (n - 1) ≤ 2 * N := by
        have hnm : n - 1 = m := by omega
        rw [hnm]
        calc p * cmax * m = p * (cmax * m) := Nat.mul_assoc ..
          _ ≤ p * (2 * p ^ m) := Nat.mul_le_mul_left p hih_cmax
          _ = 2 * (p ^ m * p) := by ac_rfl
          _ = 2 * N := by rw [← Nat.pow_succ]
      -- Sum of `c_t` over `t < p` equals `s`!
      have hsum_c : sumNat (List.range p) c = s := by
        have hpt : ∀ t < p, c t = sumNat (List.range N) (fun x => if A x && (fpDot p n γ0 x == t) then 1 else 0) := by
          intro t _; dsimp only [c]; generalize List.range N = l
          induction l with | nil => rfl | cons a rs ih => cases h' : A a && (fpDot p n γ0 a == t) <;> simp [List.filter, h', sumNat, ih] <;> omega
        rw [sumNat_congr (List.range p) c _ (fun t ht => hpt t (List.mem_range.mp ht)), sumNat_swap]
        rw [show s = setCardFp p n A from rfl, setCardFp_eq_sumNat]
        apply sumNat_congr; intro x _
        cases hAx : A x
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumNat_const, Nat.mul_zero]
        · simp only [Bool.true_and, ↓reduceIte]
          have hd_lt : fpDot p n γ0 x < p := fpDot_lt hp1 n γ0 x
          have hpick : ∀ k, fpDot p n γ0 x < k → sumNat (List.range k) (fun t => if (fpDot p n γ0 x == t) then 1 else 0) = 1 := by
            intro k; induction k with
            | zero => intro h; omega
            | succ u ihu =>
              intro hu; rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero]
              by_cases he : fpDot p n γ0 x = u
              · rw [he, beq_self_eq_true]; simp only [↓reduceIte]
                have h0 : sumNat (List.range u) (fun t => if (u == t) then 1 else 0) = 0 := by
                  have := sumNat_congr (List.range u) (fun t => if (u == t) then 1 else 0) (fun _ => 0)
                    (fun t ht => by have : t < u := List.mem_range.mp ht; simp [show u ≠ t by omega])
                  rw [this, sumNat_const, Nat.mul_zero]
                rw [h0]
              · have hne : (fpDot p n γ0 x == u) = false := beq_false_of_ne he
                simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ihu (by omega)
          exact hpick p hd_lt
      have hs_le_pcmax : s ≤ p * cmax := by
        rw [← hsum_c]
        calc sumNat (List.range p) c ≤ sumNat (List.range p) (fun _ => cmax) :=
              sumNat_le_sumNat (List.range p) c (fun _ => cmax) (fun t ht => htmax_max t ht)
          _ = p * cmax := by rw [sumNat_const, List.length_range]
      -- STRICT INTEGER GAP: `(p * cmax - s) * (N - s) + 1 ≤ s * s - N`!
      have hgap : (p * cmax - s) * (N - s) + 1 ≤ s * s - N := by
        -- First prove `p * cmax * (N - s) + 1 ≤ N * (s - 1)` by multiplying by `(n - 1)`!
        have hstep_nm : p * cmax * (n - 1) * (N - s) + (n - 1) ≤ N * (s - 1) * (n - 1) := by
          have h1 : p * cmax * (n - 1) * (N - s) ≤ 2 * N * (N - s) := Nat.mul_le_mul_right (N - s) hpcmax_le
          have h2 : 2 * (N - s) + 3 ≤ (s - 1) * (n - 1) := by
            -- `(s - 1)*(n - 1) = s*n - s - n + 1 ≥ 2*N + 1 - s - n + 1`;
            -- `2*(N - s) + 3 = 2*N - 2*s + 3`; difference = `(s*n - 2*N) + (s - n) - 1 ≥ 1 + 1 - 1`?
            -- Wait: check carefully! `s*n - s - n + 1 - (2*N - 2*s) = (s*n - 2*N) + s - n + 1 ≥ 1 + (n + 1) - n + 1 = 3`!!
            have hmul : (s - 1) * (n - 1) + s + n = s * n + 1 := by
              have h1' : (s - 1) * (n - 1) + (s - 1) = (s - 1) * n := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n)]
              have h2' : (s - 1) * n + n = s * n := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ s)]
              omega
            omega
          have h3 : 2 * N * (N - s) + 3 * N ≤ N * (s - 1) * (n - 1) := by
            have := Nat.mul_le_mul_left N h2
            rw [Nat.mul_add] at this
            have hL : N * (2 * (N - s)) = 2 * N * (N - s) := by ac_rfl
            have hR : N * ((s - 1) * (n - 1)) = N * (s - 1) * (n - 1) := (Nat.mul_assoc ..).symm
            omega
          have hn_le_3N : n - 1 ≤ 3 * N := by omega
          omega
        have hstep : p * cmax * (N - s) + 1 ≤ N * (s - 1) := by
          have hmul : (p * cmax * (N - s) + 1) * (n - 1) ≤ (N * (s - 1)) * (n - 1) := by
            rw [Nat.add_mul, Nat.one_mul]
            have : p * cmax * (N - s) * (n - 1) = p * cmax * (n - 1) * (N - s) := by ac_rfl
            omega
          exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < n - 1)
        have hN_le_ss : N < s * s := by
          have h1 : N * (s - 1) < s * (N - s) + (s * s - N) + 1 := by
            --Wait: `s * (N - s) + s * s = s * N` and `N * (s - 1) + N = s * N`!
            have hNs : N * (s - 1) + N = s * N := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.mul_comm]
            have hsN : s * (N - s) + s * s = s * N := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : s ≤ N)]
            -- Need `N < s * s` FIRST! Since `s ≥ n + 1` and `s * n > 2 * N`:
            -- If `s ≤ n` impossible; actually `s > 2 N / n`! Does `s^2 > N`? Wait: if `N = 27, n = 3`, `s * 3 ≥ 55 ⟹ s ≥ 19`, `19^2 = 361 > 27`!
            -- In general: `n ≤ s` and `s * n > 2 * N` ⟹ `s * s ≥ s * n > 2 * N > N`!!
            have hss : s * n ≤ s * s := Nat.mul_le_mul_left s (by omega)
            omega
          have hss : s * n ≤ s * s := Nat.mul_le_mul_left s (by omega)
          omega
        have hsub_mul : (p * cmax - s) * (N - s) + s * (N - s) = p * cmax * (N - s) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hs_le_pcmax]
        have hsN : s * (N - s) + s * s = s * N := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : s ≤ N)]
        have hNs : N * (s - 1) + N = s * N := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.mul_comm]
        omega
      -- Step 1: Zero-`p`-loss hyperplane upper bound on `(fpDft (indG A) γ0).normSq`!
      -- `Â(γ0) = cmax * (∑_{t<p} χ(t)) - ∑_{t<p} (cmax - c_t) * χ(t)`!
      -- So `|Â(γ0)|^2 ≤ (p * cmax - s)^2 + 1 / (64 * N^8)`!
      have hγ0_ub : (fpDft R.ω p n (indG A) γ0).normSq ≤
          QRat.ofNat ((p * cmax - s) ^ 2) + QRat.mk 1 (64 * N ^ 8) (by have := Nat.pow_pos hN_pos (n := 8); omega) :=
        meshulam_hyperplane_ub hp (by omega) R A γ0 tmax rfl htmax_max hsum_c
      -- Step 2: 3-AP Fourier Counting Identity: `|S_3 - ⟨N * s, 0⟩| ≤ O(N^4 / E)`!
      let S3 : GaussRat := gSum (List.range N) (fun γ =>
        fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) (fpScale p n (p - 2) γ))
      have hS3_approx : QRat.ofNat (E * E) * (S3 - ⟨QRat.ofNat (N * s), QRat.zero⟩).normSq ≤ QRat.ofNat (18 * N ^ 8) :=
        meshulam_s3_approx hp hp3 R A hfree
      -- Step 3: Isolate `γ = 0` (`fpDft (indG A) 0 = ⟨s, 0⟩`), apply Lagrange Cauchy–Schwarz on `nonZero`!
      have hdft0 : fpDft R.ω p n (indG A) 0 ≈g ⟨QRat.ofNat s, QRat.zero⟩ := by
        unfold fpDft
        have hpt : gSum (List.range N) (fun x => indG A x * fpChi R.ω p n 0 x) ≈g gSum (List.range N) (fun x => indG A x) :=
          gSum_eqv_congr (List.range N) fun x _ => by
            have hchi0 : fpChi R.ω p n 0 x = GaussRat.one := by
              unfold fpChi; rw [fpDot_comm, fpDot_zero_right]; unfold χ; simp [GaussRat.pow]
            rw [hchi0]; exact GaussRat.mul_one_eqv (indG A x)
        refine GaussRat.eqv_trans hpt ?_
        rw [show s = setCardFp p n A from rfl, setCardFp_eq_sumNat]
        generalize List.range N = l; induction l with
        | nil => exact GaussRat.eqv_refl _
        | cons a ts ih =>
          simp only [gSum, sumNat_cons]; unfold indG
          cases ha : A a
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact GaussRat.eqv_trans (GaussRat.zero_add_eqv _) ih
          · simp only [↓reduceIte]
            refine GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih) ?_
            constructor
            · unfold GaussRat.one QRat.one QRat.ofInt QRat.ofNat QRat.eqv
              change (1 * 1 + ((sumNat ts (fun x => if A x then 1 else 0) : Nat) : Int) * 1) * 1 =
                ((1 + sumNat ts (fun x => if A x then 1 else 0) : Nat) : Int) * ((1 * 1 : Nat) : Int)
              simp only [Int.natCast_add]; omega
            · change QRat.zero + QRat.zero ≈q QRat.zero; decide
      let nzSum : GaussRat := gSum nonZero (fun γ =>
        fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) (fpScale p n (p - 2) γ))
      have hS3_split : S3 ≈g ⟨QRat.ofNat (s * s * s), QRat.zero⟩ + nzSum := by
        -- `List.range N = 0 :: nonZero`!
        have hrange_eq : List.range N = 0 :: nonZero := by
          have hposN : 1 ≤ N := hN_pos
          have hrg : ∀ k, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
            intro k; induction k with
            | zero => rfl
            | succ u ihu =>
              calc List.range (u + 2) = List.range (u + 1) ++ [u + 1] := List.range_succ
                _ = (0 :: (List.range u).map (· + 1)) ++ [u + 1] := by rw [ihu]
                _ = 0 :: ((List.range u).map (· + 1) ++ [u + 1]) := rfl
                _ = 0 :: (List.range u ++ [u]).map (· + 1) := by rw [List.map_append]; rfl
                _ = 0 :: (List.range (u + 1)).map (· + 1) := by rw [← List.range_succ]
          have hN_succ : N = (N - 1) + 1 := by omega
          dsimp only [nonZero]; rw [hN_succ, hrg (N - 1), List.filter_cons]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          congr 1
          have hfilt_all : ∀ l : List Nat, (l.map (· + 1)).filter (fun γ => γ != 0) = l.map (· + 1) := by
            intro l; induction l with | nil => rfl | cons u ts ih => simp [ih]
          exact (hfilt_all (List.range (N - 1))).symm
        dsimp only [S3, nzSum]; rw [hrange_eq, gSum]
        apply GaussRat.eqv_add_congr _ (GaussRat.eqv_refl _)
        rw [fpScale_zero_right hp1]
        have h3 := GaussRat.eqv_mul_congr (GaussRat.eqv_mul_congr hdft0 hdft0) hdft0
        refine GaussRat.eqv_trans h3 ?_
        constructor
        · unfold QRat.eqv QRat.ofNat QRat.zero
          change ((((s : Int) * (s : Int) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((1 * 1 : Nat) : Int)) * (s : Int)) * (((1 * 1) * (1 * 1) : Nat) : Int) -
              (((s : Int) * 0 * ((1 * 1 : Nat) : Int) + 0 * (s : Int) * ((1 * 1 : Nat) : Int)) * 0) * ((((1 * 1) * (1 * 1)) * 1 : Nat) : Int)) * 1 =
            ((s * s * s : Nat) : Int) * (((((1 * 1) * (1 * 1)) * 1) * ((((1 * 1) * (1 * 1)) * 1) : Nat) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · unfold QRat.eqv QRat.ofNat QRat.zero
          change ((((s : Int) * (s : Int) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((1 * 1 : Nat) : Int)) * 0) * (((1 * 1) * (1 * 1) : Nat) : Int) +
              (((s : Int) * 0 * ((1 * 1 : Nat) : Int) + 0 * (s : Int) * ((1 * 1 : Nat) : Int)) * (s : Int)) * ((((1 * 1) * (1 * 1)) * 1 : Nat) : Int)) * 1 =
            0 * (((((1 * 1) * (1 * 1)) * 1) * ((((1 * 1) * (1 * 1)) * 1) : Nat) : Nat) : Int); grind
      -- Bound `nzSum.normSq ≤ M * (∑_{nonZero} |Â|^2)^2` via `gSum_cauchy_schwarz` and bijection `γ ↦ (p - 2) γ`!
      have hnz_cs : nzSum.normSq ≤ (fpDft R.ω p n (indG A) γ0).normSq *
          (rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) * rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq)) := by
        have hcs := gSum_cauchy_schwarz nonZero
          (fun γ => fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) γ)
          (fun γ => fpDft R.ω p n (indG A) (fpScale p n (p - 2) γ))
        -- Left factor: `∑ |Â(γ)^2|^2 = ∑ |Â(γ)|^4 ≤ |Â(γ0)|^2 * ∑ |Â(γ)|^2`!
        have hL_le : rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) γ).normSq) ≤
            (fpDft R.ω p n (indG A) γ0).normSq * rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) := by
          have hpt : ∀ γ ∈ nonZero, (fpDft R.ω p n (indG A) γ * fpDft R.ω p n (indG A) γ).normSq ≤
              (fpDft R.ω p n (indG A) γ0).normSq * (fpDft R.ω p n (indG A) γ).normSq := fun γ hγ =>
            QRat.le_of_eqv_left (normSq_mul _ _)
              (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
                (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) (hγ0_max γ hγ)) (QRat.mul_comm_eqv _ _)))
          exact QRat.le_of_eqv_right (rSum_le_rSum nonZero hpt) (rSum_mul_left nonZero _ _)
        -- Right factor: `∑_{nonZero} |Â((p-2)γ)|^2 ≈q ∑_{nonZero} |Â(γ)|^2` via `fpScale p n (p - 2)` bijection!
        have hR_eq : rSum nonZero (fun γ => (fpDft R.ω p n (indG A) (fpScale p n (p - 2) γ)).normSq) ≈q
            rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) := by
          let inv2 := fpInv p (p - 2)
          have hmul_inv : ((p - 2) * inv2) % p = 1 := fpInv_mul_mod hp (by omega) (by omega)
          have hscale_inv : ∀ γ < N, fpScale p n inv2 (fpScale p n (p - 2) γ) = γ := fun γ hγ => by
            rw [fpScale_mul hp1]; apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) hγ
            intro i hi; rw [fpCoord_scale hp1 hi, Nat.mul_mod, Nat.mul_comm inv2 (p - 2), hmul_inv, Nat.one_mul,
              Nat.mod_mod, Nat.mod_eq_of_lt (fpCoord_lt hp1 γ i)]
          have hscale_inv' : ∀ γ < N, fpScale p n (p - 2) (fpScale p n inv2 γ) = γ := fun γ hγ => by
            rw [fpScale_mul hp1]; apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) hγ
            intro i hi; rw [fpCoord_scale hp1 hi, Nat.mul_mod, hmul_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (fpCoord_lt hp1 γ i)]
          have hnd_nz : nonZero.Nodup := by
            dsimp only [nonZero]; have hnd : (List.range N).Nodup := List.nodup_range; generalize List.range N = l at hnd ⊢
            induction l with
            | nil => exact List.nodup_nil
            | cons a ts ih =>
              rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
              cases a != 0
              · exact ih hnd.2
              · simp only [↓reduceIte, List.nodup_cons]; exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
          have hnd_map : (nonZero.map (fpScale p n (p - 2))).Nodup := by
            have hgen : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < N) → (l.map (fpScale p n (p - 2))).Nodup := by
              intro l; induction l with
              | nil => intro _ _; exact List.nodup_nil
              | cons a ts ih =>
                intro hnd hlt; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ih hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem a hy))⟩
                rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
                have := congrArg (fpScale p n inv2) hfy
                rw [hscale_inv a (hlt a (List.mem_cons_self ..)), hscale_inv y (hlt y (List.mem_cons_of_mem a hy))] at this
                exact hnd.1 (this ▸ hy)
            exact hgen nonZero hnd_nz (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
          have hperm : (nonZero.map (fpScale p n (p - 2))).Perm nonZero :=
            (List.perm_ext_iff_of_nodup hnd_map hnd_nz).mpr fun y => by
              constructor
              · intro hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
                have hx_lt := List.mem_range.mp (List.mem_filter.mp hx).1
                have hx_ne : x ≠ 0 := by have := (List.mem_filter.mp hx).2; simp only [bne_iff_ne] at this; exact this
                refine List.mem_filter.mpr ⟨List.mem_range.mpr (fpScale_lt hp1 n _ _), bne_iff_ne.mpr fun h0 => hx_ne ?_⟩
                have := congrArg (fpScale p n inv2) h0; rwa [hscale_inv x hx_lt, fpScale_zero_right hp1] at this
              · intro hy
                have hy_lt := List.mem_range.mp (List.mem_filter.mp hy).1
                have hy_ne : y ≠ 0 := by have := (List.mem_filter.mp hy).2; simp only [bne_iff_ne] at this; exact this
                rw [List.mem_map]; refine ⟨fpScale p n inv2 y, ?_, hscale_inv' y hy_lt⟩
                refine List.mem_filter.mpr ⟨List.mem_range.mpr (fpScale_lt hp1 n _ _), bne_iff_ne.mpr fun h0 => hy_ne ?_⟩
                have := congrArg (fpScale p n (p - 2)) h0; rwa [hscale_inv' y hy_lt, fpScale_zero_right hp1] at this
          rw [← rSum_map nonZero (fpScale p n (p - 2)) (fun γ => (fpDft R.ω p n (indG A) γ).normSq)]
          exact rSum_perm_eqv hperm _
        have hR_nn : QRat.zero ≤ rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) :=
          rSum_nonneg nonZero (fun _ _ => GaussRat.normSq_nonneg _)
        have hstep1 := QRat.le_of_eqv_right hcs (QRat.eqv_mul_congr (QRat.eqv_refl _) hR_eq)
        have hstep2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hR_nn hL_le) (QRat.mul_comm_eqv _ _))
        refine QRat.le_trans (QRat.le_trans hstep1 hstep2) ?_
        let M := (fpDft R.ω p n (indG A) γ0).normSq
        let Q := rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq)
        change ((M.num * Q.num) * Q.num) * ((M.den * (Q.den * Q.den) : Nat) : Int) ≤
          (M.num * (Q.num * Q.num)) * (((M.den * Q.den) * Q.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      -- Step 4: Parseval upper bound on `∑_{nonZero} |Â(γ)|^2 ≤ (N * s - s * s) + 1 / (64 * N^8)`!
      have hnz_parseval : rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) ≤
          QRat.ofNat (N * s - s * s) + QRat.mk 1 (64 * N ^ 8) (by have := Nat.pow_pos hN_pos (n := 8); omega) :=
        meshulam_nz_parseval hp R A rfl hdft0
      -- Step 5: Combine `hS3_approx`, `hS3_split`, `hnz_cs`, `hγ0_ub`, `hnz_parseval` to contradict `hgap`!
      -- From `S3 = s^3 + nzSum` and `|S3 - N*s|^2 ≤ 18 N^8 / E^2`:
      -- `nzSum = (S3 - N*s) - (s^3 - N*s)`, so `|(s^3 - N*s)|^2 ≤ |nzSum|^2 + 1/4` (via AM-GM with `K2 = 32 * N^6`!)
      let D0 : Nat := s * s * s - N * s
      have hNs_lt_s3 : N * s < s * s * s := by
        have h1 : N < s * s := by have := Nat.mul_le_mul_left s (by omega : n ≤ s); omega
        exact Nat.mul_lt_mul_of_pos_right h1 (by omega : 0 < s)
      have hD0_eq : (⟨QRat.ofNat D0, QRat.zero⟩ : GaussRat) ≈g (S3 - ⟨QRat.ofNat (N * s), QRat.zero⟩) - nzSum := by
        have h1 := GaussRat.eqv_sub_congr hS3_split (GaussRat.eqv_refl (⟨QRat.ofNat (N * s), QRat.zero⟩ : GaussRat))
        have h2 : (⟨QRat.ofNat (s * s * s), QRat.zero⟩ + nzSum) - ⟨QRat.ofNat (N * s), QRat.zero⟩ - nzSum ≈g
            ⟨QRat.ofNat D0, QRat.zero⟩ := by
          constructor
          · unfold QRat.eqv QRat.ofNat
            have hD0i : (D0 : Int) = ((s * s * s : Nat) : Int) - ((N * s : Nat) : Int) := Int.ofNat_sub (Nat.le_of_lt hNs_lt_s3)
            change (((((s * s * s : Nat) : Int) * (nzSum.re.den : Int) + nzSum.re.num * 1) * 1 -
                ((N * s : Nat) : Int) * ((1 * nzSum.re.den : Nat) : Int)) * (nzSum.re.den : Int) -
                nzSum.re.num * (((1 * nzSum.re.den) * 1 : Nat) : Int)) * 1 =
              (D0 : Int) * ((((1 * nzSum.re.den) * 1) * nzSum.re.den : Nat) : Int)
            rw [hD0i]; simp only [Int.natCast_mul, Int.natCast_one]; grind
          · unfold QRat.eqv QRat.zero QRat.ofInt
            change ((((0 * (nzSum.im.den : Int) + nzSum.im.num * 1) * 1 - 0 * ((1 * nzSum.im.den : Nat) : Int)) * (nzSum.im.den : Int) -
                nzSum.im.num * (((1 * nzSum.im.den) * 1 : Nat) : Int)) * 1) =
              0 * ((((1 * nzSum.im.den) * 1) * nzSum.im.den : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.eqv_sub_congr h1 (GaussRat.eqv_refl nzSum)) h2)
      -- Use exact identity `K2 |a - b|^2 + |K2 a + b|^2 = (K2 + 1) |b|^2 + K2 (K2 + 1) |a|^2`
      -- with `a = S3 - N*s`, `b = nzSum`, `K2 = 32 * N^8`!
      let K2 : Nat := 32 * N ^ 8
      have hK2_pos : 1 ≤ K2 := by dsimp only [K2]; have := Nat.pow_pos hN_pos (n := 8); omega
      let a3 := S3 - ⟨QRat.ofNat (N * s), QRat.zero⟩
      have hamgm2 : QRat.ofNat K2 * (a3 - nzSum).normSq ≤
          QRat.ofNat (K2 + 1) * nzSum.normSq + QRat.ofNat (K2 * (K2 + 1)) * a3.normSq :=
        gauss_amgm_sub_le K2 a3 nzSum
      -- Bound `nzSum.normSq ≤ ((p * cmax - s) * (N * s - s * s))^2 + 1/2`? Even simpler:
      -- Let `δ := 1 / (8 * N^4)`, `B_γ := (p * cmax - s)^2`, `B_P := N * s - s * s`.
      -- `nzSum.normSq ≤ (B_γ + δ) * (B_P + δ)^2`!
      let δ : QRat := QRat.mk 1 (64 * N ^ 8) (by have := Nat.pow_pos hN_pos (n := 8); omega)
      have hδ_nn : QRat.zero ≤ δ := by unfold δ QRat.zero QRat.ofInt; change (0 : Int) * ((64 * N ^ 8 : Nat) : Int) ≤ 1 * 1; omega
      have hB_γ_nn : QRat.zero ≤ QRat.ofNat ((p * cmax - s) ^ 2) + δ :=
        QRat.le_of_eqv_left (by change QRat.zero ≈q QRat.zero + QRat.zero; decide) (QRat.add_le_add (qrat_ofNat_nonneg _) hδ_nn)
      have hB_P_nn : QRat.zero ≤ QRat.ofNat (N * s - s * s) + δ :=
        QRat.le_of_eqv_left (by change QRat.zero ≈q QRat.zero + QRat.zero; decide) (QRat.add_le_add (qrat_ofNat_nonneg _) hδ_nn)
      have hnz_ub : nzSum.normSq ≤ (QRat.ofNat ((p * cmax - s) ^ 2) + δ) * ((QRat.ofNat (N * s - s * s) + δ) * (QRat.ofNat (N * s - s * s) + δ)) := by
        have hQ_nn : QRat.zero ≤ rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) :=
          rSum_nonneg nonZero (fun _ _ => GaussRat.normSq_nonneg _)
        have hQ2 : rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) * rSum nonZero (fun γ => (fpDft R.ω p n (indG A) γ).normSq) ≤
            (QRat.ofNat (N * s - s * s) + δ) * (QRat.ofNat (N * s - s * s) + δ) :=
          QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hQ_nn hnz_parseval)
            (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
              (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hB_P_nn hnz_parseval) (QRat.mul_comm_eqv _ _)))
        have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (fpDft R.ω p n (indG A) γ0)) hQ2
        have hQ2_nn : QRat.zero ≤ (QRat.ofNat (N * s - s * s) + δ) * (QRat.ofNat (N * s - s * s) + δ) :=
          QRat.le_of_eqv_left (by change QRat.zero ≈q (QRat.ofNat (N * s - s * s) + δ) * QRat.zero; unfold QRat.eqv QRat.zero; change 0 * _ = (_ * 0) * 1; grind)
            (QRat.mul_le_mul_of_nonneg_left hB_P_nn hB_P_nn)
        have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hQ2_nn hγ0_ub) (QRat.mul_comm_eqv _ _))
        exact QRat.le_trans hnz_cs (QRat.le_trans h1 h2)
      -- Simplify `(B_γ + δ) * (B_P + δ)^2 ≤ B_γ * B_P^2 + 1/8`!
      let B_γ : Nat := (p * cmax - s) ^ 2
      let B_P : Nat := N * s - s * s
      have hBγ_le : B_γ ≤ N ^ 4 := by
        have hc_le : cmax ≤ N := by
          dsimp only [cmax, c]; have := List.length_filter_le (fun x => A x && (fpDot p n γ0 x == tmax)) (List.range N); rwa [List.length_range] at this
        have hp_le_N : p ≤ N := by have : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right hp1 (by omega); rwa [Nat.pow_one] at this
        have h1 : p * cmax - s ≤ N * N := Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul hp_le_N hc_le)
        calc B_γ = (p * cmax - s) ^ 2 := rfl
          _ ≤ (N * N) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = N ^ 4 := by rw [← Nat.pow_two, ← Nat.pow_mul]
      have hBP_le : B_P ≤ N ^ 2 := by
        calc B_P ≤ N * s := Nat.sub_le _ _
          _ ≤ N * N := Nat.mul_le_mul_left N (Nat.le_of_lt hs_lt_N)
          _ = N ^ 2 := (Nat.pow_two N).symm
      have hnz_eighth : nzSum.normSq ≤ QRat.ofNat (B_γ * (B_P * B_P)) + QRat.mk 1 8 (by decide) := by
        refine QRat.le_trans hnz_ub ?_
        -- With `M := 64 * N^8`: `8 * (B_γ * M + 1) * (B_P * M + 1)^2 ≤ (8 * B_γ * B_P^2 + 1) * M^3`!
        let M : Nat := 64 * N ^ 8
        have hM_ge : 1 ≤ M := by dsimp only [M]; have := Nat.pow_pos hN_pos (n := 8); omega
        have hcross : 8 * (B_γ * 2 * B_P * M * M + B_P * B_P * M * M + B_γ * M + 2 * B_P * M + 1) ≤ M * M * M := by
          have hN2_le_M : N ^ 2 ≤ M := by dsimp only [M]; have := Nat.pow_le_pow_right hN_pos (by omega : 2 ≤ 8); omega
          have hN4_le_M : N ^ 4 ≤ M := by dsimp only [M]; have := Nat.pow_le_pow_right hN_pos (by omega : 4 ≤ 8); omega
          have hN6_le : 2 * B_γ * B_P ≤ 2 * N ^ 6 := by
            have h1 : B_γ * B_P ≤ N ^ 4 * N ^ 2 := Nat.mul_le_mul hBγ_le hBP_le
            rw [← Nat.pow_add] at h1; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h1
          have h1 : B_γ * 2 * B_P * M * M ≤ 2 * N ^ 6 * (M * M) := by
            have : B_γ * 2 * B_P * M * M = (2 * B_γ * B_P) * (M * M) := by ac_rfl
            rw [this]; exact Nat.mul_le_mul_right _ hN6_le
          have h2 : B_P * B_P * M * M ≤ N ^ 4 * (M * M) := by
            have : B_P * B_P * M * M = (B_P * B_P) * (M * M) := by ac_rfl
            rw [this]; exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul hBP_le hBP_le; rwa [← Nat.pow_add] at this)
          have h3 : B_γ * M ≤ M * M := Nat.mul_le_mul_right M (Nat.le_trans hBγ_le hN4_le_M)
          have h4 : 2 * B_P * M ≤ 2 * (M * M) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right M (Nat.le_trans hBP_le hN2_le_M))
          have h5 : 1 ≤ M * M := Nat.mul_le_mul hM_ge hM_ge
          have hN6_le_N8 : N ^ 6 ≤ N ^ 8 := Nat.pow_le_pow_right hN_pos (by omega)
          have hN4_le_N8 : N ^ 4 ≤ N ^ 8 := Nat.pow_le_pow_right hN_pos (by omega)
          have h1_le_N8 : 1 ≤ N ^ 8 := Nat.pow_pos hN_pos
          have hsum_le : B_γ * 2 * B_P * M * M + B_P * B_P * M * M + B_γ * M + 2 * B_P * M + 1 ≤
              (2 * N ^ 8 + N ^ 8 + 1 + 2 + 1) * (M * M) := by
            have h1' : 2 * N ^ 6 * (M * M) ≤ (2 * N ^ 8) * (M * M) := Nat.mul_le_mul_right _ (by omega)
            have h2' : N ^ 4 * (M * M) ≤ N ^ 8 * (M * M) := Nat.mul_le_mul_right _ hN4_le_N8
            have hexp : (2 * N ^ 8 + N ^ 8 + 1 + 2 + 1) * (M * M) =
                (2 * N ^ 8) * (M * M) + N ^ 8 * (M * M) + M * M + 2 * (M * M) + M * M := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
            omega
          have h8_le : 8 * (2 * N ^ 8 + N ^ 8 + 1 + 2 + 1) ≤ M := by dsimp only [M]; omega
          calc 8 * (B_γ * 2 * B_P * M * M + B_P * B_P * M * M + B_γ * M + 2 * B_P * M + 1)
              ≤ 8 * ((2 * N ^ 8 + N ^ 8 + 1 + 2 + 1) * (M * M)) := Nat.mul_le_mul_left 8 hsum_le
            _ = (8 * (2 * N ^ 8 + N ^ 8 + 1 + 2 + 1)) * (M * M) := (Nat.mul_assoc ..).symm
            _ ≤ M * (M * M) := Nat.mul_le_mul_right _ h8_le
            _ = M * M * M := (Nat.mul_assoc ..).symm
        unfold δ QRat.ofNat
        change (((B_γ : Int) * (M : Int) + 1 * 1) * (((B_P : Int) * (M : Int) + 1 * 1) * ((B_P : Int) * (M : Int) + 1 * 1))) * ((1 * 8 : Nat) : Int) ≤
          (((B_γ * (B_P * B_P) : Nat) : Int) * 8 + 1 * 1) * (((1 * M) * ((1 * M) * (1 * M)) : Nat) : Int)
        have hci := Int.ofNat_le.mpr hcross
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hci ⊢; grind
      -- Now plug `hnz_eighth` and `hS3_approx` into `hamgm2` to deduce `D0^2 ≤ B_γ * B_P^2`!
      have hD0_ns : (a3 - nzSum).normSq ≈q QRat.ofNat (D0 * D0) := by
        refine QRat.eqv_trans (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm hD0_eq)) ?_
        unfold GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
        change ((D0 : Int) * (D0 : Int) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
          ((D0 * D0 : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have ha3_q : a3.normSq ≤ QRat.mk (18 * N ^ 8) (E * E) (Nat.mul_pos (by omega) (by omega)) := by
        have hE2_pos : QRat.zero < QRat.ofNat (E * E) := by
          unfold QRat.zero QRat.ofInt QRat.ofNat; change 0 * 1 < ((E * E : Nat) : Int) * 1
          have := Nat.mul_pos (by omega : 0 < E) (by omega : 0 < E); omega
        apply qrat_le_of_mul_pos_left hE2_pos
        refine QRat.le_trans hS3_approx ?_
        unfold QRat.ofNat; change ((18 * N ^ 8 : Nat) : Int) * ((1 * (E * E) : Nat) : Int) ≤ (((E * E : Nat) : Int) * ((18 * N ^ 8 : Nat) : Int)) * 1
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hcomb : QRat.ofNat K2 * QRat.ofNat (D0 * D0) ≤
          QRat.ofNat (K2 + 1) * (QRat.ofNat (B_γ * (B_P * B_P)) + QRat.mk 1 8 (by decide)) +
          QRat.ofNat (K2 * (K2 + 1)) * QRat.mk (18 * N ^ 8) (E * E) (Nat.mul_pos (by omega) (by omega)) :=
        QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hD0_ns)) hamgm2)
          (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (K2 + 1)) hnz_eighth)
            (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (K2 * (K2 + 1))) ha3_q))
      -- Show `K2 * (D0 * D0) < K2 * (B_γ * (B_P * B_P) + 1)` via integer arithmetic!
      have hD0_le_B : D0 * D0 ≤ B_γ * (B_P * B_P) := by
        have hBB_le : B_γ * (B_P * B_P) ≤ N ^ 8 := by
          have h1 : B_P * B_P ≤ N ^ 4 := by have := Nat.mul_le_mul hBP_le hBP_le; rwa [← Nat.pow_add] at this
          have h2 := Nat.mul_le_mul hBγ_le h1; rwa [← Nat.pow_add] at h2
        have hK2_lt : (K2 + 1) * (8 * (B_γ * (B_P * B_P)) + 1) * (E * E) + K2 * (K2 + 1) * (18 * N ^ 8) * 8 <
            K2 * (8 * (B_γ * (B_P * B_P) + 1)) * (E * E) := by
          -- Excess on LHS over `K2 * (8 * B_γ * B_P^2) * E^2` is:
          -- `(8 * B_γ * B_P^2 + K2 + 1) * E^2 + K2 * (K2 + 1) * 144 * N^8`
          -- while RHS headroom is `8 * K2 * E^2`!
          have hpart1 : 8 * (B_γ * (B_P * B_P)) + K2 + 1 ≤ 2 * K2 := by dsimp only [K2]; omega
          have hpart2 : (K2 + 1) * (18 * N ^ 8) * 8 ≤ E * E := by
            have hK2_le : K2 + 1 ≤ 64 * (N ^ 14 + 1) := by
              have h8 : N ^ 8 ≤ N ^ 14 := Nat.pow_le_pow_right hN_pos (by omega)
              dsimp only [K2]; omega
            have h8le : N ^ 8 ≤ N ^ 14 + 1 := Nat.le_trans (Nat.pow_le_pow_right hN_pos (by decide : 8 ≤ 14)) (Nat.le_succ _)
            have h1 : (K2 + 1) * (18 * N ^ 8) * 8 ≤ 9216 * (N ^ 14 + 1) * (N ^ 14 + 1) := by
              calc (K2 + 1) * (18 * N ^ 8) * 8 = (K2 + 1) * ((18 * 8) * N ^ 8) := by ac_rfl
                _ = (K2 + 1) * (144 * N ^ 8) := rfl
                _ ≤ (64 * (N ^ 14 + 1)) * (144 * (N ^ 14 + 1)) := Nat.mul_le_mul hK2_le (Nat.mul_le_mul_left 144 h8le)
                _ = (64 * 144) * (N ^ 14 + 1) * (N ^ 14 + 1) := by ac_rfl
                _ = 9216 * (N ^ 14 + 1) * (N ^ 14 + 1) := rfl
            have h2 : 9216 * (N ^ 14 + 1) * (N ^ 14 + 1) ≤ E * E := by
              dsimp only [E]
              calc 9216 * (N ^ 14 + 1) * (N ^ 14 + 1) ≤ 1048576 * (N ^ 14 + 1) * (N ^ 14 + 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 9216 ≤ 1048576))
                _ = (1024 * 1024) * (N ^ 14 + 1) * (N ^ 14 + 1) := rfl
                _ = (1024 * (N ^ 14 + 1)) * (1024 * (N ^ 14 + 1)) := by ac_rfl
            exact Nat.le_trans h1 h2
          have hpart2' : K2 * (K2 + 1) * (18 * N ^ 8) * 8 ≤ K2 * (E * E) := by
            rw [Nat.mul_assoc K2, Nat.mul_assoc K2]; exact Nat.mul_le_mul_left K2 hpart2
          have hpart1' : (8 * (B_γ * (B_P * B_P)) + K2 + 1) * (E * E) ≤ 2 * K2 * (E * E) := Nat.mul_le_mul_right _ hpart1
          have hK2E_pos : 0 < K2 * (E * E) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
          have hL_exp : (K2 + 1) * (8 * (B_γ * (B_P * B_P)) + 1) * (E * E) =
              K2 * (8 * (B_γ * (B_P * B_P))) * (E * E) + (8 * (B_γ * (B_P * B_P)) + K2 + 1) * (E * E) := by
            have h1 : (K2 + 1) * (8 * (B_γ * (B_P * B_P)) + 1) = K2 * (8 * (B_γ * (B_P * B_P))) + (8 * (B_γ * (B_P * B_P)) + K2 + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            rw [h1, Nat.add_mul]
          have hR_exp : K2 * (8 * (B_γ * (B_P * B_P) + 1)) * (E * E) =
              K2 * (8 * (B_γ * (B_P * B_P))) * (E * E) + 8 * (K2 * (E * E)) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]; ac_rfl
          have h2K : 2 * K2 * (E * E) = 2 * (K2 * (E * E)) := Nat.mul_assoc ..
          omega
        unfold QRat.ofNat at hcomb
        change ((K2 : Int) * ((D0 * D0 : Nat) : Int)) * (((1 * (1 * 8)) * (1 * (E * E)) : Nat) : Int) ≤
          ((((K2 + 1 : Nat) : Int) * (((B_γ * (B_P * B_P) : Nat) : Int) * 8 + 1 * 1)) * ((1 * (E * E) : Nat) : Int) +
            (((K2 * (K2 + 1) : Nat) : Int) * ((18 * N ^ 8 : Nat) : Int)) * ((1 * (1 * 8) : Nat) : Int)) * ((1 * 1 : Nat) : Int) at hcomb
        have hlt_i := Int.ofNat_lt.mpr hK2_lt
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hcomb hlt_i
        have hlt_D : ((K2 * (D0 * D0) * 8 * (E * E) : Nat) : Int) < ((K2 * (8 * (B_γ * (B_P * B_P) + 1)) * (E * E) : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind
        have hlt_nat := Int.ofNat_lt.mp hlt_D
        have hrewL : K2 * (D0 * D0) * 8 * (E * E) = (D0 * D0) * (K2 * 8 * (E * E)) := by ac_rfl
        have hrewR : K2 * (8 * (B_γ * (B_P * B_P) + 1)) * (E * E) = (B_γ * (B_P * B_P) + 1) * (K2 * 8 * (E * E)) := by ac_rfl
        rw [hrewL, hrewR] at hlt_nat
        have hpos_f : 0 < K2 * 8 * (E * E) := Nat.mul_pos (Nat.mul_pos (by omega) (by decide)) (Nat.mul_pos (by omega) (by omega))
        have hlt_D0 : D0 * D0 < B_γ * (B_P * B_P) + 1 := Nat.lt_of_mul_lt_mul_right hlt_nat
        omega
      -- Final contradiction with `hgap`!
      -- `hgap`: `(p * cmax - s) * (N - s) + 1 ≤ s * s - N`!
      -- Multiply by `s ≥ 1`: `(p * cmax - s) * B_P + 1 ≤ D0`, so `B_γ * B_P^2 + 1 ≤ D0 * D0`!
      have hmul_gap : (p * cmax - s) * B_P + 1 ≤ D0 := by
        have h1 : ((p * cmax - s) * (N - s) + 1) * s ≤ (s * s - N) * s := Nat.mul_le_mul_right s hgap
        have hBP_eq : (N - s) * s = B_P := by dsimp only [B_P]; rw [Nat.sub_mul]
        have hD0_eq' : (s * s - N) * s = D0 := by dsimp only [D0]; rw [Nat.sub_mul]
        rw [Nat.add_mul, Nat.mul_assoc, hBP_eq, Nat.one_mul, hD0_eq'] at h1
        omega
      have hsq_gap : B_γ * (B_P * B_P) + 1 ≤ D0 * D0 := by
        have h1 : ((p * cmax - s) * B_P + 1) * ((p * cmax - s) * B_P + 1) ≤ D0 * D0 := Nat.mul_le_mul hmul_gap hmul_gap
        have h2 : ((p * cmax - s) * B_P) * ((p * cmax - s) * B_P) = B_γ * (B_P * B_P) := by
          dsimp only [B_γ]; rw [Nat.pow_two]; ac_rfl
        have h3 : ((p * cmax - s) * B_P + 1) * ((p * cmax - s) * B_P + 1) =
            ((p * cmax - s) * B_P) * ((p * cmax - s) * B_P) + 2 * ((p * cmax - s) * B_P) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega
      omega

end Wave8Apex.AllPrimeMeshulam
