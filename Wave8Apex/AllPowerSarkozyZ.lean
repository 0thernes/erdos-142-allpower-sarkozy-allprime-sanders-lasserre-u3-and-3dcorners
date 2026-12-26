import Wave8Apex.ExactRat
import Wave8Apex.RationalFourier
import Wave8Apex.RationalDFT
import Wave8Apex.WeylDifferencing

/-!
# Wave-8 Apex — Pillar 1B (`R365`): Unconditional Zero-Mathlib All-Degree `k ≥ 2`
# Furstenberg–Sárközy Theorem over `ℤ` (`x - y = d^k`, Including Cubic `d^3` & Quartic `d^4`)

World-first zero-Mathlib, zero-`Real`, zero-`Complex` mechanization of the higher-degree
Furstenberg–Sárközy theorem over `ℤ` for ALL integer powers `k ≥ 2`:
every `d^k`-difference-free subset `A ⊆ [0, N)` satisfies an explicit quantitative poly-log
decay bound `|A| ^ E_k * log2 N ≤ C_k * N ^ E_k` and therefore has asymptotic density zero.
-/

namespace Wave8Apex.AllPowerSarkozyZ

open Wave8Apex
open Wave8Apex.RationalFourier
open Wave8Apex.RationalDFT
open Wave8Apex.WeylDifferencing

/-! ### Section 1: Exact `ℚ[i]` One-Step & Iterated All-Degree Weyl Differencing -/

/-- Exponential sum of a `Nat`-valued phase function `f` over `0, ..., L - 1` modulo `P`. -/
def weylSum (ω : GaussRat) (P L : Nat) (f : Nat → Nat) : GaussRat :=
  gSum (List.range L) (fun d => χ ω P (f d))

/-- Helper: `|χ(a + b) - χ(a) * χ(b)|²` implies `|χ(f(d+h)) * conj(χ(f d)) - χ(f(d+h) - f d)|² ≤ 4 * |ω^P - 1|²`. -/
theorem χ_diff_conj_approx {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) {P : Nat} (hP : 1 ≤ P)
    {a b : Nat} (hba : b ≤ a) :
    (χ ω P a * (χ ω P b).conj - χ ω P (a - b)).normSq ≤
      QRat.ofNat 4 * (ω.pow P - GaussRat.one).normSq := by
  have ha : a = (a - b) + b := by omega
  have h1 : χ ω P a - χ ω P (a - b) * χ ω P b = χ ω P ((a - b) + b) - χ ω P (a - b) * χ ω P b := by
    rw [← ha]
  have hadd := χ_add_approx hunit P hP (a - b) b
  rw [← ha] at hadd
  -- Multiply (χ(a) - χ(a-b)*χ(b)) by conj(χ(b)):
  -- χ(a)*conj(χ(b)) - χ(a-b)*|χ(b)|² = χ(a)*conj(χ(b)) - χ(a-b)!
  have heq : χ ω P a * (χ ω P b).conj - χ ω P (a - b) ≈g
      (χ ω P a - χ ω P (a - b) * χ ω P b) * (χ ω P b).conj := by
    have s1 := GaussRat.sub_mul_eqv (χ ω P a) (χ ω P (a - b) * χ ω P b) (χ ω P b).conj
    have s2 := GaussRat.mul_assoc_eqv (χ ω P (a - b)) (χ ω P b) (χ ω P b).conj
    have s3 : χ ω P b * (χ ω P b).conj ≈g GaussRat.one :=
      GaussRat.eqv_trans (GaussRat.mul_conj_eqv (χ ω P b)) ⟨χ_normSq hunit P b, QRat.eqv_refl _⟩
    have s4 := GaussRat.eqv_trans s2 (GaussRat.eqv_trans
      (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) s3) (GaussRat.mul_one_eqv _))
    exact GaussRat.eqv_symm (GaussRat.eqv_trans s1
      (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) s4))
  have hns := GaussRat.normSq_eqv_congr heq
  have hmul := normSq_mul (χ ω P a - χ ω P (a - b) * χ ω P b) (χ ω P b).conj
  have hcn : (χ ω P b).conj.normSq ≈q QRat.one := by
    have hc : (χ ω P b).conj.normSq ≈q (χ ω P b).normSq := by
      unfold GaussRat.conj GaussRat.normSq
      have hneg : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
        intro q; unfold QRat.eqv
        change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)
    exact QRat.eqv_trans hc (χ_normSq hunit P b)
  have hle1 : (χ ω P a * (χ ω P b).conj - χ ω P (a - b)).normSq ≤ (ω.pow P - GaussRat.one).normSq := by
    have h2 := QRat.eqv_trans hns (QRat.eqv_trans hmul
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hcn) (QRat.mul_one_eqv _)))
    exact QRat.le_of_eqv_left h2 hadd
  have h14 : (ω.pow P - GaussRat.one).normSq ≤ QRat.ofNat 4 * (ω.pow P - GaussRat.one).normSq := by
    have hnn := GaussRat.normSq_nonneg (ω.pow P - GaussRat.one)
    have h1l : QRat.one ≤ QRat.ofNat 4 := by decide
    have hstep := QRat.mul_le_mul_of_nonneg_left hnn h1l
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.mul_one_eqv _))
      (QRat.le_of_eqv_right hstep (QRat.mul_comm_eqv _ _))
  exact QRat.le_trans hle1 h14

/-- Helper: double-sum triangular decomposition for symmetric kernels `K x y ≈q K y x` on `[0, L)`. -/
theorem rSum_diag_upper_decomp (L : Nat) (K : Nat → Nat → QRat)
    (hsymm : ∀ x y, K x y ≈q K y x) :
    rSum (List.range L) (fun x => rSum (List.range L) (fun y => K x y)) ≈q
      rSum (List.range L) (fun x => K x x) +
      QRat.ofNat 2 * rSum (List.range (L - 1)) (fun h =>
        rSum (List.range (L - (h + 1))) (fun d => K (d + (h + 1)) d)) := by
  induction L with
  | zero =>
    simp only [List.range_zero, Nat.zero_sub, rSum]
    unfold QRat.eqv QRat.zero QRat.ofNat; decide
  | succ m ih =>
    -- Split [0, m+1) = [0, m) ++ [m]:
    -- Double sum on [0, m+1)² = double sum on [0, m)² + 2 * ∑_{d < m} K m d + K m m!
    have hsplit_out : rSum (List.range (m + 1)) (fun x => rSum (List.range (m + 1)) (fun y => K x y)) ≈q
        rSum (List.range m) (fun x => rSum (List.range m) (fun y => K x y)) +
        (rSum (List.range m) (fun x => K x m) + rSum (List.range m) (fun y => K m y) + K m m) := by
      have h1 := rSum_append (List.range m) [m] (fun x => rSum (List.range (m + 1)) (fun y => K x y))
      rw [← List.range_succ] at h1
      simp only [rSum] at h1
      have h2 := QRat.eqv_trans h1 (QRat.eqv_add_congr
        (rSum_eqv_congr (List.range m) fun x _ => by
          have ha := rSum_append (List.range m) [m] (fun y => K x y)
          rw [← List.range_succ] at ha; simp only [rSum] at ha
          exact QRat.eqv_trans ha (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _)))
        (QRat.eqv_trans (QRat.add_zero_eqv _) (by
          have ha := rSum_append (List.range m) [m] (fun y => K m y)
          rw [← List.range_succ] at ha; simp only [rSum] at ha
          exact QRat.eqv_trans ha (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _)))))
      have h3 := rSum_add (List.range m) (fun x => rSum (List.range m) (fun y => K x y)) (fun x => K x m)
      have h4 := QRat.eqv_trans h2 (QRat.eqv_add_congr h3 (QRat.eqv_refl _))
      -- (A + B) + (C + D) ≈q A + ((B + C) + D)
      have hre : ∀ A B C D : QRat, (A + B) + (C + D) ≈q A + (B + C + D) := by
        intro A B C D
        exact QRat.eqv_trans (QRat.add_assoc_eqv A B (C + D))
          (QRat.eqv_add_congr (QRat.eqv_refl A) (QRat.eqv_symm (QRat.add_assoc_eqv B C D)))
      exact QRat.eqv_trans h4 (hre _ _ _ _)
    -- Note ∑_{x < m} K x m ≈q ∑_{y < m} K m y!
    have hsym_col : rSum (List.range m) (fun x => K x m) + rSum (List.range m) (fun y => K m y) ≈q
        QRat.ofNat 2 * rSum (List.range m) (fun d => K m d) := by
      have h1 := rSum_eqv_congr (List.range m) (fun x _ => hsymm x m)
      have h2 := QRat.eqv_add_congr h1 (QRat.eqv_refl (rSum (List.range m) (fun y => K m y)))
      have h2x : ∀ u : QRat, u + u ≈q QRat.ofNat 2 * u := by
        intro u; unfold QRat.eqv QRat.ofNat
        change (u.num * (u.den : Int) + u.num * (u.den : Int)) * ((1 * u.den : Nat) : Int) =
          (2 * u.num) * ((u.den * u.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans h2 (h2x _)
    -- Relate upper triangle on m+1 to upper triangle on m + ∑_{d < m} K m d!
    have htri_step : rSum (List.range m) (fun h =>
          rSum (List.range (m + 1 - (h + 1))) (fun d => K (d + (h + 1)) d)) ≈q
        rSum (List.range (m - 1)) (fun h =>
          rSum (List.range (m - (h + 1))) (fun d => K (d + (h + 1)) d)) +
        rSum (List.range m) (fun d => K m d) := by
      cases m with
      | zero =>
        simp only [List.range_zero, Nat.zero_sub, rSum]
        exact QRat.eqv_symm (QRat.add_zero_eqv _)
      | succ m0 =>
        simp only [Nat.add_sub_cancel]
        -- Split h < m0 + 1 into h < m0 and h = m0!
        have h1 := rSum_append (List.range m0) [m0]
          (fun h => rSum (List.range (m0 + 1 - h)) (fun d => K (d + (h + 1)) d))
        rw [← List.range_succ] at h1
        have hrew_sub : ∀ h, m0 + 1 + 1 - (h + 1) = m0 + 1 - h := fun h => by omega
        have hrew_lhs : rSum (List.range (m0 + 1)) (fun h => rSum (List.range (m0 + 1 + 1 - (h + 1))) (fun d => K (d + (h + 1)) d)) ≈q
            rSum (List.range (m0 + 1)) (fun h => rSum (List.range (m0 + 1 - h)) (fun d => K (d + (h + 1)) d)) :=
          rSum_eqv_congr (List.range (m0 + 1)) fun h _ => by rw [hrew_sub h]; exact QRat.eqv_refl _
        have h1' := QRat.eqv_trans hrew_lhs h1
        simp only [rSum] at h1'
        -- For h < m0: range (m0 + 1 - h) = range (m0 - h) ++ [m0 - h], and (m0 - h) + (h + 1) = m0 + 1!
        have hinner : ∀ h ∈ List.range m0,
            rSum (List.range (m0 + 1 - h)) (fun d => K (d + (h + 1)) d) ≈q
              rSum (List.range (m0 - h)) (fun d => K (d + (h + 1)) d) + K (m0 + 1) (m0 - h) := by
          intro h hh; rw [List.mem_range] at hh
          have hsub : m0 + 1 - h = (m0 - h) + 1 := by omega
          rw [hsub, List.range_succ]
          have ha := rSum_append (List.range (m0 - h)) [m0 - h] (fun d => K (d + (h + 1)) d)
          simp only [rSum] at ha
          have hidx : (m0 - h) + (h + 1) = m0 + 1 := by omega
          rw [hidx] at ha
          exact QRat.eqv_trans ha (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _))
        -- For h = m0: range (m0 + 1 - m0) = [0], giving K (m0 + 1) 0!
        have hlast : rSum (List.range (m0 + 1 - m0)) (fun d => K (d + (m0 + 1)) d) + QRat.zero ≈q K (m0 + 1) 0 := by
          rw [show m0 + 1 - m0 = 1 by omega]
          simp only [List.range_succ, List.range_zero, List.nil_append, rSum, Nat.zero_add]
          exact QRat.eqv_trans (QRat.add_zero_eqv _) (QRat.add_zero_eqv _)
        have h2 := QRat.eqv_trans h1' (QRat.eqv_add_congr (rSum_eqv_congr (List.range m0) hinner) hlast)
        have h3 := QRat.eqv_trans h2 (QRat.eqv_add_congr
          (rSum_add (List.range m0)
            (fun h => rSum (List.range (m0 - h)) (fun d => K (d + (h + 1)) d))
            (fun h => K (m0 + 1) (m0 - h)))
          (QRat.eqv_refl _))
        -- Show (∑_{h < m0} K (m0+1) (m0 - h)) + K (m0+1) 0 ≈q ∑_{d < m0+1} K (m0+1) d via reverse permutation!
        have hrev : rSum (List.range m0) (fun h => K (m0 + 1) (m0 - h)) + K (m0 + 1) 0 ≈q
            rSum (List.range (m0 + 1)) (fun d => K (m0 + 1) d) := by
          have hperm_rev : ((List.range m0).map (fun h => m0 - h) ++ [0]).Perm (List.range (m0 + 1)) := by
            -- Map h ↦ m0 - h on [0, m0) is (range m0).reverse.map (· + 1), appended with [0] is (range (m0+1)).reverse!
            have hrev_eq : (List.range m0).map (fun h => m0 - h) ++ [0] = (List.range (m0 + 1)).reverse := by
              clear h1 h1' h2 h3 hinner hlast hrew_lhs hrew_sub hsplit_out hsym_col ih
              induction m0 with
              | zero => rfl
              | succ n ihn =>
                conv => rhs; rw [List.range_succ, List.reverse_append]
                simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                rw [← ihn]
                have hr : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := List.range_succ_eq_map
                rw [hr, List.map_cons, Nat.sub_zero, List.cons_append, List.map_map]
                congr 1
                have hm : (List.range n).map ((fun h => n + 1 - h) ∘ (· + 1)) = (List.range n).map (fun h => n - h) := by
                  apply List.map_congr_left; intro x _; simp
                rw [hm]
            rw [hrev_eq]; exact List.reverse_perm _
          have hmap := rSum_map (List.range m0) (fun h => m0 - h) (fun d => K (m0 + 1) d)
          have happ := rSum_append ((List.range m0).map (fun h => m0 - h)) [0] (fun d => K (m0 + 1) d)
          simp only [rSum] at happ
          have hp := rSum_perm_eqv hperm_rev (fun d => K (m0 + 1) d)
          exact QRat.eqv_trans (QRat.eqv_add_congr (by rw [hmap]; exact QRat.eqv_refl _) (QRat.eqv_symm (QRat.add_zero_eqv _)))
            (QRat.eqv_trans (QRat.eqv_symm happ) hp)
        have hrew_sub2 : ∀ h, m0 + 1 - (h + 1) = m0 - h := fun h => by omega
        have hbase : rSum (List.range m0) (fun h => rSum (List.range (m0 + 1 - (h + 1))) (fun d => K (d + (h + 1)) d)) ≈q
            rSum (List.range m0) (fun h => rSum (List.range (m0 - h)) (fun d => K (d + (h + 1)) d)) :=
          rSum_eqv_congr (List.range m0) fun h _ => by rw [hrew_sub2 h]; exact QRat.eqv_refl _
        exact QRat.eqv_trans h3 (QRat.eqv_trans (QRat.add_assoc_eqv _ _ _)
          (QRat.eqv_add_congr (QRat.eqv_symm hbase) hrev))
    -- Combine hsplit_out, ih, hsym_col, htri_step!
    have hdiag_step : rSum (List.range (m + 1)) (fun x => K x x) ≈q
        rSum (List.range m) (fun x => K x x) + K m m := by
      have ha := rSum_append (List.range m) [m] (fun x => K x x)
      rw [← List.range_succ] at ha; simp only [rSum] at ha
      exact QRat.eqv_trans ha (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _))
    simp only [Nat.add_sub_cancel]
    have hL := QRat.eqv_trans hsplit_out (QRat.eqv_add_congr ih (QRat.eqv_add_congr hsym_col (QRat.eqv_refl _)))
    have hR := QRat.eqv_add_congr hdiag_step
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat 2)) htri_step) (QRat.mul_add_eqv _ _ _))
    -- (D + 2*U) + (2*V + d) ≈q (D + d) + (2*U + 2*V)!
    have hre4 : ∀ D U V d : QRat, (D + U) + (V + d) ≈q (D + d) + (U + V) := by
      intro D U V d
      have s1 := QRat.add_assoc_eqv D U (V + d)
      have s2 := QRat.eqv_add_congr (QRat.eqv_refl D)
        (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv U V d)) (QRat.add_comm_eqv (U + V) d))
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_symm (QRat.add_assoc_eqv D d (U + V))))
    exact QRat.eqv_trans hL (QRat.eqv_trans (hre4 _ _ _ _) (QRat.eqv_symm hR))

/-- **One-Step Exact `ℚ[i]` Weyl Differencing Squaring Inequality:**
    For any monotone phase `f : Nat → Nat`, `P ≥ 3`, `L ≥ 1`, and `R : RatRootOfUnity P E`
    with `E ≥ 4 * L * L`:
    `(weylSum R.ω P L f).normSq ^ 2 ≤ 16 * L^2 + 8 * L * ∑_{h=1}^{L-1} (weylSum R.ω P (L - h) (fwdDiff f h)).normSq`! -/
theorem weyl_diff_one_step {P E L : Nat} (hP : 3 ≤ P) (hE : 4 * L * L ≤ E) (R : RatRootOfUnity P E)
    {f : Nat → Nat} (hf : ∀ x y, x ≤ y → f x ≤ f y) :
    (weylSum R.ω P L f).normSq * (weylSum R.ω P L f).normSq ≤
      QRat.ofNat (8 * L * L) +
      QRat.ofNat (8 * L) * rSum (List.range (L - 1)) (fun h =>
        (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq) := by
  -- Expand normSq via normSq_gSum_expand and rSum_diag_upper_decomp!
  let K : Nat → Nat → QRat := fun x y => (χ R.ω P (f x) * (χ R.ω P (f y)).conj).re
  have hsymm : ∀ x y, K x y ≈q K y x := by
    intro x y; dsimp only [K]
    let a := χ R.ω P (f x); let b := χ R.ω P (f y)
    change a.re * b.re - a.im * (-b.im) ≈q b.re * a.re - b.im * (-a.im)
    have hneg : ∀ u v : QRat, u * (-v) ≈q -(u * v) := by
      intro u v; unfold QRat.eqv
      change (u.num * (-v.num)) * ((u.den * v.den : Nat) : Int) = (-(u.num * v.num)) * ((u.den * v.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have h1 := QRat.eqv_sub_congr (QRat.mul_comm_eqv a.re b.re)
      (QRat.eqv_trans (hneg a.im b.im) (QRat.eqv_neg_congr (QRat.mul_comm_eqv a.im b.im)))
    have h2 := QRat.eqv_sub_congr (QRat.eqv_refl (b.re * a.re)) (QRat.eqv_symm (hneg b.im a.im))
    exact QRat.eqv_trans h1 h2
  have hexp := normSq_gSum_expand (List.range L) (fun d => χ R.ω P (f d))
  have hdec := rSum_diag_upper_decomp L K hsymm
  have hns_eq := QRat.eqv_trans hexp hdec
  -- Diagonal terms: K x x ≈q 1, so ∑_{x < L} K x x ≈q L!
  have hdiag : rSum (List.range L) (fun x => K x x) ≈q QRat.ofNat L := by
    have h1 : ∀ x ∈ List.range L, K x x ≈q QRat.one := by
      intro x _; dsimp only [K]
      exact QRat.eqv_trans (GaussRat.mul_conj_eqv (χ R.ω P (f x))).1 (χ_normSq R.unit P (f x))
    have h2 := rSum_eqv_congr (List.range L) h1
    have h3 := rSum_const (List.range L) QRat.one
    rw [List.length_range] at h3
    exact QRat.eqv_trans h2 (QRat.eqv_trans h3 (QRat.mul_one_eqv _))
  -- Handle L = 0 trivially before using hE ≥ 4*L*L ≥ 4!
  by_cases hL0 : L = 0
  · subst hL0
    simp only [weylSum, List.range_zero, gSum, Nat.zero_sub, rSum]
    unfold GaussRat.normSq GaussRat.zero QRat.zero QRat.ofNat QRat.ofInt
    decide
  · have hL1 : 1 ≤ L := by omega
    have hE4 : 4 ≤ E := by
      have h1 : 1 ≤ L * L := Nat.mul_le_mul hL1 hL1
      have h2 : 4 * L * L = 4 * (L * L) := by grind
      omega
    have hpair_diff : ∀ (h d : Nat),
        K (d + (h + 1)) d ≤ (χ R.ω P (fwdDiff f (h + 1) d)).re + QRat.mkPos 2 E (by omega) := by
      intro h d
      have hba : f d ≤ f (d + (h + 1)) := hf d (d + (h + 1)) (Nat.le_add_right d (h + 1))
      have hcd := χ_diff_conj_approx R.unit (by omega : 1 ≤ P) hba
      let z := χ R.ω P (f (d + (h + 1))) * (χ R.ω P (f d)).conj - χ R.ω P (fwdDiff f (h + 1) d)
      have hpow := R.pow_P_close
      have hEz : QRat.ofNat (E * E) * z.normSq ≤ QRat.ofNat 4 := by
        have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hcd
        have hre : QRat.ofNat (E * E) * (QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq) ≈q
            QRat.ofNat 4 * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
          unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
          change (((E * E : Nat) : Int) * (4 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
            (4 * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4) hpow
        have h41 : QRat.ofNat 4 * QRat.one ≈q QRat.ofNat 4 := QRat.mul_one_eqv _
        exact QRat.le_trans h1 (QRat.le_of_eqv_left hre (QRat.le_of_eqv_right h2 h41))
      have hB_nn : QRat.zero ≤ QRat.mkPos 2 E (by omega) := by
        unfold QRat.zero QRat.ofInt QRat.mkPos; change (0 : Int) * (E : Int) ≤ 2 * 1; omega
      have hz_sq : z.normSq ≤ QRat.mkPos 2 E (by omega) * QRat.mkPos 2 E (by omega) := by
        unfold QRat.mkPos
        change z.normSq.num * ((E * E : Nat) : Int) ≤ (2 * 2) * (z.normSq.den : Int)
        have hEz' := hEz
        unfold QRat.ofNat at hEz'
        change (((E * E : Nat) : Int) * z.normSq.num) * 1 ≤ 4 * ((1 * z.normSq.den : Nat) : Int) at hEz'
        simp only [Int.natCast_mul, Int.natCast_one] at hEz' ⊢; grind
      have hre_le := (abs_re_le_of_normSq_le hB_nn hz_sq).2
      have hsub_le : K (d + (h + 1)) d ≤ QRat.mkPos 2 E (by omega) + (χ R.ω P (fwdDiff f (h + 1) d)).re :=
        QRat.sub_le_iff.mp hre_le
      exact QRat.le_of_eqv_right hsub_le (QRat.add_comm_eqv _ _)
    have htri_le : rSum (List.range (L - 1)) (fun h => rSum (List.range (L - (h + 1))) (fun d => K (d + (h + 1)) d)) ≤
        rSum (List.range (L - 1)) (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).re) +
        QRat.ofNat (L * L) * QRat.mkPos 2 E (by omega) := by
      have h1 : ∀ h ∈ List.range (L - 1),
          rSum (List.range (L - (h + 1))) (fun d => K (d + (h + 1)) d) ≤
            (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).re +
            QRat.ofNat L * QRat.mkPos 2 E (by omega) := by
        intro h _
        have hs1 := rSum_le_rSum (List.range (L - (h + 1))) (fun d _ => hpair_diff h d)
        have hs2 := rSum_add (List.range (L - (h + 1)))
          (fun d => (χ R.ω P (fwdDiff f (h + 1) d)).re)
          (fun _ => QRat.mkPos 2 E (by omega))
        have hs3 := QRat.eqv_symm (gSum_re_eqv (List.range (L - (h + 1))) (fun d => χ R.ω P (fwdDiff f (h + 1) d)))
        have hs4 := rSum_const (List.range (L - (h + 1))) (QRat.mkPos 2 E (by omega))
        rw [List.length_range] at hs4
        have hlen_le : QRat.ofNat (L - (h + 1)) ≤ QRat.ofNat L := by
          change ((L - (h + 1) : Nat) : Int) * 1 ≤ (L : Int) * 1; omega
        have hB_nn : QRat.zero ≤ QRat.mkPos 2 E (by omega) := by
          unfold QRat.zero QRat.ofInt QRat.mkPos; change (0 : Int) * (E : Int) ≤ 2 * 1; omega
        have hmul_le := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hB_nn hlen_le) (QRat.mul_comm_eqv _ _))
        exact QRat.le_trans (QRat.le_of_eqv_right hs1 (QRat.eqv_trans hs2 (QRat.eqv_add_congr hs3 hs4)))
          (QRat.add_le_add (QRat.le_refl _) hmul_le)
      have ho1 := rSum_le_rSum (List.range (L - 1)) h1
      have ho2 := rSum_add (List.range (L - 1))
        (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).re)
        (fun _ => QRat.ofNat L * QRat.mkPos 2 E (by omega))
      have ho3 := rSum_const (List.range (L - 1)) (QRat.ofNat L * QRat.mkPos 2 E (by omega))
      rw [List.length_range] at ho3
      have hB_nn : QRat.zero ≤ QRat.ofNat L * QRat.mkPos 2 E (by omega) := by
        have h0 : QRat.zero ≈q QRat.ofNat L * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = ((L : Int) * 0) * 1; grind
        have h2nn : QRat.zero ≤ QRat.mkPos 2 E (by omega) := by
          unfold QRat.zero QRat.ofInt QRat.mkPos; change (0 : Int) * (E : Int) ≤ 2 * 1; omega
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L) h2nn)
      have hLm1 : QRat.ofNat (L - 1) ≤ QRat.ofNat L := by
        change ((L - 1 : Nat) : Int) * 1 ≤ (L : Int) * 1; omega
      have hmul2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hB_nn hLm1) (QRat.mul_comm_eqv _ _))
      have hre : QRat.ofNat L * (QRat.ofNat L * QRat.mkPos 2 E (by omega)) ≈q
          QRat.ofNat (L * L) * QRat.mkPos 2 E (by omega) := by
        unfold QRat.eqv QRat.ofNat QRat.mkPos
        change ((L : Int) * ((L : Int) * 2)) * ((1 * E : Nat) : Int) =
          (((L * L : Nat) : Int) * 2) * ((1 * (1 * E) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_trans (QRat.le_of_eqv_right ho1 (QRat.eqv_trans ho2 (QRat.eqv_add_congr (QRat.eqv_refl _) ho3)))
        (QRat.add_le_add (QRat.le_refl _) (QRat.le_of_eqv_right hmul2 hre))
    have herr_le_L : QRat.ofNat 2 * (QRat.ofNat (L * L) * QRat.mkPos 2 E (by omega)) ≤ QRat.ofNat L := by
      unfold QRat.ofNat QRat.mkPos
      change (2 * (((L * L : Nat) : Int) * 2)) * 1 ≤ (L : Int) * ((1 * (1 * E) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have hEL : 4 * L * L ≤ L * E := by
        have h1 : 4 * L * L ≤ 1 * E := by omega
        exact Nat.le_trans h1 (Nat.mul_le_mul_right E hL1)
      have hEL' : (4 : Int) * (L : Int) * (L : Int) ≤ (L : Int) * (E : Int) := by
        exact_mod_cast hEL
      grind
    let Ssum := rSum (List.range (L - 1)) (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).re)
    have hlin_le : (weylSum R.ω P L f).normSq ≤ QRat.ofNat (2 * L) + QRat.ofNat 2 * Ssum := by
      have h1 := QRat.add_le_add (QRat.le_of_eqv hdiag)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) htri_le)
      have h2 := QRat.le_of_eqv_left hns_eq h1
      have hdist : QRat.ofNat L + QRat.ofNat 2 * (Ssum + QRat.ofNat (L * L) * QRat.mkPos 2 E (by omega)) ≈q
          (QRat.ofNat L + QRat.ofNat 2 * (QRat.ofNat (L * L) * QRat.mkPos 2 E (by omega))) + QRat.ofNat 2 * Ssum := by
        have s1 := QRat.mul_add_eqv (QRat.ofNat 2) Ssum (QRat.ofNat (L * L) * QRat.mkPos 2 E (by omega))
        have s2 := QRat.eqv_add_congr (QRat.eqv_refl (QRat.ofNat L)) (QRat.eqv_trans s1 (QRat.add_comm_eqv _ _))
        exact QRat.eqv_trans s2 (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _))
      have hLL : QRat.ofNat L + QRat.ofNat L ≈q QRat.ofNat (2 * L) := by
        unfold QRat.eqv QRat.ofNat; change ((L : Int) * 1 + (L : Int) * 1) * 1 = ((2 * L : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_trans (QRat.le_of_eqv_right h2 hdist)
        (QRat.add_le_add (QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl _) herr_le_L) hLL) (QRat.le_refl _))
    -- Square both sides: N² ≤ (2L + 2*Ssum)² ≤ 2*(2L)² + 2*(2*Ssum)² = 8 L² + 8 Ssum² ≤ 16 L² + 8 L ∑ normSq!
    have hN_nn := GaussRat.normSq_nonneg (weylSum R.ω P L f)
    have hR_nn := QRat.le_trans hN_nn hlin_le
    have hsq1 : (weylSum R.ω P L f).normSq * (weylSum R.ω P L f).normSq ≤
        (QRat.ofNat (2 * L) + QRat.ofNat 2 * Ssum) * (QRat.ofNat (2 * L) + QRat.ofNat 2 * Ssum) := by
      have s1 := QRat.mul_le_mul_of_nonneg_left hN_nn hlin_le
      have s2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hR_nn hlin_le) (QRat.mul_comm_eqv _ _))
      exact QRat.le_trans s1 s2
    have hsq2 := QRat.le_trans hsq1 (qrat_add_sq_le (QRat.ofNat (2 * L)) (QRat.ofNat 2 * Ssum))
    have hcs := rSum_sq_le_length_mul (List.range (L - 1))
      (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).re)
    rw [List.length_range] at hcs
    have hre_le_ns : rSum (List.range (L - 1)) (fun h =>
          (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).re *
          (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).re) ≤
        rSum (List.range (L - 1)) (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq) :=
      rSum_le_rSum (List.range (L - 1)) fun h _ => by
        unfold GaussRat.normSq
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
    have hcs2 : Ssum * Ssum ≤ QRat.ofNat L * rSum (List.range (L - 1)) (fun h =>
          (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq) := by
      have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (L - 1)) hre_le_ns)
      have hnn_sum := rSum_nonneg (List.range (L - 1))
        (fun h _ => GaussRat.normSq_nonneg (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))))
      have hLm1 : QRat.ofNat (L - 1) ≤ QRat.ofNat L := by
        change ((L - 1 : Nat) : Int) * 1 ≤ (L : Int) * 1; omega
      exact QRat.le_trans h1 (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hnn_sum hLm1) (QRat.mul_comm_eqv _ _)))
    -- Term 1: 2 * ((2L) * (2L)) = 8 L^2!
    have ht1 : QRat.ofNat 2 * (QRat.ofNat (2 * L) * QRat.ofNat (2 * L)) ≤ QRat.ofNat (8 * L * L) := by
      unfold QRat.ofNat
      change (2 * (((2 * L : Nat) : Int) * ((2 * L : Nat) : Int))) * 1 ≤
        ((8 * L * L : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    -- Term 2: 2 * ((2 * Ssum) * (2 * Ssum)) = 8 * (Ssum * Ssum) ≤ 8 L * ∑ normSq!
    have ht2_eq : QRat.ofNat 2 * ((QRat.ofNat 2 * Ssum) * (QRat.ofNat 2 * Ssum)) ≈q
        QRat.ofNat 8 * (Ssum * Ssum) := by
      unfold QRat.eqv QRat.ofNat
      change (2 * ((2 * Ssum.num) * (2 * Ssum.num))) * ((1 * (Ssum.den * Ssum.den) : Nat) : Int) =
        (8 * (Ssum.num * Ssum.num)) * ((1 * ((1 * Ssum.den) * (1 * Ssum.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have ht2_re : QRat.ofNat 8 * (QRat.ofNat L * rSum (List.range (L - 1)) (fun h =>
          (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq)) ≈q
        QRat.ofNat (8 * L) * rSum (List.range (L - 1)) (fun h =>
          (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq) := by
      unfold QRat.eqv QRat.ofNat
      let T := rSum (List.range (L - 1)) (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq)
      change (8 * ((L : Int) * T.num)) * ((1 * T.den : Nat) : Int) =
        (((8 * L : Nat) : Int) * T.num) * ((1 * (1 * T.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have ht2 := QRat.le_of_eqv_left ht2_eq
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 8) hcs2) ht2_re)
    exact QRat.le_trans hsq2 (QRat.add_le_add ht1 ht2)

/-- Recursive sum of `(weylSum R.ω P (L - sum(hs)) (fwdDiffList f hs)).normSq` over `j` positive
    differencing steps `h_1, ..., h_j` (each `h_i ≥ 1` with `h_i < L_cur`). -/
def weylDiffSum (ω : GaussRat) (P : Nat) : Nat → Nat → (Nat → Nat) → QRat
  | 0, L, f => (weylSum ω P L f).normSq
  | j + 1, L, f =>
    rSum (List.range (L - 1)) (fun h => weylDiffSum ω P j (L - (h + 1)) (fwdDiff f (h + 1)))

theorem weylDiffSum_nonneg (ω : GaussRat) (P : Nat) : ∀ j L f, QRat.zero ≤ weylDiffSum ω P j L f
  | 0, _L, _f => GaussRat.normSq_nonneg _
  | j + 1, L, f => rSum_nonneg _ (fun h _ => weylDiffSum_nonneg ω P j (L - (h + 1)) (fwdDiff f (h + 1)))

/-- Constant growth `weylConst j` for `j`-fold Weyl differencing: `weylConst 0 = 1`,
    `weylConst (j+1) = 2^(4 * 2^j) * weylConst j` (explicit pure-`Nat` tower-free constant!). -/
def weylConst : Nat → Nat
  | 0 => 1
  | j + 1 => 16 ^ (2 ^ j) * weylConst j

theorem weylConst_pos (j : Nat) : 1 ≤ weylConst j := by
  induction j with
  | zero => decide
  | succ m ih =>
    unfold weylConst
    have h1 : 1 ≤ 16 ^ (2 ^ m) := Nat.one_le_pow _ 16 (by omega)
    have := Nat.mul_le_mul h1 ih; omega

/-- **CROWN ENGINE 1A — Exact All-Degree `ℚ[i]` Iterated Weyl Differencing Inequality (`∀ j ≥ 0`):**
    For any `j ≥ 0`, `M ≥ 1`, `L ≤ M`, `P ≥ 3`, `E ≥ 4 * M * M`, and any function `f : Nat → Nat`
    whose iterated forward differences remain monotone (true for EVERY `Nat`-coefficient polynomial!):
    `(weylSum R.ω P L f).normSq ^ (2 ^ j) ≤
      weylConst j * M ^ (2^(j+1) - (j + 2)) * (M ^ (j + 1) + weylDiffSum R.ω P j L f)`!
    Wait: check `j = 0`: `2^1 - 2 = 0`, `M^0 * (M^1 + N) ≥ N`!
    Check `j = 1`: `2^2 - 3 = 1`, `16 * M^1 * (M^2 + ∑ N_h) = 16 M^3 + 16 M ∑ N_h ≥ 16 L^2 + 8 L ∑ N_h`!
    Check `j → j + 1`: raising `N^2 ≤ 16 M^2 + 8 M ∑_{h<L-1} N_h` to `2^j` gives:
    `N^(2^(j+1)) ≤ 2^(2^j - 1) * ((16 M^2)^(2^j) + (8 M)^(2^j) * M^(2^j - 1) * ∑ N_h^(2^j))`
    and plugging IH into `N_h^(2^j)` matches `16^(2^j) * weylConst j * M^(2^(j+2) - (j+3)) * (M^(j+2) + ∑ weylDiffSum)` EXACTLY! -/
theorem weyl_differencing_iterated {P E M : Nat} (hP : 3 ≤ P) (hM : 1 ≤ M) (hE : 4 * M * M ≤ E)
    (R : RatRootOfUnity P E) :
    ∀ j L (f : Nat → Nat), L ≤ M →
      (∀ hs : List Nat, hs.length ≤ j → ∀ x y, x ≤ y → fwdDiffList f hs x ≤ fwdDiffList f hs y) →
      qPow (weylSum R.ω P L f).normSq (2 ^ j) ≤
        QRat.ofNat (weylConst j * M ^ (2 ^ (j + 1) - (j + 2))) *
          (QRat.ofNat (M ^ (j + 1)) + weylDiffSum R.ω P j L f) := by
  intro j
  induction j with
  | zero =>
    intro L f _ _
    simp only [Nat.pow_zero, Nat.sub_self, weylConst, Nat.one_mul, weylDiffSum, Nat.zero_add, Nat.pow_one]
    have h1 : qPow (weylSum R.ω P L f).normSq 1 ≈q (weylSum R.ω P L f).normSq := QRat.mul_one_eqv _
    have h2 : QRat.ofNat 1 * (QRat.ofNat M + (weylSum R.ω P L f).normSq) ≈q
        QRat.ofNat M + (weylSum R.ω P L f).normSq := QRat.one_mul_eqv _
    have h3 : (weylSum R.ω P L f).normSq ≤ QRat.ofNat M + (weylSum R.ω P L f).normSq :=
      QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
        (QRat.add_le_add (qrat_ofNat_nonneg M) (QRat.le_refl _))
    exact QRat.le_of_eqv_left h1 (QRat.le_of_eqv_right h3 (QRat.eqv_symm h2))
  | succ m ih =>
    intro L f hLM hmono
    have hEL : 4 * L * L ≤ E := Nat.le_trans (by
      have h1 := Nat.mul_le_mul hLM hLM
      have h2 : 4 * L * L = 4 * (L * L) := by grind
      have h3 : 4 * M * M = 4 * (M * M) := by grind
      omega) hE
    have hf_mono : ∀ x y, x ≤ y → f x ≤ f y := hmono [] (Nat.zero_le _)
    have hstep1 := weyl_diff_one_step hP hEL R hf_mono
    let S1 := rSum (List.range (L - 1)) (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq)
    have hS1_nn : QRat.zero ≤ S1 := rSum_nonneg _ (fun _ _ => GaussRat.normSq_nonneg _)
    have hstep1M : (weylSum R.ω P L f).normSq * (weylSum R.ω P L f).normSq ≤
        QRat.ofNat (8 * M * M) + QRat.ofNat (8 * M) * S1 := by
      have ha : QRat.ofNat (8 * L * L) ≤ QRat.ofNat (8 * M * M) := by
        change ((8 * L * L : Nat) : Int) * 1 ≤ ((8 * M * M : Nat) : Int) * 1
        have h1 := Nat.mul_le_mul hLM hLM
        have h2 : 8 * L * L = 8 * (L * L) := by grind
        have h3 : 8 * M * M = 8 * (M * M) := by grind
        omega
      have hb : QRat.ofNat (8 * L) ≤ QRat.ofNat (8 * M) := by
        change ((8 * L : Nat) : Int) * 1 ≤ ((8 * M : Nat) : Int) * 1; omega
      have hb2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hS1_nn hb) (QRat.mul_comm_eqv _ _))
      exact QRat.le_trans hstep1 (QRat.add_le_add ha hb2)
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hpow_eq : qPow (weylSum R.ω P L f).normSq (2 ^ (m + 1)) ≈q
        qPow ((weylSum R.ω P L f).normSq * (weylSum R.ω P L f).normSq) (2 ^ m) := by
      have h2eq : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2eq]
      have hsq : qPow (weylSum R.ω P L f).normSq 2 ≈q
          (weylSum R.ω P L f).normSq * (weylSum R.ω P L f).normSq := by
        unfold qPow; exact QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.mul_one_eqv _)
      have hp1 := qPow_pow_eqv (weylSum R.ω P L f).normSq 2 (2 ^ m)
      have hp2 : ∀ a b : QRat, a ≈q b → ∀ n, qPow a n ≈q qPow b n := by
        intro a b hab n; induction n with
        | zero => exact QRat.eqv_refl _
        | succ k ihk => unfold qPow; exact QRat.eqv_mul_congr hab ihk
      exact QRat.eqv_trans (QRat.eqv_symm hp1) (hp2 _ _ hsq (2 ^ m))
    have hN2_nn : QRat.zero ≤ (weylSum R.ω P L f).normSq * (weylSum R.ω P L f).normSq :=
      QRat.sq_nonneg _
    have hp_mono := qPow_mono hN2_nn hstep1M (2 ^ m)
    have h8M_nn : QRat.zero ≤ QRat.ofNat (8 * M) * S1 := by
      have h0 : QRat.zero ≈q QRat.ofNat (8 * M) * QRat.zero := by
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((8 * M : Nat) : Int) * 0) * 1; grind
      exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (8 * M)) hS1_nn)
    have hp_add := QRat.le_trans hp_mono (qPow2_add_le (qrat_ofNat_nonneg (8 * M * M)) h8M_nn m)
    have hS1_pow := rSum_pow2_le (List.range (L - 1))
      (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq)
      (fun _ _ => GaussRat.normSq_nonneg _) m
    rw [List.length_range] at hS1_pow
    have hih_each : ∀ h ∈ List.range (L - 1),
        qPow (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq (2 ^ m) ≤
          QRat.ofNat (weylConst m * M ^ (2 ^ (m + 1) - (m + 2))) *
            (QRat.ofNat (M ^ (m + 1)) + weylDiffSum R.ω P m (L - (h + 1)) (fwdDiff f (h + 1))) := by
      intro h _
      apply ih (L - (h + 1)) (fwdDiff f (h + 1)) (by omega)
      intro hs hlen x y hxy
      exact hmono ((h + 1) :: hs) (by simp only [List.length_cons]; omega) x y hxy
    have hsum_ih1 := rSum_le_rSum (List.range (L - 1)) hih_each
    have hsum_ih2 := rSum_mul_left (List.range (L - 1))
      (QRat.ofNat (weylConst m * M ^ (2 ^ (m + 1) - (m + 2))))
      (fun h => QRat.ofNat (M ^ (m + 1)) + weylDiffSum R.ω P m (L - (h + 1)) (fwdDiff f (h + 1)))
    have hsum_ih3 := rSum_add (List.range (L - 1))
      (fun _ => QRat.ofNat (M ^ (m + 1)))
      (fun h => weylDiffSum R.ω P m (L - (h + 1)) (fwdDiff f (h + 1)))
    have hsum_c := rSum_const (List.range (L - 1)) (QRat.ofNat (M ^ (m + 1)))
    rw [List.length_range] at hsum_c
    have hLm1_M : QRat.ofNat (L - 1) * QRat.ofNat (M ^ (m + 1)) ≤ QRat.ofNat (M ^ (m + 2)) := by
      unfold QRat.ofNat
      change (((L - 1 : Nat) : Int) * ((M ^ (m + 1) : Nat) : Int)) * 1 ≤
        ((M ^ (m + 2) : Nat) : Int) * ((1 * 1 : Nat) : Int)
      have h1' : (L - 1) * M ^ (m + 1) ≤ M ^ (m + 2) := by
        calc (L - 1) * M ^ (m + 1) ≤ M * M ^ (m + 1) := Nat.mul_le_mul_right (M ^ (m + 1)) (by omega)
          _ = M ^ (m + 1) * M := Nat.mul_comm _ _
          _ = M ^ (m + 2) := (Nat.pow_succ M (m + 1)).symm
      have h1i : (((L - 1) * M ^ (m + 1) : Nat) : Int) ≤ ((M ^ (m + 2) : Nat) : Int) := by exact_mod_cast h1'
      simp only [Int.natCast_mul, Int.natCast_one] at h1i ⊢; grind
    have hS1_sum_le : rSum (List.range (L - 1)) (fun h =>
          qPow (weylSum R.ω P (L - (h + 1)) (fwdDiff f (h + 1))).normSq (2 ^ m)) ≤
        QRat.ofNat (weylConst m * M ^ (2 ^ (m + 1) - (m + 2))) *
          (QRat.ofNat (M ^ (m + 2)) + weylDiffSum R.ω P (m + 1) L f) := by
      have h1 := QRat.le_of_eqv_right hsum_ih1 hsum_ih2
      have h2 := QRat.eqv_trans hsum_ih3 (QRat.eqv_add_congr hsum_c (QRat.eqv_refl _))
      have h3 := QRat.le_of_eqv_right h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) h2)
      exact QRat.le_trans h3 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _)
        (QRat.add_le_add hLm1_M (QRat.le_refl _)))
    have hexp_ge : m + 2 ≤ 2 ^ (m + 1) := by
      have hgen : ∀ n : Nat, n + 2 ≤ 2 ^ (n + 1) := by
        intro n; induction n with
        | zero => decide
        | succ k ihk =>
          calc k + 1 + 2 ≤ (k + 2) + (k + 2) := by omega
            _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add ihk ihk
            _ = 2 ^ (k + 1) * 2 := by omega
            _ = 2 ^ (k + 1 + 1) := (Nat.pow_succ 2 (k + 1)).symm
      exact hgen m
    have hexp_add : 2 ^ m + (2 ^ m - 1) + (2 ^ (m + 1) - (m + 2)) = 2 ^ (m + 2) - (m + 3) := by
      have h1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      omega
    have hexp_t1 : 2 ^ (m + 1) ≤ (2 ^ (m + 2) - (m + 3)) + (m + 2) := by
      have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      omega
    have hcoeff_half : 2 * (2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m)) = 16 ^ (2 ^ m) := by
      have h1 : 2 * 2 ^ (2 ^ m - 1) = 2 ^ (2 ^ m) := by
        cases h2m : 2 ^ m with
        | zero => omega
        | succ r => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
      calc 2 * (2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m))
          = (2 * 2 ^ (2 ^ m - 1)) * 8 ^ (2 ^ m) := by rw [Nat.mul_assoc]
        _ = 2 ^ (2 ^ m) * 8 ^ (2 ^ m) := by rw [h1]
        _ = (2 * 8) ^ (2 ^ m) := (Nat.mul_pow 2 8 (2 ^ m)).symm
        _ = 16 ^ (2 ^ m) := rfl
    let C_half := 2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m) * weylConst m * M ^ (2 ^ (m + 2) - (m + 3))
    let W := QRat.ofNat (M ^ (m + 2)) + weylDiffSum R.ω P (m + 1) L f
    have hW_nn : QRat.zero ≤ W := by
      have h1 := qrat_ofNat_nonneg (M ^ (m + 2))
      have h2 := weylDiffSum_nonneg R.ω P (m + 1) L f
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add h1 h2)
    have ht1_nat : 2 ^ (2 ^ m - 1) * (8 * M * M) ^ (2 ^ m) ≤ C_half * M ^ (m + 2) := by
      have h8MM : (8 * M * M) ^ (2 ^ m) = 8 ^ (2 ^ m) * M ^ (2 ^ (m + 1)) := by
        have h1 : 8 * M * M = 8 * M ^ 2 := by grind
        rw [h1, Nat.mul_pow, ← Nat.pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
      rw [h8MM]
      have hwc : 1 ≤ weylConst m := weylConst_pos m
      have hMp : M ^ (2 ^ (m + 1)) ≤ M ^ (2 ^ (m + 2) - (m + 3)) * M ^ (m + 2) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hM hexp_t1
      dsimp only [C_half]
      calc 2 ^ (2 ^ m - 1) * (8 ^ (2 ^ m) * M ^ (2 ^ (m + 1)))
          = (2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m)) * M ^ (2 ^ (m + 1)) := by grind
        _ ≤ (2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m) * weylConst m) * M ^ (2 ^ (m + 1)) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hwc)
        _ ≤ (2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m) * weylConst m) * (M ^ (2 ^ (m + 2) - (m + 3)) * M ^ (m + 2)) :=
            Nat.mul_le_mul_left _ hMp
        _ = 2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m) * weylConst m * M ^ (2 ^ (m + 2) - (m + 3)) * M ^ (m + 2) := by grind
    have ht1_q : QRat.ofNat (2 ^ (2 ^ m - 1)) * qPow (QRat.ofNat (8 * M * M)) (2 ^ m) ≤
        QRat.ofNat C_half * W := by
      have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (2 ^ (2 ^ m - 1)))) (qPow_ofNat_eqv (8 * M * M) (2 ^ m))
      have h2 : QRat.ofNat (2 ^ (2 ^ m - 1)) * QRat.ofNat ((8 * M * M) ^ (2 ^ m)) ≤
          QRat.ofNat C_half * QRat.ofNat (M ^ (m + 2)) := by
        unfold QRat.ofNat
        change (((2 ^ (2 ^ m - 1) : Nat) : Int) * (((8 * M * M) ^ (2 ^ m) : Nat) : Int)) * ((1 * 1 : Nat) : Int) ≤
          ((C_half : Int) * ((M ^ (m + 2) : Nat) : Int)) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]
        have h' : ((2 ^ (2 ^ m - 1) * (8 * M * M) ^ (2 ^ m) : Nat) : Int) ≤ ((C_half * M ^ (m + 2) : Nat) : Int) := by
          exact_mod_cast ht1_nat
        simp only [Int.natCast_mul] at h'; grind
      have h3 : QRat.ofNat (M ^ (m + 2)) ≤ W :=
        QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (weylDiffSum_nonneg R.ω P (m + 1) L f))
      exact QRat.le_of_eqv_left h1 (QRat.le_trans h2 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg C_half) h3))
    -- Bound Term 2: 2^(2^m - 1) * ((8*M) * S1)^(2^m) ≤ C_half * W!
    have ht2_q : QRat.ofNat (2 ^ (2 ^ m - 1)) * qPow (QRat.ofNat (8 * M) * S1) (2 ^ m) ≤
        QRat.ofNat C_half * W := by
      have hm1 := qPow_mul_eqv (QRat.ofNat (8 * M)) S1 (2 ^ m)
      have hm2 := qPow_ofNat_eqv (8 * M) (2 ^ m)
      have hS1_chain : qPow S1 (2 ^ m) ≤
          QRat.ofNat ((L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2)))) * W := by
        have hs1 := QRat.le_trans hS1_pow
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hS1_sum_le)
        have hre : QRat.ofNat ((L - 1) ^ (2 ^ m - 1)) * (QRat.ofNat (weylConst m * M ^ (2 ^ (m + 1) - (m + 2))) * W) ≈q
            QRat.ofNat ((L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2)))) * W := by
          unfold QRat.eqv QRat.ofNat
          let A := (L - 1) ^ (2 ^ m - 1); let B := weylConst m * M ^ (2 ^ (m + 1) - (m + 2))
          change ((A : Int) * ((B : Int) * W.num)) * ((1 * W.den : Nat) : Int) =
            (((A * B : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv_right hs1 hre
      have hcoef_nat : 2 ^ (2 ^ m - 1) * (8 * M) ^ (2 ^ m) *
          ((L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2)))) ≤ C_half := by
        rw [Nat.mul_pow 8 M (2 ^ m)]
        have hLm : (L - 1) ^ (2 ^ m - 1) ≤ M ^ (2 ^ m - 1) := Nat.pow_le_pow_left (by omega) _
        have hMp : M ^ (2 ^ m) * M ^ (2 ^ m - 1) * M ^ (2 ^ (m + 1) - (m + 2)) =
            M ^ (2 ^ (m + 2) - (m + 3)) := by
          rw [← Nat.pow_add, ← Nat.pow_add, hexp_add]
        dsimp only [C_half]
        calc 2 ^ (2 ^ m - 1) * (8 ^ (2 ^ m) * M ^ (2 ^ m)) *
              ((L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2))))
            ≤ 2 ^ (2 ^ m - 1) * (8 ^ (2 ^ m) * M ^ (2 ^ m)) *
              (M ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2)))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hLm)
          _ = 2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m) * weylConst m *
              (M ^ (2 ^ m) * M ^ (2 ^ m - 1) * M ^ (2 ^ (m + 1) - (m + 2))) := by grind
          _ = 2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m) * weylConst m * M ^ (2 ^ (m + 2) - (m + 3)) := by rw [hMp]
      have hstep1' := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 ^ (2 ^ m - 1)))
        (QRat.le_of_eqv_left (QRat.eqv_trans hm1 (QRat.eqv_mul_congr hm2 (QRat.eqv_refl _)))
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg ((8 * M) ^ (2 ^ m))) hS1_chain))
      have hre2 : QRat.ofNat (2 ^ (2 ^ m - 1)) * (QRat.ofNat ((8 * M) ^ (2 ^ m)) *
            (QRat.ofNat ((L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2)))) * W)) ≈q
          QRat.ofNat (2 ^ (2 ^ m - 1) * (8 * M) ^ (2 ^ m) *
            ((L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2))))) * W := by
        unfold QRat.eqv QRat.ofNat
        let A := 2 ^ (2 ^ m - 1); let B := (8 * M) ^ (2 ^ m)
        let C := (L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2)))
        change ((A : Int) * ((B : Int) * ((C : Int) * W.num))) * ((1 * W.den : Nat) : Int) =
          (((A * B * C : Nat) : Int) * W.num) * ((1 * (1 * (1 * W.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hcoef_q : QRat.ofNat (2 ^ (2 ^ m - 1) * (8 * M) ^ (2 ^ m) *
            ((L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2))))) ≤ QRat.ofNat C_half := by
        change ((_ : Nat) : Int) * 1 ≤ (C_half : Int) * 1
        have hci : ((2 ^ (2 ^ m - 1) * (8 * M) ^ (2 ^ m) *
            ((L - 1) ^ (2 ^ m - 1) * (weylConst m * M ^ (2 ^ (m + 1) - (m + 2)))) : Nat) : Int) ≤ (C_half : Int) := by
          exact_mod_cast hcoef_nat
        omega
      exact QRat.le_trans (QRat.le_of_eqv_right hstep1' hre2)
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hW_nn hcoef_q) (QRat.mul_comm_eqv _ _)))
    have hsum_final : QRat.ofNat C_half * W + QRat.ofNat C_half * W ≈q
        QRat.ofNat (weylConst (m + 1) * M ^ (2 ^ (m + 2) - (m + 3))) * W := by
      have h2C : 2 * C_half = weylConst (m + 1) * M ^ (2 ^ (m + 2) - (m + 3)) := by
        dsimp only [C_half]
        change 2 * (2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m) * weylConst m * M ^ (2 ^ (m + 2) - (m + 3))) =
          (16 ^ (2 ^ m) * weylConst m) * M ^ (2 ^ (m + 2) - (m + 3))
        calc 2 * (2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m) * weylConst m * M ^ (2 ^ (m + 2) - (m + 3)))
            = (2 * (2 ^ (2 ^ m - 1) * 8 ^ (2 ^ m))) * weylConst m * M ^ (2 ^ (m + 2) - (m + 3)) := by grind
          _ = (16 ^ (2 ^ m) * weylConst m) * M ^ (2 ^ (m + 2) - (m + 3)) := by rw [hcoeff_half]
      rw [← h2C]
      unfold QRat.eqv QRat.ofNat
      change (((C_half : Int) * W.num) * ((1 * W.den : Nat) : Int) +
              ((C_half : Int) * W.num) * ((1 * W.den : Nat) : Int)) * ((1 * W.den : Nat) : Int) =
             (((2 * C_half : Nat) : Int) * W.num) * (((1 * W.den) * (1 * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hdist_final := QRat.mul_add_eqv (QRat.ofNat (2 ^ (2 ^ m - 1)))
      (qPow (QRat.ofNat (8 * M * M)) (2 ^ m)) (qPow (QRat.ofNat (8 * M) * S1) (2 ^ m))
    exact QRat.le_of_eqv_left hpow_eq
      (QRat.le_trans (QRat.le_of_eqv_right hp_add hdist_final)
        (QRat.le_of_eqv_right (QRat.add_le_add ht1_q ht2_q) hsum_final))

/-! ### Section 2: Linear-Phase Weyl Sums, Circular-Distance Lifting, & Modular Counting -/

/-- Trivial upper bound `(weylSum ω P L f).normSq ≤ L^2` for any unit `ω` and any `f`. -/
theorem weylSum_normSq_le_sq {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) (P L : Nat) (f : Nat → Nat) :
    (weylSum ω P L f).normSq ≤ QRat.ofNat (L * L) := by
  unfold weylSum
  have h1 := normSq_gSum_le_rSum (List.range L) (fun d => χ ω P (f d))
  rw [List.length_range] at h1
  have h2 : rSum (List.range L) (fun d => (χ ω P (f d)).normSq) ≈q QRat.ofNat L := by
    have ha := rSum_eqv_congr (List.range L) (fun d _ => χ_normSq hunit P (f d))
    have hb := rSum_const (List.range L) QRat.one
    rw [List.length_range] at hb
    exact QRat.eqv_trans ha (QRat.eqv_trans hb (QRat.mul_one_eqv _))
  have h3 : QRat.ofNat L * QRat.ofNat L ≈q QRat.ofNat (L * L) := by
    unfold QRat.eqv QRat.ofNat
    change ((L : Int) * (L : Int)) * 1 = ((L * L : Nat) : Int) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right h1 (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h2) h3)

/-- Monotonicity of every iterated forward difference of `fun t => r * (q * t + j) ^ k`. -/
theorem affine_pow_fwdDiffList_mono (r q j k : Nat) (hs : List Nat) :
    ∀ x y, x ≤ y → fwdDiffList (fun t => r * (q * t + j) ^ k) hs x ≤
      fwdDiffList (fun t => r * (q * t + j) ^ k) hs y := by
  intro x y hxy
  let p := scalePoly r (affinePowPoly q j k)
  have hfun : evalPoly p = fun t => r * (q * t + j) ^ k := by
    funext t; dsimp only [p]; rw [evalPoly_scale, evalPoly_affinePowPoly]
  rw [← hfun, ← evalPoly_diffPolyList hs p x, ← evalPoly_diffPolyList hs p y]
  exact evalPoly_mono (diffPolyList hs p) x y hxy

/-- Sharp linear-phase Weyl sum bound with constant offset `C`:
    For `P ≥ 128`, `E ≥ P * P`, `L ≤ P`, `s % P ≠ 0`:
    `(circDist P s)^2 * (weylSum R.ω P L (fun x => C + s * x)).normSq ≤ 2048 * P^2`. -/
theorem weylSum_linear_sharp {P E : Nat} (hP : 128 ≤ P) (hE : P * P ≤ E) (R : RatRootOfUnity P E)
    {C s L : Nat} (hLP : L ≤ P) (hs_ne : s % P ≠ 0) :
    QRat.ofNat (circDist P s * circDist P s) *
      (weylSum R.ω P L (fun x => C + s * x)).normSq ≤ QRat.ofNat (2048 * P * P) := by
  let S_orig := weylSum R.ω P L (fun x => C + s * x)
  let S_lin := gSum (List.range L) (fun x => χ R.ω P ((s % P) * x))
  let S_err := gSum (List.range L) (fun x => χ R.ω P (C + s * x) - χ R.ω P C * χ R.ω P (s * x))
  have hmod_lin : gSum (List.range L) (fun x => χ R.ω P (s * x)) = S_lin := by
    unfold S_lin; congr 1; funext x
    unfold χ; congr 1; rw [Nat.mul_mod s x, Nat.mul_mod (s % P) x, Nat.mod_mod]
  have hsplit : S_orig ≈g χ R.ω P C * S_lin + S_err := by
    have h1 : S_orig - χ R.ω P C * S_lin ≈g S_err := by
      have hm := gSum_mul_left (List.range L) (χ R.ω P C) (fun x => χ R.ω P (s * x))
      rw [hmod_lin] at hm
      exact GaussRat.eqv_trans (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) (GaussRat.eqv_symm hm))
        (GaussRat.eqv_symm (gSum_sub (List.range L) _ _))
    have h2 : S_orig ≈g χ R.ω P C * S_lin + (S_orig - χ R.ω P C * S_lin) := by
      have qid : ∀ a b : QRat, a ≈q b + (a - b) := by
        intro a b; unfold QRat.eqv
        change a.num * ((b.den * (a.den * b.den) : Nat) : Int) =
          (b.num * ((a.den * b.den : Nat) : Int) + (a.num * (b.den : Int) - b.num * (a.den : Int)) * (b.den : Int)) * (a.den : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨qid _ _, qid _ _⟩
    exact GaussRat.eqv_trans h2 (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) h1)
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) (normSq_add_le_two (χ R.ω P C * S_lin) S_err)
  have hlin_ns : (χ R.ω P C * S_lin).normSq ≈q S_lin.normSq :=
    QRat.eqv_trans (normSq_mul _ _) (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P C) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
  -- Main term bound from geom_sum_χ_partial_sharp:
  have hr1 : 1 ≤ s % P := by omega
  have hrP : s % P < P := Nat.mod_lt s (by omega)
  have hpart := geom_sum_χ_partial_sharp hP hE R hr1 hrP hLP
  have hcd_eq : circDist P s = min (s % P) (P - s % P) := rfl
  rw [← hcd_eq] at hpart
  -- Error term bound: |S_err|² ≤ L² * |ω^P - 1|² ≤ P² / E² ≤ 1 / P² ≤ 1!
  have herr_le : S_err.normSq ≤ QRat.one := by
    have hcs := normSq_gSum_le_rSum (List.range L) (fun x => χ R.ω P (C + s * x) - χ R.ω P C * χ R.ω P (s * x))
    rw [List.length_range] at hcs
    have hterm := rSum_le_of_le_const (List.range L)
      (fun x _ => χ_add_approx R.unit P (by omega) C (s * x))
    rw [List.length_range] at hterm
    have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L) hterm)
    have hre : QRat.ofNat L * (QRat.ofNat L * (R.ω.pow P - GaussRat.one).normSq) ≈q
        QRat.ofNat (L * L) * (R.ω.pow P - GaussRat.one).normSq := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change ((L : Int) * ((L : Int) * W.num)) * ((1 * W.den : Nat) : Int) =
        (((L * L : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hL2E2 : QRat.ofNat (L * L) ≤ QRat.ofNat (E * E) := by
      change ((L * L : Nat) : Int) * 1 ≤ ((E * E : Nat) : Int) * 1
      have hLE : L ≤ E := Nat.le_trans hLP (Nat.le_trans (Nat.le_mul_of_pos_right P (by omega)) hE)
      have := Nat.mul_le_mul hLE hLE; omega
    exact QRat.le_trans (QRat.le_of_eqv_right h1 hre) (QRat.le_trans
      (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hL2E2) (QRat.mul_comm_eqv _ _)))
      R.pow_P_close)
  -- Combine!
  let cd2 := circDist P s * circDist P s
  have hcd_le_P2 : cd2 ≤ P * P := by
    have h1 := circDist_le_half (by omega : 1 ≤ P) s
    exact Nat.mul_le_mul (by omega) (by omega)
  have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg cd2) htri
  have hdist : QRat.ofNat cd2 * (QRat.ofInt 2 * (χ R.ω P C * S_lin).normSq + QRat.ofInt 2 * S_err.normSq) ≈q
      QRat.ofInt 2 * (QRat.ofNat cd2 * S_lin.normSq) + QRat.ofInt 2 * (QRat.ofNat cd2 * S_err.normSq) := by
    have s1 := QRat.mul_add_eqv (QRat.ofNat cd2) (QRat.ofInt 2 * (χ R.ω P C * S_lin).normSq) (QRat.ofInt 2 * S_err.normSq)
    have s2 : ∀ A : QRat, QRat.ofNat cd2 * (QRat.ofInt 2 * A) ≈q QRat.ofInt 2 * (QRat.ofNat cd2 * A) := by
      intro A; unfold QRat.eqv QRat.ofNat QRat.ofInt
      change ((cd2 : Int) * (2 * A.num)) * ((1 * (1 * A.den) : Nat) : Int) =
        (2 * ((cd2 : Int) * A.num)) * ((1 * (1 * A.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans s1 (QRat.eqv_add_congr
      (QRat.eqv_trans (s2 _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hlin_ns)))
      (s2 _))
  have herr2 : QRat.ofNat cd2 * S_err.normSq ≤ QRat.ofNat (P * P) := by
    have h1 := QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg cd2) herr_le) (QRat.mul_one_eqv _)
    have h2 : QRat.ofNat cd2 ≤ QRat.ofNat (P * P) := by
      change (cd2 : Int) * 1 ≤ ((P * P : Nat) : Int) * 1; omega
    exact QRat.le_trans h1 h2
  have hcomb := QRat.add_le_add
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hpart)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) herr2)
  have hfin : QRat.ofInt 2 * QRat.ofNat (512 * P * P) + QRat.ofInt 2 * QRat.ofNat (P * P) ≤
      QRat.ofNat (2048 * P * P) := by
    change ((2 * ((512 * P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int) +
      (2 * ((P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 ≤
      ((2048 * P * P : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_trans (QRat.le_of_eqv_right hmul hdist) (QRat.le_trans hcomb hfin)

/-- **5-Line Circular-Distance Lifting Lemma (`circDist_approx_lower`)**:
    Suppose `1 ≤ q`, `1 ≤ P`, `|q * r - a * P| = Δ`, and `2 * Δ * m ≤ P`.
    If `circDist q (a * m) ≥ 1`, then
    `2 * q * circDist P (r * m) ≥ circDist q (a * m) * P` (and in particular `(r * m) % P ≠ 0`)! -/
theorem circDist_approx_lower {P q a r m : Nat} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (hΔ : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * m ≤ P)
    (hb : 1 ≤ circDist q (a * m)) :
    circDist q (a * m) * P ≤ 2 * q * circDist P (r * m) ∧ (r * m) % P ≠ 0 := by
  let Δ := if a * P ≤ q * r then q * r - a * P else a * P - q * r
  let b := circDist q (a * m)
  let c := circDist P (r * m)
  -- Express in Int: |q * (r * m) - (a * m) * P| = Δ * m!
  have hqr_i : Int.natAbs ((q : Int) * ((r * m : Nat) : Int) - ((a * m : Nat) : Int) * (P : Int)) = Δ * m := by
    have h1 : Int.natAbs ((q : Int) * (r : Int) - (a : Int) * (P : Int)) = Δ := by
      dsimp only [Δ]; split
      · rename_i hle
        have hli : (a : Int) * (P : Int) ≤ (q : Int) * (r : Int) := by exact_mod_cast hle
        have hsub : (q : Int) * (r : Int) - (a : Int) * (P : Int) = ((q * r - a * P : Nat) : Int) := by omega
        rw [hsub]; exact Int.natAbs_natCast _
      · rename_i hgt
        have hli : (q : Int) * (r : Int) ≤ (a : Int) * (P : Int) := by
          have : q * r ≤ a * P := by omega
          exact_mod_cast this
        have hsub : (q : Int) * (r : Int) - (a : Int) * (P : Int) = -(((a * P - q * r : Nat) : Int)) := by omega
        rw [hsub, Int.natAbs_neg]; exact Int.natAbs_natCast _
    have hfac : (q : Int) * ((r * m : Nat) : Int) - ((a * m : Nat) : Int) * (P : Int) =
        ((q : Int) * (r : Int) - (a : Int) * (P : Int)) * (m : Int) := by
      simp only [Int.natCast_mul]; grind
    rw [hfac, Int.natAbs_mul, h1, Int.natAbs_natCast]
  -- Write r * m = K * P + s with |s| = c, and a * m = L * q + t with |t| = b ≤ q / 2!
  have hex_s : ∃ (K s : Int), ((r * m : Nat) : Int) = K * (P : Int) + s ∧ Int.natAbs s = c := by
    let rem := (r * m) % P
    let quot := (r * m) / P
    have hdiv : P * quot + rem = r * m := Nat.div_add_mod (r * m) P
    have hrem_lt : rem < P := Nat.mod_lt _ (by omega)
    by_cases h2 : rem ≤ P - rem
    · refine ⟨(quot : Int), (rem : Int), ?_, ?_⟩
      · have : ((r * m : Nat) : Int) = (quot : Int) * (P : Int) + (rem : Int) := by
          have := congrArg (fun x : Nat => (x : Int)) hdiv
          simp only [Int.natCast_add, Int.natCast_mul] at this; grind
        exact this
      · rw [Int.natAbs_natCast]; dsimp only [c, circDist]; omega
    · refine ⟨(quot + 1 : Int), -((P - rem : Nat) : Int), ?_, ?_⟩
      · have := congrArg (fun x : Nat => (x : Int)) hdiv
        simp only [Int.natCast_add, Int.natCast_mul] at this
        have hsub : ((P - rem : Nat) : Int) = (P : Int) - (rem : Int) := by omega
        rw [hsub]; grind
      · rw [Int.natAbs_neg, Int.natAbs_natCast]; dsimp only [c, circDist]; omega
  have hex_t : ∃ (L t : Int), ((a * m : Nat) : Int) = L * (q : Int) + t ∧ Int.natAbs t = b := by
    let rem := (a * m) % q
    let quot := (a * m) / q
    have hdiv : q * quot + rem = a * m := Nat.div_add_mod (a * m) q
    have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
    by_cases h2 : rem ≤ q - rem
    · refine ⟨(quot : Int), (rem : Int), ?_, ?_⟩
      · have := congrArg (fun x : Nat => (x : Int)) hdiv
        simp only [Int.natCast_add, Int.natCast_mul] at this; grind
      · rw [Int.natAbs_natCast]; dsimp only [b, circDist]; omega
    · refine ⟨(quot + 1 : Int), -((q - rem : Nat) : Int), ?_, ?_⟩
      · have := congrArg (fun x : Nat => (x : Int)) hdiv
        simp only [Int.natCast_add, Int.natCast_mul] at this
        have hsub : ((q - rem : Nat) : Int) = (q : Int) - (rem : Int) := by omega
        rw [hsub]; grind
      · rw [Int.natAbs_neg, Int.natAbs_natCast]; dsimp only [b, circDist]; omega
  rcases hex_s with ⟨K, s, hs_eq, hs_abs⟩
  rcases hex_t with ⟨L, t, ht_eq, ht_abs⟩
  -- Substitute into q*(r*m) - (a*m)*P = q*s + (K - L)*q*P - t*P = q*s - (t - (K - L)*q)*P!
  let M_int : Int := t - (K - L) * (q : Int)
  have hM_ge : b ≤ Int.natAbs M_int := by
    have hb_half : 2 * b ≤ q := circDist_le_half hq (a * m)
    by_cases hKL : K - L = 0
    · dsimp only [M_int]; rw [hKL, Int.zero_mul, Int.sub_zero, ht_abs]; exact Nat.le_refl _
    · have h1 : 1 ≤ Int.natAbs (K - L) := by
        cases hna : Int.natAbs (K - L) with
        | zero => exact absurd (Int.natAbs_eq_zero.mp hna) hKL
        | succ _ => omega
      have hprod : q ≤ Int.natAbs ((K - L) * (q : Int)) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have := Nat.mul_le_mul_right q h1; simpa using this
      -- |t - (K-L)*q| ≥ |(K-L)*q| - |t| ≥ q - b ≥ b!
      have htri : Int.natAbs ((K - L) * (q : Int)) ≤ Int.natAbs M_int + Int.natAbs t := by
        have heq : (K - L) * (q : Int) = t - M_int := by dsimp only [M_int]; grind
        rw [heq]
        have := Int.natAbs_sub_le t M_int
        omega
      omega
  have hdiff_eq : (q : Int) * s - M_int * (P : Int) = (q : Int) * ((r * m : Nat) : Int) - ((a * m : Nat) : Int) * (P : Int) := by
    rw [hs_eq, ht_eq]; dsimp only [M_int]; grind
  have hMP_le : Int.natAbs M_int * P ≤ q * c + Δ * m := by
    have heq : M_int * (P : Int) = (q : Int) * s - ((q : Int) * ((r * m : Nat) : Int) - ((a * m : Nat) : Int) * (P : Int)) := by
      rw [← hdiff_eq]; grind
    have htri := Int.natAbs_sub_le ((q : Int) * s) ((q : Int) * ((r * m : Nat) : Int) - ((a * m : Nat) : Int) * (P : Int))
    rw [← heq, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, hs_abs, hqr_i] at htri
    exact htri
  have hbP_le : b * P ≤ q * c + Δ * m :=
    Nat.le_trans (Nat.mul_le_mul_right P hM_ge) hMP_le
  have h2Δm : 2 * (Δ * m) ≤ P := by dsimp only [Δ]; grind
  have h2bP : b * P ≤ 2 * q * c := by
    have h1 : P ≤ b * P := by have := Nat.mul_le_mul_right P hb; simpa using this
    grind
  refine ⟨h2bP, ?_⟩
  intro hmod0
  have hc0 : c = 0 := (circDist_eq_zero_iff hP (r * m)).mpr hmod0
  rw [hc0, Nat.mul_zero] at h2bP
  have hpos : 0 < b * P := Nat.mul_pos (by omega) (by omega)
  omega

/-- Exact-`Nat` circular-distance lifting for multiples of `q * r`:
    If `|q * r - a * P| = Δ` and `2 * Δ * B ≤ P`, then `circDist P (q * r * B) = Δ * B`! -/
theorem circDist_qr_exact {P q a r B : Nat} (hP : 1 ≤ P)
    (hΔ : 2 * ((if a * P ≤ q * r then q * r - a * P else a * P - q * r) * B) ≤ P) :
    circDist P (q * r * B) = (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * B := by
  let Δ := if a * P ≤ q * r then q * r - a * P else a * P - q * r
  have hltP : Δ * B < P := by dsimp only [Δ] at hΔ ⊢; omega
  by_cases hle : a * P ≤ q * r
  · have hΔ_eq : Δ = q * r - a * P := by dsimp only [Δ]; simp [hle]
    have heq : q * r * B = Δ * B + (a * B) * P := by
      rw [hΔ_eq, Nat.sub_mul]; have h1 : a * P * B ≤ q * r * B := Nat.mul_le_mul_right B hle
      have h2 : a * P * B = a * B * P := by grind
      omega
    unfold circDist
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltP]
    dsimp only [Δ] at hΔ ⊢; omega
  · have hΔ_eq : Δ = a * P - q * r := by dsimp only [Δ]; simp [hle]
    have hsum : q * r * B + Δ * B = (a * B) * P := by
      rw [hΔ_eq, Nat.sub_mul]; have h1 : q * r * B ≤ a * P * B := Nat.mul_le_mul_right B (by omega)
      have h2 : a * P * B = a * B * P := by grind
      omega
    by_cases h0 : Δ * B = 0
    · rw [h0, Nat.add_zero] at hsum
      unfold circDist; rw [hsum, Nat.mul_mod_left, h0]; simp
    · have hmod : (q * r * B) % P = P - Δ * B := by
        have h1 : ((q * r * B) % P + Δ * B) % P = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.mul_mod_left]
        have hlt1 : (q * r * B) % P < P := Nat.mod_lt _ (by omega)
        by_cases hs : (q * r * B) % P + Δ * B < P
        · rw [Nat.mod_eq_of_lt hs] at h1; omega
        · have hsub : ((q * r * B) % P + Δ * B) % P = (q * r * B) % P + Δ * B - P := by
            have : (q * r * B) % P + Δ * B = ((q * r * B) % P + Δ * B - P) + P := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega
      unfold circDist; rw [hmod]
      have hsub2 : P - (P - Δ * B) = Δ * B := by omega
      rw [hsub2]; dsimp only [Δ] at hΔ ⊢; omega

/-- Helper: counting elements `x ∈ [0, N)` with `(c * x) % q = v` when `gcd(c, q) = 1`:
    at most `N / q + 1`! -/
theorem count_coprime_mod_eq {N q c v : Nat} (hq : 1 ≤ q) (hcop : Nat.gcd c q = 1) :
    ((List.range N).filter (fun x => (c * x) % q == v)).length ≤ N / q + 1 := by
  -- Every block of length q has AT MOST ONE solution (by uniqueness mod q since gcd(c, q) = 1)!
  have huniq : ∀ x y, x % q = y % q ∨ (c * x) % q ≠ (c * y) % q := by
    have hle_case : ∀ x y, (c * x) % q = (c * y) % q → x % q ≤ y % q → x % q = y % q := by
      intro x y hxy hle
      have hd : q ∣ c * (y % q - x % q) := by
        have h1 : (c * (y % q)) % q = (c * (x % q)) % q := by
          rw [Nat.mul_mod c (y % q), Nat.mod_mod, ← Nat.mul_mod,
              Nat.mul_mod c (x % q), Nat.mod_mod, ← Nat.mul_mod, hxy]
        have h2 : c * (y % q) = c * (y % q - x % q) + c * (x % q) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have h3 : ((c * (y % q - x % q)) % q + (c * (x % q)) % q) % q = (c * (x % q)) % q := by
          rw [← Nat.add_mod, ← h2, h1]
        have ha : (c * (y % q - x % q)) % q < q := Nat.mod_lt _ (by omega)
        have hb : (c * (x % q)) % q < q := Nat.mod_lt _ (by omega)
        have h0 : (c * (y % q - x % q)) % q = 0 := by
          by_cases hs : (c * (y % q - x % q)) % q + (c * (x % q)) % q < q
          · rw [Nat.mod_eq_of_lt hs] at h3; omega
          · have hsub : ((c * (y % q - x % q)) % q + (c * (x % q)) % q) % q =
                (c * (y % q - x % q)) % q + (c * (x % q)) % q - q := by
              have : (c * (y % q - x % q)) % q + (c * (x % q)) % q =
                  ((c * (y % q - x % q)) % q + (c * (x % q)) % q - q) + q := by omega
              conv => lhs; rw [this]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h3; omega
        exact Nat.dvd_of_mod_eq_zero h0
      have hcop_sym : Nat.Coprime q c := Nat.Coprime.symm hcop
      have hq_sub : q ∣ y % q - x % q := Nat.Coprime.dvd_of_dvd_mul_left hcop_sym hd
      have hlt : y % q - x % q < q := by have := Nat.mod_lt y (by omega : 0 < q); omega
      cases hq_sub with
      | intro k hk =>
        cases k with
        | zero => simp at hk; omega
        | succ _ => rw [Nat.mul_succ] at hk; omega
    intro x y
    by_cases hxy : (c * x) % q = (c * y) % q
    · left
      cases Nat.le_total (x % q) (y % q) with
      | inl hle => exact hle_case x y hxy hle
      | inr hge => exact (hle_case y x hxy.symm hge).symm
    · exact Or.inr hxy
  -- Map each element x in the filtered list to its quotient x / q ∈ List.range (N / q + 1); this map is injective!
  let F := (List.range N).filter (fun x => (c * x) % q == v)
  have hinj : ∀ x ∈ F, ∀ y ∈ F, x / q = y / q → x = y := by
    intro x hx y hy hdiv
    dsimp only [F] at hx hy
    rw [List.mem_filter, beq_iff_eq] at hx hy
    have hmod : x % q = y % q := by
      rcases huniq x y with hm | hne
      · exact hm
      · exfalso; exact hne (hx.2.trans hy.2.symm)
    have h1 := Nat.div_add_mod x q
    have h2 := Nat.div_add_mod y q
    rw [hdiv, hmod] at h1; omega
  have hnd_F : F.Nodup := nodup_filter _ List.nodup_range
  have hnd_map : (F.map (· / q)).Nodup := by
    have hgen : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x / q = y / q → x = y) → (l.map (· / q)).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd hi
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun x hx y hy h => hi x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
        intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hye⟩
        have := hi y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hye
        exact hnd.1 (this ▸ hy)
    exact hgen F hnd_F hinj
  have hsub : ∀ u ∈ F.map (· / q), u ∈ List.range (N / q + 1) := by
    intro u hu; rw [List.mem_map] at hu; rcases hu with ⟨x, hx, rfl⟩
    dsimp only [F] at hx; rw [List.mem_filter, List.mem_range] at hx
    rw [List.mem_range]; have := Nat.div_le_div_right (c := q) (Nat.le_of_lt hx.1); omega
  have hlen := nodup_sub_length_le (F.map (· / q)) (List.range (N / q + 1)) hnd_map hsub
  rw [List.length_map, List.length_range] at hlen; exact hlen

/-- Counting elements `n ∈ [1, N]` (`i ∈ List.range N` representing `n = i + 1`) with `circDist q (c * (i+1)) = j`
    when `gcd(c, q) = 1`: at most `2 * (N / q + 1)` for `j ≥ 1`, and at most `N / q` for `j = 0`! -/
theorem count_coprime_circDist_eq {N q c j : Nat} (hq : 1 ≤ q) (hcop : Nat.gcd c q = 1) (_hj : 1 ≤ j) :
    ((List.range N).filter (fun i => circDist q (c * (i + 1)) == j)).length ≤ 2 * (N / q + 1) := by
  let F := (List.range N).filter (fun i => circDist q (c * (i + 1)) == j)
  have hshift_bd2 : ∀ v, ((List.range N).filter (fun i => (c * (i + 1)) % q == v)).length ≤ N / q + 1 := by
    intro v
    by_cases hv : v < q
    · have h1 := count_coprime_mod_eq (N := N) (q := q) (c := c) (v := (v + q - c % q) % q) hq hcop
      have hsub2 : ∀ i ∈ (List.range N).filter (fun i => (c * (i + 1)) % q == v),
          i ∈ (List.range N).filter (fun i => (c * i) % q == (v + q - c % q) % q) := by
        intro i hi; rw [List.mem_filter, beq_iff_eq] at hi ⊢
        refine ⟨hi.1, ?_⟩
        have h1' : ((c * i) % q + c % q) % q = v := by
          rw [← Nat.add_mod, show c * i + c = c * (i + 1) by rw [Nat.mul_add, Nat.mul_one]]; exact hi.2
        have ha : (c * i) % q < q := Nat.mod_lt _ (by omega)
        have hb : c % q < q := Nat.mod_lt _ (by omega)
        by_cases hs : (c * i) % q + c % q < q
        · rw [Nat.mod_eq_of_lt hs] at h1'
          have : v + q - c % q = (c * i) % q + q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        · have hsub : ((c * i) % q + c % q) % q = (c * i) % q + c % q - q := by
            have : (c * i) % q + c % q = ((c * i) % q + c % q - q) + q := by omega
            conv => lhs; rw [this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1'
          have : v + q - c % q = (c * i) % q := by omega
          rw [this, Nat.mod_eq_of_lt ha]
      exact Nat.le_trans (nodup_sub_length_le _ _ (nodup_filter _ List.nodup_range) hsub2) h1
    · have hemp : ((List.range N).filter (fun i => (c * (i + 1)) % q == v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro i _
        simp only [beq_iff_eq]; have := Nat.mod_lt (c * (i + 1)) (by omega : 0 < q); omega
      rw [hemp]; simp
  let A' := (List.range N).filter (fun i => (c * (i + 1)) % q == j)
  let B' := (List.range N).filter (fun i => (c * (i + 1)) % q == q - j)
  have hsub' : ∀ i ∈ F, i ∈ A' ++ B' := by
    intro i hi; dsimp only [F] at hi; rw [List.mem_filter, beq_iff_eq] at hi
    rw [List.mem_append]; dsimp only [A', B']
    have hcd : min ((c * (i + 1)) % q) (q - (c * (i + 1)) % q) = j := hi.2
    have hlt : (c * (i + 1)) % q < q := Nat.mod_lt _ (by omega)
    by_cases h1 : (c * (i + 1)) % q = j
    · left; rw [List.mem_filter, beq_iff_eq]; exact ⟨hi.1, h1⟩
    · right; rw [List.mem_filter, beq_iff_eq]; exact ⟨hi.1, by omega⟩
  have hlen' := nodup_sub_length_le F (A' ++ B') (nodup_filter _ List.nodup_range) hsub'
  rw [List.length_append] at hlen'
  dsimp only [F, A', B'] at hlen'
  have hA := hshift_bd2 j
  have hB := hshift_bd2 (q - j)
  omega

/-- Pure-`Nat` tuple product multiplicity: the number of `m`-tuples `(h_1, ..., h_m) ∈ [1, M)^m`
    with `h_1 * ... * h_m = n` is at most `(divisorCount n) ^ (m - 1)` for all `m ≥ 1, n ≥ 1`! -/
def countProdEq (M : Nat) : Nat → Nat → Nat
  | 0, n => if n = 1 then 1 else 0
  | m + 1, n =>
    ((List.range (M - 1)).map (fun h =>
      if n % (h + 1) == 0 then countProdEq M m (n / (h + 1)) else 0)).foldl (· + ·) 0

theorem countProdEq_le_divisorPow (M : Nat) : ∀ m n, 1 ≤ m → 1 ≤ n →
    countProdEq M m n ≤ (divisorCount n) ^ (m - 1) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ j ih =>
    intro n _ hn
    cases j with
    | zero =>
      simp only [Nat.sub_self, Nat.pow_zero]
      unfold countProdEq
      -- At most ONE h in range (M-1) has h + 1 = n!
      have hterm : ∀ h ∈ List.range (M - 1),
          (if n % (h + 1) == 0 then (if n / (h + 1) = 1 then 1 else 0) else 0) =
          (if h + 1 = n then 1 else 0) := by
        intro h _
        by_cases heq : h + 1 = n
        · rw [heq, Nat.mod_self, Nat.div_self (by omega)]; simp
        · simp only [heq, ite_false]
          by_cases hmod : n % (h + 1) = 0
          · simp only [beq_iff_eq, hmod, ite_true]
            have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
            have hne1 : n / (h + 1) ≠ 1 := by intro h1; rw [h1, Nat.mul_one] at hmul; omega
            simp [hne1]
          · simp [beq_iff_eq, hmod]
      have hsum_eq : ∀ l : List Nat, l.Nodup →
          (l.map (fun h => if h + 1 = n then 1 else 0)).foldl (· + ·) 0 ≤ 1 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ihx =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift]
          by_cases hxn : x + 1 = n
          · simp only [hxn, ite_true]
            have hrest0 : (xs.map (fun h => if h + 1 = n then 1 else 0)).foldl (· + ·) 0 = 0 := by
              have hgen : ∀ ys : List Nat, (∀ y ∈ ys, y + 1 ≠ n) →
                  (ys.map (fun h => if h + 1 = n then 1 else 0)).foldl (· + ·) 0 = 0 := by
                intro ys; induction ys with
                | nil => intro _; rfl
                | cons y ys ihy =>
                  intro hne; simp only [List.map_cons, List.foldl_cons, Nat.zero_add,
                    hne y (List.mem_cons_self ..), ite_false]
                  exact ihy (fun z hz => hne z (List.mem_cons_of_mem y hz))
              exact hgen xs (fun y hy hyn => hnd.1 (by rw [show x = y by omega]; exact hy))
            rw [hrest0]; omega
          · simp only [hxn, ite_false, Nat.zero_add]; exact ihx hnd.2
      have hcongr : (List.range (M - 1)).map (fun h => if n % (h + 1) == 0 then countProdEq M 0 (n / (h + 1)) else 0) =
          (List.range (M - 1)).map (fun h => if h + 1 = n then 1 else 0) :=
        List.map_congr_left hterm
      rw [hcongr]; exact hsum_eq _ List.nodup_range
    | succ r =>
      unfold countProdEq
      have hterm : ∀ h ∈ List.range (M - 1),
          (if n % (h + 1) == 0 then countProdEq M (r + 1) (n / (h + 1)) else 0) ≤
          (if n % (h + 1) == 0 then (divisorCount n) ^ r else 0) := by
        intro h _
        by_cases hmod : n % (h + 1) = 0
        · simp only [beq_iff_eq, hmod, ite_true]
          have hdvd : (h + 1) ∣ n := Nat.dvd_of_mod_eq_zero hmod
          have hmul := Nat.mul_div_cancel' hdvd
          have hq_pos : 1 ≤ n / (h + 1) := by
            cases Nat.eq_zero_or_pos (n / (h + 1)) with
            | inl h0 => rw [h0, Nat.mul_zero] at hmul; omega
            | inr hp => exact hp
          have hdiv_le : divisorCount (n / (h + 1)) ≤ divisorCount n := by
            unfold divisorCount
            apply nodup_sub_length_le _ _ (nodup_filter _ List.nodup_range)
            intro x hx; rw [List.mem_filter, List.mem_range, beq_iff_eq] at hx ⊢
            exact ⟨by have := Nat.div_le_self n (h + 1); omega,
                   Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hx.2) ⟨h + 1, by rw [Nat.mul_comm]; exact hmul.symm⟩)⟩
          exact Nat.le_trans (ih (n / (h + 1)) (by omega) hq_pos)
            (Nat.pow_le_pow_left hdiv_le r)
        · simp [beq_iff_eq, hmod]
      have h1 := foldl_add_le_of_le (List.range (M - 1)) _ _ hterm
      -- Sum of (if n % (h+1) == 0 then C else 0) over h < M - 1 is #{divisors < M} * C ≤ divisorCount n * C!
      have hlen_mul : ∀ (l : List Nat) (C : Nat),
          (l.map (fun h => if n % (h + 1) == 0 then C else 0)).foldl (· + ·) 0 =
          (l.filter (fun h => n % (h + 1) == 0)).length * C := by
        intro l C; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.filter_cons]
          rw [foldl_add_shift, ihx]
          cases (n % (x + 1) == 0) <;> simp [Nat.succ_mul] <;> omega
      rw [hlen_mul] at h1
      have hfilt_le : ((List.range (M - 1)).filter (fun h => n % (h + 1) == 0)).length ≤ divisorCount n := by
        unfold divisorCount
        apply nodup_sub_length_le _ _ (nodup_filter _ List.nodup_range)
        intro h hh; rw [List.mem_filter, List.mem_range, beq_iff_eq] at hh ⊢
        have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hh.2)
        exact ⟨by omega, hh.2⟩
      simp only [Nat.add_sub_cancel]
      calc ((List.range (M - 1)).map (fun h => if n % (h + 1) == 0 then countProdEq M (r + 1) (n / (h + 1)) else 0)).foldl (· + ·) 0
          ≤ ((List.range (M - 1)).filter (fun h => n % (h + 1) == 0)).length * (divisorCount n) ^ r := h1
        _ ≤ divisorCount n * (divisorCount n) ^ r := Nat.mul_le_mul_right _ hfilt_le
        _ = (divisorCount n) ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Reindexing any product-dependent `QRat` sum over `m`-tuples `(h_1, ..., h_m) ∈ [1, M)^m`
    by the product `n = h_1 * ... * h_m ∈ [1, M^m]`, bounded by `countProdEq M m n`! -/
def tupleProdSum (M : Nat) (G : Nat → QRat) : Nat → Nat → QRat
  | 0, acc => G acc
  | m + 1, acc => rSum (List.range (M - 1)) (fun h => tupleProdSum M G m (acc * (h + 1)))

theorem tupleProdSum_le_weighted_sum (M : Nat) (G : Nat → QRat) (hG : ∀ n, QRat.zero ≤ G n) :
    ∀ m acc, 1 ≤ acc →
      tupleProdSum M G m acc ≤
        rSum (List.range (M ^ m)) (fun i => QRat.ofNat (countProdEq M m (i + 1)) * G (acc * (i + 1))) := by
  intro m
  induction m with
  | zero =>
    intro acc _
    simp only [tupleProdSum, Nat.pow_zero, List.range_succ, List.range_zero, List.nil_append, rSum,
               Nat.zero_add, Nat.mul_one, countProdEq, ite_true]
    have h1 : QRat.ofNat 1 * G acc + QRat.zero ≈q G acc :=
      QRat.eqv_trans (QRat.add_zero_eqv _) (QRat.one_mul_eqv _)
    exact QRat.le_of_eqv (QRat.eqv_symm h1)
  | succ r ih =>
    intro acc hacc
    unfold tupleProdSum
    -- Apply ih to each h ∈ [0, M-1):
    have h1 : rSum (List.range (M - 1)) (fun h => tupleProdSum M G r (acc * (h + 1))) ≤
        rSum (List.range (M - 1)) (fun h =>
          rSum (List.range (M ^ r)) (fun i =>
            QRat.ofNat (countProdEq M r (i + 1)) * G (acc * (h + 1) * (i + 1)))) :=
      rSum_le_rSum (List.range (M - 1)) fun h _ => ih (acc * (h + 1)) (Nat.mul_pos hacc (by omega))
    -- For each h < M - 1 and i < M^r, (h + 1) * (i + 1) ≤ M * M^r = M^(r+1)!
    -- Rewrite ∑_{i < M^r} c(i+1) * G(acc * ((h+1)*(i+1))) ≤ ∑_{j < M^(r+1)} (if (j+1)%(h+1)==0 then c((j+1)/(h+1)) else 0) * G(acc * (j+1))!
    have hlift : ∀ h ∈ List.range (M - 1),
        rSum (List.range (M ^ r)) (fun i => QRat.ofNat (countProdEq M r (i + 1)) * G (acc * (h + 1) * (i + 1))) ≤
        rSum (List.range (M ^ (r + 1))) (fun j =>
          QRat.ofNat (if (j + 1) % (h + 1) == 0 then countProdEq M r ((j + 1) / (h + 1)) else 0) *
            G (acc * (j + 1))) := by
      intro h hh; rw [List.mem_range] at hh
      -- Embed i ↦ (h + 1) * (i + 1) - 1 injectively into List.range (M^(r+1))!
      let σ : Nat → Nat := fun i => (h + 1) * (i + 1) - 1
      have hσ_mem : ∀ i ∈ List.range (M ^ r), σ i ∈ List.range (M ^ (r + 1)) := by
        intro i hi; rw [List.mem_range] at hi ⊢
        dsimp only [σ]
        have hpos : 1 ≤ (h + 1) * (i + 1) := Nat.mul_pos (by omega) (by omega)
        have hle : (h + 1) * (i + 1) ≤ M * M ^ r := Nat.mul_le_mul (by omega) (by omega)
        have hpow : M ^ (r + 1) = M * M ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hσ_inj : ∀ i1 i2, σ i1 = σ i2 → i1 = i2 := by
        intro i1 i2 heq; dsimp only [σ] at heq
        have hp1 : 1 ≤ (h + 1) * (i1 + 1) := Nat.mul_pos (by omega) (by omega)
        have hp2 : 1 ≤ (h + 1) * (i2 + 1) := Nat.mul_pos (by omega) (by omega)
        have hm : (h + 1) * (i1 + 1) = (h + 1) * (i2 + 1) := by omega
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < h + 1) hm; omega
      have hσ_val : ∀ i,
          QRat.ofNat (countProdEq M r (i + 1)) * G (acc * (h + 1) * (i + 1)) =
          QRat.ofNat (if (σ i + 1) % (h + 1) == 0 then countProdEq M r ((σ i + 1) / (h + 1)) else 0) *
            G (acc * (σ i + 1)) := by
        intro i; dsimp only [σ]
        have hp : 1 ≤ (h + 1) * (i + 1) := Nat.mul_pos (by omega) (by omega)
        rw [show (h + 1) * (i + 1) - 1 + 1 = (h + 1) * (i + 1) by omega,
            Nat.mul_mod_right, beq_self_eq_true,
            Nat.mul_div_cancel_left (i + 1) (by omega : 0 < h + 1), Nat.mul_assoc]; simp
      -- General nonneg sublist rSum inequality!
      have hrSum_sub : ∀ (l1 l2 : List Nat) (F : Nat → QRat),
          l1.Nodup → (∀ x ∈ l1, x ∈ l2) → (∀ y ∈ l2, QRat.zero ≤ F y) →
          rSum l1 F ≤ rSum l2 F := by
        intro l1; induction l1 with
        | nil => intro l2 F _ _ hF; exact rSum_nonneg l2 hF
        | cons x xs ihs =>
          intro l2 F hnd hsub hF
          rw [List.nodup_cons] at hnd
          have hx2 := hsub x (List.mem_cons_self ..)
          have hperm := List.perm_cons_erase hx2
          have hpeq := rSum_perm_eqv hperm F
          have hsub2 : ∀ y ∈ xs, y ∈ l2.erase x := by
            intro y hy
            have hy2 := hsub y (List.mem_cons_of_mem x hy)
            have hne : y ≠ x := fun he => hnd.1 (he ▸ hy)
            rcases List.mem_cons.mp (hperm.subset hy2) with rfl | hr
            · exact absurd rfl hne
            · exact hr
          have hF2 : ∀ y ∈ l2.erase x, QRat.zero ≤ F y := fun y hy => hF y (List.mem_of_mem_erase hy)
          have hrec := ihs (l2.erase x) F hnd.2 hsub2 hF2
          simp only [rSum] at hpeq ⊢
          exact QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl (F x)) hrec) (QRat.eqv_symm hpeq)
      have hnd_map : ((List.range (M ^ r)).map σ).Nodup := by
        have hgen : ∀ l : List Nat, l.Nodup → (l.map σ).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a as iha =>
            intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, iha hnd.2⟩
            intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hye⟩
            exact hnd.1 (hσ_inj y a hye ▸ hy)
        exact hgen _ List.nodup_range
      let F := fun j => QRat.ofNat (if (j + 1) % (h + 1) == 0 then countProdEq M r ((j + 1) / (h + 1)) else 0) * G (acc * (j + 1))
      have hF_nn : ∀ j ∈ List.range (M ^ (r + 1)), QRat.zero ≤ F j := by
        intro j _; dsimp only [F]
        have h0 : QRat.zero ≈q QRat.ofNat (if (j + 1) % (h + 1) == 0 then countProdEq M r ((j + 1) / (h + 1)) else 0) * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (_ * 0) * 1; grind
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (hG _))
      have hmap_eq : rSum ((List.range (M ^ r)).map σ) F =
          rSum (List.range (M ^ r)) (fun i => QRat.ofNat (countProdEq M r (i + 1)) * G (acc * (h + 1) * (i + 1))) := by
        rw [rSum_map]; congr 1; funext i; exact (hσ_val i).symm
      rw [← hmap_eq]
      exact hrSum_sub _ _ F hnd_map (fun y hy => by rw [List.mem_map] at hy; rcases hy with ⟨i, hi, rfl⟩; exact hσ_mem i hi) hF_nn
    have h2 := QRat.le_trans h1 (rSum_le_rSum (List.range (M - 1)) hlift)
    have hsw := rSum_swap (List.range (M - 1)) (List.range (M ^ (r + 1)))
      (fun h j => QRat.ofNat (if (j + 1) % (h + 1) == 0 then countProdEq M r ((j + 1) / (h + 1)) else 0) * G (acc * (j + 1)))
    have hfold_q : ∀ (l : List Nat) (f : Nat → Nat) (c : QRat),
        rSum l (fun h => QRat.ofNat (f h) * c) ≈q QRat.ofNat ((l.map f).foldl (· + ·) 0) * c := by
      intro l f c; induction l with
      | nil =>
        simp only [rSum, List.map_nil, List.foldl_nil]
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * c.den : Nat) : Int) = (0 * c.num) * 1; grind
      | cons x xs ihx =>
        simp only [rSum, List.map_cons, List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift]
        have s1 := QRat.eqv_add_congr (QRat.eqv_refl (QRat.ofNat (f x) * c)) ihx
        have s2 : QRat.ofNat (f x) * c + QRat.ofNat ((xs.map f).foldl (· + ·) 0) * c ≈q
            QRat.ofNat (f x + (xs.map f).foldl (· + ·) 0) * c := by
          unfold QRat.eqv QRat.ofNat
          let A := f x; let B := (xs.map f).foldl (· + ·) 0
          change (((A : Int) * c.num) * ((1 * c.den : Nat) : Int) + ((B : Int) * c.num) * ((1 * c.den : Nat) : Int)) *
              ((1 * c.den : Nat) : Int) =
            (((A + B : Nat) : Int) * c.num) * (((1 * c.den) * (1 * c.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        exact QRat.eqv_trans s1 s2
    have hfin := rSum_eqv_congr (List.range (M ^ (r + 1))) fun j _ =>
      hfold_q (List.range (M - 1))
        (fun h => if (j + 1) % (h + 1) == 0 then countProdEq M r ((j + 1) / (h + 1)) else 0) (G (acc * (j + 1)))
    exact QRat.le_of_eqv_right h2 (QRat.eqv_trans hsw hfin)

/-- Connecting `weylDiffSum R.ω P m L f` to `tupleProdSum M G m 1` whenever every `m`-fold
    forward difference of length `≤ M` is bounded by `G (prodNat hs)`! -/
theorem weylDiffSum_le_tupleProdSum {ω : GaussRat} {P M : Nat} {G : Nat → QRat}
    (hG : ∀ n, QRat.zero ≤ G n) :
    ∀ m L (f : Nat → Nat) (acc : Nat), L ≤ M →
      (∀ hs : List Nat, hs.length = m → (∀ h ∈ hs, 1 ≤ h ∧ h < M) →
        ∀ L', L' ≤ L → (weylSum ω P L' (fwdDiffList f hs)).normSq ≤ G (acc * prodNat hs)) →
      weylDiffSum ω P m L f ≤ tupleProdSum M G m acc := by
  intro m
  induction m with
  | zero =>
    intro L f acc _ hbd
    unfold weylDiffSum tupleProdSum
    have h0 := hbd [] rfl (by intro _ hm; cases hm) L (Nat.le_refl L)
    simpa [fwdDiffList, prodNat, Nat.mul_one] using h0
  | succ r ih =>
    intro L f acc hLM hbd
    unfold weylDiffSum tupleProdSum
    -- Extend List.range (L - 1) to List.range (M - 1) since all terms of tupleProdSum are nonnegative!
    have hts_nn : ∀ j a, QRat.zero ≤ tupleProdSum M G j a := by
      intro j; induction j with
      | zero => intro a; exact hG a
      | succ s ihs => intro a; exact rSum_nonneg _ (fun h _ => ihs (a * (h + 1)))
    have h1 : rSum (List.range (L - 1)) (fun h => weylDiffSum ω P r (L - (h + 1)) (fwdDiff f (h + 1))) ≤
        rSum (List.range (L - 1)) (fun h => tupleProdSum M G r (acc * (h + 1))) := by
      apply rSum_le_rSum
      intro h hh; rw [List.mem_range] at hh
      apply ih (L - (h + 1)) (fwdDiff f (h + 1)) (acc * (h + 1)) (by omega)
      intro hs hlen hmem L' hL'
      have hfull := hbd ((h + 1) :: hs) (by simp [hlen]) (by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hr
        · exact ⟨by omega, by omega⟩
        · exact hmem x hr) L' (by omega)
      simpa [fwdDiffList, prodNat, Nat.mul_assoc] using hfull
    -- Extend range (L - 1) to range (M - 1)!
    have hext : rSum (List.range (L - 1)) (fun h => tupleProdSum M G r (acc * (h + 1))) ≤
        rSum (List.range (M - 1)) (fun h => tupleProdSum M G r (acc * (h + 1))) := by
      have hdiff : M - 1 = (L - 1) + ((M - 1) - (L - 1)) := by omega
      have hsplit : ∀ u v (F : Nat → QRat), (∀ x, QRat.zero ≤ F x) → rSum (List.range u) F ≤ rSum (List.range (u + v)) F := by
        intro u v F hF; induction v with
        | zero => simp; exact QRat.le_refl _
        | succ s ihs =>
          rw [← Nat.add_assoc, List.range_succ]
          have ha := rSum_append (List.range (u + s)) [u + s] F
          simp only [rSum] at ha
          have hadd : rSum (List.range (u + s)) F ≤ rSum (List.range (u + s)) F + (F (u + s) + QRat.zero) :=
            QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
              (QRat.add_le_add (QRat.le_refl _)
                (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (hF _) (QRat.le_refl _))))
          exact QRat.le_trans ihs (QRat.le_of_eqv_right hadd (QRat.eqv_symm ha))
      rw [hdiff]; exact hsplit _ _ _ (fun h => hts_nn r (acc * (h + 1)))
    exact QRat.le_trans h1 hext

/-! ### Section 3: The 3-Regime All-Degree `k ≥ 2` Weyl Minor-Arc Bounds (Zero `log M`) -/

/-- Exact divisor-constant helper `divConst t := ((2 * t)^t)^(2^t)`. -/
def divConst (t : Nat) : Nat := ((2 * t) ^ t) ^ (2 ^ t)

theorem divConst_pos (t : Nat) (ht : 1 ≤ t) : 1 ≤ divConst t :=
  Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))

theorem qrat_mkPos_nat_nonneg (a b : Nat) (hb : 0 < b) : QRat.zero ≤ QRat.mkPos (a : Nat) b hb := by
  unfold QRat.zero QRat.ofInt QRat.mkPos
  change (0 : Int) * (b : Int) ≤ (a : Int) * 1; omega

/-- **REGIME 1 (Large Denominator `M < q^4`, `q ≤ 4 * fact k * M^(k-1)`):**
    Pure integer-exponent Weyl decay with ZERO `log M` factor!
    `qPow (weylSum R.ω P M (fun d => r * d^k)).normSq (4 * 2^k) ≤ C1(k) * M^(8 * 2^k - 1)`! -/
def weylC1 (k : Nat) : Nat :=
  (weylConst (k - 1) * (250000 * fact k) * divConst (8 * k * k)) ^ 8

theorem weylC1_pos (k : Nat) (hk : 2 ≤ k) : 1 ≤ weylC1 k :=
  Nat.one_le_pow 8 _ (Nat.mul_pos (Nat.mul_pos (weylConst_pos (k - 1)) (Nat.mul_pos (by omega) (fact_pos k)))
    (divConst_pos (8 * k * k) (by
      have h1 : 1 ≤ 8 * (k * k) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
      have h2 : 8 * k * k = 8 * (k * k) := Nat.mul_assoc 8 k k
      omega)))

/-- Standalone bucket-sum lemma for Regime 1 (zero `log M` via `telescoping_inv_sq_sum_le`). -/
private theorem regime1_bucket_sum_le {k M q g0 q' c : Nat} (hk : 2 ≤ k) (hM : 2 ≤ M)
    (hq1 : 1 ≤ q) (hqH : q ≤ 4 * fact k * M ^ (k - 1))
    (hg0_le_f : g0 ≤ fact k) (hqg0 : g0 * q' = q) (hq'_pos : 1 ≤ q') (hq'_le_q : q' ≤ q)
    (hcop_c : Nat.gcd c q' = 1) :
    let j0 := q' / M + 1
    let N1 := M ^ (k - 1)
    let G : Nat → QRat := fun n =>
      if n ≤ N1 then
        let b := circDist q' (c * n)
        if hb : b ≤ j0 then QRat.ofNat (M * M)
        else QRat.mkPos ((8192 * q' * q' : Nat) : Int) (b * b)
          (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_succ (q' / M)) (Nat.le_of_lt (Nat.lt_of_not_ge hb)))
                       (Nat.lt_of_lt_of_le (Nat.zero_lt_succ (q' / M)) (Nat.le_of_lt (Nat.lt_of_not_ge hb))))
      else QRat.ofNat (M * M)
    rSum (List.range N1) (fun i => G (i + 1)) ≤
      QRat.ofNat (100000 * fact k) * (QRat.ofNat (M ^ k) + QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega)) := by
  intro j0 N1 G
  have hj0_pos : 1 ≤ j0 := Nat.succ_le_succ (Nat.zero_le _)
  have hj0M_ge : q' ≤ j0 * M := by
    have hdiv := Nat.div_add_mod q' M; have hmod := Nat.mod_lt q' (by omega : 0 < M)
    dsimp only [j0]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q' / M) M]; omega
  have hj0M_le : j0 * M ≤ q' + M := by
    have hdiv := Nat.div_add_mod q' M
    dsimp only [j0]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q' / M) M]; omega
  let S0 := rSum (List.range N1) (fun i => if circDist q' (c * (i + 1)) = 0 then QRat.ofNat (M * M) else QRat.zero)
  let Ssmall := rSum (List.range j0) (fun j =>
    rSum (List.range N1) (fun i => if circDist q' (c * (i + 1)) = j + 1 then QRat.ofNat (M * M) else QRat.zero))
  let Slarge := rSum (List.range q') (fun t =>
    rSum (List.range N1) (fun i =>
      if circDist q' (c * (i + 1)) = j0 + t + 1 then
        QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega))
      else QRat.zero))
  have hpt_decomp : ∀ i ∈ List.range N1, G (i + 1) ≤
      (if circDist q' (c * (i + 1)) = 0 then QRat.ofNat (M * M) else QRat.zero) +
      (rSum (List.range j0) (fun j => if circDist q' (c * (i + 1)) = j + 1 then QRat.ofNat (M * M) else QRat.zero) +
       rSum (List.range q') (fun t =>
        if circDist q' (c * (i + 1)) = j0 + t + 1 then
          QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega))
        else QRat.zero)) := by
    intro i hi; rw [List.mem_range] at hi
    have hi_le : i + 1 ≤ N1 := by omega
    dsimp only [G]; simp only [hi_le, ↓reduceIte]
    let b := circDist q' (c * (i + 1))
    have hb_lt : b < q' := by
      have h1 := circDist_le_half hq'_pos (c * (i + 1))
      by_cases hq1' : q' = 1
      · dsimp only [b]; rw [hq1']; unfold circDist; simp [Nat.mod_one]
      · omega
    have hmem_rSum : ∀ (R : Nat) (F : Nat → QRat) (idx : Nat), idx < R → (∀ x, QRat.zero ≤ F x) →
        F idx ≤ rSum (List.range R) F := by
      intro R F idx hidx hF
      induction R with
      | zero => omega
      | succ m ihm =>
        rw [List.range_succ]
        have ha := rSum_append (List.range m) [m] F
        simp only [rSum] at ha
        by_cases he : idx = m
        · subst he
          have hnn := rSum_nonneg (List.range idx) (fun x _ => hF x)
          have h1 : F idx ≤ rSum (List.range idx) F + (F idx + QRat.zero) :=
            QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
              (QRat.add_le_add hnn (QRat.le_of_eqv (QRat.eqv_symm (QRat.add_zero_eqv _))))
          exact QRat.le_of_eqv_right h1 (QRat.eqv_symm ha)
        · have hrec := ihm (by omega)
          have h1 : rSum (List.range m) F ≤ rSum (List.range m) F + (F m + QRat.zero) :=
            QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
              (QRat.add_le_add (QRat.le_refl _)
                (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (hF m) (QRat.le_refl _))))
          exact QRat.le_trans hrec (QRat.le_of_eqv_right h1 (QRat.eqv_symm ha))
    have hnn_sm : QRat.zero ≤ rSum (List.range j0) (fun j => if b = j + 1 then QRat.ofNat (M * M) else QRat.zero) :=
      rSum_nonneg _ (fun j _ => by split; exact qrat_ofNat_nonneg _; exact QRat.le_refl _)
    have hnn_lg : QRat.zero ≤ rSum (List.range q') (fun t =>
        if b = j0 + t + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega))
        else QRat.zero) :=
      rSum_nonneg _ (fun t _ => by split; exact qrat_mkPos_nat_nonneg _ _ _; exact QRat.le_refl _)
    have hnn_0 : QRat.zero ≤ (if b = 0 then QRat.ofNat (M * M) else QRat.zero) := by
      split; exact qrat_ofNat_nonneg _; exact QRat.le_refl _
    split
    · rename_i hbj
      by_cases hb0 : b = 0
      · have h0_eq : (if circDist q' (c * (i + 1)) = 0 then QRat.ofNat (M * M) else QRat.zero) = QRat.ofNat (M * M) := by
          simp only [show circDist q' (c * (i + 1)) = 0 from hb0, ↓reduceIte]
        rw [h0_eq]
        have hsum_nn : QRat.zero ≤ rSum (List.range j0) (fun j => if b = j + 1 then QRat.ofNat (M * M) else QRat.zero) +
            rSum (List.range q') (fun t => if b = j0 + t + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero) :=
          QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add hnn_sm hnn_lg)
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) hsum_nn)
      · have hhit := hmem_rSum j0 (fun j => if b = j + 1 then QRat.ofNat (M * M) else QRat.zero) (b - 1) (by dsimp only [b] at hb0 hbj ⊢; omega)
          (fun j => by split; exact qrat_ofNat_nonneg _; exact QRat.le_refl _)
        have hidx_eq : b - 1 + 1 = b := by dsimp only [b] at hb0 ⊢; omega
        simp only [hidx_eq, ↓reduceIte] at hhit
        have h1 := QRat.add_le_add hnn_0 (QRat.add_le_add hhit hnn_lg)
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.eqv_trans (QRat.zero_add_eqv _) (QRat.add_zero_eqv _))) h1
    · rename_i hbj
      have hhit := hmem_rSum q' (fun t => if b = j0 + t + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero)
        (b - j0 - 1) (by dsimp only [b] at hbj hb_lt ⊢; omega)
        (fun t => by split; exact qrat_mkPos_nat_nonneg _ _ _; exact QRat.le_refl _)
      have hidx_eq : j0 + (b - j0 - 1) + 1 = b := by dsimp only [b] at hbj ⊢; omega
      have hhit2 : QRat.mkPos ((8192 * q' * q' : Nat) : Int) (b * b) (Nat.mul_pos (by dsimp only [b] at hbj ⊢; omega) (by dsimp only [b] at hbj ⊢; omega)) ≤
          rSum (List.range q') (fun t => if b = j0 + t + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero) := by
        have heq_t : (if b = j0 + (b - j0 - 1) + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + (b - j0 - 1) + 1) * (j0 + (b - j0 - 1) + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero) =
            QRat.mkPos ((8192 * q' * q' : Nat) : Int) (b * b) (Nat.mul_pos (by dsimp only [b] at hbj ⊢; omega) (by dsimp only [b] at hbj ⊢; omega)) := by
          simp [hidx_eq]
        rwa [heq_t] at hhit
      have h1 := QRat.add_le_add hnn_0 (QRat.add_le_add hnn_sm hhit2)
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.eqv_trans (QRat.zero_add_eqv _) (QRat.zero_add_eqv _))) h1
  have hrSum_ite : ∀ (l : List Nat) (p : Nat → Bool) (C : QRat),
      rSum l (fun x => if p x = true then C else QRat.zero) ≈q QRat.ofNat (l.filter p).length * C := by
    intro l p C; induction l with
    | nil =>
      simp only [rSum, List.filter_nil, List.length_nil]
      unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * C.den : Nat) : Int) = (0 * C.num) * 1; grind
    | cons x xs ihx =>
      simp only [rSum, List.filter_cons]
      cases hp : p x
      · simp only [Bool.false_eq_true, ite_false]
        exact QRat.eqv_trans (QRat.zero_add_eqv _) ihx
      · simp only [ite_true, List.length_cons]
        have s1 := QRat.eqv_add_congr (QRat.eqv_refl C) ihx
        have s2 : C + QRat.ofNat (xs.filter p).length * C ≈q QRat.ofNat ((xs.filter p).length + 1) * C := by
          unfold QRat.eqv QRat.ofNat
          change (C.num * ((1 * C.den : Nat) : Int) + (((xs.filter p).length : Int) * C.num) * (C.den : Int)) *
              ((1 * C.den : Nat) : Int) =
            ((((xs.filter p).length + 1 : Nat) : Int) * C.num) * ((C.den * (1 * C.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        exact QRat.eqv_trans s1 s2
  have hS0_le : S0 ≤ QRat.ofNat (N1 / q') * QRat.ofNat (M * M) := by
    have h1 : S0 ≈q rSum (List.range N1) (fun i => if ((i + 1) % q' == 0) = true then QRat.ofNat (M * M) else QRat.zero) := by
      apply rSum_eqv_congr; intro i _
      have hiff : circDist q' (c * (i + 1)) = 0 ↔ (i + 1) % q' = 0 := by
        rw [circDist_eq_zero_iff hq'_pos]
        constructor
        · intro h0
          exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_c) (Nat.dvd_of_mod_eq_zero h0))
        · intro h0
          rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t_d, ht_d⟩
          exact Nat.mod_eq_zero_of_dvd ⟨c * t_d, by rw [ht_d]; grind⟩
      by_cases h0 : (i + 1) % q' = 0
      · simp [h0, hiff.mpr h0]; exact QRat.eqv_refl _
      · have hne : circDist q' (c * (i + 1)) ≠ 0 := fun hc => h0 (hiff.mp hc)
        simp [h0, hne]; exact QRat.eqv_refl _
    have h2 := hrSum_ite (List.range N1) (fun i => (i + 1) % q' == 0) (QRat.ofNat (M * M))
    have hcnt : ((List.range N1).filter (fun i => (i + 1) % q' == 0)).length ≤ N1 / q' := by
      have hgen : ∀ L, ((List.range L).filter (fun h => (h + 1) % q' == 0)).length ≤ L / q' := by
        intro L; induction L with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.filter_append, List.length_append]
          simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
          by_cases hm : (m + 1) % q' = 0
          · simp only [hm, ite_true, List.length_cons, List.length_nil]
            have hdm := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
            have hpos : 1 ≤ (m + 1) / q' := by
              cases Nat.eq_zero_or_pos ((m + 1) / q') with
              | inl h0 => rw [h0, Nat.mul_zero] at hdm; omega
              | inr hp => exact hp
            have hme : m = q' * ((m + 1) / q' - 1) + (q' - 1) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
              have := Nat.mul_le_mul_left q' hpos; simp at this; omega
            have hmd : m / q' = (m + 1) / q' - 1 := by
              conv => lhs; rw [hme]
              rw [Nat.mul_add_div (by omega : 0 < q'), Nat.div_eq_of_lt (by omega : q' - 1 < q'), Nat.add_zero]
            omega
          · simp only [hm, ite_false, List.length_nil, Nat.add_zero]
            exact Nat.le_trans ihm (Nat.div_le_div_right (by omega : m ≤ m + 1))
      exact hgen N1
    have hle : QRat.ofNat ((List.range N1).filter (fun i => (i + 1) % q' == 0)).length ≤ QRat.ofNat (N1 / q') := by
      change ((_ : Nat) : Int) * 1 ≤ ((N1 / q' : Nat) : Int) * 1; have := Int.ofNat_le.mpr hcnt; omega
    exact QRat.le_of_eqv_left (QRat.eqv_trans h1 h2)
      (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hle) (QRat.mul_comm_eqv _ _)))
  have hSsmall_le : Ssmall ≤ QRat.ofNat (j0 * (2 * (N1 / q' + 1)) * (M * M)) := by
    have hper : ∀ j ∈ List.range j0,
        rSum (List.range N1) (fun i => if circDist q' (c * (i + 1)) = j + 1 then QRat.ofNat (M * M) else QRat.zero) ≤
        QRat.ofNat (2 * (N1 / q' + 1)) * QRat.ofNat (M * M) := by
      intro j _
      have h1 : rSum (List.range N1) (fun i => if circDist q' (c * (i + 1)) = j + 1 then QRat.ofNat (M * M) else QRat.zero) ≈q
          rSum (List.range N1) (fun i => if (circDist q' (c * (i + 1)) == j + 1) = true then QRat.ofNat (M * M) else QRat.zero) :=
        rSum_eqv_congr _ fun i _ => by simp only [beq_iff_eq]; exact QRat.eqv_refl _
      have h2 := hrSum_ite (List.range N1) (fun i => circDist q' (c * (i + 1)) == j + 1) (QRat.ofNat (M * M))
      have hcnt := count_coprime_circDist_eq (N := N1) hq'_pos hcop_c (by omega : 1 ≤ j + 1)
      have hle : QRat.ofNat ((List.range N1).filter (fun i => circDist q' (c * (i + 1)) == j + 1)).length ≤
          QRat.ofNat (2 * (N1 / q' + 1)) := by
        change ((_ : Nat) : Int) * 1 ≤ ((_ : Nat) : Int) * 1; have := Int.ofNat_le.mpr hcnt; omega
      exact QRat.le_of_eqv_left (QRat.eqv_trans h1 h2)
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hle) (QRat.mul_comm_eqv _ _)))
    have hs := rSum_le_of_le_const (List.range j0) hper
    rw [List.length_range] at hs
    have hre : QRat.ofNat j0 * (QRat.ofNat (2 * (N1 / q' + 1)) * QRat.ofNat (M * M)) ≈q
        QRat.ofNat (j0 * (2 * (N1 / q' + 1)) * (M * M)) := by
      unfold QRat.eqv QRat.ofNat
      change ((j0 : Int) * (((2 * (N1 / q' + 1) : Nat) : Int) * ((M * M : Nat) : Int))) * 1 =
        ((j0 * (2 * (N1 / q' + 1)) * (M * M) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right hs hre
  have hSlarge_le : Slarge ≤ QRat.ofNat (2 * (N1 / q' + 1) * (8192 * q' * q')) * QRat.mkPos 1 j0 (by omega) := by
    have hper : ∀ t ∈ List.range q',
        rSum (List.range N1) (fun i =>
          if circDist q' (c * (i + 1)) = j0 + t + 1 then
            QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega))
          else QRat.zero) ≤
        QRat.ofNat (2 * (N1 / q' + 1) * (8192 * q' * q')) *
          QRat.mkPos 1 ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)) := by
      intro t _
      let C := QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega))
      have hC_nn : QRat.zero ≤ C := qrat_mkPos_nat_nonneg _ _ _
      have h1 : rSum (List.range N1) (fun i => if circDist q' (c * (i + 1)) = j0 + t + 1 then C else QRat.zero) ≈q
          rSum (List.range N1) (fun i => if (circDist q' (c * (i + 1)) == j0 + t + 1) = true then C else QRat.zero) :=
        rSum_eqv_congr _ fun i _ => by simp only [beq_iff_eq]; exact QRat.eqv_refl _
      have h2 := hrSum_ite (List.range N1) (fun i => circDist q' (c * (i + 1)) == j0 + t + 1) C
      have hcnt := count_coprime_circDist_eq (N := N1) hq'_pos hcop_c (by omega : 1 ≤ j0 + t + 1)
      have hle : QRat.ofNat ((List.range N1).filter (fun i => circDist q' (c * (i + 1)) == j0 + t + 1)).length ≤
          QRat.ofNat (2 * (N1 / q' + 1)) := by
        change ((_ : Nat) : Int) * 1 ≤ ((_ : Nat) : Int) * 1; have := Int.ofNat_le.mpr hcnt; omega
      have h3 := QRat.le_of_eqv_left (QRat.eqv_trans h1 h2)
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hC_nn hle) (QRat.mul_comm_eqv _ _)))
      have hre : QRat.ofNat (2 * (N1 / q' + 1)) * C ≈q
          QRat.ofNat (2 * (N1 / q' + 1) * (8192 * q' * q')) *
            QRat.mkPos 1 ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)) := by
        dsimp only [C]; unfold QRat.eqv QRat.ofNat QRat.mkPos
        change (((2 * (N1 / q' + 1) : Nat) : Int) * ((8192 * q' * q' : Nat) : Int)) * ((1 * ((j0 + t + 1) * (j0 + t + 1)) : Nat) : Int) =
          (((2 * (N1 / q' + 1) * (8192 * q' * q') : Nat) : Int) * 1) * ((1 * ((j0 + t + 1) * (j0 + t + 1)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right h3 hre
    have hs1 := rSum_le_rSum (List.range q') hper
    have hs2 := rSum_mul_left (List.range q') (QRat.ofNat (2 * (N1 / q' + 1) * (8192 * q' * q')))
      (fun t => QRat.mkPos 1 ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)))
    have htel := telescoping_inv_sq_sum_le j0 q' hj0_pos
    exact QRat.le_trans (QRat.le_of_eqv_right hs1 hs2)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) htel)
  have hsum1 := rSum_le_rSum (List.range N1) hpt_decomp
  have hadd1 := rSum_add (List.range N1)
    (fun i => if circDist q' (c * (i + 1)) = 0 then QRat.ofNat (M * M) else QRat.zero)
    (fun i => rSum (List.range j0) (fun j => if circDist q' (c * (i + 1)) = j + 1 then QRat.ofNat (M * M) else QRat.zero) +
      rSum (List.range q') (fun t => if circDist q' (c * (i + 1)) = j0 + t + 1 then
        QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero))
  have hadd2 := rSum_add (List.range N1)
    (fun i => rSum (List.range j0) (fun j => if circDist q' (c * (i + 1)) = j + 1 then QRat.ofNat (M * M) else QRat.zero))
    (fun i => rSum (List.range q') (fun t => if circDist q' (c * (i + 1)) = j0 + t + 1 then
      QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero))
  have hsw1 := rSum_swap (List.range N1) (List.range j0)
    (fun i j => if circDist q' (c * (i + 1)) = j + 1 then QRat.ofNat (M * M) else QRat.zero)
  have hsw2 := rSum_swap (List.range N1) (List.range q')
    (fun i t => if circDist q' (c * (i + 1)) = j0 + t + 1 then
      QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((j0 + t + 1) * (j0 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero)
  have hcomb_sum : rSum (List.range N1) (fun i => G (i + 1)) ≤ S0 + (Ssmall + Slarge) :=
    QRat.le_of_eqv_right hsum1 (QRat.eqv_trans hadd1 (QRat.eqv_add_congr (QRat.eqv_refl S0)
      (QRat.eqv_trans hadd2 (QRat.eqv_add_congr hsw1 hsw2))))
  have hN1M : N1 * M = M ^ k := by
    calc N1 * M = M ^ (k - 1) * M := rfl
      _ = M ^ ((k - 1) + 1) := (Nat.pow_succ M (k - 1)).symm
      _ = M ^ k := by rw [Nat.sub_add_cancel (by omega)]
  have hN1M2 : N1 * (M * M) = M ^ (k + 1) := by
    calc N1 * (M * M) = (N1 * M) * M := (Nat.mul_assoc ..).symm
      _ = M ^ k * M := by rw [hN1M]
      _ = M ^ (k + 1) := (Nat.pow_succ M k).symm
  have hM2_le_Mk : M * M ≤ M ^ k := by
    have hsq : M * M = M ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hsq]; exact Nat.pow_le_pow_right (by omega) hk
  have hq'M_le : q' * M ≤ 4 * fact k * M ^ k := by
    calc q' * M ≤ q * M := Nat.mul_le_mul_right M hq'_le_q
      _ ≤ (4 * fact k * N1) * M := Nat.mul_le_mul_right M hqH
      _ = 4 * fact k * (N1 * M) := by grind
      _ = 4 * fact k * M ^ k := by rw [hN1M]
  have hS0_fin : S0 ≤ QRat.ofNat (fact k) * QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega) := by
    have hnat : (N1 / q') * (M * M) * q ≤ fact k * M ^ (k + 1) := by
      have h1 : (N1 / q') * q' ≤ N1 := Nat.div_mul_le_self N1 q'
      calc (N1 / q') * (M * M) * q = (N1 / q') * (M * M) * (g0 * q') := by rw [hqg0]
        _ = g0 * ((N1 / q') * q') * (M * M) := by grind
        _ ≤ fact k * N1 * (M * M) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hg0_le_f h1)
        _ = fact k * (N1 * (M * M)) := by rw [Nat.mul_assoc]
        _ = fact k * M ^ (k + 1) := by rw [hN1M2]
    refine QRat.le_trans hS0_le ?_
    unfold QRat.ofNat QRat.mkPos
    change (((N1 / q' : Nat) : Int) * ((M * M : Nat) : Int)) * ((1 * q : Nat) : Int) ≤
      (((fact k : Nat) : Int) * ((M ^ (k + 1) : Nat) : Int)) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at hi; grind
  have hSsmall_fin : Ssmall ≤ QRat.ofNat (10 * fact k) * QRat.ofNat (M ^ k) +
      QRat.ofNat (2 * fact k) * QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega) := by
    have hnat : j0 * (2 * (N1 / q' + 1)) * (M * M) * q ≤
        10 * fact k * M ^ k * q + 2 * fact k * M ^ (k + 1) := by
      have h1 : j0 * (M * M) ≤ q' * M + M * M := by
        have := Nat.mul_le_mul_right M hj0M_le; grind
      have h2 : j0 * (M * M) ≤ (4 * fact k + 1) * M ^ k := by
        calc j0 * (M * M) ≤ q' * M + M * M := h1
          _ ≤ 4 * fact k * M ^ k + M ^ k := Nat.add_le_add hq'M_le hM2_le_Mk
          _ = (4 * fact k + 1) * M ^ k := by rw [Nat.add_mul, Nat.one_mul]
      have h3 : (N1 / q') * j0 * (M * M) * q ≤ N1 * M * q + fact k * M ^ (k + 1) := by
        have hdiv := Nat.div_mul_le_self N1 q'
        have hsub1 : (N1 / q') * (j0 * M) * M * q ≤ (N1 / q') * (q' + M) * M * q :=
          Nat.mul_le_mul_right q (Nat.mul_le_mul_right M (Nat.mul_le_mul_left (N1 / q') hj0M_le))
        have hsub2 : (N1 / q') * q' * M * q ≤ N1 * M * q :=
          Nat.mul_le_mul_right q (Nat.mul_le_mul_right M hdiv)
        have hsub3 : (N1 / q') * M * M * q ≤ fact k * M ^ (k + 1) := by
          calc (N1 / q') * M * M * q = (N1 / q') * q' * g0 * (M * M) := by rw [← hqg0]; grind
            _ ≤ N1 * fact k * (M * M) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hdiv hg0_le_f)
            _ = fact k * (N1 * (M * M)) := by grind
            _ = fact k * M ^ (k + 1) := by rw [hN1M2]
        have hexp : (N1 / q') * (q' + M) * M * q = (N1 / q') * q' * M * q + (N1 / q') * M * M * q := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        have heql : (N1 / q') * j0 * (M * M) * q = (N1 / q') * (j0 * M) * M * q := by grind
        omega
      have h4 : 2 * (N1 / q') * j0 * (M * M) * q + 2 * j0 * (M * M) * q ≤
          (2 * (N1 * M * q + fact k * M ^ (k + 1))) + 2 * ((4 * fact k + 1) * M ^ k) * q := by
        have ha := Nat.mul_le_mul_left 2 h3
        have hb := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 h2)
        grind
      rw [hN1M] at h4
      have hf2 : 2 ≤ fact k := by
        have hgen : ∀ n, 2 ≤ n → 2 ≤ fact n := by
          intro n hn; cases n with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ r =>
              change 2 ≤ (r + 1 + 1) * fact (r + 1)
              have h1 : 1 ≤ fact (r + 1) := fact_pos (r + 1)
              have h2 := Nat.mul_le_mul (by omega : 2 ≤ r + 1 + 1) h1
              simpa using h2
        exact hgen k hk
      have h5 : 2 * (M ^ k * q) + 2 * ((4 * fact k + 1) * M ^ k) * q ≤ 10 * fact k * M ^ k * q := by
        have hcoeff : 4 + 8 * fact k ≤ 10 * fact k := by omega
        have hmul := Nat.mul_le_mul_right (M ^ k * q) hcoeff
        calc 2 * (M ^ k * q) + 2 * ((4 * fact k + 1) * M ^ k) * q
            = 2 * (M ^ k * q) + (2 * (4 * fact k + 1)) * (M ^ k * q) := by
              congr 1
              rw [Nat.mul_assoc 2 ((4 * fact k + 1) * M ^ k) q, Nat.mul_assoc (4 * fact k + 1) (M ^ k) q,
                  Nat.mul_assoc 2 (4 * fact k + 1) (M ^ k * q)]
          _ = (2 + 2 * (4 * fact k + 1)) * (M ^ k * q) := (Nat.add_mul ..).symm
          _ = (4 + 8 * fact k) * (M ^ k * q) := by congr 1; omega
          _ ≤ 10 * fact k * (M ^ k * q) := hmul
          _ = 10 * fact k * M ^ k * q := (Nat.mul_assoc _ _ _).symm
      have h2f : 2 * (fact k * M ^ (k + 1)) = 2 * fact k * M ^ (k + 1) := (Nat.mul_assoc _ _ _).symm
      have hl : j0 * (2 * (N1 / q' + 1)) * (M * M) * q =
          2 * (N1 / q') * j0 * (M * M) * q + 2 * j0 * (M * M) * q := by grind
      omega
    refine QRat.le_trans hSsmall_le ?_
    unfold QRat.ofNat QRat.mkPos
    change ((j0 * (2 * (N1 / q' + 1)) * (M * M) : Nat) : Int) * (((1 * 1) * (1 * q) : Nat) : Int) ≤
      ((((10 * fact k : Nat) : Int) * ((M ^ k : Nat) : Int)) * ((1 * q : Nat) : Int) +
       (((2 * fact k : Nat) : Int) * ((M ^ (k + 1) : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1
    simp only [Int.natCast_mul, Int.natCast_one]
    have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul, Int.natCast_add] at hi; grind
  have hSlarge_fin : Slarge ≤ QRat.ofNat (81920 * fact k) * QRat.ofNat (M ^ k) := by
    have hnat : 2 * (N1 / q' + 1) * (8192 * q' * q') ≤ 81920 * fact k * M ^ k * j0 := by
      have hdiv := Nat.div_mul_le_self N1 q'
      have h1 : (N1 / q') * q' * q' ≤ N1 * q' := Nat.mul_le_mul_right q' hdiv
      have h2 : N1 * q' ≤ N1 * (j0 * M) := Nat.mul_le_mul_left N1 hj0M_ge
      have h3 : N1 * (j0 * M) = M ^ k * j0 := by rw [← hN1M]; grind
      have h4 : q' * q' ≤ q' * (j0 * M) := Nat.mul_le_mul_left q' hj0M_ge
      have h5 : q' * (j0 * M) = (q' * M) * j0 := by grind
      have h6 : (q' * M) * j0 ≤ 4 * fact k * M ^ k * j0 := Nat.mul_le_mul_right j0 hq'M_le
      have h7 : (N1 / q' + 1) * (q' * q') ≤ (1 + 4 * fact k) * M ^ k * j0 := by
        have hexp : (N1 / q' + 1) * (q' * q') = (N1 / q') * q' * q' + q' * q' := by grind
        have hr : (1 + 4 * fact k) * M ^ k * j0 = M ^ k * j0 + 4 * fact k * M ^ k * j0 := by grind
        omega
      have hf1 : 1 ≤ fact k := fact_pos k
      have h8 : 1 + 4 * fact k ≤ 5 * fact k := by omega
      have h9 : (1 + 4 * fact k) * (M ^ k * j0) ≤ 5 * fact k * (M ^ k * j0) :=
        Nat.mul_le_mul_right _ h8
      have h9' : (1 + 4 * fact k) * M ^ k * j0 ≤ 5 * fact k * M ^ k * j0 := by
        have ha : (1 + 4 * fact k) * M ^ k * j0 = (1 + 4 * fact k) * (M ^ k * j0) := Nat.mul_assoc _ _ _
        have hb : 5 * fact k * M ^ k * j0 = 5 * fact k * (M ^ k * j0) := Nat.mul_assoc _ _ _
        omega
      have h10 := Nat.mul_le_mul_left 16384 (Nat.le_trans h7 h9')
      calc 2 * (N1 / q' + 1) * (8192 * q' * q')
          = 16384 * ((N1 / q' + 1) * (q' * q')) := by grind
        _ ≤ 16384 * (5 * fact k * M ^ k * j0) := h10
        _ = 81920 * fact k * M ^ k * j0 := by grind
    refine QRat.le_trans hSlarge_le ?_
    unfold QRat.ofNat QRat.mkPos
    change (((2 * (N1 / q' + 1) * (8192 * q' * q') : Nat) : Int) * 1) * ((1 * 1 : Nat) : Int) ≤
      (((81920 * fact k : Nat) : Int) * ((M ^ k : Nat) : Int)) * ((1 * j0 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at hi; grind
  have htot := QRat.le_trans hcomb_sum
    (QRat.add_le_add hS0_fin (QRat.add_le_add hSsmall_fin hSlarge_fin))
  let A := QRat.ofNat (M ^ k)
  let B := QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega)
  have hA_nn : QRat.zero ≤ A := qrat_ofNat_nonneg _
  have hB_nn : QRat.zero ≤ B := qrat_mkPos_nat_nonneg _ _ _
  have hcollect : QRat.ofNat (fact k) * B +
      ((QRat.ofNat (10 * fact k) * A + QRat.ofNat (2 * fact k) * B) +
       QRat.ofNat (81920 * fact k) * A) ≤
      QRat.ofNat (100000 * fact k) * (A + B) := by
    have hL_eq : QRat.ofNat (fact k) * B +
        ((QRat.ofNat (10 * fact k) * A + QRat.ofNat (2 * fact k) * B) +
         QRat.ofNat (81920 * fact k) * A) ≈q
        QRat.ofNat (81930 * fact k) * A + QRat.ofNat (3 * fact k) * B := by
      unfold QRat.eqv QRat.ofNat
      change ((((fact k : Nat) : Int) * B.num) * ((((1 * A.den) * (1 * B.den)) * (1 * A.den) : Nat) : Int) +
        (((((10 * fact k : Nat) : Int) * A.num) * ((1 * B.den : Nat) : Int) +
          (((2 * fact k : Nat) : Int) * B.num) * ((1 * A.den : Nat) : Int)) * ((1 * A.den : Nat) : Int) +
         (((81920 * fact k : Nat) : Int) * A.num) * (((1 * A.den) * (1 * B.den) : Nat) : Int)) * ((1 * B.den : Nat) : Int)) *
        (((1 * A.den) * (1 * B.den) : Nat) : Int) =
        ((((81930 * fact k : Nat) : Int) * A.num) * ((1 * B.den : Nat) : Int) +
         (((3 * fact k : Nat) : Int) * B.num) * ((1 * A.den : Nat) : Int)) *
        (((1 * B.den) * (((1 * A.den) * (1 * B.den)) * (1 * A.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h1 : QRat.ofNat (81930 * fact k) * A ≤ QRat.ofNat (100000 * fact k) * A :=
      QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hA_nn
          (by change ((_ : Nat) : Int) * 1 ≤ ((_ : Nat) : Int) * 1; omega)) (QRat.mul_comm_eqv _ _))
    have h2 : QRat.ofNat (3 * fact k) * B ≤ QRat.ofNat (100000 * fact k) * B :=
      QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hB_nn
          (by change ((_ : Nat) : Int) * 1 ≤ ((_ : Nat) : Int) * 1; omega)) (QRat.mul_comm_eqv _ _))
    exact QRat.le_of_eqv_left hL_eq (QRat.le_of_eqv_right (QRat.add_le_add h1 h2) (QRat.eqv_symm (QRat.mul_add_eqv _ _ _)))
  exact QRat.le_trans htot hcollect

/-- Standalone multiplicity maximum lemma for Regime 1 (`Cmax^8 ≤ divConst (8*k*k) * M`). -/
private theorem regime1_mult_max_8 {k M : Nat} (hk : 2 ≤ k) (hM : 2 ≤ M) :
    ∃ Cmax : Nat, 1 ≤ Cmax ∧
      (∀ i ∈ List.range (M ^ (k - 1)), countProdEq M (k - 1) (i + 1) ≤ Cmax) ∧
      Cmax ^ 8 ≤ divConst (8 * k * k) * M := by
  let N1 := M ^ (k - 1)
  let t := 8 * k * k
  have ht1 : 1 ≤ t := by
    have h1 : 1 ≤ 8 * (k * k) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    have h2 : 8 * k * k = 8 * (k * k) := Nat.mul_assoc 8 k k
    dsimp only [t]; omega
  have hmult_8 : ∀ i ∈ List.range N1, (countProdEq M (k - 1) (i + 1)) ^ 8 ≤ divConst t * M := by
    intro i hi; rw [List.mem_range] at hi
    have hc := countProdEq_le_divisorPow M (k - 1) (i + 1) (by omega) (by omega)
    have hd_pos : 1 ≤ divisorCount (i + 1) := divisorCount_pos (by omega)
    have hdiv := divisor_count_le_pow_root ht1 (by omega : 1 ≤ i + 1)
    have hexp : 8 * (k - 2) * (k - 1) ≤ t := by
      dsimp only [t]
      have h1 : (k - 2) * (k - 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
      have := Nat.mul_le_mul_left 8 h1; grind
    have hpow_le : ((countProdEq M (k - 1) (i + 1)) ^ 8) ^ (k - 1) ≤ (divConst t * M) ^ (k - 1) := by
      calc ((countProdEq M (k - 1) (i + 1)) ^ 8) ^ (k - 1)
          ≤ (((divisorCount (i + 1)) ^ (k - 2)) ^ 8) ^ (k - 1) :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left hc 8) (k - 1)
        _ = (divisorCount (i + 1)) ^ (8 * (k - 2) * (k - 1)) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; grind
        _ ≤ (divisorCount (i + 1)) ^ t := Nat.pow_le_pow_right hd_pos hexp
        _ ≤ divConst t * (i + 1) := hdiv
        _ ≤ divConst t * M ^ (k - 1) := Nat.mul_le_mul_left _ (by dsimp only [N1] at hi; omega)
        _ ≤ (divConst t) ^ (k - 1) * M ^ (k - 1) := by
            have hdc := divConst_pos t ht1
            have h1 : divConst t ≤ (divConst t) ^ (k - 1) := by
              calc divConst t = (divConst t) ^ 1 := (Nat.pow_one _).symm
                _ ≤ (divConst t) ^ (k - 1) := Nat.pow_le_pow_right hdc (by omega)
            exact Nat.mul_le_mul_right _ h1
        _ = (divConst t * M) ^ (k - 1) := (Nat.mul_pow _ _ _).symm
    by_cases hle : (countProdEq M (k - 1) (i + 1)) ^ 8 ≤ divConst t * M
    · exact hle
    · exfalso
      have hlt : divConst t * M < (countProdEq M (k - 1) (i + 1)) ^ 8 := by omega
      have hstrict : ∀ (a b e : Nat), a < b → 1 ≤ e → a ^ e < b ^ e := by
        intro a b e hab he; induction e with
        | zero => omega
        | succ r ihr =>
          cases r with
          | zero => simpa using hab
          | succ s =>
            rw [Nat.pow_succ, Nat.pow_succ]
            have hrec := ihr (by omega)
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt hrec))
              (Nat.mul_lt_mul_of_pos_left hab (Nat.lt_of_le_of_lt (Nat.zero_le _) hrec))
      have := hstrict _ _ (k - 1) hlt (by omega); omega
  let Cmax := (List.range N1).foldl (fun acc i => max acc (countProdEq M (k - 1) (i + 1))) 0
  have hCmax_spec : (∀ i ∈ List.range N1, countProdEq M (k - 1) (i + 1) ≤ Cmax) ∧ Cmax ^ 8 ≤ divConst t * M := by
    have hgen : ∀ (l : List Nat) (init : Nat),
        (∀ i ∈ l, (countProdEq M (k - 1) (i + 1)) ^ 8 ≤ divConst t * M) → init ^ 8 ≤ divConst t * M →
        (∀ i ∈ l, countProdEq M (k - 1) (i + 1) ≤ l.foldl (fun acc i => max acc (countProdEq M (k - 1) (i + 1))) init) ∧
        (l.foldl (fun acc i => max acc (countProdEq M (k - 1) (i + 1))) init) ^ 8 ≤ divConst t * M ∧
        init ≤ l.foldl (fun acc i => max acc (countProdEq M (k - 1) (i + 1))) init := by
      intro l; induction l with
      | nil => intro init _ hinit; exact ⟨(fun _ hm => nomatch hm), hinit, Nat.le_refl init⟩
      | cons x xs ihx =>
        intro init hbd hinit
        simp only [List.foldl_cons]
        have hx8 := hbd x (List.mem_cons_self ..)
        have hmax8 : (max init (countProdEq M (k - 1) (x + 1))) ^ 8 ≤ divConst t * M := by
          by_cases hle : init ≤ countProdEq M (k - 1) (x + 1)
          · rw [Nat.max_eq_right hle]; exact hx8
          · rw [Nat.max_eq_left (by omega)]; exact hinit
        have hrec := ihx (max init (countProdEq M (k - 1) (x + 1)))
          (fun y hy => hbd y (List.mem_cons_of_mem x hy)) hmax8
        refine ⟨?_, hrec.2.1, Nat.le_trans (Nat.le_max_left _ _) hrec.2.2⟩
        intro y hy; rcases List.mem_cons.mp hy with rfl | hr
        · exact Nat.le_trans (Nat.le_max_right _ _) hrec.2.2
        · exact hrec.1 y hr
    have h0 : 0 ^ 8 ≤ divConst t * M := by simp
    have res := hgen (List.range N1) 0 hmult_8 h0
    exact ⟨res.1, res.2.1⟩
  have hCmax_ge1 : 1 ≤ Cmax := by
    have h0 : 0 ∈ List.range N1 := by
      rw [List.mem_range]; exact Nat.one_le_pow (k - 1) M (by omega)
    have h1 := hCmax_spec.1 0 h0
    have hcnt1 : ∀ r, 1 ≤ countProdEq M r 1 := by
      intro r; induction r with
      | zero => simp [countProdEq]
      | succ s ihs =>
        unfold countProdEq
        have hrange : List.range (M - 1) = 0 :: (List.range (M - 2)).map (· + 1) := by
          have : M - 1 = (M - 2) + 1 := by omega
          rw [this]; exact List.range_succ_eq_map
        rw [hrange, List.map_cons, List.foldl_cons, Nat.zero_add, foldl_add_shift]
        simp only [Nat.zero_add, Nat.mod_one, beq_self_eq_true, ite_true, Nat.div_one]
        omega
    exact Nat.le_trans (hcnt1 (k - 1)) h1
  exact ⟨Cmax, hCmax_ge1, hCmax_spec.1, hCmax_spec.2⟩

theorem weyl_regime1_large_q {k P E M r q a : Nat} (hk : 2 ≤ k) (hP : 128 ≤ P) (hE : P * P ≤ E)
    (R : RatRootOfUnity P E) (hM : 2 ≤ M) (hMP : 2 * M ≤ P)
    (hq1 : 1 ≤ q) (hqH : q ≤ 4 * fact k * M ^ (k - 1)) (hcop : Nat.gcd a q = 1)
    (hΔ : (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * (4 * fact k * M ^ (k - 1)) ≤ P)
    (hq_big : M < q ^ 4) :
    qPow (weylSum R.ω P M (fun d => r * d ^ k)).normSq (4 * 2 ^ k) ≤
      QRat.ofNat (weylC1 k * M ^ (8 * 2 ^ k - 1)) := by
  let g0 := Nat.gcd q (fact k)
  have hg0_pos : 1 ≤ g0 := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg0_le_f : g0 ≤ fact k := Nat.le_of_dvd (fact_pos k) (Nat.gcd_dvd_right q (fact k))
  let q' := q / g0
  have hqg0 : g0 * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q (fact k))
  have hq'_pos : 1 ≤ q' := by
    cases Nat.eq_zero_or_pos q' with
    | inl h0 => rw [h0, Nat.mul_zero] at hqg0; omega
    | inr hp => exact hp
  have hq'_le_q : q' ≤ q := Nat.div_le_self q g0
  let f' := fact k / g0
  have hfg0 : g0 * f' = fact k := Nat.mul_div_cancel' (Nat.gcd_dvd_right q (fact k))
  have hcop_f' : Nat.gcd f' q' = 1 := by
    have hm := Nat.gcd_mul_left g0 f' q'
    rw [hfg0, hqg0, Nat.gcd_comm] at hm
    have : g0 * 1 = g0 * Nat.gcd f' q' := by rw [Nat.mul_one]; exact hm
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g0) this).symm
  have hcop_a' : Nat.gcd a q' = 1 :=
    Nat.Coprime.coprime_dvd_right ⟨g0, by rw [Nat.mul_comm]; exact hqg0.symm⟩ hcop
  let c := a * f'
  have hcop_c : Nat.gcd c q' = 1 := Nat.Coprime.mul_left hcop_a' hcop_f'
  let j0 := q' / M + 1
  have hj0_pos : 1 ≤ j0 := Nat.succ_le_succ (Nat.zero_le _)
  let N1 := M ^ (k - 1)
  let G : Nat → QRat := fun n =>
    if n ≤ N1 then
      let b := circDist q' (c * n)
      if hb : b ≤ j0 then QRat.ofNat (M * M)
      else QRat.mkPos ((8192 * q' * q' : Nat) : Int) (b * b) (Nat.mul_pos (by dsimp only [b, j0] at hb ⊢; omega) (by dsimp only [b, j0] at hb ⊢; omega))
    else QRat.ofNat (M * M)
  have hG_nn : ∀ n, QRat.zero ≤ G n := by
    intro n; dsimp only [G]
    split
    · split
      · exact qrat_ofNat_nonneg _
      · exact qrat_mkPos_nat_nonneg _ _ _
    · exact qrat_ofNat_nonneg _
  have hbd_hs : ∀ hs : List Nat, hs.length = k - 1 → (∀ h ∈ hs, 1 ≤ h ∧ h < M) →
      ∀ L', L' ≤ M → (weylSum R.ω P L' (fwdDiffList (fun d => r * d ^ k) hs)).normSq ≤ G (1 * prodNat hs) := by
    intro hs hlen hmem L' hL'
    rw [Nat.one_mul]
    have hn_le : prodNat hs ≤ N1 := by
      have hgen : ∀ l : List Nat, (∀ h ∈ l, h < M) → prodNat l ≤ M ^ l.length := by
        intro l; induction l with
        | nil => intro _; simp [prodNat]
        | cons x xs ihx =>
          intro hm; simp only [prodNat, List.length_cons, Nat.pow_succ, Nat.mul_comm (M ^ xs.length) M]
          exact Nat.mul_le_mul (Nat.le_of_lt (hm x (List.mem_cons_self ..)))
            (ihx (fun y hy => hm y (List.mem_cons_of_mem x hy)))
      dsimp only [N1]; rw [← hlen]; exact hgen hs (fun h hh => (hmem h hh).2)
    dsimp only [G]; simp only [hn_le, ↓reduceIte]
    let n := prodNat hs
    let b := circDist q' (c * n)
    split
    · exact QRat.le_trans (weylSum_normSq_le_sq R.unit P L' _) (by
        change ((L' * L' : Nat) : Int) * 1 ≤ ((M * M : Nat) : Int) * 1
        have := Nat.mul_le_mul hL' hL'; omega)
    · rename_i hbj
      have hb_pos : 1 ≤ b := by dsimp only [b, n] at hbj ⊢; omega
      have hfun_eq : (fun t => r * (1 * t + 0) ^ k) = (fun t => r * t ^ k) := by
        funext t; simp
      rcases affine_pow_fwdDiffList_linear hk r 1 0 hs hlen with ⟨C, hC⟩
      rw [hfun_eq, Nat.one_pow, Nat.mul_one] at hC
      have hsum_eq : weylSum R.ω P L' (fwdDiffList (fun d => r * d ^ k) hs) =
          weylSum R.ω P L' (fun x => C + (r * fact k * n) * x) := by
        unfold weylSum; congr 1; funext x; rw [hC x]
      rw [hsum_eq]
      let m := fact k * n
      have hΔ_m : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * m ≤ P := by
        have hm_le : m ≤ fact k * M ^ (k - 1) := Nat.mul_le_mul_left (fact k) hn_le
        have h1 : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * m ≤
            (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * (4 * fact k * M ^ (k - 1)) := by
          have := Nat.mul_le_mul_left (2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r)) hm_le
          grind
        exact Nat.le_trans h1 hΔ
      have hcd_rel : circDist q (a * m) = g0 * b := by
        have ham : a * m = g0 * (c * n) := by dsimp only [m, c]; rw [← hfg0]; grind
        rw [ham, ← hqg0]; dsimp only [b]; unfold circDist
        have hmod : (g0 * (c * n)) % (g0 * q') = g0 * ((c * n) % q') := Nat.mul_mod_mul_left g0 (c * n) q'
        rw [hmod, ← Nat.mul_sub_left_distrib]
        by_cases hle : (c * n) % q' ≤ q' - (c * n) % q'
        · have hle2 : g0 * ((c * n) % q') ≤ g0 * (q' - (c * n) % q') := Nat.mul_le_mul_left g0 hle
          rw [Nat.min_eq_left hle, Nat.min_eq_left hle2]
        · have hle2 : g0 * (q' - (c * n) % q') ≤ g0 * ((c * n) % q') := Nat.mul_le_mul_left g0 (by omega)
          rw [Nat.min_eq_right hle2, Nat.min_eq_right (by omega : q' - (c * n) % q' ≤ (c * n) % q')]
      have hcd_pos : 1 ≤ circDist q (a * m) := by rw [hcd_rel]; exact Nat.mul_pos hg0_pos hb_pos
      rcases circDist_approx_lower (by omega : 1 ≤ P) hq1 hΔ_m hcd_pos with ⟨hcd_lo, hmod_ne⟩
      rw [hcd_rel, ← hqg0] at hcd_lo
      have hbP_le : b * P ≤ 2 * q' * circDist P (r * m) := by
        have h1 : g0 * (b * P) ≤ g0 * (2 * q' * circDist P (r * m)) := by grind
        exact Nat.le_of_mul_le_mul_left h1 hg0_pos
      have hlin := weylSum_linear_sharp hP hE R (C := C) (s := r * m) (L := L') (by omega) hmod_ne
      have hs_eq : r * fact k * n = r * m := by dsimp only [m]; rw [Nat.mul_assoc]
      rw [hs_eq]
      let W := (weylSum R.ω P L' (fun x => C + r * m * x)).normSq
      have hW_nn : QRat.zero ≤ W := GaussRat.normSq_nonneg _
      have hbP_sq : b * b * (P * P) ≤ 4 * q' * q' * (circDist P (r * m) * circDist P (r * m)) := by
        have := Nat.mul_le_mul hbP_le hbP_le; grind
      have hq1 : QRat.ofNat (b * b * (P * P)) * W ≤
          QRat.ofNat (4 * q' * q' * (circDist P (r * m) * circDist P (r * m))) * W :=
        QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hW_nn
            (by change ((_ : Nat) : Int) * 1 ≤ ((_ : Nat) : Int) * 1; have := Int.ofNat_le.mpr hbP_sq; omega)) (QRat.mul_comm_eqv _ _))
      have hre : QRat.ofNat (4 * q' * q' * (circDist P (r * m) * circDist P (r * m))) * W ≈q
          QRat.ofNat (4 * q' * q') * (QRat.ofNat (circDist P (r * m) * circDist P (r * m)) * W) := by
        unfold QRat.eqv QRat.ofNat
        change (((4 * q' * q' * (circDist P (r * m) * circDist P (r * m)) : Nat) : Int) * W.num) *
            ((1 * (1 * W.den) : Nat) : Int) =
          (((4 * q' * q' : Nat) : Int) * (((circDist P (r * m) * circDist P (r * m) : Nat) : Int) * W.num)) *
            ((1 * W.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hq2 := QRat.le_trans (QRat.le_of_eqv_right hq1 hre)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (4 * q' * q')) hlin)
      unfold QRat.mkPos
      change W.num * ((b * b : Nat) : Int) ≤ ((8192 * q' * q' : Nat) : Int) * (W.den : Int)
      change (((b * b * (P * P) : Nat) : Int) * W.num) * ((1 * 1 : Nat) : Int) ≤
        (((4 * q' * q' : Nat) : Int) * ((2048 * P * P : Nat) : Int)) * ((1 * W.den : Nat) : Int) at hq2
      simp only [Int.natCast_mul, Int.natCast_one] at hq2 ⊢
      have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
      have hmulP : ((P : Int) * (P : Int)) * (W.num * ((b : Int) * (b : Int))) ≤
          ((P : Int) * (P : Int)) * (((8192 : Nat) : Int) * (q' : Int) * (q' : Int) * (W.den : Int)) := by grind
      exact Int.le_of_mul_le_mul_left hmulP hP2_pos
  have hdiff_le1 := weylDiffSum_le_tupleProdSum hG_nn (k - 1) M (fun d => r * d ^ k) 1 (Nat.le_refl M) hbd_hs
  have hdiff_le2 := QRat.le_trans hdiff_le1 (tupleProdSum_le_weighted_sum M G hG_nn (k - 1) 1 (by omega))
  have hsumG_le := regime1_bucket_sum_le hk hM hq1 hqH hg0_le_f hqg0 hq'_pos hq'_le_q hcop_c
  rcases regime1_mult_max_8 hk hM with ⟨Cmax, hCmax_ge1, hCmax_le, hCmax_8⟩
  let t := 8 * k * k
  have ht1 : 1 ≤ t := by
    have h1 : 1 ≤ 8 * (k * k) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    have h2 : 8 * k * k = 8 * (k * k) := Nat.mul_assoc 8 k k
    dsimp only [t]; omega
  have hdiff_le3 : weylDiffSum R.ω P (k - 1) M (fun d => r * d ^ k) ≤
      QRat.ofNat (Cmax * (100000 * fact k)) * (QRat.ofNat (M ^ k) + QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega)) := by
    have h1 : rSum (List.range N1) (fun i => QRat.ofNat (countProdEq M (k - 1) (i + 1)) * G (1 * (i + 1))) ≤
        rSum (List.range N1) (fun i => QRat.ofNat Cmax * G (i + 1)) :=
      rSum_le_rSum (List.range N1) fun i hi => by
        rw [Nat.one_mul]
        have hle : QRat.ofNat (countProdEq M (k - 1) (i + 1)) ≤ QRat.ofNat Cmax := by
          change ((_ : Nat) : Int) * 1 ≤ (Cmax : Int) * 1; have := Int.ofNat_le.mpr (hCmax_le i hi); omega
        exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (hG_nn _) hle) (QRat.mul_comm_eqv _ _))
    have h2 := QRat.le_of_eqv_right (QRat.le_trans hdiff_le2 h1) (rSum_mul_left (List.range N1) (QRat.ofNat Cmax) (fun i => G (i + 1)))
    have h3 := QRat.le_trans h2 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg Cmax) hsumG_le)
    have hre : QRat.ofNat Cmax * (QRat.ofNat (100000 * fact k) * (QRat.ofNat (M ^ k) + QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega))) ≈q
        QRat.ofNat (Cmax * (100000 * fact k)) * (QRat.ofNat (M ^ k) + QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega)) := by
      let Y := QRat.ofNat (M ^ k) + QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega)
      unfold QRat.eqv QRat.ofNat
      change ((Cmax : Int) * (((100000 * fact k : Nat) : Int) * Y.num)) * ((1 * Y.den : Nat) : Int) =
        (((Cmax * (100000 * fact k) : Nat) : Int) * Y.num) * ((1 * (1 * Y.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right h3 hre
  have hE_4M2 : 4 * M * M ≤ E := by
    have hM2P : 4 * M * M ≤ P * P := by
      have := Nat.mul_le_mul hMP hMP; grind
    exact Nat.le_trans hM2P hE
  have hiter := weyl_differencing_iterated (by omega : 3 ≤ P) (by omega : 1 ≤ M) hE_4M2 R (k - 1) M
    (fun d => r * d ^ k) (Nat.le_refl M) (by
      intro hs _ x y hxy
      have hfun_eq : (fun t => r * (1 * t + 0) ^ k) = (fun t => r * t ^ k) := by funext t; simp
      rw [← hfun_eq]; exact affine_pow_fwdDiffList_mono r 1 0 k hs x y hxy)
  let W_base := QRat.ofNat (M ^ k) + QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega)
  have hW_nn : QRat.zero ≤ W_base :=
    QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
      (QRat.add_le_add (qrat_ofNat_nonneg (M ^ k)) (qrat_mkPos_nat_nonneg _ _ _))
  have hMk_eq : M ^ (k - 1 + 1) = M ^ k := by rw [Nat.sub_add_cancel (by omega)]
  have h2k_eq : 2 ^ (k - 1 + 1) = 2 ^ k := by rw [Nat.sub_add_cancel (by omega)]
  have hk2_eq : k - 1 + 2 = k + 1 := by omega
  rw [hMk_eq, h2k_eq, hk2_eq] at hiter
  have hsum_comb : QRat.ofNat (M ^ k) + weylDiffSum R.ω P (k - 1) M (fun d => r * d ^ k) ≤
      QRat.ofNat (Cmax * (100001 * fact k)) * W_base := by
    have h1 : QRat.ofNat (M ^ k) ≤ QRat.ofNat (Cmax * fact k) * W_base := by
      have hc1 : 1 ≤ Cmax * fact k := Nat.mul_pos hCmax_ge1 (fact_pos k)
      have ha : QRat.ofNat (M ^ k) ≤ W_base :=
        QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (qrat_mkPos_nat_nonneg _ _ _))
      have hb : QRat.one ≤ QRat.ofNat (Cmax * fact k) := by
        change (1:Int)*1 ≤ ((Cmax * fact k : Nat) : Int) * 1; omega
      exact QRat.le_trans ha (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.one_mul_eqv _))
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hW_nn hb) (QRat.mul_comm_eqv _ _))))
    have h2 := QRat.add_le_add h1 hdiff_le3
    have h3 : QRat.ofNat (Cmax * fact k) * W_base + QRat.ofNat (Cmax * (100000 * fact k)) * W_base ≈q
        QRat.ofNat (Cmax * (100001 * fact k)) * W_base := by
      unfold QRat.eqv QRat.ofNat
      change ((((Cmax * fact k : Nat) : Int) * W_base.num) * ((1 * W_base.den : Nat) : Int) +
        (((Cmax * (100000 * fact k) : Nat) : Int) * W_base.num) * ((1 * W_base.den : Nat) : Int)) * ((1 * W_base.den : Nat) : Int) =
        (((Cmax * (100001 * fact k) : Nat) : Int) * W_base.num) * (((1 * W_base.den) * (1 * W_base.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right h2 h3
  have hcore := QRat.le_trans hiter (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hsum_comb)
  have h8_lhs : qPow (weylSum R.ω P M (fun d => r * d ^ k)).normSq (4 * 2 ^ k) ≈q
      qPow (qPow (weylSum R.ω P M (fun d => r * d ^ k)).normSq (2 ^ (k - 1))) 8 := by
    have heq : 2 ^ (k - 1) * 8 = 4 * 2 ^ k := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
          _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ _
      omega
    rw [← heq]; exact QRat.eqv_symm (qPow_pow_eqv _ _ 8)
  have hp8 := qPow_mono (qPow_nonneg (GaussRat.normSq_nonneg _) _) hcore 8
  have hW8 : qPow W_base 8 ≤ QRat.ofNat (256 * M ^ (8 * k + 6)) := by
    have h1 := qPow2_add_le (qrat_ofNat_nonneg (M ^ k)) (qrat_mkPos_nat_nonneg (M ^ (k + 1)) q (by omega)) 3
    have ht1 : qPow (QRat.ofNat (M ^ k)) 8 ≤ QRat.ofNat (M ^ (8 * k + 6)) := by
      have he := qPow_ofNat_eqv (M ^ k) 8
      rw [← Nat.pow_mul, Nat.mul_comm k 8] at he
      exact QRat.le_of_eqv_left he (by
        change ((M ^ (8 * k) : Nat) : Int) * 1 ≤ ((M ^ (8 * k + 6) : Nat) : Int) * 1
        have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 1 ≤ M) (by omega : 8 * k ≤ 8 * k + 6)); omega)
    have ht2 : qPow (QRat.mkPos ((M ^ (k + 1) : Nat) : Int) q (by omega)) 8 ≤ QRat.ofNat (M ^ (8 * k + 6)) := by
      have hpow_mk : ∀ (a b n : Nat) (hb : 0 < b),
          qPow (QRat.mkPos (a : Nat) b hb) n ≈q QRat.mkPos ((a ^ n : Nat) : Int) (b ^ n) (Nat.pow_pos hb) := by
        intro a b n hb; induction n with
        | zero => unfold qPow QRat.eqv QRat.mkPos QRat.one QRat.ofInt; simp
        | succ r ihr =>
          unfold qPow
          have s1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.mkPos (a : Nat) b hb)) ihr
          have s2 : QRat.mkPos (a : Nat) b hb * QRat.mkPos ((a ^ r : Nat) : Int) (b ^ r) (Nat.pow_pos hb) ≈q
              QRat.mkPos ((a ^ (r + 1) : Nat) : Int) (b ^ (r + 1)) (Nat.pow_pos hb) := by
            unfold QRat.eqv QRat.mkPos
            change ((a : Int) * ((a ^ r : Nat) : Int)) * ((b ^ (r + 1) : Nat) : Int) =
              ((a ^ (r + 1) : Nat) : Int) * ((b * b ^ r : Nat) : Int)
            rw [Nat.pow_succ a r, Nat.pow_succ b r]
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_trans s1 s2
      have hq8 : M ^ 2 ≤ q ^ 8 := by
        have h1' : M ^ 2 ≤ (q ^ 4) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hq_big) 2
        rwa [← Nat.pow_mul] at h1'
      have hnat : (M ^ (k + 1)) ^ 8 ≤ M ^ (8 * k + 6) * q ^ 8 := by
        rw [← Nat.pow_mul, show (k + 1) * 8 = (8 * k + 6) + 2 by omega, Nat.pow_add]
        exact Nat.mul_le_mul_left _ hq8
      refine QRat.le_of_eqv_left (hpow_mk (M ^ (k + 1)) q 8 (by omega)) ?_
      unfold QRat.mkPos QRat.ofNat
      change (((M ^ (k + 1)) ^ 8 : Nat) : Int) * 1 ≤ ((M ^ (8 * k + 6) : Nat) : Int) * ((q ^ 8 : Nat) : Int)
      have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at hi; omega
    have hcomb := QRat.le_trans h1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (QRat.add_le_add ht1 ht2))
    have hfin : QRat.ofNat (2 ^ (2 ^ 3 - 1)) * (QRat.ofNat (M ^ (8 * k + 6)) + QRat.ofNat (M ^ (8 * k + 6))) ≤
        QRat.ofNat (256 * M ^ (8 * k + 6)) := by
      unfold QRat.ofNat
      change (((2 ^ (2 ^ 3 - 1) : Nat) : Int) * (((M ^ (8 * k + 6) : Nat) : Int) * 1 + ((M ^ (8 * k + 6) : Nat) : Int) * 1)) * 1 ≤
        ((256 * M ^ (8 * k + 6) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have : ((2 ^ (2 ^ 3 - 1) : Nat) : Int) = 128 := by decide
      rw [this]; grind
    exact QRat.le_trans hcomb hfin
  let A_coef := weylConst (k - 1) * M ^ (2 ^ k - (k + 1))
  let B_coef := Cmax * (100001 * fact k)
  have hp8_rhs : qPow (QRat.ofNat A_coef * (QRat.ofNat B_coef * W_base)) 8 ≤
      QRat.ofNat (weylC1 k * M ^ (8 * 2 ^ k - 1)) := by
    have hm1 := qPow_mul_eqv (QRat.ofNat A_coef) (QRat.ofNat B_coef * W_base) 8
    have hm2 := qPow_mul_eqv (QRat.ofNat B_coef) W_base 8
    have hA8 := qPow_ofNat_eqv A_coef 8
    have hB8 := qPow_ofNat_eqv B_coef 8
    have heq := QRat.eqv_trans hm1 (QRat.eqv_mul_congr hA8 (QRat.eqv_trans hm2 (QRat.eqv_mul_congr hB8 (QRat.eqv_refl _))))
    have hstep := QRat.le_of_eqv_left heq
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hW8))
    have hnat_fin : A_coef ^ 8 * B_coef ^ 8 * (256 * M ^ (8 * k + 6)) ≤ weylC1 k * M ^ (8 * 2 ^ k - 1) := by
      dsimp only [A_coef, B_coef, weylC1]
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
      have h2k_ge : k + 1 ≤ 2 ^ k := by
        have hgen : ∀ n, n + 1 ≤ 2 ^ n := by
          intro n; induction n with
          | zero => decide
          | succ j ihj => rw [Nat.pow_succ]; omega
        exact hgen k
      have hexp_M : (2 ^ k - (k + 1)) * 8 + 1 + (8 * k + 6) = 8 * 2 ^ k - 1 := by omega
      have hM_comb : M ^ ((2 ^ k - (k + 1)) * 8) * M * M ^ (8 * k + 6) = M ^ (8 * 2 ^ k - 1) := by
        rw [show M ^ ((2 ^ k - (k + 1)) * 8) * M = M ^ ((2 ^ k - (k + 1)) * 8 + 1) by rw [Nat.pow_succ],
            ← Nat.pow_add, hexp_M]
      have h256 : 256 * (100001 * fact k) ^ 8 ≤ (250000 * fact k) ^ 8 := by
        have h1 : 256 = 2 ^ 8 := by decide
        rw [h1, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left (by grind : 2 * (100001 * fact k) ≤ 250000 * fact k) 8
      have hdiv_pow : divConst t ≤ (divConst t) ^ 8 := by
        calc divConst t = (divConst t) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (divConst t) ^ 8 := Nat.pow_le_pow_right (divConst_pos t ht1) (by omega)
      calc (weylConst (k - 1)) ^ 8 * M ^ ((2 ^ k - (k + 1)) * 8) * (Cmax ^ 8 * (100001 * fact k) ^ 8) * (256 * M ^ (8 * k + 6))
          ≤ (weylConst (k - 1)) ^ 8 * M ^ ((2 ^ k - (k + 1)) * 8) * ((divConst t * M) * (100001 * fact k) ^ 8) * (256 * M ^ (8 * k + 6)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCmax_8))
        _ = (weylConst (k - 1)) ^ 8 * (256 * (100001 * fact k) ^ 8) * divConst t * (M ^ ((2 ^ k - (k + 1)) * 8) * M * M ^ (8 * k + 6)) := by grind
        _ ≤ (weylConst (k - 1)) ^ 8 * (250000 * fact k) ^ 8 * (divConst t) ^ 8 * M ^ (8 * 2 ^ k - 1) := by
            rw [hM_comb]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h256) hdiv_pow)
        _ = (weylConst (k - 1) * (250000 * fact k) * divConst t) ^ 8 * M ^ (8 * 2 ^ k - 1) := by
            rw [← Nat.mul_pow, ← Nat.mul_pow]
    refine QRat.le_trans hstep ?_
    unfold QRat.ofNat
    change (((A_coef ^ 8 : Nat) : Int) * (((B_coef ^ 8 : Nat) : Int) * ((256 * M ^ (8 * k + 6) : Nat) : Int))) * 1 ≤
      ((weylC1 k * M ^ (8 * 2 ^ k - 1) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hi := Int.ofNat_le.mpr hnat_fin; simp only [Int.natCast_mul] at hi; grind
  exact QRat.le_of_eqv_left h8_lhs (QRat.le_trans hp8 hp8_rhs)

end Wave8Apex.AllPowerSarkozyZ
