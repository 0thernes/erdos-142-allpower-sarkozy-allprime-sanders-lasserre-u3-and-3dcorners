/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Wave8Apex.AllPowerWeylArcs

/-!
# Pillar 1 Crown (`R365`): Unconditional Zero-Mathlib All-Degree `k ≥ 2` Furstenberg–Sárközy over `ℤ`

Builds directly on our zero-Mathlib `ℚ[i]` rational Fourier engine (`ExactRat`, `RationalFourier`,
`RationalDFT`) and our 3-regime all-degree `k ≥ 2` Hardy–Littlewood–Weyl minor-arc circle-method
engine (`WeylDifferencing`, `AllPowerSarkozyZ`, `AllPowerWeylArcs`) to prove, for **every** integer
degree `k ≥ 2`, an unconditional, zero-Mathlib, zero-`Real`/zero-`Complex` quantitative
Furstenberg–Sárközy theorem over `ℤ`:
- `furstenberg_sarkozy_all_k_quantitative_Z`:
  `∀ k ≥ 2, ∀ N ≥ 2, ∀ A, IsPowerDiffFree k A N → (countSet A N) ^ (2 ^ (k + 2)) * Nat.log2 N ≤ C_FS_pow k * N ^ (2 ^ (k + 2))`
- `furstenberg_sarkozy_all_k_density_zero`:
  `∀ k ≥ 2, ∀ ε_den ≥ 1, ∃ N0 ≥ 2, ∀ N ≥ N0, ∀ A, IsPowerDiffFree k A N → countSet A N * ε_den ≤ N`
- `furstenberg_sarkozy_cubic_Z` (`k = 3`, cube-difference-free sets over `ℤ`),
- `furstenberg_sarkozy_quartic_Z` (`k = 4`, fourth-power-difference-free sets over `ℤ`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats` overrides, zero Mathlib.
-/

namespace Wave8Apex.AllPowerSarkozyCrown

open Wave8Apex
open Wave8Apex.RationalFourier
open Wave8Apex.RationalDFT
open Wave8Apex.WeylDifferencing
open Wave8Apex.AllPowerSarkozyZ
open Wave8Apex.AllPowerWeylArcs

/-! ### Section 1: `k`-th-Power-Difference-Free Sets, Exact Binary `k`-th Root, & Elementary `Nat` Bounds -/

/-- `A ⊆ [0, N)` contains no two elements differing by a nonzero `k`-th power `d ^ k` (`d ≥ 1`). -/
def IsPowerDiffFree (k : Nat) (A : Nat → Bool) (N : Nat) : Prop :=
  ∀ x y d : Nat, x < N → y < N → 1 ≤ d → A x = true → A y = true → x + d ^ k ≠ y

/-- Cardinality of `A ∩ [0, N)`. -/
def countSet (A : Nat → Bool) (N : Nat) : Nat :=
  ((List.range N).filter A).length

theorem countSet_le (A : Nat → Bool) (N : Nat) : countSet A N ≤ N := by
  unfold countSet
  have h1 : ((List.range N).filter A).length ≤ (List.range N).length := List.length_filter_le _ _
  rwa [List.length_range] at h1

/-- Shifting and dilating by `q0 ^ k` (`q0 ≥ 1`) preserves `IsPowerDiffFree k`! -/
theorem IsPowerDiffFree.shift_scale_pow {k : Nat} {A : Nat → Bool} {N x0 q0 L : Nat}
    (hfree : IsPowerDiffFree k A N) (hq0 : 1 ≤ q0) (hbd : x0 + q0 ^ k * L ≤ N) :
    IsPowerDiffFree k (fun j => A (x0 + q0 ^ k * j)) L := by
  intro j1 j2 d hj1 hj2 hd hA1 hA2 heq
  have hqk_pos : 1 ≤ q0 ^ k := Nat.one_le_pow k q0 hq0
  have hx1 : x0 + q0 ^ k * j1 < N := by
    have h1 : q0 ^ k * (j1 + 1) ≤ q0 ^ k * L := Nat.mul_le_mul_left _ (by omega)
    have h2 : q0 ^ k * j1 + q0 ^ k = q0 ^ k * (j1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hx2 : x0 + q0 ^ k * j2 < N := by
    have h1 : q0 ^ k * (j2 + 1) ≤ q0 ^ k * L := Nat.mul_le_mul_left _ (by omega)
    have h2 : q0 ^ k * j2 + q0 ^ k = q0 ^ k * (j2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hqd : 1 ≤ q0 * d := Nat.mul_pos hq0 hd
  have hpow : x0 + q0 ^ k * j1 + (q0 * d) ^ k = x0 + q0 ^ k * j2 := by
    rw [Nat.mul_pow, ← heq, Nat.mul_add, Nat.add_assoc]
  exact hfree (x0 + q0 ^ k * j1) (x0 + q0 ^ k * j2) (q0 * d) hx1 hx2 hqd hA1 hA2 hpow

theorem countSet_add (A : Nat → Bool) (a b : Nat) :
    countSet A (a + b) = countSet A a + countSet (fun j => A (a + j)) b := by
  unfold countSet
  induction b with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ (n := m), List.filter_append, List.filter_append,
        List.length_append, List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    cases A (a + m) <;> simp <;> omega

theorem countSet_half_exists (A : Nat → Bool) (N : Nat) :
    let H := N / 2
    ∃ A' : Nat → Bool,
      ((∀ j, A' j = A j) ∨ (∀ j, A' j = A (H + j))) ∧
      countSet A N ≤ 2 * countSet A' H + 1 := by
  dsimp only
  let H := N / 2
  have hN : N = H + H + N % 2 := by dsimp only [H]; omega
  have h1 : countSet A N = countSet A H + countSet (fun j => A (H + j)) H + countSet (fun j => A (H + H + j)) (N % 2) := by
    conv => lhs; rw [hN]
    rw [countSet_add, countSet_add]
  have hrem : countSet (fun j => A (H + H + j)) (N % 2) ≤ 1 :=
    Nat.le_trans (countSet_le _ _) (by omega)
  by_cases hcmp : countSet A H ≤ countSet (fun j => A (H + j)) H
  · refine ⟨fun j => A (H + j), Or.inr (fun _ => rfl), ?_⟩
    change countSet A N ≤ 2 * countSet (fun j => A (H + j)) H + 1; omega
  · refine ⟨A, Or.inl (fun _ => rfl), ?_⟩
    change countSet A N ≤ 2 * countSet A H + 1; omega

theorem rSum_ind_eq_countSet (A : Nat → Bool) (N : Nat) :
    rSum (List.range N) (fun x => if A x then QRat.one else QRat.zero) ≈q QRat.ofNat (countSet A N) := by
  unfold countSet
  induction N with
  | zero => simp only [List.range_zero, rSum, List.filter_nil, List.length_nil]; exact QRat.eqv_refl _
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    have h1 := rSum_append (List.range m) [m] (fun x => if A x then QRat.one else QRat.zero)
    simp only [rSum, List.filter_cons, List.filter_nil] at h1 ⊢
    cases hAm : A m
    · simp only [hAm, Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero] at h1 ⊢
      exact QRat.eqv_trans h1 (QRat.eqv_trans (QRat.eqv_add_congr ih (QRat.add_zero_eqv QRat.zero)) (QRat.add_zero_eqv _))
    · simp only [hAm, ite_true, List.length_cons, List.length_nil, Nat.zero_add] at h1 ⊢
      have hadd : QRat.ofNat ((List.range m).filter A).length + QRat.one ≈q
          QRat.ofNat (((List.range m).filter A).length + 1) := by
        unfold QRat.eqv QRat.ofNat QRat.one
        let c := ((List.range m).filter A).length
        change ((c : Int) * 1 + 1 * 1) * 1 = ((c + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans h1 (QRat.eqv_trans (QRat.eqv_add_congr ih (QRat.add_zero_eqv QRat.one)) hadd)

/-- Exact binary-search integer `k`-th root `kthRoot k n` satisfying `r ^ k ≤ n < (r + 1) ^ k`. -/
def kthRootAux (k n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid ^ k ≤ n then kthRootAux k n fuel mid hi
      else kthRootAux k n fuel lo mid
    else lo

def kthRoot (k n : Nat) : Nat :=
  kthRootAux k n (Nat.log2 (n + 1) + 2) 0 (n + 1)

theorem kthRoot_spec {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    (kthRoot k n) ^ k ≤ n ∧ n < (kthRoot k n + 1) ^ k := by
  have hinv : ∀ fuel lo hi, lo ^ k ≤ n → n < hi ^ k → lo < hi → hi - lo ≤ 2 ^ fuel →
      (kthRootAux k n fuel lo hi) ^ k ≤ n ∧ n < (kthRootAux k n fuel lo hi + 1) ^ k := by
    intro fuel; induction fuel with
    | zero =>
      intro lo hi hlo hhi hlt hspan
      simp only [kthRootAux]
      have h1 : hi = lo + 1 := by simp only [Nat.pow_zero] at hspan; omega
      rw [← h1]; exact ⟨hlo, hhi⟩
    | succ f ihf =>
      intro lo hi hlo hhi hlt hspan
      simp only [kthRootAux]
      by_cases hgap : lo + 1 < hi
      · simp only [hgap, ↓reduceIte]
        let mid := (lo + hi) / 2
        have hmid_lo : lo < mid := by dsimp only [mid]; omega
        have hmid_hi : mid < hi := by dsimp only [mid]; omega
        have hpow2 : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        by_cases hm : ((lo + hi) / 2) ^ k ≤ n
        · simp only [hm, ↓reduceIte]
          exact ihf mid hi hm hhi hmid_hi (by dsimp only [mid]; omega)
        · simp only [hm, ↓reduceIte]
          exact ihf lo mid hlo (by dsimp only [mid]; omega) hmid_lo (by dsimp only [mid]; omega)
      · simp only [hgap, ↓reduceIte]
        have h1 : hi = lo + 1 := by omega
        rw [← h1]; exact ⟨hlo, hhi⟩
  unfold kthRoot
  have h0 : 0 ^ k ≤ n := by
    have : 0 ^ k = 0 := Nat.zero_pow (by omega)
    omega
  have hhi : n < (n + 1) ^ k := by
    have : n + 1 ≤ (n + 1) ^ k := by
      calc n + 1 = (n + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hspan : n + 1 - 0 ≤ 2 ^ (Nat.log2 (n + 1) + 2) := by
    have h1 : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self (Nat.log2 (n + 1)))
    have h2 : 2 ^ (Nat.log2 (n + 1) + 1) ≤ 2 ^ (Nat.log2 (n + 1) + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact hinv (Nat.log2 (n + 1) + 2) 0 (n + 1) h0 hhi (by omega) hspan

theorem nat_pow_lt_pow_left {a b k : Nat} (hk : 1 ≤ k) (hab : a < b) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ m ihm =>
    cases m with
    | zero => simpa only [Nat.zero_add, Nat.pow_one] using hab
    | succ r =>
      have hrec := ihm (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_lt hrec hab

theorem nat_le_of_pow_le {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have := nat_pow_lt_pow_left hk (show b < a by omega)
    omega

theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hb0 : b ≠ 0 := by omega
    exact (Nat.le_log2 hb0).mpr (Nat.le_trans ((Nat.le_log2 ha0).mp (Nat.le_refl _)) h)

theorem nat_log2_div2 {N : Nat} (hN : 2 ≤ N) : Nat.log2 (N / 2) + 1 = Nat.log2 N := by
  conv => rhs; rw [Nat.log2_def]
  split <;> omega

theorem nat_le_log2_of_pow_le {k n : Nat} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  have hpos : n ≠ 0 := by have := Nat.one_le_pow k 2 (by omega); omega
  exact (Nat.le_log2 hpos).mpr h

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; have := Nat.one_le_pow m 2 (by omega); omega

theorem nat_log2_lt_self {n : Nat} (hn : 1 ≤ n) : Nat.log2 n < n := by
  by_cases h1 : n = 1
  · subst h1; decide
  · have hpow : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
    have hlt : ∀ m, m < 2 ^ m := by
      intro m; induction m with
      | zero => decide
      | succ j ih => rw [Nat.pow_succ]; omega
    exact Nat.lt_of_lt_of_le (hlt (Nat.log2 n)) hpow

/-- `fact n ≤ n ^ n` for all `n ≥ 1`. -/
theorem fact_le_pow_self {n : Nat} (_hn : 1 ≤ n) : fact n ≤ n ^ n := by
  have hgen : ∀ m, m ≤ n → fact m ≤ n ^ m := by
    intro m; induction m with
    | zero => intro _; simp [fact]
    | succ r ihr =>
      intro hr
      simp only [fact, Nat.pow_succ, Nat.mul_comm (n ^ r) n]
      exact Nat.mul_le_mul hr (ihr (by omega))
  exact hgen n (Nat.le_refl n)

/-- Pure-elementary bound `lcmRange Q ≤ 2 ^ (Q * Q)` (zero prime-number theory needed!). -/
theorem lcmRange_le_pow2_sq {Q : Nat} (hQ : 1 ≤ Q) : lcmRange Q ≤ 2 ^ (Q * Q) := by
  calc lcmRange Q ≤ fact Q := lcmRange_le_fact Q
    _ ≤ Q ^ Q := fact_le_pow_self hQ
    _ ≤ (2 ^ Q) ^ Q := Nat.pow_le_pow_left (nat_le_two_pow Q) Q
    _ = 2 ^ (Q * Q) := (Nat.pow_mul 2 Q Q).symm

/-- Bernoulli lower bound for Case-1 halving: `a ^ m ≤ (a - 1) ^ m + m * a ^ (m - 1)` for `a ≥ 1`. -/
theorem nat_pow_le_pred_pow_add {a : Nat} (ha : 1 ≤ a) :
    ∀ m, 1 ≤ m → a ^ m ≤ (a - 1) ^ m + m * a ^ (m - 1) := by
  intro m hm; induction m with
  | zero => omega
  | succ r ihr =>
    cases r with
    | zero => simp; omega
    | succ s =>
      have hrec := ihr (by omega)
      simp only [Nat.add_sub_cancel] at hrec
      have ha_eq : a = (a - 1) + 1 := by omega
      have h1 : a ^ (s + 2) = a * a ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : a * ((a - 1) ^ (s + 1) + (s + 1) * a ^ s) =
          (a - 1) ^ (s + 2) + (a - 1) ^ (s + 1) + (s + 1) * a ^ (s + 1) := by
        calc a * ((a - 1) ^ (s + 1) + (s + 1) * a ^ s)
            = a * (a - 1) ^ (s + 1) + a * ((s + 1) * a ^ s) := Nat.mul_add ..
          _ = ((a - 1) + 1) * (a - 1) ^ (s + 1) + (s + 1) * (a ^ s * a) := by
              conv => lhs; arg 1; rw [ha_eq]
              congr 1; grind
          _ = (a - 1) * (a - 1) ^ (s + 1) + (a - 1) ^ (s + 1) + (s + 1) * a ^ (s + 1) := by
              rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_succ]
          _ = (a - 1) ^ (s + 2) + (a - 1) ^ (s + 1) + (s + 1) * a ^ (s + 1) := by
              rw [Nat.pow_succ (a - 1) (s + 1), Nat.mul_comm]
      have h3 : (a - 1) ^ (s + 1) ≤ a ^ (s + 1) := Nat.pow_le_pow_left (by omega) (s + 1)
      have h4 := Nat.mul_le_mul_left a hrec
      rw [← h1, h2] at h4
      have h5 : (s + 2) * a ^ (s + 1) = a ^ (s + 1) + (s + 1) * a ^ (s + 1) := by
        rw [show s + 2 = 1 + (s + 1) by omega, Nat.add_mul, Nat.one_mul]
      rw [show s + 1 + 1 = s + 2 by omega, show s + 2 - 1 = s + 1 by omega]
      omega

/-! ### Section 2: Balanced Function, Shifted Convolution, Plancherel, & Major-Arc Kernel -/

def balFn (A : Nat → Bool) (N : Nat) (hN : 0 < N) (x : Nat) : QRat :=
  if x < N then
    (if A x then QRat.one else QRat.zero) - QRat.mkPos (countSet A N : Nat) N hN
  else QRat.zero

def ofQRat (q : QRat) : GaussRat := ⟨q, QRat.zero⟩

def shiftConv (P : Nat) (f : Nat → GaussRat) (shifts : List Nat) (x : Nat) : GaussRat :=
  gSum shifts (fun s => f ((x + s) % P))

def shiftKernel (ω : GaussRat) (P : Nat) (shifts : List Nat) (r : Nat) : GaussRat :=
  gSum shifts (fun s => χ ω P (r * s))

private theorem gSum_im_eqv (l : List Nat) (f : Nat → GaussRat) :
    (gSum l f).im ≈q rSum l (fun x => (f x).im) := by
  induction l with
  | nil => exact QRat.eqv_refl _
  | cons a t ih => simp only [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih

private theorem gSum_reindex_range (P : Nat) (σ τ : Nat → Nat)
    (hσ_lt : ∀ i, i < P → σ i < P) (hτ_lt : ∀ j, j < P → τ j < P)
    (hστ : ∀ i, i < P → τ (σ i) = i) (hτσ : ∀ j, j < P → σ (τ j) = j)
    (f : Nat → GaussRat) :
    gSum (List.range P) (fun i => f (σ i)) ≈g gSum (List.range P) f :=
  ⟨QRat.eqv_trans (gSum_re_eqv (List.range P) (fun i => f (σ i)))
    (QRat.eqv_trans (rSum_reindex_range P σ τ hσ_lt hτ_lt hστ hτσ (fun x => (f x).re))
      (QRat.eqv_symm (gSum_re_eqv (List.range P) f))),
   QRat.eqv_trans (gSum_im_eqv (List.range P) (fun i => f (σ i)))
    (QRat.eqv_trans (rSum_reindex_range P σ τ hσ_lt hτ_lt hστ hτσ (fun x => (f x).im))
      (QRat.eqv_symm (gSum_im_eqv (List.range P) f)))⟩

private theorem rSum_neg (l : List Nat) (g : Nat → QRat) :
    rSum l (fun x => -(g x)) ≈q -(rSum l g) := by
  induction l with
  | nil => exact QRat.eqv_refl _
  | cons u t ih =>
    simp only [rSum]
    have hna : ∀ p q : QRat, -p + -q ≈q -(p + q) := by
      intro p q; unfold QRat.eqv
      change ((-p.num) * (q.den : Int) + (-q.num) * (p.den : Int)) * ((p.den * q.den : Nat) : Int) =
        (-(p.num * (q.den : Int) + q.num * (p.den : Int))) * ((p.den * q.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) (hna _ _)

private theorem qrat_sub_tel (a b c : QRat) : (a - b) + (b - c) ≈q a - c := by
  unfold QRat.eqv
  change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
      (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
    (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

private theorem abs_re_mul_conj_sub_le {a u v : GaussRat} {A δ : QRat}
    (hA_nn : QRat.zero ≤ A) (hδ_nn : QRat.zero ≤ δ)
    (ha : a.normSq ≤ A * A) (huv : (u - v).normSq ≤ δ * δ) :
    (a * u.conj).re - (a * v.conj).re ≤ A * δ ∧
    (a * v.conj).re - (a * u.conj).re ≤ A * δ := by
  let z := a * (u - v).conj
  have hdiff : (a * u.conj).re - (a * v.conj).re ≈q z.re := by
    dsimp only [z]; unfold GaussRat.conj QRat.eqv
    change (((a.re.num * u.re.num) * ((a.im.den * u.im.den : Nat) : Int) -
        (a.im.num * (-u.im.num)) * ((a.re.den * u.re.den : Nat) : Int)) * (((a.re.den * v.re.den) * (a.im.den * v.im.den) : Nat) : Int) -
      ((a.re.num * v.re.num) * ((a.im.den * v.im.den : Nat) : Int) -
        (a.im.num * (-v.im.num)) * ((a.re.den * v.re.den : Nat) : Int)) * (((a.re.den * u.re.den) * (a.im.den * u.im.den) : Nat) : Int)) *
        (((a.re.den * (u.re.den * v.re.den)) * (a.im.den * (u.im.den * v.im.den)) : Nat) : Int) =
      ((a.re.num * (u.re.num * (v.re.den : Int) - v.re.num * (u.re.den : Int))) * ((a.im.den * (u.im.den * v.im.den) : Nat) : Int) -
        (a.im.num * (-(u.im.num * (v.im.den : Int) - v.im.num * (u.im.den : Int)))) * ((a.re.den * (u.re.den * v.re.den) : Nat) : Int)) *
        ((((a.re.den * u.re.den) * (a.im.den * u.im.den)) * ((a.re.den * v.re.den) * (a.im.den * v.im.den)) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have hconj_n : (u - v).conj.normSq ≈q (u - v).normSq := by
    unfold GaussRat.conj GaussRat.normSq
    have hneg : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
      intro q; unfold QRat.eqv
      change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)
  have hz_ns : z.normSq ≤ (A * δ) * (A * δ) := by
    have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg a) (QRat.le_of_eqv_left hconj_n huv)
    have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg δ) ha) (QRat.mul_comm_eqv _ _))
    have hre : (A * A) * (δ * δ) ≈q (A * δ) * (A * δ) := by
      unfold QRat.eqv
      change ((A.num * A.num) * (δ.num * δ.num)) * (((A.den * δ.den) * (A.den * δ.den) : Nat) : Int) =
        ((A.num * δ.num) * (A.num * δ.num)) * (((A.den * A.den) * (δ.den * δ.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.le_of_eqv_left (normSq_mul a (u - v).conj) (QRat.le_of_eqv_right (QRat.le_trans h1 h2) hre)
  have hAd_nn : QRat.zero ≤ A * δ := by
    have h0 : QRat.zero ≈q A * QRat.zero := by
      unfold QRat.eqv QRat.zero; change 0 * ((A.den * 1 : Nat) : Int) = (A.num * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left hA_nn hδ_nn)
  have habs := abs_re_le_of_normSq_le hAd_nn hz_ns
  refine ⟨QRat.le_of_eqv_left hdiff habs.2, ?_⟩
  have hneg_eq : (a * v.conj).re - (a * u.conj).re ≈q -z.re := by
    have hflip : ∀ x y : QRat, y - x ≈q -(x - y) := by
      intro x y; unfold QRat.eqv
      change (y.num * (x.den : Int) - x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int) =
        (-(x.num * (y.den : Int) - y.num * (x.den : Int))) * ((y.den * x.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans (hflip _ _) (QRat.eqv_neg_congr hdiff)
  have hneg_le : -z.re ≤ A * δ := by
    have h1 := habs.1; let B := A * δ
    change (-B.num) * (z.re.den : Int) ≤ z.re.num * (B.den : Int) at h1
    change (-z.re.num) * (B.den : Int) ≤ B.num * (z.re.den : Int); grind
  exact QRat.le_of_eqv_left hneg_eq hneg_le

private theorem abs_normSq_sub_le {u v : GaussRat} {B δ : QRat}
    (hB_nn : QRat.zero ≤ B) (hδ_nn : QRat.zero ≤ δ)
    (hu : u.normSq ≤ B * B) (hv : v.normSq ≤ B * B) (huv : (u - v).normSq ≤ δ * δ) :
    u.normSq - v.normSq ≤ QRat.ofNat 2 * B * δ ∧
    v.normSq - u.normSq ≤ QRat.ofNat 2 * B * δ := by
  let z := (u + v) * (u - v).conj
  have hid : u.normSq - v.normSq ≈q z.re := by
    dsimp only [z]; unfold GaussRat.normSq GaussRat.conj QRat.eqv
    change (((u.re.num * u.re.num) * ((u.im.den * u.im.den : Nat) : Int) + (u.im.num * u.im.num) * ((u.re.den * u.re.den : Nat) : Int)) *
          (((v.re.den * v.re.den) * (v.im.den * v.im.den) : Nat) : Int) -
        ((v.re.num * v.re.num) * ((v.im.den * v.im.den : Nat) : Int) + (v.im.num * v.im.num) * ((v.re.den * v.re.den : Nat) : Int)) *
          (((u.re.den * u.re.den) * (u.im.den * u.im.den) : Nat) : Int)) *
        ((((u.re.den * v.re.den) * (u.re.den * v.re.den)) * ((u.im.den * v.im.den) * (u.im.den * v.im.den)) : Nat) : Int) =
      (((u.re.num * (v.re.den : Int) + v.re.num * (u.re.den : Int)) * (u.re.num * (v.re.den : Int) - v.re.num * (u.re.den : Int))) *
          (((u.im.den * v.im.den) * (u.im.den * v.im.den) : Nat) : Int) -
        ((u.im.num * (v.im.den : Int) + v.im.num * (u.im.den : Int)) * (-(u.im.num * (v.im.den : Int) - v.im.num * (u.im.den : Int)))) *
          (((u.re.den * v.re.den) * (u.re.den * v.re.den) : Nat) : Int)) *
        ((((u.re.den * u.re.den) * (u.im.den * u.im.den)) * ((v.re.den * v.re.den) * (v.im.den * v.im.den)) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have hsum_bd : (u + v).normSq ≤ (QRat.ofNat 2 * B) * (QRat.ofNat 2 * B) := by
    have h1 := QRat.le_trans (normSq_add_le_two u v)
      (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hu)
                       (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hv))
    have h2 : QRat.ofInt 2 * (B * B) + QRat.ofInt 2 * (B * B) ≈q (QRat.ofNat 2 * B) * (QRat.ofNat 2 * B) := by
      unfold QRat.eqv QRat.ofInt QRat.ofNat
      change ((2 * (B.num * B.num)) * ((1 * (B.den * B.den) : Nat) : Int) +
          (2 * (B.num * B.num)) * ((1 * (B.den * B.den) : Nat) : Int)) * (((1 * B.den) * (1 * B.den) : Nat) : Int) =
        ((2 * B.num) * (2 * B.num)) * (((1 * (B.den * B.den)) * (1 * (B.den * B.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right h1 h2
  have h2B_nn : QRat.zero ≤ QRat.ofNat 2 * B := by
    have h0 : QRat.zero ≈q QRat.ofNat 2 * QRat.zero := by
      unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (2 * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hB_nn)
  have hconj_n : (u - v).conj.normSq ≈q (u - v).normSq := by
    unfold GaussRat.conj GaussRat.normSq
    have hneg : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
      intro q; unfold QRat.eqv
      change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)
  have hz_ns : z.normSq ≤ (QRat.ofNat 2 * B * δ) * (QRat.ofNat 2 * B * δ) := by
    have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (u + v)) (QRat.le_of_eqv_left hconj_n huv)
    have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (QRat.sq_nonneg δ) hsum_bd) (QRat.mul_comm_eqv _ _))
    have hre : ((QRat.ofNat 2 * B) * (QRat.ofNat 2 * B)) * (δ * δ) ≈q
        (QRat.ofNat 2 * B * δ) * (QRat.ofNat 2 * B * δ) := by
      let C := QRat.ofNat 2 * B; unfold QRat.eqv
      change ((C.num * C.num) * (δ.num * δ.num)) * (((C.den * δ.den) * (C.den * δ.den) : Nat) : Int) =
        ((C.num * δ.num) * (C.num * δ.num)) * (((C.den * C.den) * (δ.den * δ.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.le_of_eqv_left (normSq_mul (u + v) (u - v).conj) (QRat.le_of_eqv_right (QRat.le_trans h1 h2) hre)
  have h2Bd_nn : QRat.zero ≤ QRat.ofNat 2 * B * δ := by
    have h0 : QRat.zero ≈q (QRat.ofNat 2 * B) * QRat.zero := by
      let C := QRat.ofNat 2 * B; unfold QRat.eqv QRat.zero
      change 0 * ((C.den * 1 : Nat) : Int) = (C.num * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left h2B_nn hδ_nn)
  have habs := abs_re_le_of_normSq_le h2Bd_nn hz_ns
  refine ⟨QRat.le_of_eqv_left hid habs.2, ?_⟩
  have hneg_eq : v.normSq - u.normSq ≈q -z.re := by
    have hflip : ∀ x y : QRat, y - x ≈q -(x - y) := by
      intro x y; unfold QRat.eqv
      change (y.num * (x.den : Int) - x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int) =
        (-(x.num * (y.den : Int) - y.num * (x.den : Int))) * ((y.den * x.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans (hflip _ _) (QRat.eqv_neg_congr hid)
  have hneg_le : -z.re ≤ QRat.ofNat 2 * B * δ := by
    have h1 := habs.1; let C := QRat.ofNat 2 * B * δ
    change (-C.num) * (z.re.den : Int) ≤ z.re.num * (C.den : Int) at h1
    change (-z.re.num) * (C.den : Int) ≤ C.num * (z.re.den : Int); grind
  exact QRat.le_of_eqv_left hneg_eq hneg_le

theorem dft_shift_conv_approx {P E : Nat} (hP : 3 ≤ P) (_hE : 1 ≤ E) (R : RatRootOfUnity P E)
    (f : Nat → GaussRat) (hf1 : ∀ x, x < P → (f x).normSq ≤ QRat.one)
    (shifts : List Nat) (r : Nat) :
    QRat.ofNat (E * E) *
      (dft R.ω P (shiftConv P f shifts) r - dft R.ω P f r * (shiftKernel R.ω P shifts r).conj).normSq ≤
      QRat.ofNat (4 * P * P * shifts.length * shifts.length) := by
  have hdft_eq : dft R.ω P (shiftConv P f shifts) r ≈g
      gSum shifts (fun s => gSum (List.range P) (fun u => f u * χ R.ω P (r * ((u + P - s % P) % P)))) := by
    unfold dft shiftConv
    have s1 := gSum_eqv_congr (List.range P) fun x _ =>
      GaussRat.eqv_symm (gSum_mul_right shifts (fun s => f ((x + s) % P)) (χ R.ω P (r * x)))
    have s2 := gSum_swap (List.range P) shifts (fun x s => f ((x + s) % P) * χ R.ω P (r * x))
    have s3 := gSum_eqv_congr shifts fun s _ => by
      let sm := s % P
      have hsm_lt : sm < P := Nat.mod_lt s (by omega)
      have hbij := gSum_reindex_range P
        (fun u => (u + P - sm) % P) (fun x => (x + sm) % P)
        (fun u _ => Nat.mod_lt _ (by omega))
        (fun x _ => Nat.mod_lt _ (by omega))
        (fun u hu => by
          have h1 : ((u + P - sm) % P + sm) % P = u % P := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show u + P - sm + sm = u + P by omega, Nat.add_mod_right]
          rw [h1, Nat.mod_eq_of_lt hu])
        (fun x hx => by
          have h1 : ((x + sm) % P + P - sm) % P = x % P := by
            by_cases hlt : x + sm < P
            · rw [Nat.mod_eq_of_lt hlt, show x + sm + P - sm = x + P by omega, Nat.add_mod_right]
            · have hsub : (x + sm) % P = x + sm - P := by
                have hs : x + sm = (x + sm - P) + P := by omega
                calc (x + sm) % P = ((x + sm - P) + P) % P := by rw [← hs]
                  _ = (x + sm - P) % P := Nat.add_mod_right _ _
                  _ = x + sm - P := Nat.mod_eq_of_lt (by omega)
              rw [hsub, show x + sm - P + P - sm = x by omega]
          rw [h1, Nat.mod_eq_of_lt hx])
        (fun x => f ((x + s) % P) * χ R.ω P (r * x))
      have harg : ∀ u ∈ List.range P,
          f (((u + P - sm) % P + s) % P) * χ R.ω P (r * ((u + P - sm) % P)) ≈g
          f u * χ R.ω P (r * ((u + P - sm) % P)) := by
        intro u hu; rw [List.mem_range] at hu
        have hu_eq : ((u + P - sm) % P + s) % P = u := by
          calc ((u + P - sm) % P + s) % P
              = ((u + P - sm) % P % P + s % P) % P := Nat.add_mod _ _ _
            _ = ((u + P - sm) % P + sm % P) % P := by rw [Nat.mod_mod, show s % P = sm from rfl, Nat.mod_eq_of_lt hsm_lt]
            _ = (u + P - sm + sm) % P := (Nat.add_mod _ _ _).symm
            _ = (u + P) % P := by rw [show u + P - sm + sm = u + P by omega]
            _ = u % P := Nat.add_mod_right u P
            _ = u := Nat.mod_eq_of_lt hu
        rw [hu_eq]; exact GaussRat.eqv_refl _
      exact GaussRat.eqv_trans (GaussRat.eqv_symm hbij) (gSum_eqv_congr (List.range P) harg)
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
  have hprod_eq : dft R.ω P f r * (shiftKernel R.ω P shifts r).conj ≈g
      gSum shifts (fun s => gSum (List.range P) (fun u => f u * (χ R.ω P (r * u) * (χ R.ω P (r * s)).conj))) := by
    unfold dft shiftKernel
    have s1 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (gSum (List.range P) (fun u => f u * χ R.ω P (r * u))))
      (gSum_conj shifts (fun s => χ R.ω P (r * s)))
    have s2 := GaussRat.eqv_symm (gSum_mul_left shifts (gSum (List.range P) (fun u => f u * χ R.ω P (r * u)))
      (fun s => (χ R.ω P (r * s)).conj))
    have s3 := gSum_eqv_congr shifts fun s _ =>
      GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_mul_right (List.range P) (fun u => f u * χ R.ω P (r * u)) (χ R.ω P (r * s)).conj))
        (gSum_eqv_congr (List.range P) fun u _ => GaussRat.mul_assoc_eqv (f u) (χ R.ω P (r * u)) (χ R.ω P (r * s)).conj)
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
  let D : Nat → Nat → GaussRat := fun s u =>
    f u * (χ R.ω P (r * ((u + P - s % P) % P)) - χ R.ω P (r * u) * (χ R.ω P (r * s)).conj)
  have hdiff_eq : dft R.ω P (shiftConv P f shifts) r - dft R.ω P f r * (shiftKernel R.ω P shifts r).conj ≈g
      gSum shifts (fun s => gSum (List.range P) (fun u => D s u)) := by
    have s1 := GaussRat.eqv_sub_congr hdft_eq hprod_eq
    have s2 := GaussRat.eqv_symm (gSum_sub shifts
      (fun s => gSum (List.range P) (fun u => f u * χ R.ω P (r * ((u + P - s % P) % P))))
      (fun s => gSum (List.range P) (fun u => f u * (χ R.ω P (r * u) * (χ R.ω P (r * s)).conj))))
    have s3 := gSum_eqv_congr shifts fun s _ =>
      GaussRat.eqv_trans
        (GaussRat.eqv_symm (gSum_sub (List.range P)
          (fun u => f u * χ R.ω P (r * ((u + P - s % P) % P)))
          (fun u => f u * (χ R.ω P (r * u) * (χ R.ω P (r * s)).conj))))
        (gSum_eqv_congr (List.range P) fun u _ =>
          GaussRat.eqv_symm (GaussRat.mul_sub_eqv (f u) _ _))
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
  have hterm_bd : ∀ s, ∀ u ∈ List.range P, (D s u).normSq ≤ QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq := by
    intro s u hu; rw [List.mem_range] at hu
    have hcong : (r * s + r * ((u + P - s % P) % P)) % P = (r * u) % P := by
      have h1 : (s + (u + P - s % P) % P) % P = u % P := by
        have hsm : s % P < P := Nat.mod_lt s (by omega)
        calc (s + (u + P - s % P) % P) % P
            = (s % P + (u + P - s % P) % P % P) % P := Nat.add_mod _ _ _
          _ = (s % P % P + (u + P - s % P) % P) % P := by rw [Nat.mod_mod, Nat.mod_eq_of_lt hsm]
          _ = (s % P + (u + P - s % P)) % P := (Nat.add_mod _ _ _).symm
          _ = (u + P) % P := by rw [show s % P + (u + P - s % P) = u + P by omega]
          _ = u % P := Nat.add_mod_right u P
      rw [← Nat.mul_add, Nat.mul_mod, h1, ← Nat.mul_mod]
    have hsym : (χ R.ω P (r * ((u + P - s % P) % P)) - χ R.ω P (r * u) * (χ R.ω P (r * s)).conj).normSq ≈q
        (χ R.ω P (r * u) * (χ R.ω P (r * s)).conj - χ R.ω P (r * ((u + P - s % P) % P))).normSq := by
      have hsq : ∀ x y : QRat, (x - y) * (x - y) ≈q (y - x) * (y - x) := by
        intro x y; unfold QRat.eqv
        change ((x.num * (y.den : Int) - y.num * (x.den : Int)) * (x.num * (y.den : Int) - y.num * (x.den : Int))) *
            (((y.den * x.den) * (y.den * x.den) : Nat) : Int) =
          ((y.num * (x.den : Int) - x.num * (y.den : Int)) * (y.num * (x.den : Int) - x.num * (y.den : Int))) *
            (((x.den * y.den) * (x.den * y.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
    have hχ_bd : (χ R.ω P (r * u) * (χ R.ω P (r * s)).conj - χ R.ω P (r * ((u + P - s % P) % P))).normSq ≤
        QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq := by
      -- Multiply inside by χ(r*s) of unit norm: |(χ(r*u)*conj(χ(r*s)) - χ(w))*χ(r*s)|² = |χ(r*u) - χ(r*s)*χ(w)|²!
      let a1 := χ R.ω P (r * u); let b1 := χ R.ω P (r * s); let c1 := χ R.ω P (r * ((u + P - s % P) % P))
      have hb1 : b1.normSq ≈q QRat.one := χ_normSq R.unit P (r * s)
      have hmul_eq : (a1 * b1.conj - c1) * b1 ≈g a1 - b1 * c1 := by
        have h1 := GaussRat.sub_mul_eqv (a1 * b1.conj) c1 b1
        have h2 : (a1 * b1.conj) * b1 ≈g a1 := by
          have hb_bc : b1.conj * b1 ≈g GaussRat.one :=
            GaussRat.eqv_trans (GaussRat.mul_comm_eqv b1.conj b1)
              (GaussRat.eqv_trans (GaussRat.mul_conj_eqv b1) ⟨hb1, QRat.eqv_refl _⟩)
          exact GaussRat.eqv_trans (GaussRat.mul_assoc_eqv a1 b1.conj b1)
            (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl a1) hb_bc) (GaussRat.mul_one_eqv a1))
        exact GaussRat.eqv_trans h1 (GaussRat.eqv_sub_congr h2 (GaussRat.mul_comm_eqv c1 b1))
      have hns_eq : (a1 * b1.conj - c1).normSq ≈q (a1 - b1 * c1).normSq :=
        QRat.eqv_trans (QRat.eqv_symm (QRat.mul_one_eqv _))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hb1))
            (QRat.eqv_trans (QRat.eqv_symm (normSq_mul (a1 * b1.conj - c1) b1))
              (GaussRat.normSq_eqv_congr hmul_eq)))
      have ha1_eq : a1 = χ R.ω P (r * s + r * ((u + P - s % P) % P)) := by
        dsimp only [a1]; unfold χ; rw [hcong]
      have hadd := χ_add_approx R.unit P (by omega) (r * s) (r * ((u + P - s % P) % P))
      rw [← ha1_eq] at hadd
      refine QRat.le_of_eqv_left hns_eq (QRat.le_trans hadd ?_)
      have hW_nn := GaussRat.normSq_nonneg (R.ω.pow P - GaussRat.one)
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.one_mul_eqv _))
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hW_nn (by decide : QRat.one ≤ QRat.ofNat 4)) (QRat.mul_comm_eqv _ _)))
    have hχ_bd' := QRat.le_of_eqv_left hsym hχ_bd
    have hmul1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (f u)) hχ_bd'
    have h4W_nn : QRat.zero ≤ QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq := by
      have h0 : QRat.zero ≈q QRat.ofNat 4 * QRat.zero := by
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (4 * 0) * 1; grind
      exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4) (GaussRat.normSq_nonneg _))
    have hmul2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left h4W_nn (hf1 u hu))
        (QRat.eqv_trans (QRat.mul_comm_eqv _ _) (QRat.one_mul_eqv _)))
    exact QRat.le_of_eqv_left (normSq_mul (f u) _) (QRat.le_trans hmul1 hmul2)
  have hinner : ∀ s ∈ shifts, (gSum (List.range P) (fun u => D s u)).normSq ≤
      QRat.ofNat (4 * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
    intro s _
    have hcs := normSq_gSum_le_rSum (List.range P) (fun u => D s u)
    rw [List.length_range] at hcs
    have hsum := rSum_le_of_le_const (List.range P) (hterm_bd s)
    rw [List.length_range] at hsum
    have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
    have hre : QRat.ofNat P * (QRat.ofNat P * (QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq)) ≈q
        QRat.ofNat (4 * P * P) * (R.ω.pow P - GaussRat.one).normSq := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
      change ((P : Int) * ((P : Int) * (4 * W.num))) * ((1 * W.den : Nat) : Int) =
        (((4 * P * P : Nat) : Int) * W.num) * ((1 * (1 * (1 * W.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right h1 hre
  have houter := normSq_gSum_le_rSum shifts (fun s => gSum (List.range P) (fun u => D s u))
  have hsum_out := rSum_le_of_le_const shifts hinner
  have htot := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hdiff_eq)
    (QRat.le_trans houter (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg shifts.length) hsum_out))
  have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) htot
  have hre_fin : QRat.ofNat (E * E) * (QRat.ofNat shifts.length * (QRat.ofNat shifts.length *
      (QRat.ofNat (4 * P * P) * (R.ω.pow P - GaussRat.one).normSq))) ≈q
      QRat.ofNat (4 * P * P * shifts.length * shifts.length) * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
    unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq; let S := shifts.length
    change (((E * E : Nat) : Int) * ((S : Int) * ((S : Int) * (((4 * P * P : Nat) : Int) * W.num)))) * ((1 * (1 * W.den) : Nat) : Int) =
      (((4 * P * P * S * S : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * (1 * (1 * W.den))) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_trans (QRat.le_of_eqv_right hmulE hre_fin)
    (QRat.le_of_eqv_right
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (4 * P * P * shifts.length * shifts.length)) R.pow_P_close)
      (QRat.mul_one_eqv _))

theorem balFn_sum_zero {A : Nat → Bool} {N P : Nat} (hN : 0 < N) (hNP : N ≤ P) :
    rSum (List.range P) (balFn A N hN) ≈q QRat.zero := by
  have hsplit : ∀ m : Nat, rSum (List.range (N + m)) (balFn A N hN) ≈q rSum (List.range N) (balFn A N hN) := by
    intro m; induction m with
    | zero => exact QRat.eqv_refl _
    | succ j ih =>
      rw [← Nat.add_assoc, List.range_succ]
      have h1 := rSum_append (List.range (N + j)) [N + j] (balFn A N hN)
      have h2 : rSum [N + j] (balFn A N hN) ≈q QRat.zero := by
        simp only [rSum, balFn, show ¬(N + j < N) by omega, ite_false]; exact QRat.add_zero_eqv _
      exact QRat.eqv_trans h1 (QRat.eqv_trans (QRat.eqv_add_congr ih h2) (QRat.add_zero_eqv _))
  have hP_eq : P = N + (P - N) := by omega
  have hred : rSum (List.range P) (balFn A N hN) ≈q rSum (List.range N) (balFn A N hN) := by
    conv => lhs; rw [hP_eq]
    exact hsplit (P - N)
  have hN_eq : rSum (List.range N) (balFn A N hN) ≈q QRat.zero := by
    have h1 : rSum (List.range N) (balFn A N hN) ≈q
        rSum (List.range N) (fun x => (if A x then QRat.one else QRat.zero) - QRat.mkPos (countSet A N : Nat) N hN) :=
      rSum_eqv_congr (List.range N) fun x hx => by
        rw [List.mem_range] at hx; unfold balFn; simp only [hx, ite_true]; exact QRat.eqv_refl _
    have h2 := rSum_sub (List.range N) (fun x => if A x then QRat.one else QRat.zero)
      (fun _ => QRat.mkPos (countSet A N : Nat) N hN)
    have h3 := rSum_ind_eq_countSet A N
    have h4 : rSum (List.range N) (fun _ => QRat.mkPos (countSet A N : Nat) N hN) ≈q QRat.ofNat (countSet A N) := by
      have hc := rSum_const (List.range N) (QRat.mkPos (countSet A N : Nat) N hN)
      rw [List.length_range] at hc
      have hmul : QRat.ofNat N * QRat.mkPos (countSet A N : Nat) N hN ≈q QRat.ofNat (countSet A N) := by
        unfold QRat.eqv QRat.ofNat QRat.mkPos
        change ((N : Int) * ((countSet A N : Nat) : Int)) * 1 = ((countSet A N : Nat) : Int) * ((1 * N : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans hc hmul
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2
      (QRat.eqv_trans (QRat.eqv_sub_congr h3 h4) (QRat.sub_self_eqv _)))
  exact QRat.eqv_trans hred hN_eq

theorem balFn_sq_le_one {A : Nat → Bool} {N : Nat} (hN : 0 < N) (x : Nat) :
    balFn A N hN x * balFn A N hN x ≤ QRat.one := by
  have ha_le : countSet A N ≤ N := countSet_le A N
  unfold balFn; split
  · split
    · change ((1 * (N : Int) - ((countSet A N : Nat) : Int) * 1) * (1 * (N : Int) - ((countSet A N : Nat) : Int) * 1)) * 1 ≤
        1 * (((1 * N) * (1 * N) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have h1 : (0 : Int) ≤ (N : Int) - (countSet A N : Int) := by omega
      have h2 : (N : Int) - (countSet A N : Int) ≤ (N : Int) := by omega
      have h3 := Int.mul_le_mul h2 h2 h1 (by omega)
      grind
    · change ((0 * (N : Int) - ((countSet A N : Nat) : Int) * 1) * (0 * (N : Int) - ((countSet A N : Nat) : Int) * 1)) * 1 ≤
        1 * (((1 * N) * (1 * N) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have h1 : (countSet A N) * (countSet A N) ≤ N * N := Nat.mul_le_mul ha_le ha_le
      have h2 := Int.ofNat_le.mpr h1; simp only [Int.natCast_mul] at h2; grind
  · decide

theorem balFn_l2_le_count {A : Nat → Bool} {N P : Nat} (hN : 0 < N) (hNP : N ≤ P) :
    rSum (List.range P) (fun x => balFn A N hN x * balFn A N hN x) ≤ QRat.ofNat (countSet A N) := by
  have hsplit : ∀ m : Nat, rSum (List.range (N + m)) (fun x => balFn A N hN x * balFn A N hN x) ≈q
      rSum (List.range N) (fun x => balFn A N hN x * balFn A N hN x) := by
    intro m; induction m with
    | zero => exact QRat.eqv_refl _
    | succ j ih =>
      rw [← Nat.add_assoc, List.range_succ]
      have h1 := rSum_append (List.range (N + j)) [N + j] (fun x => balFn A N hN x * balFn A N hN x)
      have h2 : rSum [N + j] (fun x => balFn A N hN x * balFn A N hN x) ≈q QRat.zero := by
        simp only [rSum, balFn, show ¬(N + j < N) by omega, ite_false]; decide
      exact QRat.eqv_trans h1 (QRat.eqv_trans (QRat.eqv_add_congr ih h2) (QRat.add_zero_eqv _))
  have hP_eq : P = N + (P - N) := by omega
  have hred : rSum (List.range P) (fun x => balFn A N hN x * balFn A N hN x) ≈q
      rSum (List.range N) (fun x => balFn A N hN x * balFn A N hN x) := by
    conv => lhs; rw [hP_eq]
    exact hsplit (P - N)
  let α := QRat.mkPos (countSet A N : Nat) N hN
  have hterm : ∀ x ∈ List.range N, balFn A N hN x * balFn A N hN x ≈q
      ((if A x then QRat.one else QRat.zero) - QRat.ofNat 2 * α * (if A x then QRat.one else QRat.zero)) + α * α := by
    intro x hx; rw [List.mem_range] at hx
    simp only [balFn, hx, ite_true]
    cases A x
    · simp only [Bool.false_eq_true, ite_false]
      unfold QRat.eqv QRat.zero QRat.ofNat
      change ((0 * (α.den : Int) - α.num * 1) * (0 * (α.den : Int) - α.num * 1)) *
          ((((1 * ((1 * α.den) * 1)) * (α.den * α.den)) : Nat) : Int) =
        ((0 * (((1 * α.den) * 1 : Nat) : Int) - ((2 * α.num) * 0) * 1) * ((α.den * α.den : Nat) : Int) +
          (α.num * α.num) * ((1 * ((1 * α.den) * 1) : Nat) : Int)) * (((1 * α.den) * (1 * α.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    · simp only [ite_true]
      unfold QRat.eqv QRat.one QRat.ofNat
      change ((1 * (α.den : Int) - α.num * 1) * (1 * (α.den : Int) - α.num * 1)) *
          ((((1 * ((1 * α.den) * 1)) * (α.den * α.den)) : Nat) : Int) =
        ((1 * (((1 * α.den) * 1 : Nat) : Int) - ((2 * α.num) * 1) * 1) * ((α.den * α.den : Nat) : Int) +
          (α.num * α.num) * ((1 * ((1 * α.den) * 1) : Nat) : Int)) * (((1 * α.den) * (1 * α.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hsum1 := rSum_eqv_congr (List.range N) hterm
  have hsum2 := rSum_add (List.range N)
    (fun x => (if A x then QRat.one else QRat.zero) - QRat.ofNat 2 * α * (if A x then QRat.one else QRat.zero))
    (fun _ => α * α)
  have hsum3 := rSum_sub (List.range N)
    (fun x => if A x then QRat.one else QRat.zero)
    (fun x => QRat.ofNat 2 * α * (if A x then QRat.one else QRat.zero))
  have hsum4 := rSum_mul_left (List.range N) (QRat.ofNat 2 * α) (fun x => if A x then QRat.one else QRat.zero)
  have hind := rSum_ind_eq_countSet A N
  have hconst := rSum_const (List.range N) (α * α)
  rw [List.length_range] at hconst
  have htot_eq : rSum (List.range N) (fun x => balFn A N hN x * balFn A N hN x) ≈q
      (QRat.ofNat (countSet A N) - QRat.ofNat 2 * α * QRat.ofNat (countSet A N)) + QRat.ofNat N * (α * α) :=
    QRat.eqv_trans hsum1 (QRat.eqv_trans hsum2 (QRat.eqv_add_congr
      (QRat.eqv_trans hsum3 (QRat.eqv_sub_congr hind (QRat.eqv_trans hsum4 (QRat.eqv_mul_congr (QRat.eqv_refl _) hind))))
      hconst))
  have hle_a : (QRat.ofNat (countSet A N) - QRat.ofNat 2 * α * QRat.ofNat (countSet A N)) + QRat.ofNat N * (α * α) ≤
      QRat.ofNat (countSet A N) := by
    let a := countSet A N
    change ((((a : Int) * (((1 * N) * 1 : Nat) : Int) - ((2 * (a : Int)) * (a : Int)) * 1) * ((1 * (N * N) : Nat) : Int) +
        ((N : Int) * ((a : Int) * (a : Int))) * ((1 * ((1 * N) * 1) : Nat) : Int)) * 1) ≤
      (a : Int) * (((1 * ((1 * N) * 1)) * (1 * (N * N)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have h0 : (0 : Int) ≤ ((a : Int) * (a : Int)) * ((N : Int) * (N : Int)) :=
      Int.mul_nonneg (int_sq_nonneg (a : Int)) (int_sq_nonneg (N : Int))
    grind
  exact QRat.le_of_eqv_left (QRat.eqv_trans hred htot_eq) hle_a

private theorem gauss_polar_re (u v : GaussRat) :
    QRat.ofNat 4 * (u * v.conj).re ≈q (u + v).normSq - (u - v).normSq := by
  unfold GaussRat.conj GaussRat.normSq QRat.eqv QRat.ofNat
  change (4 * ((u.re.num * v.re.num) * ((u.im.den * v.im.den : Nat) : Int) -
      (u.im.num * (-v.im.num)) * ((u.re.den * v.re.den : Nat) : Int))) *
      (((((u.re.den * v.re.den) * (u.re.den * v.re.den)) * ((u.im.den * v.im.den) * (u.im.den * v.im.den))) *
        (((u.re.den * v.re.den) * (u.re.den * v.re.den)) * ((u.im.den * v.im.den) * (u.im.den * v.im.den))) : Nat) : Int) =
    ((((u.re.num * (v.re.den : Int) + v.re.num * (u.re.den : Int)) * (u.re.num * (v.re.den : Int) + v.re.num * (u.re.den : Int))) *
        (((u.im.den * v.im.den) * (u.im.den * v.im.den) : Nat) : Int) +
      ((u.im.num * (v.im.den : Int) + v.im.num * (u.im.den : Int)) * (u.im.num * (v.im.den : Int) + v.im.num * (u.im.den : Int))) *
        (((u.re.den * v.re.den) * (u.re.den * v.re.den) : Nat) : Int)) *
        ((((u.re.den * v.re.den) * (u.re.den * v.re.den)) * ((u.im.den * v.im.den) * (u.im.den * v.im.den)) : Nat) : Int) -
     (((u.re.num * (v.re.den : Int) - v.re.num * (u.re.den : Int)) * (u.re.num * (v.re.den : Int) - v.re.num * (u.re.den : Int))) *
        (((u.im.den * v.im.den) * (u.im.den * v.im.den) : Nat) : Int) +
      ((u.im.num * (v.im.den : Int) - v.im.num * (u.im.den : Int)) * (u.im.num * (v.im.den : Int) - v.im.num * (u.im.den : Int))) *
        (((u.re.den * v.re.den) * (u.re.den * v.re.den) : Nat) : Int)) *
        ((((u.re.den * v.re.den) * (u.re.den * v.re.den)) * ((u.im.den * v.im.den) * (u.im.den * v.im.den)) : Nat) : Int)) *
      ((1 * ((u.re.den * v.re.den) * (u.im.den * v.im.den)) : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one]; grind

theorem dft_plancherel_re_approx {P E : Nat} (hP : 3 ≤ P) (hE : 1 ≤ E) (R : RatRootOfUnity P E)
    (f h : Nat → GaussRat)
    (hf1 : ∀ x, x < P → (f x).normSq ≤ QRat.one)
    (hhP : ∀ x, x < P → (h x).normSq ≤ QRat.ofNat (P * P)) :
    let lhs := rSum (List.range P) (fun r => (dft R.ω P f r * (dft R.ω P h r).conj).re)
    let rhs := QRat.ofNat P * rSum (List.range P) (fun x => (f x * (h x).conj).re)
    QRat.ofNat E * (lhs - rhs) ≤ QRat.ofNat (32 * P * P * P * P * P * P * P * 5 ^ P) ∧
    QRat.ofNat E * (rhs - lhs) ≤ QRat.ofNat (32 * P * P * P * P * P * P * P * 5 ^ P) := by
  dsimp only
  let fp : Nat → GaussRat := fun x => f x + h x
  let fm : Nat → GaussRat := fun x => f x - h x
  have hM_bd : ∀ x, x < P → (fp x).normSq ≤ QRat.ofNat (4 * P * P) ∧ (fm x).normSq ≤ QRat.ofNat (4 * P * P) := by
    intro x hx
    have h1_le_P2 : QRat.one ≤ QRat.ofNat (P * P) := by
      change (1 : Int) * 1 ≤ ((P * P : Nat) : Int) * 1
      have := Nat.mul_pos (show 0 < P by omega) (show 0 < P by omega); omega
    have h4 : QRat.ofInt 2 * QRat.ofNat (P * P) + QRat.ofInt 2 * QRat.ofNat (P * P) ≈q QRat.ofNat (4 * P * P) := by
      unfold QRat.eqv QRat.ofInt QRat.ofNat
      change ((2 * ((P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int) + (2 * ((P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 =
        ((4 * P * P : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hadd := QRat.le_of_eqv_right
      (QRat.le_trans (normSq_add_le_two (f x) (h x))
        (QRat.add_le_add
          (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) (QRat.le_trans (hf1 x hx) h1_le_P2))
          (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) (hhP x hx))))
      h4
    have hsub_eq : (f x - h x).normSq ≈q (f x + ⟨-(h x).re, -(h x).im⟩).normSq := by
      unfold GaussRat.normSq
      have hsq : ∀ a b : QRat, (a - b) * (a - b) ≈q (a + -b) * (a + -b) := by
        intro a b; unfold QRat.eqv
        change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (a.num * (b.den : Int) - b.num * (a.den : Int))) *
            (((a.den * b.den) * (a.den * b.den) : Nat) : Int) =
          ((a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * (a.num * (b.den : Int) + (-b.num) * (a.den : Int))) *
            (((a.den * b.den) * (a.den * b.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
    have hneg_ns : (⟨-(h x).re, -(h x).im⟩ : GaussRat).normSq ≈q (h x).normSq := by
      unfold GaussRat.normSq
      have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
        intro q; unfold QRat.eqv
        change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (hn _) (hn _)
    have hsub := QRat.le_of_eqv_right
      (QRat.le_trans (QRat.le_of_eqv_left hsub_eq (normSq_add_le_two (f x) ⟨-(h x).re, -(h x).im⟩))
        (QRat.add_le_add
          (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) (QRat.le_trans (hf1 x hx) h1_le_P2))
          (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) (QRat.le_of_eqv_left hneg_ns (hhP x hx)))))
      h4
    exact ⟨hadd, hsub⟩
  have hp_par := dft_parseval_approx hP hE R fp (qrat_ofNat_nonneg (4 * P * P)) (fun x hx => (hM_bd x hx).1)
  have hm_par := dft_parseval_approx hP hE R fm (qrat_ofNat_nonneg (4 * P * P)) (fun x hx => (hM_bd x hx).2)
  have hdft_fp : ∀ r, dft R.ω P fp r ≈g dft R.ω P f r + dft R.ω P h r := by
    intro r; unfold dft fp
    exact GaussRat.eqv_trans (gSum_eqv_congr (List.range P) fun x _ => GaussRat.add_mul_eqv (f x) (h x) (χ R.ω P (r * x)))
      (gSum_add (List.range P) _ _)
  have hdft_fm : ∀ r, dft R.ω P fm r ≈g dft R.ω P f r - dft R.ω P h r := by
    intro r; unfold dft fm
    exact GaussRat.eqv_trans (gSum_eqv_congr (List.range P) fun x _ =>
      GaussRat.eqv_trans (GaussRat.mul_comm_eqv (f x - h x) (χ R.ω P (r * x)))
        (GaussRat.eqv_trans (GaussRat.mul_sub_eqv (χ R.ω P (r * x)) (f x) (h x))
          (GaussRat.eqv_sub_congr (GaussRat.mul_comm_eqv _ _) (GaussRat.mul_comm_eqv _ _))))
      (gSum_sub (List.range P) _ _)
  let Lp := rSum (List.range P) (fun r => (dft R.ω P fp r).normSq)
  let Lm := rSum (List.range P) (fun r => (dft R.ω P fm r).normSq)
  let Rp := QRat.ofNat P * rSum (List.range P) (fun x => (fp x).normSq)
  let Rm := QRat.ofNat P * rSum (List.range P) (fun x => (fm x).normSq)
  let lhs := rSum (List.range P) (fun r => (dft R.ω P f r * (dft R.ω P h r).conj).re)
  let rhs := QRat.ofNat P * rSum (List.range P) (fun x => (f x * (h x).conj).re)
  have h4L : QRat.ofNat 4 * lhs ≈q Lp - Lm := by
    have s1 := QRat.eqv_symm (rSum_mul_left (List.range P) (QRat.ofNat 4) (fun r => (dft R.ω P f r * (dft R.ω P h r).conj).re))
    have s2 := rSum_eqv_congr (List.range P) fun r _ =>
      QRat.eqv_trans (gauss_polar_re (dft R.ω P f r) (dft R.ω P h r))
        (QRat.eqv_sub_congr (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm (hdft_fp r)))
                            (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm (hdft_fm r))))
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (rSum_sub (List.range P) _ _))
  have h4R : QRat.ofNat 4 * rhs ≈q Rp - Rm := by
    have s1 : QRat.ofNat 4 * rhs ≈q QRat.ofNat P * (QRat.ofNat 4 * rSum (List.range P) (fun x => (f x * (h x).conj).re)) := by
      let S := rSum (List.range P) (fun x => (f x * (h x).conj).re); unfold QRat.eqv QRat.ofNat
      change (4 * ((P : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int) = ((P : Int) * (4 * S.num)) * ((1 * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have s2 := QRat.eqv_symm (rSum_mul_left (List.range P) (QRat.ofNat 4) (fun x => (f x * (h x).conj).re))
    have s3 := rSum_eqv_congr (List.range P) fun x _ => gauss_polar_re (f x) (h x)
    have s4 := rSum_sub (List.range P) (fun x => (fp x).normSq) (fun x => (fm x).normSq)
    have s5 : QRat.ofNat P * (rSum (List.range P) (fun x => (fp x).normSq) - rSum (List.range P) (fun x => (fm x).normSq)) ≈q Rp - Rm := by
      let A := rSum (List.range P) (fun x => (fp x).normSq); let B := rSum (List.range P) (fun x => (fm x).normSq)
      unfold QRat.eqv QRat.ofNat
      change ((P : Int) * (A.num * (B.den : Int) - B.num * (A.den : Int))) * (((1 * A.den) * (1 * B.den) : Nat) : Int) =
        (((P : Int) * A.num) * ((1 * B.den : Nat) : Int) - ((P : Int) * B.num) * ((1 * A.den : Nat) : Int)) *
          ((1 * (A.den * B.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans s1 (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_trans s2 (QRat.eqv_trans s3 s4))) s5)
  have hcancel4 : ∀ Δ : QRat, QRat.ofNat 4 * (QRat.ofNat E * Δ) ≤
      QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * QRat.ofNat (4 * P * P) +
      QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * QRat.ofNat (4 * P * P) →
      QRat.ofNat E * Δ ≤ QRat.ofNat (32 * P * P * P * P * P * P * P * 5 ^ P) := by
    intro Δ h4
    change (4 * ((E : Int) * Δ.num)) * (((1 * 1) * (1 * 1) : Nat) : Int) ≤
      ((((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((4 * P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int) +
       (((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((4 * P * P : Nat) : Int)) * ((1 * 1 : Nat) : Int)) *
        ((1 * (1 * Δ.den) : Nat) : Int) at h4
    change ((E : Int) * Δ.num) * 1 ≤ ((32 * P * P * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((1 * Δ.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one] at h4 ⊢
    have h4_le : 4 * ((E : Int) * Δ.num * 1) ≤
        4 * ((32 : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * (P : Int) * ((5 ^ P : Nat) : Int) * (1 * (Δ.den : Int))) := by
      grind
    exact Int.le_of_mul_le_mul_left h4_le (by omega)
  have halg : ∀ a b c d : QRat, QRat.ofNat E * ((a - b) - (c - d)) ≈q QRat.ofNat E * (a - c) + QRat.ofNat E * (d - b) := by
    intro a b c d; unfold QRat.eqv QRat.ofNat
    change ((E : Int) * ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int) -
        (c.num * (d.den : Int) - d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int))) *
        (((1 * (a.den * c.den)) * (1 * (d.den * b.den)) : Nat) : Int) =
      (((E : Int) * (a.num * (c.den : Int) - c.num * (a.den : Int))) * ((1 * (d.den * b.den) : Nat) : Int) +
        ((E : Int) * (d.num * (b.den : Int) - b.num * (d.den : Int))) * ((1 * (a.den * c.den) : Nat) : Int)) *
        ((1 * ((a.den * b.den) * (c.den * d.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have h4dist : ∀ x y : QRat, QRat.ofNat 4 * (QRat.ofNat E * (x - y)) ≈q QRat.ofNat E * (QRat.ofNat 4 * x - QRat.ofNat 4 * y) := by
    intro x y; unfold QRat.eqv QRat.ofNat
    change (4 * ((E : Int) * (x.num * (y.den : Int) - y.num * (x.den : Int)))) * ((1 * ((1 * x.den) * (1 * y.den)) : Nat) : Int) =
      ((E : Int) * ((4 * x.num) * ((1 * y.den : Nat) : Int) - (4 * y.num) * ((1 * x.den : Nat) : Int))) *
        ((1 * (1 * (x.den * y.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  constructor
  · apply hcancel4
    exact QRat.le_of_eqv_left (QRat.eqv_trans (h4dist lhs rhs)
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_sub_congr h4L h4R)) (halg Lp Lm Rp Rm)))
      (QRat.add_le_add hp_par.1 hm_par.2)
  · apply hcancel4
    exact QRat.le_of_eqv_left (QRat.eqv_trans (h4dist rhs lhs)
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_sub_congr h4R h4L)) (halg Rp Rm Lp Lm)))
      (QRat.add_le_add hp_par.2 hm_par.1)

/-- Major-arc progression kernel lower bound: when `|r * step - m * P| * L * 100 ≤ P`,
    every phase `χ(r * step * j)` stays within `Re ≥ 3/4`, so `2 * |∑_{j<L} χ(r * step * j)|² ≥ L²`! -/
theorem major_arc_kernel_lower {P E r step m_int L : Nat}
    (hP : 128 ≤ P) (hE : 100 * P ≤ E) (R : RatRootOfUnity P E)
    (hclose : Int.natAbs ((r * step : Nat) - (m_int : Int) * (P : Int)) * L * 100 ≤ P) :
    QRat.ofNat (L * L) ≤ QRat.ofNat 2 * (gSum (List.range L) (fun j => χ R.ω P (r * step * j))).normSq := by
  have hterm_re : ∀ j ∈ List.range L, QRat.mkPos 3 4 (by decide) ≤ (χ R.ω P (r * step * j)).re := by
    intro j hj; rw [List.mem_range] at hj
    let m := circDist P (r * step * j)
    have hm_small : m * 100 ≤ P := by
      have hdist_le : m ≤ j * Int.natAbs ((r * step : Nat) - (m_int : Int) * (P : Int)) := by
        have hmul : ((r * step * j : Nat) : Int) - ((m_int * j : Nat) : Int) * (P : Int) =
            (j : Int) * (((r * step : Nat) : Int) - (m_int : Int) * (P : Int)) := by
          simp only [Int.natCast_mul]; grind
        let quot := (r * step * j) / P
        let rem := (r * step * j) % P
        have hdiv : r * step * j = P * quot + rem := (Nat.div_add_mod (r * step * j) P).symm
        have hrem_lt : rem < P := Nat.mod_lt _ (by omega)
        have hcase : ∀ c : Int, circDist P (r * step * j) ≤ Int.natAbs (((r * step * j : Nat) : Int) - c * (P : Int)) := by
          intro c; unfold circDist
          have heq : ((r * step * j : Nat) : Int) - c * (P : Int) = ((quot : Int) - c) * (P : Int) + (rem : Int) := by
            rw [hdiv]; simp only [Int.natCast_add, Int.natCast_mul]; grind
          rw [heq]
          by_cases hq0 : (quot : Int) - c = 0
          · rw [hq0, Int.zero_mul, Int.zero_add, Int.natAbs_natCast]; exact Nat.min_le_left _ _
          · by_cases hqneg : (quot : Int) - c = -1
            · rw [hqneg]
              have : (-1 : Int) * (P : Int) + (rem : Int) = -((P - rem : Nat) : Int) := by omega
              rw [this, Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.min_le_right _ _
            · have habs : P ≤ Int.natAbs (((quot : Int) - c) * (P : Int) + (rem : Int)) := by
                by_cases hpos : 1 ≤ (quot : Int) - c
                · have h1 : (P : Int) ≤ ((quot : Int) - c) * (P : Int) := by
                    have := Int.mul_le_mul_of_nonneg_right hpos (by omega : (0 : Int) ≤ (P : Int)); grind
                  omega
                · have h1 : ((quot : Int) - c) * (P : Int) ≤ -2 * (P : Int) :=
                    Int.mul_le_mul_of_nonneg_right (by omega) (by omega : (0 : Int) ≤ (P : Int))
                  omega
              exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.le_of_lt hrem_lt) habs)
        have hc := hcase ((m_int * j : Nat) : Int)
        rw [hmul, Int.natAbs_mul, Int.natAbs_natCast] at hc
        exact hc
      calc m * 100 ≤ j * Int.natAbs ((r * step : Nat) - (m_int : Int) * (P : Int)) * 100 :=
            Nat.mul_le_mul_right 100 hdist_le
        _ ≤ L * Int.natAbs ((r * step : Nat) - (m_int : Int) * (P : Int)) * 100 :=
            Nat.mul_le_mul_right 100 (Nat.mul_le_mul_right _ (Nat.le_of_lt hj))
        _ = Int.natAbs ((r * step : Nat) - (m_int : Int) * (P : Int)) * L * 100 := by grind
        _ ≤ P := hclose
    have hdiff_le : (χ R.ω P (r * step * j) - GaussRat.one).normSq ≤ QRat.mkPos 1 2 (by decide) := by
      let rem := (r * step * j) % P
      have hrem_lt : rem < P := Nat.mod_lt _ (by omega)
      have hm_bd : (R.ω.pow m - GaussRat.one).normSq ≤ QRat.mkPos 1 10 (by decide) := by
        have h1 := normSq_pow_sub_one_le R.unit m
        have h2 := R.step_upper hP
        have h3 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (m * m)) h2
        have hre : QRat.ofNat (m * m) * (QRat.ofNat (P * P) * (R.ω - GaussRat.one).normSq) ≈q
            QRat.ofNat (P * P) * (QRat.ofNat (m * m) * (R.ω - GaussRat.one).normSq) := by
          unfold QRat.eqv QRat.ofNat; let W := (R.ω - GaussRat.one).normSq
          change (((m * m : Nat) : Int) * (((P * P : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
            (((P * P : Nat) : Int) * (((m * m : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have h4 := QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) h1)
          (QRat.le_of_eqv_left (QRat.eqv_symm hre) h3)
        let A := (R.ω.pow m - GaussRat.one).normSq
        change (((P * P : Nat) : Int) * A.num) * ((1 * 1 : Nat) : Int) ≤ (((m * m : Nat) : Int) * 256) * ((1 * A.den : Nat) : Int) at h4
        change A.num * 10 ≤ 1 * (A.den : Int)
        simp only [Int.natCast_mul, Int.natCast_one] at h4
        have hm2 := Nat.mul_le_mul hm_small hm_small
        have hm2_i : 10000 * ((m : Int) * (m : Int)) ≤ (P : Int) * (P : Int) := by
          have := Int.ofNat_le.mpr hm2; simp only [Int.natCast_mul] at this; grind
        have hAd := QRat.den_int_pos A
        have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
        have hmul : (A.num * 10) * ((P : Int) * (P : Int)) ≤ (1 * (A.den : Int)) * ((P : Int) * (P : Int)) := by
          have h1' : (A.num * 10) * ((P : Int) * (P : Int)) ≤ (2560 * ((m : Int) * (m : Int))) * (A.den : Int) := by grind
          have h2' : (2560 * ((m : Int) * (m : Int))) * (A.den : Int) ≤ ((P : Int) * (P : Int)) * (A.den : Int) := by
            have h3' : 2560 * ((m : Int) * (m : Int)) ≤ (P : Int) * (P : Int) := by
              have := int_sq_nonneg (m : Int); omega
            exact Int.mul_le_mul_of_nonneg_right h3' (Int.le_of_lt hAd)
          grind
        exact Int.le_of_mul_le_mul_right hmul hP2_pos
      unfold χ
      by_cases hle : rem ≤ P - rem
      · have hmeq : m = rem := Nat.min_eq_left hle
        change (R.ω.pow rem - GaussRat.one).normSq ≤ QRat.mkPos 1 2 (by decide)
        rw [← hmeq]; exact QRat.le_trans hm_bd (by decide)
      · have hmeq : m = P - rem := Nat.min_eq_right (by omega)
        have hadd : rem + m = P := by omega
        let u1 := R.ω.pow rem * (GaussRat.one - R.ω.pow m)
        let u2 := R.ω.pow P - GaussRat.one
        have hsp : R.ω.pow rem - GaussRat.one ≈g u1 + u2 := by
          have hp : R.ω.pow P ≈g R.ω.pow rem * R.ω.pow m := by
            have := GaussRat.pow_add_eqv R.ω rem m; rwa [hadd] at this
          have h1 : u1 ≈g R.ω.pow rem - R.ω.pow P :=
            GaussRat.eqv_trans (GaussRat.mul_sub_eqv _ _ _)
              (GaussRat.eqv_sub_congr (GaussRat.mul_one_eqv _) (GaussRat.eqv_symm hp))
          have qtel : ∀ a b c : QRat, a - c ≈q (a - b) + (b - c) := by
            intro a b c; exact QRat.eqv_symm (qrat_sub_tel a b c)
          have hmid : R.ω.pow rem - GaussRat.one ≈g (R.ω.pow rem - R.ω.pow P) + u2 := ⟨qtel _ _ _, qtel _ _ _⟩
          exact GaussRat.eqv_trans hmid (GaussRat.eqv_add_congr (GaussRat.eqv_symm h1) (GaussRat.eqv_refl _))
        have hu1 : u1.normSq ≤ QRat.mkPos 1 10 (by decide) := by
          have h1 := QRat.eqv_trans (normSq_mul (R.ω.pow rem) (GaussRat.one - R.ω.pow m))
            (QRat.eqv_trans (QRat.eqv_mul_congr (normSq_pow_eq_one R.unit rem) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
          have hsym : (GaussRat.one - R.ω.pow m).normSq ≈q (R.ω.pow m - GaussRat.one).normSq := by
            have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
              intro u v; unfold QRat.eqv
              change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) *
                  (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
                ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) *
                  (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
              simp only [Int.natCast_mul]; grind
            exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
          exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hsym) hm_bd
        have hu2 : u2.normSq ≤ QRat.mkPos 1 10 (by decide) := by
          have hE10 : QRat.ofNat 10 ≤ QRat.ofNat (E * E) := by
            change (10 : Int) * 1 ≤ ((E * E : Nat) : Int) * 1
            have : 100 ≤ E := by omega
            have := Nat.mul_le_mul this this; omega
          have h1 := QRat.le_trans
            (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
              (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hE10) (QRat.mul_comm_eqv _ _)))
            R.pow_P_close
          change (10 * u2.normSq.num) * 1 ≤ 1 * ((1 * u2.normSq.den : Nat) : Int) at h1
          change u2.normSq.num * 10 ≤ 1 * (u2.normSq.den : Int)
          simp only [Int.natCast_mul, Int.natCast_one] at h1; omega
        have htri := QRat.le_trans (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) (normSq_add_le_two u1 u2))
          (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hu1)
                           (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hu2))
        exact QRat.le_trans htri (by decide)
    let z := χ R.ω P (r * step * j)
    have hz1 : z.normSq ≈q QRat.one := χ_normSq R.unit P (r * step * j)
    have hre_id : (z - GaussRat.one).normSq + QRat.ofInt 2 * z.re ≈q z.normSq + QRat.one := by
      unfold GaussRat.normSq GaussRat.one QRat.eqv QRat.one QRat.zero QRat.ofInt
      change (((z.re.num * 1 - 1 * (z.re.den : Int)) * (z.re.num * 1 - 1 * (z.re.den : Int))) *
          (((z.im.den * 1) * (z.im.den * 1) : Nat) : Int) +
          ((z.im.num * 1 - 0 * (z.im.den : Int)) * (z.im.num * 1 - 0 * (z.im.den : Int))) *
          (((z.re.den * 1) * (z.re.den * 1) : Nat) : Int)) * ((1 * z.re.den : Nat) : Int) +
        (2 * z.re.num) * ((((z.re.den * 1) * (z.re.den * 1)) * ((z.im.den * 1) * (z.im.den * 1)) : Nat) : Int) |>
        fun lhs => lhs * ((((z.re.den * z.re.den) * (z.im.den * z.im.den)) * 1 : Nat) : Int) =
        (((z.re.num * z.re.num) * ((z.im.den * z.im.den : Nat) : Int) +
          (z.im.num * z.im.num) * ((z.re.den * z.re.den : Nat) : Int)) * 1 +
          1 * (((z.re.den * z.re.den) * (z.im.den * z.im.den) : Nat) : Int)) *
          (((((z.re.den * 1) * (z.re.den * 1)) * ((z.im.den * 1) * (z.im.den * 1))) * (1 * z.re.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h2eq : (z - GaussRat.one).normSq + QRat.ofInt 2 * z.re ≈q QRat.ofInt 2 :=
      QRat.eqv_trans hre_id (QRat.eqv_trans (QRat.eqv_add_congr hz1 (QRat.eqv_refl _)) (by decide))
    have hle2 : QRat.ofInt 2 ≤ QRat.mkPos 1 2 (by decide) + QRat.ofInt 2 * z.re :=
      QRat.le_of_eqv_left (QRat.eqv_symm h2eq) (QRat.add_le_add hdiff_le (QRat.le_refl _))
    change (2 : Int) * ((2 * (1 * z.re.den) : Nat) : Int) ≤
      (1 * ((1 * z.re.den : Nat) : Int) + (2 * z.re.num) * 2) * 1 at hle2
    change (3 : Int) * (z.re.den : Int) ≤ z.re.num * 4
    simp only [Int.natCast_mul, Int.natCast_one] at hle2; omega
  let S := gSum (List.range L) (fun j => χ R.ω P (r * step * j))
  have hS_re : QRat.ofNat L * QRat.mkPos 3 4 (by decide) ≤ S.re := by
    have h1 := rSum_le_rSum (List.range L) hterm_re
    have h2 := rSum_const (List.range L) (QRat.mkPos 3 4 (by decide))
    rw [List.length_range] at h2
    exact QRat.le_of_eqv_left (QRat.eqv_symm h2) (QRat.le_of_eqv_right h1 (QRat.eqv_symm (gSum_re_eqv _ _)))
  have hre_sq : (QRat.ofNat L * QRat.mkPos 3 4 (by decide)) * (QRat.ofNat L * QRat.mkPos 3 4 (by decide)) ≤ S.re * S.re := by
    have hnn1 : QRat.zero ≤ QRat.ofNat L * QRat.mkPos 3 4 (by decide) := by
      unfold QRat.zero QRat.ofNat QRat.mkPos QRat.ofInt; change (0 : Int) * ((1 * 4 : Nat) : Int) ≤ ((L : Int) * 3) * 1; omega
    have hnn2 := QRat.le_trans hnn1 hS_re
    exact QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hnn1 hS_re)
      (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hnn2 hS_re) (QRat.mul_comm_eqv _ _)))
  have hre_ns : S.re * S.re ≤ S.normSq := by
    unfold GaussRat.normSq
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
      (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
  have hmul2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (QRat.le_trans hre_sq hre_ns)
  have hL2_le : QRat.ofNat (L * L) ≤
      QRat.ofNat 2 * ((QRat.ofNat L * QRat.mkPos 3 4 (by decide)) * (QRat.ofNat L * QRat.mkPos 3 4 (by decide))) := by
    change ((L * L : Nat) : Int) * ((1 * ((1 * 4) * (1 * 4)) : Nat) : Int) ≤ (2 * (((L : Int) * 3) * ((L : Int) * 3))) * 1
    simp only [Int.natCast_mul, Int.natCast_one]; have := int_sq_nonneg (L : Int); grind
  exact QRat.le_trans hL2_le hmul2

/-! ### Section 3: All-Degree `k ≥ 2` Correlation Bound & Major-Arc Energy Concentration -/

/-- Exact `f`-with-`f` correlation upper bound for `k`-th powers (`32 * M ^ k ≤ countSet A N`):
    `∑_{x < 4N} f(x) * (∑_{d=1}^M f((x + d^k) % 4N)) ≤ -(15/16) * (a² / N) * M`! -/
theorem sarkozy_correlation_bound_all_k {k : Nat} {A : Nat → Bool} {N M : Nat}
    (hN : 0 < N) (hfree : IsPowerDiffFree k A N) (hMk : 32 * M ^ k ≤ countSet A N) :
    let P := 4 * N
    let a := countSet A N
    let f := balFn A N hN
    let shifts := (List.range M).map (fun j => (j + 1) ^ k)
    rSum (List.range P) (fun x => f x * rSum shifts (fun s => f ((x + s) % P))) ≤
      -(QRat.mkPos 15 16 (by decide) * QRat.mkPos (a * a * M : Nat) N hN) := by
  dsimp only
  let P := 4 * N
  let a := countSet A N
  let α := QRat.mkPos (a : Nat) N hN
  let f := balFn A N hN
  let shifts := (List.range M).map (fun j => (j + 1) ^ k)
  have ha_le : a ≤ N := countSet_le A N
  have hMk_lt : M ^ k < N := by omega
  have hswap : rSum (List.range P) (fun x => f x * rSum shifts (fun s => f ((x + s) % P))) ≈q
      rSum shifts (fun s => rSum (List.range N) (fun x => f x * f ((x + s) % P))) := by
    have h1 := rSum_eqv_congr (List.range P) fun x _ => QRat.eqv_symm (rSum_mul_left shifts (f x) (fun s => f ((x + s) % P)))
    have h2 := rSum_swap (List.range P) shifts (fun x s => f x * f ((x + s) % P))
    have h3 : rSum shifts (fun s => rSum (List.range P) (fun x => f x * f ((x + s) % P))) ≈q
        rSum shifts (fun s => rSum (List.range N) (fun x => f x * f ((x + s) % P))) :=
      rSum_eqv_congr shifts fun s _ => by
        have htrim : ∀ m : Nat, rSum (List.range (N + m)) (fun x => f x * f ((x + s) % P)) ≈q
            rSum (List.range N) (fun x => f x * f ((x + s) % P)) := by
          intro m; induction m with
          | zero => exact QRat.eqv_refl _
          | succ j ih =>
            rw [← Nat.add_assoc, List.range_succ]
            have a1 := rSum_append (List.range (N + j)) [N + j] (fun x => f x * f ((x + s) % P))
            have a2 : rSum [N + j] (fun x => f x * f ((x + s) % P)) ≈q QRat.zero := by
              simp only [rSum, f, balFn, show ¬(N + j < N) by omega, ite_false]
              let v := if (N + j + s) % P < N then (if A ((N + j + s) % P) then QRat.one else QRat.zero) - α else QRat.zero
              have hz : QRat.zero * v ≈q QRat.zero := by
                unfold QRat.eqv QRat.zero; change (0 * v.num) * 1 = 0 * ((1 * v.den : Nat) : Int); grind
              exact QRat.eqv_trans (QRat.add_zero_eqv (QRat.zero * v)) hz
            exact QRat.eqv_trans a1 (QRat.eqv_trans (QRat.eqv_add_congr ih a2) (QRat.add_zero_eqv _))
        have hP_eq : P = N + 3 * N := by dsimp only [P]; omega
        have h := htrim (3 * N)
        rwa [← hP_eq] at h
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
  have hpers : ∀ s ∈ shifts, rSum (List.range N) (fun x => f x * f ((x + s) % P)) ≤
      -(QRat.mkPos 15 16 (by decide) * QRat.mkPos (a * a : Nat) N hN) := by
    intro s hs
    simp only [shifts, List.mem_map, List.mem_range] at hs
    rcases hs with ⟨j, hj, rfl⟩
    let d := j + 1
    let pw := d ^ k
    have hpw_le : pw ≤ M ^ k := Nat.pow_le_pow_left (by omega) k
    have hpw_lt : pw < N := by omega
    have hred : rSum (List.range N) (fun x => f x * f ((x + pw) % P)) ≈q
        rSum (List.range (N - pw)) (fun x => f x * f (x + pw)) := by
      have hgen : ∀ m : Nat, m ≤ pw →
          rSum (List.range (N - pw + m)) (fun x => f x * f ((x + pw) % P)) ≈q
          rSum (List.range (N - pw)) (fun x => f x * f (x + pw)) := by
        intro m; induction m with
        | zero =>
          intro _; simp only [Nat.add_zero]
          exact rSum_eqv_congr (List.range (N - pw)) fun x hx => by
            rw [List.mem_range] at hx
            rw [Nat.mod_eq_of_lt (show x + pw < P by dsimp only [P]; omega)]
            exact QRat.eqv_refl _
        | succ t ih =>
          intro ht
          rw [← Nat.add_assoc, List.range_succ]
          have a1 := rSum_append (List.range (N - pw + t)) [N - pw + t] (fun x => f x * f ((x + pw) % P))
          have a2 : rSum [N - pw + t] (fun x => f x * f ((x + pw) % P)) ≈q QRat.zero := by
            have hmod : (N - pw + t + pw) % P = N - pw + t + pw := Nat.mod_eq_of_lt (by dsimp only [P]; omega)
            simp only [rSum, hmod, f, balFn, show ¬(N - pw + t + pw < N) by omega, ite_false]
            let u := if N - pw + t < N then (if A (N - pw + t) then QRat.one else QRat.zero) - α else QRat.zero
            have hz : u * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.zero; change (u.num * 0) * 1 = 0 * ((u.den * 1 : Nat) : Int); grind
            exact QRat.eqv_trans (QRat.add_zero_eqv _) hz
          exact QRat.eqv_trans a1 (QRat.eqv_trans (QRat.eqv_add_congr (ih (by omega)) a2) (QRat.add_zero_eqv _))
      have h := hgen pw (Nat.le_refl pw)
      rwa [show N - pw + pw = N by omega] at h
    have hpt : ∀ x ∈ List.range (N - pw), f x * f (x + pw) ≈q
        (-(α * (if A x then QRat.one else QRat.zero)) - α * (if A (x + pw) then QRat.one else QRat.zero)) + α * α := by
      intro x hx; rw [List.mem_range] at hx
      simp only [f, balFn, show x < N by omega, show x + pw < N by omega, ite_true]
      cases hAx : A x
      · cases hAxs : A (x + pw)
        · simp only [Bool.false_eq_true, ite_false]
          unfold QRat.eqv QRat.zero
          change ((0 * (α.den : Int) - α.num * 1) * (0 * (α.den : Int) - α.num * 1)) *
              ((((α.den * 1) * (α.den * 1)) * (α.den * α.den) : Nat) : Int) =
            (((-(α.num * 0)) * ((α.den * 1 : Nat) : Int) - (α.num * 0) * ((α.den * 1 : Nat) : Int)) * ((α.den * α.den : Nat) : Int) +
              (α.num * α.num) * (((α.den * 1) * (α.den * 1) : Nat) : Int)) * (((1 * α.den) * (1 * α.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · simp only [Bool.false_eq_true, ite_false, ite_true]
          unfold QRat.eqv QRat.zero QRat.one
          change ((0 * (α.den : Int) - α.num * 1) * (1 * (α.den : Int) - α.num * 1)) *
              ((((α.den * 1) * (α.den * 1)) * (α.den * α.den) : Nat) : Int) =
            (((-(α.num * 0)) * ((α.den * 1 : Nat) : Int) - (α.num * 1) * ((α.den * 1 : Nat) : Int)) * ((α.den * α.den : Nat) : Int) +
              (α.num * α.num) * (((α.den * 1) * (α.den * 1) : Nat) : Int)) * (((1 * α.den) * (1 * α.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
      · cases hAxs : A (x + pw)
        · simp only [Bool.false_eq_true, ite_false, ite_true]
          unfold QRat.eqv QRat.zero QRat.one
          change ((1 * (α.den : Int) - α.num * 1) * (0 * (α.den : Int) - α.num * 1)) *
              ((((α.den * 1) * (α.den * 1)) * (α.den * α.den) : Nat) : Int) =
            (((-(α.num * 1)) * ((α.den * 1 : Nat) : Int) - (α.num * 0) * ((α.den * 1 : Nat) : Int)) * ((α.den * α.den : Nat) : Int) +
              (α.num * α.num) * (((α.den * 1) * (α.den * 1) : Nat) : Int)) * (((1 * α.den) * (1 * α.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · exfalso
          exact hfree x (x + pw) d (by omega) (by omega) (by omega) hAx hAxs rfl
    let c1 := countSet A (N - pw)
    let c2 := countSet (fun x => A (x + pw)) (N - pw)
    have hc1_ge : a ≤ c1 + pw := by
      have hadd := countSet_add A (N - pw) pw
      rw [show N - pw + pw = N by omega] at hadd
      have htail := countSet_le (fun t => A (N - pw + t)) pw
      change a ≤ countSet A (N - pw) + pw; omega
    have hc2_ge : a ≤ c2 + pw := by
      have hadd := countSet_add A pw (N - pw)
      rw [show pw + (N - pw) = N by omega] at hadd
      have hhead := countSet_le A pw
      have hcomm : countSet (fun x => A (pw + x)) (N - pw) = c2 := by
        dsimp only [c2]; unfold countSet; congr 2; funext x; rw [Nat.add_comm]
      rw [hcomm] at hadd; change a ≤ c2 + pw; omega
    have hsum_eq : rSum (List.range (N - pw)) (fun x => f x * f (x + pw)) ≈q
        (-(α * QRat.ofNat c1) - α * QRat.ofNat c2) + QRat.ofNat (N - pw) * (α * α) := by
      have s1 := rSum_eqv_congr (List.range (N - pw)) hpt
      have s2 := rSum_add (List.range (N - pw))
        (fun x => -(α * (if A x then QRat.one else QRat.zero)) - α * (if A (x + pw) then QRat.one else QRat.zero))
        (fun _ => α * α)
      have s3 := rSum_sub (List.range (N - pw))
        (fun x => -(α * (if A x then QRat.one else QRat.zero)))
        (fun x => α * (if A (x + pw) then QRat.one else QRat.zero))
      have hneg_pull : rSum (List.range (N - pw)) (fun x => -(α * (if A x then QRat.one else QRat.zero))) ≈q
          -(α * QRat.ofNat c1) :=
        QRat.eqv_trans (rSum_neg _ _)
          (QRat.eqv_neg_congr (QRat.eqv_trans (rSum_mul_left _ _ _)
            (QRat.eqv_mul_congr (QRat.eqv_refl α) (rSum_ind_eq_countSet A (N - pw)))))
      have hc2_eq : rSum (List.range (N - pw)) (fun x => α * (if A (x + pw) then QRat.one else QRat.zero)) ≈q
          α * QRat.ofNat c2 :=
        QRat.eqv_trans (rSum_mul_left _ _ _)
          (QRat.eqv_mul_congr (QRat.eqv_refl α) (rSum_ind_eq_countSet (fun x => A (x + pw)) (N - pw)))
      have hc3 := rSum_const (List.range (N - pw)) (α * α)
      rw [List.length_range] at hc3
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_add_congr (QRat.eqv_trans s3 (QRat.eqv_sub_congr hneg_pull hc2_eq)) hc3))
    -- From c1 + c2 ≥ 2a - 2 pw ≥ 2a - a/16 = (31/16) a and N - pw ≤ N:
    -- (-a(c1+c2)/N + (N-pw) a²/N²) ≤ (-31/16 + 1) a²/N = -(15/16) a²/N!
    refine QRat.le_of_eqv_left (QRat.eqv_trans hred hsum_eq) ?_
    dsimp only [α]
    change (((-((a : Int) * (c1 : Int))) * ((N * 1 : Nat) : Int) - ((a : Int) * (c2 : Int)) * ((N * 1 : Nat) : Int)) * ((1 * (N * N) : Nat) : Int) +
        (((N - pw : Nat) : Int) * ((a : Int) * (a : Int))) * (((N * 1) * (N * 1) : Nat) : Int)) * ((16 * N : Nat) : Int) ≤
      (-(15 * ((a * a : Nat) : Int))) * ((((N * 1) * (N * 1)) * (1 * (N * N)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hsum_c : 31 * a ≤ 16 * (c1 + c2) := by omega
    have hsum_ci := Int.ofNat_le.mpr hsum_c
    simp only [Int.natCast_mul, Int.natCast_add] at hsum_ci
    have hNsub : ((N - pw : Nat) : Int) ≤ (N : Int) := by omega
    have hN3_nn : (0 : Int) ≤ (N : Int) * ((N : Int) * (N : Int)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hN4_nn : (0 : Int) ≤ ((N : Int) * (N : Int)) * ((N : Int) * (N : Int)) :=
      Int.mul_nonneg (int_sq_nonneg (N : Int)) (int_sq_nonneg (N : Int))
    have ha_nn : (0 : Int) ≤ (a : Int) := by omega
    have ha2_nn : (0 : Int) ≤ (a : Int) * (a : Int) := int_sq_nonneg (a : Int)
    have h1 := Int.mul_le_mul_of_nonneg_left hsum_ci (Int.mul_nonneg ha_nn hN4_nn)
    have h2 := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hNsub ha2_nn) (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) hN3_nn)
    grind
  have hsum := rSum_le_of_le_const shifts hpers
  have hlen : shifts.length = M := by dsimp only [shifts]; rw [List.length_map, List.length_range]
  rw [hlen] at hsum
  have hrhs : QRat.ofNat M * -(QRat.mkPos 15 16 (by decide) * QRat.mkPos (a * a : Nat) N hN) ≈q
      -(QRat.mkPos 15 16 (by decide) * QRat.mkPos (a * a * M : Nat) N hN) := by
    unfold QRat.eqv QRat.ofNat QRat.mkPos
    change ((M : Int) * (-(15 * ((a * a : Nat) : Int)))) * ((16 * N : Nat) : Int) =
      (-(15 * ((a * a * M : Nat) : Int))) * ((1 * (16 * N) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_left hswap (QRat.le_of_eqv_right hsum hrhs)

private theorem dft_normSq_le_P_sq {P : Nat} (ω : GaussRat) (hunit : ω.normSq ≈q QRat.one)
    (f : Nat → GaussRat) (hf1 : ∀ x, x < P → (f x).normSq ≤ QRat.one) (r : Nat) :
    (dft ω P f r).normSq ≤ QRat.ofNat P * QRat.ofNat P := by
  unfold dft
  have hcs := normSq_gSum_le_rSum (List.range P) (fun x => f x * χ ω P (r * x))
  rw [List.length_range] at hcs
  have hpt : ∀ x ∈ List.range P, (f x * χ ω P (r * x)).normSq ≤ QRat.one := by
    intro x hx; rw [List.mem_range] at hx
    have h1 := QRat.eqv_trans (normSq_mul (f x) (χ ω P (r * x)))
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq hunit P (r * x))) (QRat.mul_one_eqv _))
    exact QRat.le_of_eqv_left h1 (hf1 x hx)
  have hsum := rSum_le_of_le_const (List.range P) hpt
  rw [List.length_range] at hsum
  exact QRat.le_trans hcs
    (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) (QRat.le_of_eqv_right hsum (QRat.mul_one_eqv _)))

private theorem shiftConv_normSq_le {P : Nat} (hP : 0 < P) (f : Nat → GaussRat)
    (hf1 : ∀ y, y < P → (f y).normSq ≤ QRat.one) (shifts : List Nat) (x : Nat) :
    (shiftConv P f shifts x).normSq ≤ QRat.ofNat (shifts.length * shifts.length) := by
  unfold shiftConv
  have hcs := normSq_gSum_le_rSum shifts (fun s => f ((x + s) % P))
  have hsum := rSum_le_of_le_const shifts (f := fun s => (f ((x + s) % P)).normSq) (fun s _ => hf1 ((x + s) % P) (Nat.mod_lt (x + s) hP))
  have h1 := QRat.le_trans hcs
    (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg shifts.length) (QRat.le_of_eqv_right hsum (QRat.mul_one_eqv _)))
  have hre : QRat.ofNat shifts.length * QRat.ofNat shifts.length ≈q QRat.ofNat (shifts.length * shifts.length) := by
    unfold QRat.eqv QRat.ofNat
    change ((shifts.length : Int) * (shifts.length : Int)) * 1 = ((shifts.length * shifts.length : Nat) : Int) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right h1 hre

private theorem shiftKernel_normSq_le {P : Nat} (ω : GaussRat) (hunit : ω.normSq ≈q QRat.one)
    (shifts : List Nat) (r : Nat) :
    (shiftKernel ω P shifts r).normSq ≤ QRat.ofNat shifts.length * QRat.ofNat shifts.length := by
  unfold shiftKernel
  have hcs := normSq_gSum_le_rSum shifts (fun s => χ ω P (r * s))
  have hsum := rSum_le_of_le_const shifts (fun s _ => QRat.le_of_eqv (χ_normSq hunit P (r * s)))
  exact QRat.le_trans hcs
    (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg shifts.length) (QRat.le_of_eqv_right hsum (QRat.mul_one_eqv _)))

private theorem dft_balFn_zero {A : Nat → Bool} {N P : Nat} (ω : GaussRat)
    (hN : 0 < N) (hNP : N ≤ P) :
    (dft ω P (fun x => ofQRat (balFn A N hN x)) 0).normSq ≈q QRat.zero := by
  have h0 : dft ω P (fun x => ofQRat (balFn A N hN x)) 0 ≈g GaussRat.zero := by
    unfold dft
    have h1 : gSum (List.range P) (fun x => ofQRat (balFn A N hN x) * χ ω P (0 * x)) ≈g
        gSum (List.range P) (fun x => ofQRat (balFn A N hN x)) :=
      gSum_eqv_congr (List.range P) fun x _ => by
        have hχ0 : χ ω P (0 * x) = GaussRat.one := by unfold χ; simp [GaussRat.pow]
        rw [hχ0]; exact GaussRat.mul_one_eqv (ofQRat (balFn A N hN x))
    have hre := QRat.eqv_trans (gSum_re_eqv (List.range P) (fun x => ofQRat (balFn A N hN x))) (balFn_sum_zero hN hNP)
    have him : (gSum (List.range P) (fun x => ofQRat (balFn A N hN x))).im ≈q QRat.zero := by
      have s1 := gSum_im_eqv (List.range P) (fun x => ofQRat (balFn A N hN x))
      have s2 := rSum_const (List.range P) QRat.zero
      have s3 : QRat.ofNat (List.range P).length * QRat.zero ≈q QRat.zero := by
        unfold QRat.eqv QRat.ofNat QRat.zero; change (((List.range P).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    exact GaussRat.eqv_trans h1 ⟨hre, him⟩
  exact GaussRat.normSq_eqv_congr h0

/-! Opaque `QRat` arithmetic extractors (zero `isDefEq` unfolding bloat). -/

private theorem qrat_le_add64_of_sub {T R : QRat} {K : Nat}
    (hsub : T - R ≤ QRat.mkPos 1 64 (by decide)) (hR : R ≤ QRat.ofNat K) :
    T ≤ QRat.ofNat K + QRat.mkPos 1 64 (by decide) := by
  change (T.num * (R.den : Int) - R.num * (T.den : Int)) * 64 ≤ 1 * ((T.den * R.den : Nat) : Int) at hsub
  change R.num * 1 ≤ (K : Int) * (R.den : Int) at hR
  change T.num * ((1 * 64 : Nat) : Int) ≤ ((K : Int) * 64 + 1 * 1) * (T.den : Int)
  simp only [Int.natCast_mul, Int.natCast_one] at hsub hR ⊢
  have hRd := QRat.den_int_pos R; have hTd := QRat.den_int_pos T
  have h1 := Int.mul_le_mul_of_nonneg_right hR (Int.mul_nonneg (by omega : (0 : Int) ≤ 64) (Int.le_of_lt hTd))
  have hsc : (T.num * 64) * (R.den : Int) ≤ (((K : Int) * 64 + 1) * (T.den : Int)) * (R.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right hsc hRd

private theorem qrat_maj_lo_extract {a M : Nat} {ME : QRat} (hM : 0 < M)
    (h3 : QRat.mkPos 59 16 (by decide) * QRat.ofNat (a * a * M) ≤
          QRat.ofNat M * ME + QRat.mkPos 9 16 (by decide) * QRat.ofNat (a * a * M)) :
    QRat.ofNat (3 * a * a) ≤ ME := by
  change (59 * ((a * a * M : Nat) : Int)) * (((1 * ME.den) * (16 * 1) : Nat) : Int) ≤
    (((M : Int) * ME.num) * ((16 * 1 : Nat) : Int) + (9 * ((a * a * M : Nat) : Int)) * ((1 * ME.den : Nat) : Int)) *
      ((16 * 1 : Nat) : Int) at h3
  change ((3 * a * a : Nat) : Int) * (ME.den : Int) ≤ ME.num * 1
  simp only [Int.natCast_mul, Int.natCast_one] at h3 ⊢
  have hMd := QRat.den_int_pos ME
  have ha2M : (0 : Int) ≤ ((a : Int) * (a : Int)) * (M : Int) :=
    Int.mul_nonneg (int_sq_nonneg (a : Int)) (Int.natCast_nonneg M)
  have hM_pos : (0 : Int) < (M : Int) := by omega
  have hsc : (((3 * (a : Int)) * (a : Int)) * (ME.den : Int)) * (M : Int) ≤ (ME.num * 1) * (M : Int) := by
    have : (50 * ((a : Int) * (a : Int) * (M : Int))) * (ME.den : Int) ≤ (16 * (M : Int)) * ME.num := by grind
    have h48 : 48 * ((a : Int) * (a : Int) * (M : Int)) * (ME.den : Int) ≤
        50 * ((a : Int) * (a : Int) * (M : Int)) * (ME.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by grind) (Int.le_of_lt hMd)
    grind
  exact Int.le_of_mul_le_mul_right hsc hM_pos

private theorem qrat_fk_sc_extract {a L N P : Nat} {FK SC : QRat}
    (ha : 0 < a) (hL : 0 < L) (hN : 0 < N) (hP4N : P = 4 * N)
    (hfk : QRat.ofNat (3 * a * a * L * L) ≤ QRat.ofNat 2 * FK)
    (hdiff : FK - QRat.ofNat P * SC ≤ QRat.mkPos 1 32 (by decide)) :
    QRat.mkPos (a * a * L * L : Nat) (4 * N) (by omega) ≤ SC := by
  change ((3 * a * a * L * L : Nat) : Int) * ((1 * FK.den : Nat) : Int) ≤ (2 * FK.num) * 1 at hfk
  change (FK.num * ((1 * SC.den : Nat) : Int) - ((P : Int) * SC.num) * (FK.den : Int)) * 32 ≤
    1 * ((FK.den * (1 * SC.den) : Nat) : Int) at hdiff
  change ((a * a * L * L : Nat) : Int) * (SC.den : Int) ≤ SC.num * ((4 * N : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one] at hfk hdiff ⊢
  have hFKd := QRat.den_int_pos FK; have hSCd := QRat.den_int_pos SC
  have haL_ge1 : (1 : Int) ≤ ((a : Int) * (a : Int)) * ((L : Int) * (L : Int)) := by
    have := Nat.mul_pos (Nat.mul_pos ha ha) (Nat.mul_pos hL hL)
    have h' := Int.ofNat_le.mpr this; simp only [Int.natCast_mul] at h'; grind
  have h1 := Int.mul_le_mul_of_nonneg_right hfk (Int.mul_nonneg (by omega : (0 : Int) ≤ 16) (Int.le_of_lt hSCd))
  have h16 := Int.mul_le_mul_of_nonneg_right haL_ge1 (Int.mul_nonneg (Int.le_of_lt hSCd) (Int.le_of_lt hFKd))
  have hP_i : (P : Int) = 4 * (N : Int) := by omega
  rw [hP_i] at hdiff
  have hsc : ((a : Int) * (a : Int) * (L : Int) * (L : Int) * (SC.den : Int)) * (32 * (FK.den : Int)) ≤
      (SC.num * (4 * (N : Int))) * (32 * (FK.den : Int)) := by grind
  exact Int.le_of_mul_le_mul_right hsc (show (0 : Int) < 32 * (FK.den : Int) by omega)

private theorem qrat_int_l2_extract {a L N Bstep : Nat} {SI : QRat}
    (hN : 0 < N) (hB : 32 * Bstep * N ≤ a * a)
    (hcomb : QRat.mkPos (a * a * L * L : Nat) (4 * N) (by omega) ≤
      SI + (QRat.ofNat (Bstep * L * L) + QRat.ofNat (Bstep * L * L))) :
    QRat.mkPos (3 * a * a * L * L : Nat) (16 * N) (by omega) ≤ SI := by
  change ((a * a * L * L : Nat) : Int) * ((SI.den * (1 * 1) : Nat) : Int) ≤
    (SI.num * ((1 * 1 : Nat) : Int) + (((Bstep * L * L : Nat) : Int) * 1 + ((Bstep * L * L : Nat) : Int) * 1) * (SI.den : Int)) *
      ((4 * N : Nat) : Int) at hcomb
  change ((3 * a * a * L * L : Nat) : Int) * (SI.den : Int) ≤ SI.num * ((16 * N : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one] at hcomb ⊢
  have hB_le : 32 * (Bstep * L * L) * N ≤ a * a * L * L := by
    have h2 := Nat.mul_le_mul_right (L * L) hB; grind
  have hB_i := Int.ofNat_le.mpr hB_le; simp only [Int.natCast_mul] at hB_i
  have h1 := Int.mul_le_mul_of_nonneg_right hB_i (Int.le_of_lt (QRat.den_int_pos SI))
  grind

private theorem qrat_neg_le_of_zero_le_add {B : Nat} {SI : QRat}
    (hle0 : QRat.zero ≤ SI + (QRat.ofNat B + QRat.ofNat B)) :
    -SI ≤ QRat.ofNat (2 * B) := by
  change (0 : Int) * ((SI.den * (1 * 1) : Nat) : Int) ≤
    (SI.num * ((1 * 1 : Nat) : Int) + ((B : Int) * 1 + (B : Int) * 1) * (SI.den : Int)) * 1 at hle0
  change (-SI.num) * 1 ≤ ((2 * B : Nat) : Int) * (SI.den : Int)
  simp only [Int.natCast_mul, Int.natCast_one] at hle0 ⊢; grind

private theorem qrat_diff_sq_extract {P E K : Nat} {D : QRat} (hE : 0 < E) (hKP : K ≤ P)
    (hsc : QRat.ofNat (E * E) * D ≤ QRat.ofNat (4 * P * P * K * K)) :
    D ≤ QRat.mkPos (2 * P * P : Nat) E hE * QRat.mkPos (2 * P * P : Nat) E hE := by
  change (((E * E : Nat) : Int) * D.num) * 1 ≤ ((4 * P * P * K * K : Nat) : Int) * ((1 * D.den : Nat) : Int) at hsc
  change D.num * ((E * E : Nat) : Int) ≤ (((2 * P * P : Nat) : Int) * ((2 * P * P : Nat) : Int)) * (D.den : Int)
  simp only [Int.natCast_mul, Int.natCast_one] at hsc ⊢
  have hKK : 4 * P * P * K * K ≤ (2 * P * P) * (2 * P * P) := by
    have h1 : K * K ≤ P * P := Nat.mul_le_mul hKP hKP
    have h2 := Nat.mul_le_mul_left (4 * P * P) h1; grind
  have hKK_i := Int.ofNat_le.mpr hKK; simp only [Int.natCast_mul] at hKK_i
  have h3 := Int.mul_le_mul_of_nonneg_right hKK_i (Int.le_of_lt (QRat.den_int_pos D))
  grind

private theorem qrat_comb_sub32_le {S1 PJ B : QRat}
    (hS1_PJ : S1 - PJ ≤ QRat.mkPos 1 32 (by decide)) (hPJ_le : PJ ≤ -B) :
    B - QRat.mkPos 1 32 (by decide) ≤ -S1 := by
  change (S1.num * (PJ.den : Int) - PJ.num * (S1.den : Int)) * 32 ≤ 1 * ((S1.den * PJ.den : Nat) : Int) at hS1_PJ
  change PJ.num * (B.den : Int) ≤ (-B.num) * (PJ.den : Int) at hPJ_le
  change (B.num * 32 - 1 * (B.den : Int)) * (S1.den : Int) ≤ (-S1.num) * ((B.den * 32 : Nat) : Int)
  simp only [Int.natCast_mul, Int.one_mul] at hS1_PJ ⊢
  have hS1d := QRat.den_int_pos S1; have hPJd := QRat.den_int_pos PJ; have hBd := QRat.den_int_pos B
  have ha1 := Int.mul_le_mul_of_nonneg_right hS1_PJ (Int.le_of_lt hBd)
  have ha2 := Int.mul_le_mul_of_nonneg_right hPJ_le (Int.mul_nonneg (by omega : (0 : Int) ≤ 32) (Int.le_of_lt hS1d))
  have hfin_scaled : ((B.num * 32 - (B.den : Int)) * (S1.den : Int)) * (PJ.den : Int) ≤
      ((-S1.num) * ((B.den : Int) * 32)) * (PJ.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right hfin_scaled hPJd

private theorem sarkozy_E_tiny {P C : Nat} {X : QRat} (hP : 1 ≤ P) (hC : C ≤ 100)
    (hEX : QRat.ofNat (1048576 * P ^ 8 * 5 ^ P) * X ≤ QRat.ofNat (C * P * P * P * P * P * P * P * 5 ^ P)) :
    X ≤ QRat.mkPos 1 64 (by decide) := by
  let E := 1048576 * P ^ 8 * 5 ^ P
  have h5P : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
  have hP8 : 1 ≤ P ^ 8 := Nat.one_le_pow 8 P (by omega)
  have hE1 : 1 ≤ E := by have := Nat.mul_pos hP8 h5P; dsimp only [E]; grind
  change ((E : Int) * X.num) * 1 ≤ ((C * P * P * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((1 * X.den : Nat) : Int) at hEX
  change X.num * 64 ≤ 1 * (X.den : Int)
  simp only [Int.natCast_mul, Int.natCast_one] at hEX
  have hP7_eq : C * P * P * P * P * P * P * P * 5 ^ P = C * (P ^ 7 * 5 ^ P) := by grind
  have hE_eq : E = (1048576 * P) * (P ^ 7 * 5 ^ P) := by dsimp only [E]; grind
  have hC64 : 64 * (C * P * P * P * P * P * P * P * 5 ^ P) ≤ E := by
    rw [hP7_eq, hE_eq]
    have h1 : 64 * C ≤ 1048576 * P := by omega
    have h2 := Nat.mul_le_mul_right (P ^ 7 * 5 ^ P) h1; grind
  have hX_le : X.num * 64 * (E : Int) ≤ (1 * (X.den : Int)) * (E : Int) := by
    have h1 : X.num * 64 * (E : Int) = 64 * ((E : Int) * X.num) := by grind
    have h2 : 64 * ((E : Int) * X.num) ≤ (64 * ((C * P * P * P * P * P * P * P * 5 ^ P : Nat) : Int)) * (X.den : Int) := by
      have := Int.mul_le_mul_of_nonneg_left hEX (by omega : (0 : Int) ≤ 64); grind
    have h3 : (64 * ((C * P * P * P * P * P * P * P * 5 ^ P : Nat) : Int)) * (X.den : Int) ≤ (E : Int) * (X.den : Int) := by
      have hC_i := Int.ofNat_le.mpr hC64; simp only [Int.natCast_mul] at hC_i
      exact Int.mul_le_mul_of_nonneg_right hC_i (Int.le_of_lt (QRat.den_int_pos X))
    grind
  exact Int.le_of_mul_le_mul_right hX_le (by omega)

/-- Decidable major-arc predicate for degree `k ≥ 2` on frequency `r < P`:
    `r ≠ 0` and `∃ 1 ≤ q ≤ Q` with nearest integer `a_rnd = (q * r + P / 2) / P` satisfying
    `|q * r - a_rnd * P| * M' ^ k ≤ q * S ^ k * P`. -/
def isMajorPowBool (k P M' Q S r : Nat) : Bool :=
  if r == 0 then false
  else (List.range Q).any (fun q0' =>
    let q := q0' + 1
    let a := (q * r + P / 2) / P
    decide ((if a * P ≤ q * r then q * r - a * P else a * P - q * r) * M' ^ k ≤ q * S ^ k * P))

/-- Bridge: when `P` is even (`P = 4 * N`), `r ≠ 0`, and `isMajorPowBool k P M' Q S r = false`,
    `¬ isMajorPow k P M' Q S r` holds! -/
theorem not_isMajorPow_of_bool_false {k P M' Q S r : Nat}
    (hP_pos : 0 < P) (hP_even : P = 2 * (P / 2)) (hrne : r ≠ 0)
    (hfalse : isMajorPowBool k P M' Q S r = false) :
    ¬ isMajorPow k P M' Q S r := by
  intro ⟨q, a_num, hq1, hqQ, _, hΔ⟩
  dsimp only [isMajorPowBool] at hfalse
  rw [show (r == 0) = false from beq_false_of_ne hrne] at hfalse
  simp only [Bool.false_eq_true, ite_false, List.any_eq_false] at hfalse
  have hmem : q - 1 ∈ List.range Q := List.mem_range.mpr (by omega)
  have hnot := hfalse (q - 1) hmem
  rw [show q - 1 + 1 = q by omega] at hnot
  let a_rnd := (q * r + P / 2) / P
  have hrnd_le : (if a_rnd * P ≤ q * r then q * r - a_rnd * P else a_rnd * P - q * r) ≤
      (if a_num * P ≤ q * r then q * r - a_num * P else a_num * P - q * r) := by
    have hdiv := Nat.div_add_mod (q * r + P / 2) P
    have hmod := Nat.mod_lt (q * r + P / 2) hP_pos
    have hlo : P * a_rnd ≤ q * r + P / 2 := by dsimp only [a_rnd]; omega
    have hhi : q * r + P / 2 < P * a_rnd + P := by dsimp only [a_rnd]; omega
    have hcomm_r : a_rnd * P = P * a_rnd := Nat.mul_comm _ _
    have hcomm_n : a_num * P = P * a_num := Nat.mul_comm _ _
    have hd_rnd : (if a_rnd * P ≤ q * r then q * r - a_rnd * P else a_rnd * P - q * r) ≤ P / 2 := by
      rw [hcomm_r]; split <;> omega
    by_cases heq : a_rnd = a_num
    · rw [heq]; exact Nat.le_refl _
    · have hd_num : P / 2 ≤ (if a_num * P ≤ q * r then q * r - a_num * P else a_num * P - q * r) := by
        rw [hcomm_n]
        by_cases hlt : a_num < a_rnd
        · have hstep : P * a_num + P ≤ P * a_rnd := by
            have := Nat.mul_le_mul_left P (show a_num + 1 ≤ a_rnd by omega)
            rwa [Nat.mul_add, Nat.mul_one] at this
          split <;> omega
        · have hstep : P * a_rnd + P ≤ P * a_num := by
            have := Nat.mul_le_mul_left P (show a_rnd + 1 ≤ a_num by omega)
            rwa [Nat.mul_add, Nat.mul_one] at this
          split <;> omega
      exact Nat.le_trans hd_rnd hd_num
  have hle_rnd := Nat.le_trans (Nat.mul_le_mul_right (M' ^ k) hrnd_le) hΔ
  exact hnot (decide_eq_true hle_rnd)

/-- Bridge between `shiftKernel` over `d = 1..M` and `weylSum` over `d = 0..M`:
    `|shiftKernel|^2 ≤ 2 * |weylSum (M + 1)|^2 + 2`! -/
private theorem shiftKernel_pow_normSq_le_weyl {k P M r : Nat} (hk : 1 ≤ k) (ω : GaussRat) :
    let shifts := (List.range M).map (fun j => (j + 1) ^ k)
    (shiftKernel ω P shifts r).normSq ≤
      QRat.ofNat 2 * (weylSum ω P (M + 1) (fun d => r * d ^ k)).normSq + QRat.ofNat 2 := by
  dsimp only
  have heq_sum : weylSum ω P (M + 1) (fun d => r * d ^ k) ≈g
      GaussRat.one + shiftKernel ω P ((List.range M).map (fun j => (j + 1) ^ k)) r := by
    unfold weylSum shiftKernel
    have hrg : ∀ t, List.range (t + 1) = 0 :: (List.range t).map (· + 1) := by
      intro t; induction t with
      | zero => rfl
      | succ u ihu =>
        calc List.range (u + 2) = List.range (u + 1) ++ [u + 1] := List.range_succ
          _ = (0 :: (List.range u).map (· + 1)) ++ [u + 1] := by rw [ihu]
          _ = 0 :: ((List.range u).map (· + 1) ++ [u + 1]) := rfl
          _ = 0 :: (List.range u ++ [u]).map (· + 1) := by rw [List.map_append]; rfl
          _ = 0 :: (List.range (u + 1)).map (· + 1) := by rw [← List.range_succ]
    have hmap : ∀ (l : List Nat) (g : Nat → Nat) (F : Nat → GaussRat), gSum (l.map g) F = gSum l (fun j => F (g j)) := by
      intro l g F; induction l with | nil => rfl | cons u ts ih => simp [gSum, ih]
    rw [hrg M]
    simp only [gSum]
    rw [hmap, hmap]
    have h0 : χ ω P (r * 0 ^ k) = GaussRat.one := by
      rw [Nat.zero_pow (by omega), Nat.mul_zero]; unfold χ; simp [GaussRat.pow]
    rw [h0]
    exact GaussRat.eqv_refl _
  let K := shiftKernel ω P ((List.range M).map (fun j => (j + 1) ^ k)) r
  let W := weylSum ω P (M + 1) (fun d => r * d ^ k)
  have hsub : K ≈g W + ⟨-QRat.one, QRat.zero⟩ := by
    have h1 := GaussRat.eqv_add_congr heq_sum (GaussRat.eqv_refl ⟨-QRat.one, QRat.zero⟩)
    have h2 : (GaussRat.one + K) + ⟨-QRat.one, QRat.zero⟩ ≈g K := by
      constructor
      · unfold GaussRat.one QRat.eqv QRat.one QRat.zero
        change ((1 * (K.re.den : Int) + K.re.num * 1) * 1 + (-1) * ((1 * K.re.den : Nat) : Int)) * (K.re.den : Int) =
          K.re.num * (((1 * K.re.den) * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      · unfold GaussRat.one QRat.eqv QRat.one QRat.zero
        change ((0 * (K.im.den : Int) + K.im.num * 1) * 1 + 0 * ((1 * K.im.den : Nat) : Int)) * (K.im.den : Int) =
          K.im.num * (((1 * K.im.den) * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact GaussRat.eqv_symm (GaussRat.eqv_trans h1 h2)
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsub) (normSq_add_le_two W ⟨-QRat.one, QRat.zero⟩)
  have hm1 : (⟨-QRat.one, QRat.zero⟩ : GaussRat).normSq ≈q QRat.one := by decide
  have h2eq : QRat.ofInt 2 * W.normSq + QRat.ofInt 2 * (⟨-QRat.one, QRat.zero⟩ : GaussRat).normSq ≈q
      QRat.ofNat 2 * W.normSq + QRat.ofNat 2 :=
    QRat.eqv_add_congr (QRat.eqv_refl _)
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hm1) (QRat.mul_one_eqv _))
  exact QRat.le_of_eqv_right htri h2eq

/-- **All-Degree `k ≥ 2` Major-Arc Fourier Energy Lower Bound (`sarkozy_major_arc_energy_all_k`)**:
    For EVERY `k ≥ 2`, on `P = 4 * N` with precision `E = 1048576 * P^8 * 5^P`, any
    `k`-th-power-difference-free set `A ⊆ [0, N)` in the Case-2 parameter regime concentrates
    `≥ 3 * a²` Fourier `L²` energy on the major arcs `isMajorPowBool k (4*N) (M+1) Q S`! -/
theorem sarkozy_major_arc_energy_all_k
    {k : Nat} {A : Nat → Bool} {N M Q S B_den : Nat}
    (hk : 2 ≤ k) (hN : 32 ≤ N) (hfree : IsPowerDiffFree k A N)
    (ha_pos : 1 ≤ countSet A N)
    (hM_ge16 : 16 ≤ M) (hMk_a : 32 * M ^ k ≤ countSet A N)
    (h16N_aM : 16 * N ≤ countSet A N * M)
    (hB_den : 1024 * N * N ≤ B_den * countSet A N * countSet A N)
    (hReg1 : weylC1 k * B_den ^ (4 * 2 ^ k) ≤ M + 1)
    (hReg2 : weylC2 k * B_den ^ (2 ^ (k - 1)) ≤ S)
    (hReg3 : weylC3 k * B_den ^ (2 ^ k) ≤ Q)
    (hS_M : 2 * S ^ 4 ≤ M + 1)
    (hT_M : (2 * fact k * S ^ k) ^ 4 ≤ (M + 1) ^ 3)
    (R : RatRootOfUnity (4 * N) (1048576 * (4 * N) ^ 8 * 5 ^ (4 * N))) :
    QRat.ofNat (3 * countSet A N * countSet A N) ≤
      rSum (List.range (4 * N)) (fun r =>
        if isMajorPowBool k (4 * N) (M + 1) Q S r then
          (dft R.ω (4 * N) (fun x => ofQRat (balFn A N (by omega) x)) r).normSq
        else QRat.zero) := by
  have hN0 : 0 < N := by omega
  let a := countSet A N
  let P := 4 * N
  have hP128 : 128 ≤ P := by dsimp only [P]; omega
  have hP3 : 3 ≤ P := by omega
  have hP_pos : 0 < P := by omega
  have ha_le_N : a ≤ N := countSet_le A N
  have hM_le_Mk : M ≤ M ^ k := by
    calc M = M ^ 1 := (Nat.pow_one M).symm
      _ ≤ M ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hMN : M < N := by omega
  have h2MP : 2 * (M + 1) ≤ P := by dsimp only [P]; omega
  let E : Nat := 1048576 * P ^ 8 * 5 ^ P
  have h5P : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
  have hP8 : 1 ≤ P ^ 8 := Nat.one_le_pow 8 P hP_pos
  have hE1 : 1 ≤ E := by have := Nat.mul_pos hP8 h5P; dsimp only [E]; grind
  have hEP2 : P * P ≤ E := by
    have hP2 : P * P ≤ P ^ 8 := by
      have : P ^ 8 = (P * P) * P ^ 6 := by grind
      rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow 6 P hP_pos)
    have h1 : P ^ 8 ≤ 1048576 * P ^ 8 := Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.le_trans hP2 (Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h5P))
  have hB1 : 1 ≤ B_den := by
    by_cases h0 : B_den = 0
    · rw [h0] at hB_den; simp only [Nat.zero_mul] at hB_den
      have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < 1024) hN0) hN0; omega
    · omega
  let f : Nat → QRat := balFn A N hN0
  let fg : Nat → GaussRat := fun x => ofQRat (f x)
  have hfg1 : ∀ x, x < P → (fg x).normSq ≤ QRat.one := by
    intro x _
    have hsq : (fg x).normSq ≈q f x * f x := by
      dsimp only [fg, ofQRat]; unfold GaussRat.normSq
      exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by decide : QRat.zero * QRat.zero ≈q QRat.zero))
        (QRat.add_zero_eqv _)
    exact QRat.le_of_eqv_left hsq (balFn_sq_le_one hN0 x)
  have hE_tiny : ∀ (C : Nat) (X : QRat), C ≤ 100 →
      QRat.ofNat E * X ≤ QRat.ofNat (C * P * P * P * P * P * P * P * 5 ^ P) →
      X ≤ QRat.mkPos 1 64 (by decide) := fun C X hC hEX => sarkozy_E_tiny (by omega) hC hEX
  let powShifts := (List.range M).map (fun j => (j + 1) ^ k)
  have hpow_len : powShifts.length = M := by dsimp only [powShifts]; rw [List.length_map, List.length_range]
  let isMajorBool : Nat → Bool := isMajorPowBool k P (M + 1) Q S
  -- Minor-arc bound via weyl_all_k_minor_arc_bound + shiftKernel_pow_normSq_le_weyl!
  have hminor_weyl : ∀ r, 1 ≤ r → r < P → isMajorBool r = false →
      (shiftKernel R.ω P powShifts r).normSq ≤
        QRat.mkPos (a * M : Nat) (8 * N) (by omega) * QRat.mkPos (a * M : Nat) (8 * N) (by omega) := by
    intro r hr1 hrP hmin
    have hnot := not_isMajorPow_of_bool_false hP_pos (by dsimp only [P]; omega) (by omega) hmin
    have hweyl := weyl_all_k_minor_arc_bound hk hP128 hEP2 R (by omega) h2MP hrP hB1
      hReg1 hReg2 hReg3 hS_M hT_M hnot
    have hshift := shiftKernel_pow_normSq_le_weyl (k := k) (P := P) (M := M) (r := r) (by omega) R.ω
    dsimp only at hshift
    refine QRat.le_trans hshift ?_
    let W := (weylSum R.ω P (M + 1) (fun d => r * d ^ k)).normSq
    change ((B_den : Int) * W.num) * 1 ≤ (((M + 1) * (M + 1) : Nat) : Int) * ((1 * W.den : Nat) : Int) at hweyl
    change ((2 * W.num) * 1 + 2 * ((1 * W.den : Nat) : Int)) * (((8 * N) * (8 * N) : Nat) : Int) ≤
      (((a * M : Nat) : Int) * ((a * M : Nat) : Int)) * (((1 * W.den) * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one] at hweyl ⊢
    -- Multiply by B_den > 0:
    -- 2 * W.num * 64 * N^2 * B_den ≤ 128 * N^2 * (M+1)^2 * W.den ≤ 512 * N^2 * M^2 * W.den ≤ (1/2) * B_den * a^2 * M^2 * W.den
    -- AND 2 * 64 * N^2 * B_den = 128 * N^2 * B_den ≤ (1/2) * B_den * a^2 * M^2 (since 16 * N ≤ a * M ⟹ 256 * N^2 ≤ a^2 * M^2)!
    have hM1_sq : (M + 1) * (M + 1) ≤ 4 * (M * M) := by
      have : M + 1 ≤ 2 * M := by omega
      have := Nat.mul_le_mul this this; grind
    have h128 : 128 * (N * N) * ((M + 1) * (M + 1)) * 2 ≤ B_den * (a * M) * (a * M) := by
      have h1 : 128 * (N * N) * ((M + 1) * (M + 1)) * 2 ≤ 1024 * (N * N) * (M * M) := by
        have := Nat.mul_le_mul_left (256 * (N * N)) hM1_sq; grind
      have h2 := Nat.mul_le_mul_right (M * M) hB_den; grind
    have h256 : 256 * (N * N) ≤ (a * M) * (a * M) := by
      have := Nat.mul_le_mul h16N_aM h16N_aM; grind
    have hB_pos : (0 : Int) < (B_den : Int) := by omega
    have hWd := QRat.den_int_pos W
    have hN2_nn : (0 : Int) ≤ (N : Int) * (N : Int) := int_sq_nonneg (N : Int)
    have h1 := Int.mul_le_mul_of_nonneg_left hweyl (Int.mul_nonneg (by omega : (0 : Int) ≤ 128) hN2_nn)
    have h128_i := Int.ofNat_le.mpr h128; simp only [Int.natCast_mul] at h128_i
    have h256_i := Int.ofNat_le.mpr h256; simp only [Int.natCast_mul] at h256_i
    have h2 := Int.mul_le_mul_of_nonneg_right h128_i (Int.le_of_lt hWd)
    have h3 := Int.mul_le_mul_of_nonneg_right h256_i (Int.mul_nonneg (Int.le_of_lt hB_pos) (Int.le_of_lt hWd))
    have hscaled : (((2 * W.num) * 1 + 2 * (1 * (W.den : Int))) * ((8 * (N : Int)) * (8 * (N : Int)))) * (B_den : Int) ≤
        ((((a : Int) * (M : Int)) * ((a : Int) * (M : Int))) * ((1 * (W.den : Int)) * 1)) * (B_den : Int) := by
      -- 2 * 64 * N^2 * (B_den * W.num) ≤ 128 * N^2 * (M+1)^2 * W.den ≤ (1/2) * B_den * (a*M)^2 * W.den
      -- and 128 * N^2 * B_den * W.den ≤ (1/2) * B_den * (a*M)^2 * W.den!
      have hhalf1 : 2 * (128 * ((N : Int) * (N : Int)) * ((B_den : Int) * W.num)) ≤
          ((B_den : Int) * ((a : Int) * (M : Int)) * ((a : Int) * (M : Int))) * (W.den : Int) := by grind
      have hhalf2 : 2 * (128 * ((N : Int) * (N : Int)) * (B_den : Int) * (W.den : Int)) ≤
          ((B_den : Int) * ((a : Int) * (M : Int)) * ((a : Int) * (M : Int))) * (W.den : Int) := by grind
      grind
    exact Int.le_of_mul_le_mul_right hscaled hB_pos
  -- Step B: Plancherel + correlation bound + major/minor split!
  let hconv : Nat → GaussRat := shiftConv P fg powShifts
  have hconv_P : ∀ x, x < P → (hconv x).normSq ≤ QRat.ofNat (P * P) := by
    intro x _
    have h1 := shiftConv_normSq_le hP_pos fg hfg1 powShifts x
    rw [hpow_len] at h1
    have hMP : QRat.ofNat (M * M) ≤ QRat.ofNat (P * P) := by
      change ((M * M : Nat) : Int) * 1 ≤ ((P * P : Nat) : Int) * 1
      have := Nat.mul_le_mul (show M ≤ P by omega) (show M ≤ P by omega); omega
    exact QRat.le_trans h1 hMP
  have hplanch := (dft_plancherel_re_approx hP3 hE1 R fg hconv hfg1 hconv_P).1
  have hreal_corr : rSum (List.range P) (fun x => (fg x * (hconv x).conj).re) ≈q
      rSum (List.range P) (fun x => f x * rSum powShifts (fun s => f ((x + s) % P))) := by
    apply rSum_eqv_congr (List.range P); intro x _
    have hhc_re : (hconv x).re ≈q rSum powShifts (fun s => f ((x + s) % P)) :=
      gSum_re_eqv powShifts (fun s => fg ((x + s) % P))
    have hfg_re : (fg x * (hconv x).conj).re ≈q f x * (hconv x).re := by
      dsimp only [fg, ofQRat]; unfold GaussRat.conj QRat.eqv QRat.zero
      let u := f x; let v := (hconv x).re; let w := (hconv x).im
      change ((u.num * v.num) * ((1 * w.den : Nat) : Int) - (0 * (-w.num)) * ((u.den * v.den : Nat) : Int)) * ((u.den * v.den : Nat) : Int) =
        (u.num * v.num) * (((u.den * v.den) * (1 * w.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans hfg_re (QRat.eqv_mul_congr (QRat.eqv_refl _) hhc_re)
  have hper_r_corr : ∀ r ∈ List.range P,
      (dft R.ω P fg r).normSq * (shiftKernel R.ω P powShifts r).re - (dft R.ω P fg r * (dft R.ω P hconv r).conj).re ≤
        QRat.mkPos (2 * P * P * P : Nat) E (by omega) := by
    intro r _
    have hsc := dft_shift_conv_approx hP3 hE1 R fg hfg1 powShifts r
    rw [hpow_len] at hsc
    have hdiff_sq := qrat_diff_sq_extract (by omega) (by omega) hsc
    have hpert := (abs_re_mul_conj_sub_le (qrat_ofNat_nonneg P)
      (by unfold QRat.zero QRat.mkPos QRat.ofInt; change (0 : Int) * (E : Int) ≤ ((2 * P * P : Nat) : Int) * 1; omega)
      (dft_normSq_le_P_sq R.ω R.unit fg hfg1 r) hdiff_sq).2
    have hid_r : (dft R.ω P fg r * (dft R.ω P fg r * (shiftKernel R.ω P powShifts r).conj).conj).re ≈q
        (dft R.ω P fg r).normSq * (shiftKernel R.ω P powShifts r).re := by
      let u := dft R.ω P fg r; let w := shiftKernel R.ω P powShifts r
      have hcc : (u * w.conj).conj ≈g u.conj * w := by
        have h1 := GaussRat.conj_mul_eqv u w.conj
        have h2 : w.conj.conj ≈g w := by
          unfold GaussRat.conj; refine ⟨QRat.eqv_refl _, ?_⟩
          unfold QRat.eqv; change (-(-w.im.num)) * (w.im.den : Int) = w.im.num * (w.im.den : Int); grind
        exact GaussRat.eqv_trans h1 (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) h2)
      have hmul := GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl u) hcc)
        (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv u u.conj w))
          (GaussRat.eqv_mul_congr (GaussRat.mul_conj_eqv u) (GaussRat.eqv_refl w)))
      have hre : (⟨u.normSq, QRat.zero⟩ * w : GaussRat).re ≈q u.normSq * w.re := by
        unfold QRat.eqv QRat.zero; let N := u.normSq
        change ((N.num * w.re.num) * ((1 * w.im.den : Nat) : Int) - (0 * w.im.num) * ((N.den * w.re.den : Nat) : Int)) * ((N.den * w.re.den : Nat) : Int) =
          (N.num * w.re.num) * (((N.den * w.re.den) * (1 * w.im.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans hmul.1 hre
    have hrhs_eq : QRat.ofNat P * QRat.mkPos (2 * P * P : Nat) E (by omega) ≈q QRat.mkPos (2 * P * P * P : Nat) E (by omega) := by
      unfold QRat.eqv QRat.ofNat QRat.mkPos
      change ((P : Int) * ((2 * P * P : Nat) : Int)) * (E : Int) = ((2 * P * P * P : Nat) : Int) * ((1 * E : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left (QRat.eqv_sub_congr (QRat.eqv_symm hid_r) (QRat.eqv_refl _))
      (QRat.le_of_eqv_right hpert hrhs_eq)
  have hfourier_corr_lo : QRat.mkPos 15 16 (by decide) * (QRat.ofNat P * QRat.mkPos (a * a * M : Nat) N hN0) -
      QRat.mkPos 1 32 (by decide) ≤
      rSum (List.range P) (fun r => (dft R.ω P fg r).normSq * (-(shiftKernel R.ω P powShifts r).re)) := by
    have hdiff_sum : rSum (List.range P) (fun r => (dft R.ω P fg r).normSq * (shiftKernel R.ω P powShifts r).re) -
        rSum (List.range P) (fun r => (dft R.ω P fg r * (dft R.ω P hconv r).conj).re) ≤ QRat.mkPos 1 64 (by decide) := by
      have h1 := rSum_le_of_le_const (List.range P) hper_r_corr
      rw [List.length_range] at h1
      have h2 := rSum_sub (List.range P) (fun r => (dft R.ω P fg r).normSq * (shiftKernel R.ω P powShifts r).re)
        (fun r => (dft R.ω P fg r * (dft R.ω P hconv r).conj).re)
      have h3 : QRat.ofNat P * QRat.mkPos (2 * P * P * P : Nat) E (by omega) ≤ QRat.mkPos 1 64 (by decide) := by
        change ((P : Int) * ((2 * P * P * P : Nat) : Int)) * 64 ≤ 1 * ((1 * E : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]
        have hP4 : P * P * P * P ≤ P ^ 8 := by
          have : P ^ 8 = (P * P * P * P) * (P * P * P * P) := by grind
          rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP_pos hP_pos) hP_pos) hP_pos)
        have h1' : 128 * (P * P * P * P) ≤ 1048576 * P ^ 8 := by omega
        have h2' : 1048576 * P ^ 8 ≤ E := by dsimp only [E]; exact Nat.le_mul_of_pos_right _ h5P
        have h3' := Int.ofNat_le.mpr (Nat.le_trans h1' h2'); simp only [Int.natCast_mul] at h3'; grind
      exact QRat.le_of_eqv_left (QRat.eqv_symm h2) (QRat.le_trans h1 h3)
    have hplanch_tiny : rSum (List.range P) (fun r => (dft R.ω P fg r * (dft R.ω P hconv r).conj).re) -
        QRat.ofNat P * rSum (List.range P) (fun x => (fg x * (hconv x).conj).re) ≤ QRat.mkPos 1 64 (by decide) :=
      hE_tiny 32 _ (by omega) hplanch
    have hcorr_neg := sarkozy_correlation_bound_all_k hN0 hfree hMk_a
    dsimp only at hcorr_neg
    have hPcorr := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) (QRat.le_of_eqv_left hreal_corr hcorr_neg)
    let S1 := rSum (List.range P) (fun r => (dft R.ω P fg r).normSq * (shiftKernel R.ω P powShifts r).re)
    let S2 := rSum (List.range P) (fun r => (dft R.ω P fg r * (dft R.ω P hconv r).conj).re)
    let PJ := QRat.ofNat P * rSum (List.range P) (fun x => (fg x * (hconv x).conj).re)
    let B := QRat.mkPos 15 16 (by decide) * (QRat.ofNat P * QRat.mkPos (a * a * M : Nat) N hN0)
    have hS1_neg : rSum (List.range P) (fun r => (dft R.ω P fg r).normSq * (-(shiftKernel R.ω P powShifts r).re)) ≈q -S1 := by
      have hpt : ∀ r ∈ List.range P, (dft R.ω P fg r).normSq * (-(shiftKernel R.ω P powShifts r).re) ≈q
          -((dft R.ω P fg r).normSq * (shiftKernel R.ω P powShifts r).re) := by
        intro r _; unfold QRat.eqv; let u := (dft R.ω P fg r).normSq; let v := (shiftKernel R.ω P powShifts r).re
        change (u.num * (-v.num)) * ((u.den * v.den : Nat) : Int) = (-(u.num * v.num)) * ((u.den * v.den : Nat) : Int); grind
      exact QRat.eqv_trans (rSum_eqv_congr _ hpt) (rSum_neg _ _)
    have hPJ_le : PJ ≤ -B := by
      have hBeq : QRat.ofNat P * -(QRat.mkPos 15 16 (by decide) * QRat.mkPos (a * a * M : Nat) N hN0) ≈q -B := by
        dsimp only [B]; unfold QRat.eqv QRat.ofNat QRat.mkPos
        change ((P : Int) * (-(15 * ((a * a * M : Nat) : Int)))) * ((16 * (1 * N) : Nat) : Int) =
          (-(15 * ((P : Int) * ((a * a * M : Nat) : Int)))) * ((1 * (16 * N) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right hPcorr hBeq
    have h1 := QRat.add_le_add hdiff_sum hplanch_tiny
    have h132 : QRat.mkPos 1 64 (by decide) + QRat.mkPos 1 64 (by decide) ≈q QRat.mkPos 1 32 (by decide) := by decide
    have hS1_PJ : S1 - PJ ≤ QRat.mkPos 1 32 (by decide) :=
      QRat.le_of_eqv_left (QRat.eqv_symm (qrat_sub_tel S1 S2 PJ)) (QRat.le_of_eqv_right h1 h132)
    exact QRat.le_of_eqv_right (qrat_comb_sub32_le hS1_PJ hPJ_le) (QRat.eqv_symm hS1_neg)
  let majEnergy := rSum (List.range P) (fun r => if isMajorBool r then (dft R.ω P fg r).normSq else QRat.zero)
  let totEnergy := rSum (List.range P) (fun r => (dft R.ω P fg r).normSq)
  have hsplit_up : rSum (List.range P) (fun r => (dft R.ω P fg r).normSq * (-(shiftKernel R.ω P powShifts r).re)) ≤
      QRat.ofNat M * majEnergy + QRat.mkPos (a * M : Nat) (8 * N) (by omega) * totEnergy := by
    have hpt : ∀ r ∈ List.range P,
        (dft R.ω P fg r).normSq * (-(shiftKernel R.ω P powShifts r).re) ≤
        QRat.ofNat M * (if isMajorBool r then (dft R.ω P fg r).normSq else QRat.zero) +
        QRat.mkPos (a * M : Nat) (8 * N) (by omega) * (dft R.ω P fg r).normSq := by
      intro r hr; rw [List.mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0
        have hz := dft_balFn_zero (A := A) (N := N) (P := P) R.ω hN0 (by dsimp only [P]; omega)
        have hL0 : (dft R.ω P fg 0).normSq * (-(shiftKernel R.ω P powShifts 0).re) ≈q QRat.zero := by
          have h1 := QRat.eqv_mul_congr hz (QRat.eqv_refl (-(shiftKernel R.ω P powShifts 0).re))
          let w := -(shiftKernel R.ω P powShifts 0).re
          exact QRat.eqv_trans h1 (by unfold QRat.eqv QRat.zero; change (0 * w.num) * 1 = 0 * ((1 * w.den : Nat) : Int); grind)
        have hR_nn : QRat.zero ≤ QRat.ofNat M * (if isMajorBool 0 then (dft R.ω P fg 0).normSq else QRat.zero) +
            QRat.mkPos (a * M : Nat) (8 * N) (by omega) * (dft R.ω P fg 0).normSq := by
          have h1 : QRat.zero ≤ QRat.ofNat M * (if isMajorBool 0 then (dft R.ω P fg 0).normSq else QRat.zero) := by
            have h0 : QRat.zero ≈q QRat.ofNat M * QRat.zero := by
              unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = ((M : Int) * 0) * 1; grind
            apply QRat.le_of_eqv_left h0; apply QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg M)
            split; exact GaussRat.normSq_nonneg _; exact QRat.le_refl _
          have h2 : QRat.zero ≤ QRat.mkPos (a * M : Nat) (8 * N) (by omega) * (dft R.ω P fg 0).normSq := by
            let C := QRat.mkPos (a * M : Nat) (8 * N) (by omega)
            have hC_nn : QRat.zero ≤ C := qrat_mkPos_nat_nonneg _ _ _
            have h0 : QRat.zero ≈q C * QRat.zero := by
              unfold QRat.eqv QRat.zero; change 0 * ((C.den * 1 : Nat) : Int) = (C.num * 0) * 1; grind
            exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left hC_nn (GaussRat.normSq_nonneg _))
          exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add h1 h2)
        exact QRat.le_of_eqv_left hL0 hR_nn
      · cases hmaj : isMajorBool r
        · simp only [Bool.false_eq_true, ite_false]
          have hW_bd := hminor_weyl r (by omega) hr hmaj
          have hC_nn : QRat.zero ≤ QRat.mkPos (a * M : Nat) (8 * N) (by omega) := qrat_mkPos_nat_nonneg _ _ _
          have hre_neg : -(shiftKernel R.ω P powShifts r).re ≤ QRat.mkPos (a * M : Nat) (8 * N) (by omega) := by
            have h1 := (abs_re_le_of_normSq_le hC_nn hW_bd).1
            let W := (shiftKernel R.ω P powShifts r).re; let C := QRat.mkPos (a * M : Nat) (8 * N) (by omega)
            change (-C.num) * (W.den : Int) ≤ W.num * (C.den : Int) at h1
            change (-W.num) * (C.den : Int) ≤ C.num * (W.den : Int); grind
          have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (dft R.ω P fg r)) hre_neg
          have h0 : QRat.ofNat M * QRat.zero ≈q QRat.zero := by
            unfold QRat.eqv QRat.ofNat QRat.zero; change ((M : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
          exact QRat.le_of_eqv_right h1 (QRat.eqv_trans (QRat.mul_comm_eqv _ _)
            (QRat.eqv_trans (QRat.eqv_symm (QRat.zero_add_eqv _))
              (QRat.eqv_add_congr (QRat.eqv_symm h0) (QRat.eqv_refl _))))
        · simp only [ite_true]
          have hW_triv : (shiftKernel R.ω P powShifts r).normSq ≤ QRat.ofNat M * QRat.ofNat M := by
            have h1 := shiftKernel_normSq_le (P := P) R.ω R.unit powShifts r; rwa [hpow_len] at h1
          have hre_neg : -(shiftKernel R.ω P powShifts r).re ≤ QRat.ofNat M := by
            have h1 := (abs_re_le_of_normSq_le (qrat_ofNat_nonneg M) hW_triv).1
            let W := (shiftKernel R.ω P powShifts r).re
            change (-(M : Int)) * (W.den : Int) ≤ W.num * 1 at h1
            change (-W.num) * 1 ≤ (M : Int) * (W.den : Int); grind
          have h1 := QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (dft R.ω P fg r)) hre_neg)
            (QRat.mul_comm_eqv _ _)
          have h2 : QRat.zero ≤ QRat.mkPos (a * M : Nat) (8 * N) (by omega) * (dft R.ω P fg r).normSq := by
            let C := QRat.mkPos (a * M : Nat) (8 * N) (by omega)
            have hC_nn : QRat.zero ≤ C := qrat_mkPos_nat_nonneg _ _ _
            have h0 : QRat.zero ≈q C * QRat.zero := by
              unfold QRat.eqv QRat.zero; change 0 * ((C.den * 1 : Nat) : Int) = (C.num * 0) * 1; grind
            exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left hC_nn (GaussRat.normSq_nonneg _))
          exact QRat.le_trans h1 (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
            (QRat.add_le_add (QRat.le_refl _) h2))
    have hsum := rSum_le_rSum (List.range P) hpt
    have hadd := rSum_add (List.range P)
      (fun r => QRat.ofNat M * (if isMajorBool r then (dft R.ω P fg r).normSq else QRat.zero))
      (fun r => QRat.mkPos (a * M : Nat) (8 * N) (by omega) * (dft R.ω P fg r).normSq)
    have hm1 := rSum_mul_left (List.range P) (QRat.ofNat M)
      (fun r => if isMajorBool r then (dft R.ω P fg r).normSq else QRat.zero)
    have hm2 := rSum_mul_left (List.range P) (QRat.mkPos (a * M : Nat) (8 * N) (by omega))
      (fun r => (dft R.ω P fg r).normSq)
    exact QRat.le_of_eqv_right hsum (QRat.eqv_trans hadd (QRat.eqv_add_congr hm1 hm2))
  have htot_bd : totEnergy ≤ QRat.ofNat (P * a) + QRat.mkPos 1 64 (by decide) := by
    have hpar := (dft_parseval_approx hP3 hE1 R fg (by decide : QRat.zero ≤ QRat.one) hfg1).1
    have hpar_tiny : totEnergy - QRat.ofNat P * rSum (List.range P) (fun x => (fg x).normSq) ≤ QRat.mkPos 1 64 (by decide) := by
      apply hE_tiny 16 _ (by omega)
      have h1 : QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * QRat.one ≤
          QRat.ofNat (16 * P * P * P * P * P * P * P * 5 ^ P) := by
        change (((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * 1) * 1 ≤
          ((16 * P * P * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((1 * 1 : Nat) : Int)
        have h := Nat.mul_le_mul_left (16 * P * P * P * P * P * 5 ^ P) (Nat.mul_pos hP_pos hP_pos)
        have h_i := Int.ofNat_le.mpr h; simp only [Int.natCast_mul] at h_i ⊢; grind
      exact QRat.le_trans hpar h1
    have hl2 : rSum (List.range P) (fun x => (fg x).normSq) ≤ QRat.ofNat a := by
      have heq : rSum (List.range P) (fun x => (fg x).normSq) ≈q rSum (List.range P) (fun x => f x * f x) :=
        rSum_eqv_congr (List.range P) fun x _ => by
          dsimp only [fg, ofQRat]; unfold GaussRat.normSq
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by decide : QRat.zero * QRat.zero ≈q QRat.zero))
            (QRat.add_zero_eqv _)
      exact QRat.le_of_eqv_left heq (balFn_l2_le_count hN0 (by dsimp only [P]; omega))
    have hPa : QRat.ofNat P * rSum (List.range P) (fun x => (fg x).normSq) ≤ QRat.ofNat (P * a) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hl2
      have h2 : QRat.ofNat P * QRat.ofNat a ≈q QRat.ofNat (P * a) := by
        unfold QRat.eqv QRat.ofNat
        change ((P : Int) * (a : Int)) * 1 = ((P * a : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right h1 h2
    exact qrat_le_add64_of_sub hpar_tiny hPa
  have hcomb := QRat.le_trans hfourier_corr_lo hsplit_up
  have hC_nn : QRat.zero ≤ QRat.mkPos (a * M : Nat) (8 * N) (by omega) := qrat_mkPos_nat_nonneg _ _ _
  have h2 := QRat.le_trans hcomb (QRat.add_le_add (QRat.le_refl _) (QRat.mul_le_mul_of_nonneg_left hC_nn htot_bd))
  have hL_ge : QRat.mkPos 59 16 (by decide) * QRat.ofNat (a * a * M) ≤
      QRat.mkPos 15 16 (by decide) * (QRat.ofNat P * QRat.mkPos (a * a * M : Nat) N hN0) - QRat.mkPos 1 32 (by decide) := by
    change (59 * ((a * a * M : Nat) : Int)) * (((16 * (1 * N)) * 32 : Nat) : Int) ≤
      ((15 * ((P : Int) * ((a * a * M : Nat) : Int))) * 32 - 1 * ((16 * (1 * N) : Nat) : Int)) * ((16 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hP4N : (P : Int) = 4 * (N : Int) := by dsimp only [P]; omega
    rw [hP4N]
    have h1 : (1 : Int) ≤ ((a : Int) * (a : Int)) * (M : Int) := by
      have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < a)) (by omega : 0 < M)
      have h' := Int.ofNat_le.mpr this; simp only [Int.natCast_mul] at h'; exact h'
    have h2' := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ (N : Int))
    grind
  have hR_le : QRat.mkPos (a * M : Nat) (8 * N) (by omega) * (QRat.ofNat (P * a) + QRat.mkPos 1 64 (by decide)) ≤
      QRat.mkPos 9 16 (by decide) * QRat.ofNat (a * a * M) := by
    change (((a * M : Nat) : Int) * (((P * a : Nat) : Int) * 64 + 1 * 1)) * ((16 * 1 : Nat) : Int) ≤
      (9 * ((a * a * M : Nat) : Int)) * (((8 * N) * (1 * 64) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hP4N : (P : Int) = 4 * (N : Int) := by dsimp only [P]; omega
    rw [hP4N]
    have h1 : (a : Int) * (M : Int) ≤ ((a : Int) * (a : Int)) * (M : Int) * (N : Int) := by
      have h1' : a * M ≤ (a * M) * (a * N) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hN0)
      have h2' := Int.ofNat_le.mpr h1'; simp only [Int.natCast_mul] at h2'; grind
    grind
  exact qrat_maj_lo_extract (by omega) (QRat.le_trans hL_ge (QRat.le_trans h2 (QRat.add_le_add (QRat.le_refl _) hR_le)))

/-! ### Section 4: Simultaneous `q₀^k`-Progression `17/16` Multiplicative Density Increment -/

theorem sarkozy_all_k_density_increment_step
    {k : Nat} {A : Nat → Bool} {N M Q S B_den q0 L : Nat}
    (hk : 2 ≤ k) (hN : 32 ≤ N) (hfree : IsPowerDiffFree k A N)
    (ha_pos : 1 ≤ countSet A N)
    (hM_ge16 : 16 ≤ M) (hMk_a : 32 * M ^ k ≤ countSet A N)
    (h16N_aM : 16 * N ≤ countSet A N * M)
    (hB_den : 1024 * N * N ≤ B_den * countSet A N * countSet A N)
    (hReg1 : weylC1 k * B_den ^ (4 * 2 ^ k) ≤ M + 1)
    (hReg2 : weylC2 k * B_den ^ (2 ^ (k - 1)) ≤ S)
    (hReg3 : weylC3 k * B_den ^ (2 ^ k) ≤ Q)
    (hS_M : 2 * S ^ 4 ≤ M + 1)
    (hT_M : (2 * fact k * S ^ k) ^ 4 ≤ (M + 1) ^ 3)
    (hq0_pos : 1 ≤ q0) (hq0_div : ∀ q, 1 ≤ q → q ≤ Q → q ∣ q0)
    (hL_ge2 : 2 ≤ L)
    (h100_L : 100 * q0 ^ k * Q * S ^ k * L ≤ (M + 1) ^ k)
    (h64_L : 64 * q0 ^ k * L * N ≤ countSet A N * countSet A N) :
    ∃ x0 : Nat, x0 + q0 ^ k * L ≤ N ∧
      17 * countSet A N * L < 16 * countSet (fun j => A (x0 + q0 ^ k * j)) L * N := by
  have hN0 : 0 < N := by omega
  let a := countSet A N
  let P := 4 * N
  have hP128 : 128 ≤ P := by dsimp only [P]; omega
  have hP3 : 3 ≤ P := by omega
  have hP_pos : 0 < P := by omega
  have ha_le_N : a ≤ N := countSet_le A N
  have hq0k_pos : 1 ≤ q0 ^ k := Nat.one_le_pow k q0 hq0_pos
  have hLN : q0 ^ k * L < N := by
    have h64q : 64 * (q0 ^ k * L) * N ≤ a * a := by
      have : 64 * q0 ^ k * L * N = 64 * (q0 ^ k * L) * N := by grind
      change 64 * q0 ^ k * L * N ≤ a * a at h64_L; omega
    have h2 : a * a ≤ N * N := Nat.mul_le_mul ha_le_N ha_le_N
    have h4 : 64 * (q0 ^ k * L) ≤ N := Nat.le_of_mul_le_mul_right (Nat.le_trans h64q h2) hN0
    omega
  have hL_lt_N : L < N := by
    have h2 : L ≤ q0 ^ k * L := Nat.le_mul_of_pos_left L hq0k_pos
    omega
  let E : Nat := 1048576 * P ^ 8 * 5 ^ P
  have h5P : 1 ≤ 5 ^ P := Nat.one_le_pow P 5 (by omega)
  have hE1 : 1 ≤ E := by
    have hP8 : 1 ≤ P ^ 8 := Nat.one_le_pow 8 P hP_pos
    have : 1 ≤ P ^ 8 * 5 ^ P := Nat.mul_pos hP8 h5P
    dsimp only [E]; grind
  have hE_100P : 100 * P ≤ E := by
    have hP8 : P ≤ P ^ 8 := by
      rw [show P ^ 8 = P * P ^ 7 by grind]
      exact Nat.le_mul_of_pos_right P (Nat.one_le_pow 7 P hP_pos)
    have h1 : 100 * P ≤ 1048576 * P ^ 8 := by omega
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h5P)
  rcases exists_ratRootOfUnity P hP3 E hE1 with ⟨R⟩
  let f : Nat → QRat := balFn A N hN0
  let fg : Nat → GaussRat := fun x => ofQRat (f x)
  have hfg1 : ∀ x, x < P → (fg x).normSq ≤ QRat.one := by
    intro x _
    have hsq : (fg x).normSq ≈q f x * f x := by
      dsimp only [fg, ofQRat]; unfold GaussRat.normSq
      exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by decide : QRat.zero * QRat.zero ≈q QRat.zero))
        (QRat.add_zero_eqv _)
    exact QRat.le_of_eqv_left hsq (balFn_sq_le_one hN0 x)
  have hE_tiny : ∀ (C : Nat) (X : QRat), C ≤ 100 →
      QRat.ofNat E * X ≤ QRat.ofNat (C * P * P * P * P * P * P * P * 5 ^ P) →
      X ≤ QRat.mkPos 1 64 (by decide) := fun C X hC hEX => sarkozy_E_tiny (by omega) hC hEX
  let isMajorBool : Nat → Bool := isMajorPowBool k P (M + 1) Q S
  let majEnergy := rSum (List.range P) (fun r => if isMajorBool r then (dft R.ω P fg r).normSq else QRat.zero)
  have hmaj_lo : QRat.ofNat (3 * a * a) ≤ majEnergy :=
    sarkozy_major_arc_energy_all_k hk hN hfree ha_pos hM_ge16 hMk_a h16N_aM hB_den hReg1 hReg2 hReg3 hS_M hT_M R
  -- Step C: Simultaneous q0^k-progression cyclic Parseval & L² lower bound!
  let step := q0 ^ k
  let progShifts := (List.range L).map (fun j => step * j)
  let sCyc : Nat → GaussRat := shiftConv P fg progShifts
  have hprog_len : progShifts.length = L := by dsimp only [progShifts]; rw [List.length_map, List.length_range]
  have hsCyc_P : ∀ x, x < P → (sCyc x).normSq ≤ QRat.ofNat (P * P) := by
    intro x _
    have h1 := shiftConv_normSq_le hP_pos fg hfg1 progShifts x
    rw [hprog_len] at h1
    have hLP : QRat.ofNat (L * L) ≤ QRat.ofNat (P * P) := by
      change ((L * L : Nat) : Int) * 1 ≤ ((P * P : Nat) : Int) * 1
      have := Nat.mul_le_mul (show L ≤ P by omega) (show L ≤ P by omega); omega
    exact QRat.le_trans h1 hLP
  have hmaj_kern : ∀ r, r < P → isMajorBool r = true →
      QRat.ofNat (L * L) ≤ QRat.ofNat 2 * (shiftKernel R.ω P progShifts r).normSq := by
    intro r _ hmaj
    have hrne : r ≠ 0 := by
      intro h0; subst h0; dsimp only [isMajorBool, isMajorPowBool] at hmaj; simp at hmaj
    dsimp only [isMajorBool, isMajorPowBool] at hmaj
    rw [show (r == 0) = false from beq_false_of_ne hrne] at hmaj
    simp only [Bool.false_eq_true, ite_false, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hmaj
    rcases hmaj with ⟨q0', hq0'_lt, hclose_q⟩
    let q := q0' + 1
    let a_rnd := (q * r + P / 2) / P
    rcases hq0_div q (by omega) (by omega) with ⟨m1, hm1⟩
    let mult := m1 * q0 ^ (k - 1)
    have hstep_eq : step = q * mult := by
      dsimp only [step, mult]
      calc q0 ^ k = q0 ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = q0 ^ (k - 1) * q0 := Nat.pow_succ q0 (k - 1)
        _ = q0 * q0 ^ (k - 1) := Nat.mul_comm _ _
        _ = (q * m1) * q0 ^ (k - 1) := by rw [hm1]
        _ = q * (m1 * q0 ^ (k - 1)) := Nat.mul_assoc _ _ _
    have hmult_le : mult ≤ step := by
      rw [hstep_eq]; exact Nat.le_mul_of_pos_left mult (by omega)
    let m_int := a_rnd * mult
    have hclose_prog : Int.natAbs ((r * step : Nat) - (m_int : Int) * (P : Int)) * L * 100 ≤ P := by
      let Δ := if a_rnd * P ≤ q * r then q * r - a_rnd * P else a_rnd * P - q * r
      have habs_eq : Int.natAbs ((r * step : Nat) - (m_int : Int) * (P : Int)) = mult * Δ := by
        have heq : ((r * step : Nat) : Int) - (m_int : Int) * (P : Int) =
            (mult : Int) * (((q * r : Nat) : Int) - ((a_rnd * P : Nat) : Int)) := by
          rw [hstep_eq]; dsimp only [m_int]; simp only [Int.natCast_mul]; grind
        rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
        congr 1; dsimp only [Δ]; split <;> omega
      rw [habs_eq]
      have hmul : mult * Δ * L * 100 * (M + 1) ^ k ≤ P * (M + 1) ^ k := by
        calc mult * Δ * L * 100 * (M + 1) ^ k
            = 100 * mult * L * (Δ * (M + 1) ^ k) := by grind
          _ ≤ 100 * step * L * (q * S ^ k * P) := Nat.mul_le_mul (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 100 hmult_le)) hclose_q
          _ = (100 * step * q * S ^ k * L) * P := by grind
          _ ≤ (100 * step * Q * S ^ k * L) * P :=
              Nat.mul_le_mul_right P (Nat.mul_le_mul_right L (Nat.mul_le_mul_right (S ^ k) (Nat.mul_le_mul_left _ (by omega : q ≤ Q))))
          _ ≤ (M + 1) ^ k * P := Nat.mul_le_mul_right P h100_L
          _ = P * (M + 1) ^ k := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hmul (Nat.one_le_pow k (M + 1) (by omega))
    have hml := major_arc_kernel_lower hP128 hE_100P R hclose_prog
    have hkeq : shiftKernel R.ω P progShifts r = gSum (List.range L) (fun j => χ R.ω P (r * step * j)) := by
      unfold shiftKernel progShifts
      have hmap : ∀ (l : List Nat) (g : Nat → Nat) (F : Nat → GaussRat), gSum (l.map g) F = gSum l (fun j => F (g j)) := by
        intro l g F; induction l with | nil => rfl | cons u ts ih => simp [gSum, ih]
      rw [hmap]; congr 1; funext j; congr 1; grind
    rwa [hkeq]
  have hper_r_cyc : ∀ r ∈ List.range P,
      (dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq - (dft R.ω P sCyc r).normSq ≤
        QRat.mkPos (4 * P * P * P * P : Nat) E (by omega) := by
    intro r _
    have hsc := dft_shift_conv_approx hP3 hE1 R fg hfg1 progShifts r
    rw [hprog_len] at hsc
    have hdiff_sq := qrat_diff_sq_extract (by omega) (by omega) hsc
    have hu_bd : (dft R.ω P sCyc r).normSq ≤ QRat.ofNat (P * P) * QRat.ofNat (P * P) := by
      unfold dft
      have hcs := normSq_gSum_le_rSum (List.range P) (fun x => sCyc x * χ R.ω P (r * x))
      rw [List.length_range] at hcs
      have hpt : ∀ x ∈ List.range P, (sCyc x * χ R.ω P (r * x)).normSq ≤ QRat.ofNat (P * P) := by
        intro x hx; rw [List.mem_range] at hx
        have h1 := QRat.eqv_trans (normSq_mul (sCyc x) (χ R.ω P (r * x)))
          (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (χ_normSq R.unit P (r * x))) (QRat.mul_one_eqv _))
        exact QRat.le_of_eqv_left h1 (hsCyc_P x hx)
      have hsum := rSum_le_of_le_const (List.range P) hpt; rw [List.length_range] at hsum
      have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P) hsum)
      have h2 : QRat.ofNat P * (QRat.ofNat P * QRat.ofNat (P * P)) ≈q QRat.ofNat (P * P) * QRat.ofNat (P * P) := by
        unfold QRat.eqv QRat.ofNat
        change ((P : Int) * ((P : Int) * ((P * P : Nat) : Int))) * ((1 * 1 : Nat) : Int) =
          (((P * P : Nat) : Int) * ((P * P : Nat) : Int)) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right h1 h2
    have hv_bd : (dft R.ω P fg r * (shiftKernel R.ω P progShifts r).conj).normSq ≤ QRat.ofNat (P * P) * QRat.ofNat (P * P) := by
      have hconj_n : (shiftKernel R.ω P progShifts r).conj.normSq ≈q (shiftKernel R.ω P progShifts r).normSq := by
        unfold GaussRat.conj GaussRat.normSq
        have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
          intro q; unfold QRat.eqv
          change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)
      have hK_le : (shiftKernel R.ω P progShifts r).normSq ≤ QRat.ofNat (P * P) := by
        have h1 := shiftKernel_normSq_le (P := P) R.ω R.unit progShifts r; rw [hprog_len] at h1
        have h2 : QRat.ofNat L * QRat.ofNat L ≤ QRat.ofNat (P * P) := by
          change ((L : Int) * (L : Int)) * 1 ≤ ((P * P : Nat) : Int) * ((1 * 1 : Nat) : Int)
          have h := Nat.mul_le_mul (show L ≤ P by omega) (show L ≤ P by omega)
          have h' := Int.ofNat_le.mpr h; simp only [Int.natCast_mul, Int.natCast_one] at h' ⊢; grind
        exact QRat.le_trans h1 h2
      have hf_le : (dft R.ω P fg r).normSq ≤ QRat.ofNat (P * P) := by
        have h1 := dft_normSq_le_P_sq R.ω R.unit fg hfg1 r
        have h2 : QRat.ofNat P * QRat.ofNat P ≈q QRat.ofNat (P * P) := by
          unfold QRat.eqv QRat.ofNat
          change ((P : Int) * (P : Int)) * 1 = ((P * P : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv_right h1 h2
      have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (dft R.ω P fg r)) (QRat.le_of_eqv_left hconj_n hK_le)
      have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (P * P)) hf_le) (QRat.mul_comm_eqv _ _))
      exact QRat.le_of_eqv_left (normSq_mul _ _) (QRat.le_trans h1 h2)
    have hpert := (abs_normSq_sub_le (qrat_ofNat_nonneg (P * P))
      (qrat_mkPos_nat_nonneg _ _ _) hu_bd hv_bd hdiff_sq).2
    have hprod_ns : (dft R.ω P fg r * (shiftKernel R.ω P progShifts r).conj).normSq ≈q
        (dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq := by
      have hconj_n : (shiftKernel R.ω P progShifts r).conj.normSq ≈q (shiftKernel R.ω P progShifts r).normSq := by
        unfold GaussRat.conj GaussRat.normSq
        have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
          intro q; unfold QRat.eqv
          change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)
      exact QRat.eqv_trans (normSq_mul _ _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hconj_n)
    have hrhs_eq : QRat.ofNat 2 * QRat.ofNat (P * P) * QRat.mkPos (2 * P * P : Nat) E (by omega) ≈q
        QRat.mkPos (4 * P * P * P * P : Nat) E (by omega) := by
      unfold QRat.eqv QRat.ofNat QRat.mkPos
      change ((2 * ((P * P : Nat) : Int)) * ((2 * P * P : Nat) : Int)) * (E : Int) =
        ((4 * P * P * P * P : Nat) : Int) * (((1 * 1) * E : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left (QRat.eqv_sub_congr (QRat.eqv_symm hprod_ns) (QRat.eqv_refl _))
      (QRat.le_of_eqv_right hpert hrhs_eq)
  let sReal : Nat → QRat := fun x => rSum progShifts (fun s => f ((x + s) % P))
  have hsCyc_re : ∀ x, (sCyc x).normSq ≈q sReal x * sReal x := by
    intro x
    have hre : (sCyc x).re ≈q sReal x := gSum_re_eqv progShifts (fun s => fg ((x + s) % P))
    have him : (sCyc x).im ≈q QRat.zero := by
      have s1 := gSum_im_eqv progShifts (fun s => fg ((x + s) % P))
      have s2 := rSum_const progShifts QRat.zero
      have s3 : QRat.ofNat progShifts.length * QRat.zero ≈q QRat.zero := by
        unfold QRat.eqv QRat.ofNat QRat.zero; change ((progShifts.length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    unfold GaussRat.normSq
    exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_mul_congr hre hre)
      (QRat.eqv_trans (QRat.eqv_mul_congr him him) (by decide : QRat.zero * QRat.zero ≈q QRat.zero)))
      (QRat.add_zero_eqv _)
  have hsCyc_l2_lo : QRat.mkPos (a * a * L * L : Nat) (4 * N) (by omega) ≤
      rSum (List.range P) (fun x => sReal x * sReal x) := by
    have hpar1 := (dft_parseval_approx hP3 hE1 R sCyc (qrat_ofNat_nonneg (P * P)) hsCyc_P).1
    have hpar_err : rSum (List.range P) (fun r => (dft R.ω P sCyc r).normSq) -
        QRat.ofNat P * rSum (List.range P) (fun x => (sCyc x).normSq) ≤ QRat.mkPos 1 64 (by decide) := by
      apply hE_tiny 16 _ (by omega)
      have hre : QRat.ofNat (16 * P * P * P * P * P * 5 ^ P) * QRat.ofNat (P * P) ≈q
          QRat.ofNat (16 * P * P * P * P * P * P * P * 5 ^ P) := by
        unfold QRat.eqv QRat.ofNat
        change (((16 * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((P * P : Nat) : Int)) * 1 =
          ((16 * P * P * P * P * P * P * P * 5 ^ P : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right hpar1 hre
    have hdiff_cyc : rSum (List.range P) (fun r => (dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq) -
        rSum (List.range P) (fun r => (dft R.ω P sCyc r).normSq) ≤ QRat.mkPos 1 64 (by decide) := by
      have h1 := rSum_le_of_le_const (List.range P) hper_r_cyc; rw [List.length_range] at h1
      have h2 := rSum_sub (List.range P)
        (fun r => (dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq)
        (fun r => (dft R.ω P sCyc r).normSq)
      have h3 : QRat.ofNat P * QRat.mkPos (4 * P * P * P * P : Nat) E (by omega) ≤ QRat.mkPos 1 64 (by decide) := by
        change ((P : Int) * ((4 * P * P * P * P : Nat) : Int)) * 64 ≤ 1 * ((1 * E : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]
        have hP5 : P * P * P * P * P ≤ P ^ 8 := by
          have : P ^ 8 = (P * P * P * P * P) * (P * P * P) := by grind
          rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hP_pos hP_pos) hP_pos)
        have h1' : 256 * (P * P * P * P * P) ≤ 1048576 * P ^ 8 := by omega
        have h2' : 1048576 * P ^ 8 ≤ E := by dsimp only [E]; exact Nat.le_mul_of_pos_right _ h5P
        have h3' := Int.ofNat_le.mpr (Nat.le_trans h1' h2'); simp only [Int.natCast_mul] at h3'; grind
      exact QRat.le_of_eqv_left (QRat.eqv_symm h2) (QRat.le_trans h1 h3)
    have hfk_lo : QRat.ofNat (3 * a * a * L * L) ≤
        QRat.ofNat 2 * rSum (List.range P) (fun r => (dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq) := by
      have hpt : ∀ r ∈ List.range P,
          QRat.ofNat (L * L) * (if isMajorBool r then (dft R.ω P fg r).normSq else QRat.zero) ≤
          QRat.ofNat 2 * ((dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq) := by
        intro r hr; rw [List.mem_range] at hr
        cases hmaj : isMajorBool r
        · simp only [Bool.false_eq_true, ite_false]
          have h0 : QRat.ofNat (L * L) * QRat.zero ≈q QRat.zero := by
            unfold QRat.eqv QRat.ofNat QRat.zero; change (((L * L : Nat) : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
          apply QRat.le_of_eqv_left h0
          have hprod_nn : QRat.zero ≤ (dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq := by
            have hz : QRat.zero ≈q (dft R.ω P fg r).normSq * QRat.zero := by
              let u := (dft R.ω P fg r).normSq
              unfold QRat.eqv QRat.zero; change 0 * ((u.den * 1 : Nat) : Int) = (u.num * 0) * 1; grind
            exact QRat.le_of_eqv_left hz (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) (GaussRat.normSq_nonneg _))
          have h02 : QRat.zero ≈q QRat.ofNat 2 * QRat.zero := by
            unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (2 * 0) * 1; grind
          exact QRat.le_of_eqv_left h02 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hprod_nn)
        · simp only [ite_true]
          have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (dft R.ω P fg r)) (hmaj_kern r hr hmaj)
          have hre2 : (dft R.ω P fg r).normSq * (QRat.ofNat 2 * (shiftKernel R.ω P progShifts r).normSq) ≈q
              QRat.ofNat 2 * ((dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq) := by
            let u := (dft R.ω P fg r).normSq; let v := (shiftKernel R.ω P progShifts r).normSq
            unfold QRat.eqv QRat.ofNat
            change (u.num * (2 * v.num)) * ((1 * (u.den * v.den) : Nat) : Int) =
              (2 * (u.num * v.num)) * ((u.den * (1 * v.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _) (QRat.le_of_eqv_right h1 hre2)
      have hsum := rSum_le_rSum (List.range P) hpt
      have h1 := QRat.le_of_eqv_left (QRat.eqv_symm (rSum_mul_left (List.range P) (QRat.ofNat (L * L)) _))
        (QRat.le_of_eqv_right hsum (rSum_mul_left (List.range P) (QRat.ofNat 2) _))
      have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (L * L)) hmaj_lo
      have h3 : QRat.ofNat (L * L) * QRat.ofNat (3 * a * a) ≈q QRat.ofNat (3 * a * a * L * L) := by
        unfold QRat.eqv QRat.ofNat
        change (((L * L : Nat) : Int) * ((3 * a * a : Nat) : Int)) * 1 = ((3 * a * a * L * L : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_trans (QRat.le_of_eqv (QRat.eqv_symm h3)) (QRat.le_trans h2 h1)
    let FK := rSum (List.range P) (fun r => (dft R.ω P fg r).normSq * (shiftKernel R.ω P progShifts r).normSq)
    let DS := rSum (List.range P) (fun r => (dft R.ω P sCyc r).normSq)
    let SC := rSum (List.range P) (fun x => (sCyc x).normSq)
    have hSC_eq : SC ≈q rSum (List.range P) (fun x => sReal x * sReal x) :=
      rSum_eqv_congr (List.range P) fun x _ => hsCyc_re x
    have h1 := QRat.add_le_add hdiff_cyc hpar_err
    have h132 : QRat.mkPos 1 64 (by decide) + QRat.mkPos 1 64 (by decide) ≈q QRat.mkPos 1 32 (by decide) := by decide
    have hFK_PSC : FK - QRat.ofNat P * SC ≤ QRat.mkPos 1 32 (by decide) :=
      QRat.le_of_eqv_left (QRat.eqv_symm (qrat_sub_tel FK DS (QRat.ofNat P * SC))) (QRat.le_of_eqv_right h1 h132)
    exact QRat.le_of_eqv_right (qrat_fk_sc_extract (by omega) (by omega) hN0 rfl hfk_lo hFK_PSC) hSC_eq
  -- Step D: Quadratic L²-to-L∞ multiplicative density increment on interior [0, N - step * L)!
  let Bstep := step * L
  let Ilen := N - Bstep
  have hsReal_sum_zero : rSum (List.range P) sReal ≈q QRat.zero := by
    have h1 := rSum_swap (List.range P) progShifts (fun x s => f ((x + s) % P))
    have h2 := rSum_eqv_congr progShifts fun s _ => by
      let sm := s % P
      have hsm_lt : sm < P := Nat.mod_lt s hP_pos
      have hbij := rSum_reindex_range P
        (fun x => (x + sm) % P) (fun u => (u + P - sm) % P)
        (fun x _ => Nat.mod_lt _ hP_pos) (fun u _ => Nat.mod_lt _ hP_pos)
        (fun x hx => by
          have h1' : ((x + sm) % P + P - sm) % P = x % P := by
            by_cases hlt : x + sm < P
            · rw [Nat.mod_eq_of_lt hlt, show x + sm + P - sm = x + P by omega, Nat.add_mod_right]
            · have hsub : (x + sm) % P = x + sm - P := by
                have hs : x + sm = (x + sm - P) + P := by omega
                calc (x + sm) % P = ((x + sm - P) + P) % P := by rw [← hs]
                  _ = (x + sm - P) % P := Nat.add_mod_right _ _
                  _ = x + sm - P := Nat.mod_eq_of_lt (by omega)
              rw [hsub, show x + sm - P + P - sm = x by omega]
          rw [h1', Nat.mod_eq_of_lt hx])
        (fun u hu => by
          have h1' : ((u + P - sm) % P + sm) % P = u % P := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show u + P - sm + sm = u + P by omega, Nat.add_mod_right]
          rw [h1', Nat.mod_eq_of_lt hu])
        f
      have hmod : ∀ x ∈ List.range P, f ((x + s) % P) ≈q f ((x + sm) % P) := by
        intro x _
        have hmeq : (x + s) % P = (x + sm) % P := by
          calc (x + s) % P = (x % P + s % P) % P := Nat.add_mod x s P
            _ = (x % P + sm % P) % P := by rw [show s % P = sm from rfl, Nat.mod_eq_of_lt hsm_lt]
            _ = (x + sm) % P := (Nat.add_mod x sm P).symm
        rw [hmeq]; exact QRat.eqv_refl _
      exact QRat.eqv_trans (rSum_eqv_congr (List.range P) hmod) (QRat.eqv_trans hbij (balFn_sum_zero hN0 (by dsimp only [P]; omega)))
    have h3 := rSum_const progShifts QRat.zero
    have h4 : QRat.ofNat progShifts.length * QRat.zero ≈q QRat.zero := by
      unfold QRat.eqv QRat.ofNat QRat.zero; change ((progShifts.length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_trans h3 h4))
  have hsReal_abs_le : ∀ x, -(QRat.ofNat L) ≤ sReal x ∧ sReal x ≤ QRat.ofNat L ∧ sReal x * sReal x ≤ QRat.ofNat (L * L) := by
    intro x
    have hsq := shiftConv_normSq_le hP_pos fg hfg1 progShifts x; rw [hprog_len] at hsq
    have hsq' : sReal x * sReal x ≤ QRat.ofNat L * QRat.ofNat L := by
      have hre : QRat.ofNat (L * L) ≈q QRat.ofNat L * QRat.ofNat L := by
        unfold QRat.eqv QRat.ofNat
        change ((L * L : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((L : Int) * (L : Int)) * 1
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left (QRat.eqv_symm (hsCyc_re x)) (QRat.le_of_eqv_right hsq hre)
    have habs := qrat_abs_le_of_sq_le (qrat_ofNat_nonneg L) hsq'
    exact ⟨habs.1, habs.2, QRat.le_of_eqv_left (QRat.eqv_symm (hsCyc_re x)) hsq⟩
  have hsReal_mid_zero : ∀ x, N ≤ x → x < P - Bstep → sReal x ≈q QRat.zero := by
    intro x hx1 hx2
    have hpt : ∀ s ∈ progShifts, f ((x + s) % P) ≈q QRat.zero := by
      intro s hs; simp only [progShifts, List.mem_map, List.mem_range] at hs
      rcases hs with ⟨j, hj, rfl⟩
      have hle : step * j < Bstep := Nat.mul_lt_mul_of_pos_left hj hq0k_pos
      have hmod : (x + step * j) % P = x + step * j := Nat.mod_eq_of_lt (by omega)
      simp only [f, balFn, hmod, show ¬(x + step * j < N) by omega, ite_false]; exact QRat.eqv_refl _
    have h1 := rSum_eqv_congr progShifts hpt; have h2 := rSum_const progShifts QRat.zero
    have h3 : QRat.ofNat progShifts.length * QRat.zero ≈q QRat.zero := by
      unfold QRat.eqv QRat.ofNat QRat.zero; change ((progShifts.length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
  have rSum_split_range : ∀ (u v : Nat) (g : Nat → QRat),
      rSum (List.range (u + v)) g ≈q rSum (List.range u) g + rSum (List.range v) (fun i => g (u + i)) := by
    intro u v g; induction v with
    | zero => simp only [Nat.add_zero, List.range_zero, rSum]; exact QRat.eqv_symm (QRat.add_zero_eqv _)
    | succ m ih =>
      rw [← Nat.add_assoc, List.range_succ, List.range_succ (n := m)]
      have a1 := rSum_append (List.range (u + m)) [u + m] g
      have a2 := rSum_append (List.range m) [m] (fun i => g (u + i))
      exact QRat.eqv_trans a1 (QRat.eqv_trans (QRat.eqv_add_congr ih (QRat.eqv_refl _))
        (QRat.eqv_trans (QRat.add_assoc_eqv _ _ _) (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_symm a2))))
  have hP_decomp : Ilen + Bstep + (P - Bstep - N) + Bstep = P := by
    dsimp only [Ilen, Bstep, step, P]; omega
  have hint_l2 : QRat.mkPos (3 * a * a * L * L : Nat) (16 * N) (by omega) ≤
      rSum (List.range Ilen) (fun x => sReal x * sReal x) := by
    let g := fun x => sReal x * sReal x
    have hsp1 := rSum_split_range (Ilen + Bstep + (P - Bstep - N)) Bstep g
    have hsp2 := rSum_split_range (Ilen + Bstep) (P - Bstep - N) g
    have hsp3 := rSum_split_range Ilen Bstep g
    rw [hP_decomp] at hsp1
    have hmid0 : rSum (List.range (P - Bstep - N)) (fun i => g (Ilen + Bstep + i)) ≈q QRat.zero := by
      have h1 := rSum_eqv_congr (List.range (P - Bstep - N)) fun i hi => by
        rw [List.mem_range] at hi
        have hz := hsReal_mid_zero (Ilen + Bstep + i) (by dsimp only [Ilen, Bstep]; omega) (by dsimp only [Ilen, Bstep, P]; omega)
        exact QRat.eqv_trans (QRat.eqv_mul_congr hz hz) (by decide : QRat.zero * QRat.zero ≈q QRat.zero)
      have h2 := rSum_const (List.range (P - Bstep - N)) QRat.zero
      have h3 : QRat.ofNat (List.range (P - Bstep - N)).length * QRat.zero ≈q QRat.zero := by
        unfold QRat.eqv QRat.ofNat QRat.zero; change (((List.range (P - Bstep - N)).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
      exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
    have hB1 : rSum (List.range Bstep) (fun i => g (Ilen + i)) ≤ QRat.ofNat (Bstep * L * L) := by
      have h1 := rSum_le_of_le_const (List.range Bstep) (fun i _ => (hsReal_abs_le (Ilen + i)).2.2)
      rw [List.length_range] at h1
      have h2 : QRat.ofNat Bstep * QRat.ofNat (L * L) ≈q QRat.ofNat (Bstep * L * L) := by
        unfold QRat.eqv QRat.ofNat
        change ((Bstep : Int) * ((L * L : Nat) : Int)) * 1 = ((Bstep * L * L : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right h1 h2
    have hB2 : rSum (List.range Bstep) (fun i => g (Ilen + Bstep + (P - Bstep - N) + i)) ≤ QRat.ofNat (Bstep * L * L) := by
      have h1 := rSum_le_of_le_const (List.range Bstep) (f := fun i => g (Ilen + Bstep + (P - Bstep - N) + i))
        (fun i _ => (hsReal_abs_le (Ilen + Bstep + (P - Bstep - N) + i)).2.2)
      rw [List.length_range] at h1
      have h2 : QRat.ofNat Bstep * QRat.ofNat (L * L) ≈q QRat.ofNat (Bstep * L * L) := by
        unfold QRat.eqv QRat.ofNat
        change ((Bstep : Int) * ((L * L : Nat) : Int)) * 1 = ((Bstep * L * L : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right h1 h2
    have htot_eq : rSum (List.range P) g ≈q
        rSum (List.range Ilen) g + (rSum (List.range Bstep) (fun i => g (Ilen + i)) +
          rSum (List.range Bstep) (fun i => g (Ilen + Bstep + (P - Bstep - N) + i))) := by
      have s1 := QRat.eqv_trans hsp1 (QRat.eqv_add_congr
        (QRat.eqv_trans hsp2 (QRat.eqv_trans (QRat.eqv_add_congr hsp3 hmid0) (QRat.add_zero_eqv _)))
        (QRat.eqv_refl _))
      exact QRat.eqv_trans s1 (QRat.add_assoc_eqv _ _ _)
    have hcomb := QRat.le_trans hsCyc_l2_lo (QRat.le_of_eqv_left htot_eq
      (QRat.add_le_add (QRat.le_refl _) (QRat.add_le_add hB1 hB2)))
    have hB32 : 32 * Bstep * N ≤ a * a := by
      have h1 : 64 * Bstep * N ≤ a * a := by
        have : 64 * q0 ^ k * L * N = 64 * Bstep * N := by dsimp only [Bstep, step]; grind
        change 64 * q0 ^ k * L * N ≤ a * a at h64_L; omega
      exact Nat.le_trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_right Bstep (by omega : 32 ≤ 64))) h1
    exact qrat_int_l2_extract hN0 hB32 hcomb
  have hint_sum_neg : -(rSum (List.range Ilen) sReal) ≤ QRat.ofNat (2 * Bstep * L) := by
    have hsp1 := rSum_split_range (Ilen + Bstep + (P - Bstep - N)) Bstep sReal
    have hsp2 := rSum_split_range (Ilen + Bstep) (P - Bstep - N) sReal
    have hsp3 := rSum_split_range Ilen Bstep sReal
    rw [hP_decomp] at hsp1
    have hmid0 : rSum (List.range (P - Bstep - N)) (fun i => sReal (Ilen + Bstep + i)) ≈q QRat.zero := by
      have h1 := rSum_eqv_congr (List.range (P - Bstep - N)) fun i hi => by
        rw [List.mem_range] at hi
        exact hsReal_mid_zero (Ilen + Bstep + i) (by dsimp only [Ilen, Bstep]; omega) (by dsimp only [Ilen, Bstep, P]; omega)
      have h2 := rSum_const (List.range (P - Bstep - N)) QRat.zero
      have h3 : QRat.ofNat (List.range (P - Bstep - N)).length * QRat.zero ≈q QRat.zero := by
        unfold QRat.eqv QRat.ofNat QRat.zero; change (((List.range (P - Bstep - N)).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
      exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
    have hB1 : rSum (List.range Bstep) (fun i => sReal (Ilen + i)) ≤ QRat.ofNat (Bstep * L) := by
      have h1 := rSum_le_of_le_const (List.range Bstep) (f := fun i => sReal (Ilen + i)) (fun i _ => (hsReal_abs_le (Ilen + i)).2.1)
      rw [List.length_range] at h1
      have h2 : QRat.ofNat Bstep * QRat.ofNat L ≈q QRat.ofNat (Bstep * L) := by
        unfold QRat.eqv QRat.ofNat; change ((Bstep : Int) * (L : Int)) * 1 = ((Bstep * L : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right h1 h2
    have hB2 : rSum (List.range Bstep) (fun i => sReal (Ilen + Bstep + (P - Bstep - N) + i)) ≤ QRat.ofNat (Bstep * L) := by
      have h1 := rSum_le_of_le_const (List.range Bstep) (f := fun i => sReal (Ilen + Bstep + (P - Bstep - N) + i))
        (fun i _ => (hsReal_abs_le (Ilen + Bstep + (P - Bstep - N) + i)).2.1)
      rw [List.length_range] at h1
      have h2 : QRat.ofNat Bstep * QRat.ofNat L ≈q QRat.ofNat (Bstep * L) := by
        unfold QRat.eqv QRat.ofNat; change ((Bstep : Int) * (L : Int)) * 1 = ((Bstep * L : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_right h1 h2
    have hsum0 : rSum (List.range Ilen) sReal + (rSum (List.range Bstep) (fun i => sReal (Ilen + i)) +
        rSum (List.range Bstep) (fun i => sReal (Ilen + Bstep + (P - Bstep - N) + i))) ≈q QRat.zero := by
      have s1 := QRat.eqv_trans hsp1 (QRat.eqv_add_congr
        (QRat.eqv_trans hsp2 (QRat.eqv_trans (QRat.eqv_add_congr hsp3 hmid0) (QRat.add_zero_eqv _)))
        (QRat.eqv_refl _))
      exact QRat.eqv_trans (QRat.eqv_symm (QRat.eqv_trans s1 (QRat.add_assoc_eqv _ _ _))) hsReal_sum_zero
    have hle0 := QRat.le_of_eqv_left (QRat.eqv_symm hsum0) (QRat.add_le_add (QRat.le_refl _) (QRat.add_le_add hB1 hB2))
    rw [show 2 * Bstep * L = 2 * (Bstep * L) by rw [Nat.mul_assoc]]
    exact qrat_neg_le_of_zero_le_add hle0
  have hsReal_int_eq : ∀ x, x < Ilen →
      sReal x ≈q QRat.ofNat (countSet (fun j => A (x + step * j)) L) - QRat.mkPos (a * L : Nat) N hN0 := by
    intro x hx; dsimp only [sReal, progShifts]
    rw [rSum_map]
    have hpt : ∀ j ∈ List.range L, f ((x + step * j) % P) ≈q
        (if A (x + step * j) then QRat.one else QRat.zero) - QRat.mkPos (a : Nat) N hN0 := by
      intro j hj; rw [List.mem_range] at hj
      have hltN : x + step * j < N := by
        have h1 : step * j < Bstep := Nat.mul_lt_mul_of_pos_left hj hq0k_pos
        dsimp only [Ilen] at hx; omega
      have hmod : (x + step * j) % P = x + step * j := Nat.mod_eq_of_lt (by dsimp only [P]; omega)
      simp only [f, balFn, hmod, hltN, ite_true]; exact QRat.eqv_refl _
    have h1 := rSum_eqv_congr (List.range L) hpt
    have h2 := rSum_sub (List.range L) (fun j => if A (x + step * j) then QRat.one else QRat.zero)
      (fun _ => QRat.mkPos (a : Nat) N hN0)
    have h3 := rSum_ind_eq_countSet (fun j => A (x + step * j)) L
    have h4 : rSum (List.range L) (fun _ => QRat.mkPos (a : Nat) N hN0) ≈q QRat.mkPos (a * L : Nat) N hN0 := by
      have hc := rSum_const (List.range L) (QRat.mkPos (a : Nat) N hN0); rw [List.length_range] at hc
      have hmul : QRat.ofNat L * QRat.mkPos (a : Nat) N hN0 ≈q QRat.mkPos (a * L : Nat) N hN0 := by
        unfold QRat.eqv QRat.ofNat QRat.mkPos
        change ((L : Int) * (a : Int)) * (N : Int) = ((a * L : Nat) : Int) * ((1 * N : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans hc hmul
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_sub_congr h3 h4))
  by_cases hex : ∃ x0 : Nat, x0 < Ilen ∧ 17 * a * L < 16 * countSet (fun j => A (x0 + step * j)) L * N
  · rcases hex with ⟨x0, hx0, hinc⟩
    exact ⟨x0, by dsimp only [Ilen, Bstep, step] at hx0; omega, hinc⟩
  · exfalso
    have h16N : 0 < 16 * N := by omega
    have h16N2 : 0 < 16 * N * N := Nat.mul_pos h16N hN0
    let C1 := QRat.mkPos (15 * a * L : Nat) (16 * N) h16N
    let C2 := QRat.mkPos (a * a * L * L : Nat) (16 * N * N) h16N2
    have hquad_pt : ∀ x ∈ List.range Ilen, sReal x * sReal x ≤ C1 * (-(sReal x)) + C2 := by
      intro x hx; rw [List.mem_range] at hx
      have hnot : 16 * countSet (fun j => A (x + step * j)) L * N ≤ 17 * a * L := by
        by_cases hgt : 17 * a * L < 16 * countSet (fun j => A (x + step * j)) L * N
        · exact absurd ⟨x, hx, hgt⟩ hex
        · omega
      let c := countSet (fun j => A (x + step * j)) L
      have heq := hsReal_int_eq x hx
      let t := QRat.ofNat c - QRat.mkPos (a * L : Nat) N hN0
      have ht_quad : t * t ≤ C1 * (-t) + C2 := by
        dsimp only [C1, C2, t]
        change ((c : Int) * (N : Int) - ((a * L : Nat) : Int) * 1) * ((c : Int) * (N : Int) - ((a * L : Nat) : Int) * 1) *
            ((((16 * N) * (1 * N)) * (16 * N * N) : Nat) : Int) ≤
          ((((15 * a * L : Nat) : Int) * (-((c : Int) * (N : Int) - ((a * L : Nat) : Int) * 1))) * ((16 * N * N : Nat) : Int) +
            ((a * a * L * L : Nat) : Int) * (((16 * N) * (1 * N) : Nat) : Int)) * (((1 * N) * (1 * N) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]
        have hlo : (0 : Int) ≤ (c : Int) * (N : Int) := Int.mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg N)
        have hhi : 16 * ((c : Int) * (N : Int)) - 17 * ((a : Int) * (L : Int)) ≤ 0 := by
          have := Int.ofNat_le.mpr hnot; simp only [Int.natCast_mul] at this; grind
        have hprod := Int.mul_nonpos_of_nonneg_of_nonpos hlo hhi
        have hN4 : (0 : Int) ≤ ((N : Int) * (N : Int)) * ((N : Int) * (N : Int)) :=
          Int.mul_nonneg (int_sq_nonneg (N : Int)) (int_sq_nonneg (N : Int))
        have hsc := Int.mul_nonpos_of_nonpos_of_nonneg hprod hN4
        grind
      exact QRat.le_of_eqv_left (QRat.eqv_mul_congr heq heq)
        (QRat.le_of_eqv_right ht_quad (QRat.eqv_add_congr
          (QRat.eqv_mul_congr (QRat.eqv_refl C1) (QRat.eqv_neg_congr (QRat.eqv_symm heq)))
          (QRat.eqv_refl C2)))
    have hsum_q := rSum_le_rSum (List.range Ilen) hquad_pt
    have hadd_q := rSum_add (List.range Ilen) (fun x => C1 * (-(sReal x))) (fun _ => C2)
    have hpull_q := rSum_mul_left (List.range Ilen) C1 (fun x => -(sReal x))
    have hneg_r := rSum_neg (List.range Ilen) sReal
    have hconst_q := rSum_const (List.range Ilen) C2; rw [List.length_range] at hconst_q
    have hC1_nn : QRat.zero ≤ C1 := qrat_mkPos_nat_nonneg _ _ _
    have hC2_nn : QRat.zero ≤ C2 := qrat_mkPos_nat_nonneg _ _ _
    have hterm1 := QRat.mul_le_mul_of_nonneg_left hC1_nn hint_sum_neg
    have hIlen_le_N : QRat.ofNat Ilen ≤ QRat.ofNat N := by change (Ilen : Int) * 1 ≤ (N : Int) * 1; dsimp only [Ilen]; omega
    have hterm2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv (QRat.ofNat Ilen) C2)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hC2_nn hIlen_le_N) (QRat.mul_comm_eqv C2 (QRat.ofNat N)))
    have hupper := QRat.le_trans
      (QRat.le_of_eqv_right hsum_q (QRat.eqv_trans hadd_q (QRat.eqv_add_congr
        (QRat.eqv_trans hpull_q (QRat.eqv_mul_congr (QRat.eqv_refl C1) hneg_r)) hconst_q)))
      (QRat.add_le_add hterm1 hterm2)
    have hcontra := QRat.le_trans hint_l2 hupper
    dsimp only [C1, C2] at hcontra
    change ((3 * a * a * L * L : Nat) : Int) * ((((16 * N) * 1) * (1 * (16 * N * N)) : Nat) : Int) ≤
      ((((15 * a * L : Nat) : Int) * ((2 * Bstep * L : Nat) : Int)) * ((1 * (16 * N * N) : Nat) : Int) +
        ((N : Int) * ((a * a * L * L : Nat) : Int)) * (((16 * N) * 1 : Nat) : Int)) * ((16 * N : Nat) : Int) at hcontra
    simp only [Int.natCast_mul, Int.natCast_one] at hcontra
    have h30 : 30 * a * Bstep < a * a := by
      have h1 : 64 * Bstep * a ≤ 64 * Bstep * N := Nat.mul_le_mul_left (64 * Bstep) ha_le_N
      have h2 : 64 * Bstep * a ≤ a * a := by
        have heq : 64 * Bstep * N = 64 * q0 ^ k * L * N := by dsimp only [Bstep, step]; grind
        change 64 * q0 ^ k * L * N ≤ a * a at h64_L; omega
      have h3 : 30 * a * Bstep < 64 * Bstep * a := by
        have := Nat.mul_pos (Nat.mul_pos hq0k_pos (by omega : 0 < L)) (by omega : 0 < a)
        dsimp only [Bstep, step]; grind
      omega
    have h30L := Nat.mul_lt_mul_of_pos_right h30 (Nat.mul_pos (by omega : 0 < L) (by omega : 0 < L))
    have h30L_i := Int.ofNat_lt.mpr h30L; simp only [Int.natCast_mul] at h30L_i
    have hN3_pos : (0 : Int) < (N : Int) * ((N : Int) * (N : Int)) :=
      Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
    have hstrict := Int.mul_lt_mul_of_pos_right h30L_i hN3_pos
    have ha2L2_pos : (0 : Int) < ((a : Int) * (a : Int)) * ((L : Int) * (L : Int)) * ((N : Int) * ((N : Int) * (N : Int))) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos (by omega) (by omega))) hN3_pos
    grind

/-! ### Section 5: Explicit Constants, Opaque Induction Closure, & Crown Theorems -/

/-- Explicit exponent `E_FS_pow k := 2 ^ (k + 2)` (giving `|A| ≪_k N / (log₂ N)^(1 / 2^(k+2))`). -/
def E_FS_pow (k : Nat) : Nat := 2 ^ (k + 2)

/-- Explicit log-loss coefficient for `L` in Case 2 of degree-`k` Furstenberg–Sárközy. -/
def B_loss_pow (k : Nat) : Nat :=
  (k + 1) * (weylC3 k * 1024 ^ (2 ^ k)) ^ 2 +
  k * (weylC2 k * 1024 ^ (2 ^ (k - 1))) + k + 40

/-- Explicit `M`-size threshold coefficient clearing all 3 Weyl regimes in Case 2. -/
def B_M_req_pow (k : Nat) : Nat :=
  k * (weylC1 k + 12 * E_FS_pow k) +
  4 * k * (1 + fact k + (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) + 100

/-- Explicit universal constant `C_FS_pow k` for all-degree `k ≥ 2` Furstenberg–Sárközy over `ℤ`. -/
def C_FS_pow (k : Nat) : Nat :=
  64 * 2 ^ (E_FS_pow k) * (B_loss_pow k + B_M_req_pow k)

theorem E_FS_pow_ge16 {k : Nat} (hk : 2 ≤ k) : 16 ≤ E_FS_pow k := by
  dsimp only [E_FS_pow]
  have h1 : 16 = 2 ^ 4 := by decide
  rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem C_FS_pow_pos (k : Nat) : 1 ≤ C_FS_pow k := by
  dsimp only [C_FS_pow, B_loss_pow, B_M_req_pow]
  have := Nat.one_le_pow (E_FS_pow k) 2 (by omega)
  have h2 : 1 ≤ (k + 1) * (weylC3 k * 1024 ^ (2 ^ k)) ^ 2 + k * (weylC2 k * 1024 ^ (2 ^ (k - 1))) + k + 40 +
      (k * (weylC1 k + 12 * E_FS_pow k) + 4 * k * (1 + fact k + (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) + 100) := by omega
  have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < 64) this) h2; omega

/-- Opaque pure-`Nat` Case-2 strong-induction closure for ANY exponent `E ≥ 1` and ANY loss `B`! -/
private theorem nat_case2_contradiction_pow {E C B a a' N L K D logL : Nat}
    (hE : 1 ≤ E)
    (hgt : C * N ^ E < a ^ E * D)
    (hKa_le_2N : K * a ≤ 2 * N)
    (hC_ge : 17 * 2 ^ E * B ≤ C)
    (hD_gt_B : B * K ^ E < D)
    (hinc : 17 * a * L < 16 * a' * N)
    (hlogL : D - B * K ^ E ≤ logL)
    (hIH : a' ^ E * logL ≤ C * L ^ E) : False := by
  -- Raise 17 * a * L < 16 * a' * N to power E, then use 17 * 16^(E-1) ≤ 17^E to get 17 * a^E * L^E < 16 * a'^E * N^E!
  have hpow := nat_pow_lt_pow_left hE hinc
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hpow
  have h17_ge : 17 * 16 ^ E ≤ 16 * 17 ^ E := by
    have h1 : 17 ^ E = 17 * 17 ^ (E - 1) := by
      calc 17 ^ E = 17 ^ ((E - 1) + 1) := by rw [Nat.sub_add_cancel hE]
        _ = 17 ^ (E - 1) * 17 := Nat.pow_succ 17 (E - 1)
        _ = 17 * 17 ^ (E - 1) := Nat.mul_comm _ _
    have h2 : 16 ^ E = 16 * 16 ^ (E - 1) := by
      calc 16 ^ E = 16 ^ ((E - 1) + 1) := by rw [Nat.sub_add_cancel hE]
        _ = 16 ^ (E - 1) * 16 := Nat.pow_succ 16 (E - 1)
        _ = 16 * 16 ^ (E - 1) := Nat.mul_comm _ _
    rw [h1, h2]
    have h3 : 16 ^ (E - 1) ≤ 17 ^ (E - 1) := Nat.pow_le_pow_left (by omega) (E - 1)
    have := Nat.mul_le_mul_left (17 * 16) h3; grind
  have hinc_E : 17 * a ^ E * L ^ E < 16 * a' ^ E * N ^ E := by
    have h1 : 16 * (17 ^ E * a ^ E * L ^ E) < 16 * (16 ^ E * a' ^ E * N ^ E) :=
      Nat.mul_lt_mul_of_pos_left hpow (by omega)
    have h2 : 16 ^ E * (17 * a ^ E * L ^ E) ≤ 16 * (17 ^ E * a ^ E * L ^ E) := by
      have := Nat.mul_le_mul_right (a ^ E * L ^ E) h17_ge; grind
    have h3 : 16 ^ E * (17 * a ^ E * L ^ E) < 16 ^ E * (16 * a' ^ E * N ^ E) := by grind
    exact Nat.lt_of_mul_lt_mul_left h3
  have hD_pos : 1 ≤ D - B * K ^ E := by omega
  have hLHS_gt : 17 * a ^ E * L ^ E * (D - B * K ^ E) < 16 * a' ^ E * N ^ E * logL :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hinc_E hD_pos) (Nat.mul_le_mul_left _ hlogL)
  have hRHS_le : 16 * a' ^ E * N ^ E * logL ≤ 16 * C * N ^ E * L ^ E := by
    have := Nat.mul_le_mul_left (16 * N ^ E) hIH; grind
  have hKaE : K ^ E * a ^ E ≤ 2 ^ E * N ^ E := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hKa_le_2N E
  have hsub_ge : 16 * C * N ^ E ≤ 17 * a ^ E * (D - B * K ^ E) := by
    have h1 : 17 * a ^ E * (D - B * K ^ E) + 17 * B * (K ^ E * a ^ E) = 17 * (a ^ E * D) := by
      have hsub := Nat.mul_sub (17 * a ^ E) D (B * K ^ E)
      have hle : 17 * a ^ E * (B * K ^ E) ≤ 17 * a ^ E * D := Nat.mul_le_mul_left _ (by omega)
      have hadd := Nat.sub_add_cancel hle
      rw [← hsub] at hadd
      have he1 : 17 * a ^ E * (B * K ^ E) = 17 * B * (K ^ E * a ^ E) := by grind
      have he2 : 17 * a ^ E * D = 17 * (a ^ E * D) := by grind
      rw [he1, he2] at hadd; exact hadd
    have h2 : 17 * B * (K ^ E * a ^ E) ≤ C * N ^ E := by
      calc 17 * B * (K ^ E * a ^ E) ≤ 17 * B * (2 ^ E * N ^ E) := Nat.mul_le_mul_left _ hKaE
        _ = (17 * 2 ^ E * B) * N ^ E := by grind
        _ ≤ C * N ^ E := Nat.mul_le_mul_right _ hC_ge
    have h3 : 17 * C * N ^ E < 17 * (a ^ E * D) := by
      have := Nat.mul_lt_mul_of_pos_left hgt (by omega : 0 < 17); grind
    have h17C : 17 * C * N ^ E = 16 * C * N ^ E + C * N ^ E := by
      rw [show 17 * C = 16 * C + C by omega, Nat.add_mul]
    omega
  have hmid : 16 * C * N ^ E * L ^ E ≤ 17 * a ^ E * L ^ E * (D - B * K ^ E) := by
    have := Nat.mul_le_mul_right (L ^ E) hsub_ge; grind
  exact absurd (Nat.lt_of_le_of_lt hmid (Nat.lt_of_lt_of_le hLHS_gt hRHS_le)) (Nat.lt_irrefl _)

/-- **PILLAR 1 CROWN THEOREM (`R365` — `furstenberg_sarkozy_all_k_quantitative_Z`)**:
    For EVERY integer degree `k ≥ 2`, EVERY `N ≥ 2`, and EVERY `k`-th-power-difference-free
    subset `A ⊆ [0, N)` (`x + d^k ≠ y` for all `d ≥ 1`):
    `(countSet A N) ^ (2 ^ (k + 2)) * Nat.log2 N ≤ C_FS_pow k * N ^ (2 ^ (k + 2))`!
    Equivalently, `|A| ≪_k N / (log₂ N)^(1 / 2^(k + 2))`, proved unconditionally with ZERO
    Mathlib, ZERO `Real`, ZERO `Complex`, ZERO `sorry`, and ZERO `maxHeartbeats` overrides! -/
theorem furstenberg_sarkozy_all_k_quantitative_Z (k : Nat) (hk : 2 ≤ k) (N : Nat) (hN : 2 ≤ N)
    (A : Nat → Bool) (hfree : IsPowerDiffFree k A N) :
    (countSet A N) ^ (E_FS_pow k) * Nat.log2 N ≤ C_FS_pow k * N ^ (E_FS_pow k) := by
  let E := E_FS_pow k
  let C := C_FS_pow k
  have hE16 : 16 ≤ E := E_FS_pow_ge16 hk
  have hC_pos : 1 ≤ C := C_FS_pow_pos k
  induction N using Nat.strongRecOn generalizing A with
  | ind N ih =>
    let a := countSet A N
    let D := Nat.log2 N
    have ha_le_N : a ≤ N := countSet_le A N
    by_cases hok : a ^ E * D ≤ C * N ^ E
    · exact hok
    · exfalso
      have hgt : C * N ^ E < a ^ E * D := by omega
      have ha_pos : 1 ≤ a := by
        by_cases ha0 : a = 0
        · rw [ha0, Nat.zero_pow (by omega)] at hgt; simp at hgt
        · omega
      have hD_gt_C : C < D := by
        have haE : a ^ E ≤ N ^ E := Nat.pow_le_pow_left ha_le_N E
        have h1 : C * N ^ E < D * N ^ E := by
          have := Nat.mul_le_mul_right D haE; grind
        exact Nat.lt_of_mul_lt_mul_right h1
      have hN_ge_pow : 2 ^ D ≤ N := (Nat.le_log2 (by omega)).mp (Nat.le_refl D)
      -- ===== CASE 1: a^E * D ≥ 2 * C * N^E (instant Bernoulli halving contradiction!) =====
      by_cases hcase1 : 2 * C * N ^ E ≤ a ^ E * D
      · rcases countSet_half_exists A N with ⟨A', hor, hsplit⟩
        let H := N / 2
        have hC_ge_100E : 100 * E ≤ C := by
          dsimp only [C, C_FS_pow, B_M_req_pow]
          have h1 : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by omega)
          have h2 : E ≤ 2 ^ E := nat_le_two_pow E
          have h3 : 100 ≤ B_loss_pow k + (k * (weylC1 k + 12 * E) + 4 * k * (1 + fact k + (k + 4) * (weylC2 k * 1024 ^ 2 ^ (k - 1))) + 100) := by omega
          have := Nat.mul_le_mul h2 h3; grind
        have hH_ge2 : 2 ≤ H := by
          have : 2 ^ 10 ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
          dsimp only [H]; omega
        have hH_lt : H < N := by dsimp only [H]; omega
        have hfree' : IsPowerDiffFree k A' H := by
          rcases hor with hleft | hright
          · intro x y d hx hy hd h1 h2 heq
            rw [hleft] at h1 h2
            exact hfree x y d (by dsimp only [H] at hx; omega) (by dsimp only [H] at hy; omega) hd h1 h2 heq
          · intro x y d hx hy hd h1 h2 heq
            rw [hright] at h1 h2
            exact hfree (H + x) (H + y) d (by dsimp only [H] at hx; omega) (by dsimp only [H] at hy; omega) hd h1 h2 (by omega)
        have hIH := ih H hH_lt hH_ge2 A' hfree'
        -- Show 10 * E ≤ a (since a^E * N > a^E * D > C * N^E ≥ 100 E * N^E ⟹ a^E > 100 E * N^(E-1) ≥ (10 E)^E? Wait: easier!
        -- Actually N ≥ 2^D ≥ 2^C and C ≥ 100 E ⟹ a^E > C * N^(E-1) ≥ N^(E-1) ≥ (2^C)^(E-1) ≥ (10 E)^E!)
        have ha_ge_10E : 10 * E ≤ a := by
          have hD_lt_N : D < N := nat_log2_lt_self (by omega)
          have h1 : C * N ^ E < a ^ E * N := Nat.lt_of_lt_of_le hgt (Nat.mul_le_mul_left (a ^ E) (Nat.le_of_lt hD_lt_N))
          have hNE : N ^ E = N ^ (E - 1) * N := by
            calc N ^ E = N ^ ((E - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
              _ = N ^ (E - 1) * N := Nat.pow_succ N (E - 1)
          rw [hNE] at h1
          have h2 : C * N ^ (E - 1) < a ^ E := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc]; exact h1)
          -- Compare (10 * E)^E with N^(E - 1): since N ≥ 2^D ≥ 2^(100 * E), N^(E-1) ≥ 2^(100 * E * (E-1)) ≥ (2^(10*E))^E ≥ (10*E)^E!
          have h10E_pow : (10 * E) ^ E ≤ N ^ (E - 1) := by
            have h1' : 10 * E ≤ 2 ^ (10 * E) := nat_le_two_pow (10 * E)
            have h2' : (10 * E) ^ E ≤ 2 ^ (10 * E * E) := by
              rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h1' E
            have h3' : 10 * E * E ≤ D * (E - 1) := by
              calc 10 * E * E ≤ 10 * E * (2 * (E - 1)) := Nat.mul_le_mul_left _ (by omega)
                _ = (20 * E) * (E - 1) := by grind
                _ ≤ D * (E - 1) := Nat.mul_le_mul_right _ (by omega)
            calc (10 * E) ^ E ≤ 2 ^ (10 * E * E) := h2'
              _ ≤ 2 ^ (D * (E - 1)) := Nat.pow_le_pow_right (by omega) h3'
              _ = (2 ^ D) ^ (E - 1) := Nat.pow_mul 2 D (E - 1)
              _ ≤ N ^ (E - 1) := Nat.pow_le_pow_left hN_ge_pow (E - 1)
          have hlt : (10 * E) ^ E < a ^ E := by
            have : N ^ (E - 1) ≤ C * N ^ (E - 1) := Nat.le_mul_of_pos_left _ hC_pos
            omega
          exact nat_le_of_pow_le (by omega) (Nat.le_of_lt hlt)
        let a' := countSet A' H
        have h2a' : a - 1 ≤ 2 * a' := by change a ≤ 2 * a' + 1 at hsplit; omega
        have h2a'_pow : (a - 1) ^ E ≤ 2 ^ E * a' ^ E := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h2a' E
        -- Bernoulli: 9 * a^E ≤ 10 * (a - 1)^E!
        have h9aE : 9 * a ^ E ≤ 10 * (a - 1) ^ E := by
          have hbern := nat_pow_le_pred_pow_add ha_pos E (by omega)
          have h10E : 10 * E * a ^ (E - 1) ≤ a ^ E := by
            have h1 : a * a ^ (E - 1) = a ^ E := by
              calc a * a ^ (E - 1) = a ^ (E - 1) * a := Nat.mul_comm _ _
                _ = a ^ ((E - 1) + 1) := (Nat.pow_succ a (E - 1)).symm
                _ = a ^ E := by rw [Nat.sub_add_cancel (by omega)]
            rw [← h1]; exact Nat.mul_le_mul_right _ ha_ge_10E
          have h10b := Nat.mul_le_mul_left 10 hbern
          rw [Nat.mul_add] at h10b
          have hassoc : 10 * (E * a ^ (E - 1)) = 10 * E * a ^ (E - 1) := (Nat.mul_assoc 10 E _).symm
          omega
        have hlogH : Nat.log2 H + 1 = D := nat_log2_div2 hN
        have h9D : 9 * D ≤ 10 * Nat.log2 H := by omega
        have h2HE : 2 ^ E * H ^ E ≤ N ^ E := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by dsimp only [H]; omega) E
        -- 162 * C * N^E ≤ 81 * a^E * D ≤ 100 * (a-1)^E * log2 H ≤ 100 * 2^E * a'^E * log2 H ≤ 100 * C * 2^E * H^E ≤ 100 * C * N^E!
        have hstep1 : 81 * (a ^ E * D) ≤ 100 * (2 ^ E * (a' ^ E * Nat.log2 H)) := by
          have h1 := Nat.mul_le_mul h9aE h9D
          have h2 := Nat.mul_le_mul_right (Nat.log2 H) (Nat.mul_le_mul_left 100 h2a'_pow)
          grind
        have hstep2 : 100 * (2 ^ E * (a' ^ E * Nat.log2 H)) ≤ 100 * (C * (2 ^ E * H ^ E)) := by
          have := Nat.mul_le_mul_left (100 * 2 ^ E) hIH; grind
        have hstep3 : 100 * (C * (2 ^ E * H ^ E)) ≤ 100 * (C * N ^ E) :=
          Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left C h2HE)
        have hstep4 : 162 * (C * N ^ E) ≤ 81 * (a ^ E * D) := by
          have := Nat.mul_le_mul_left 81 hcase1; grind
        have hpos : 0 < C * N ^ E := Nat.mul_pos hC_pos (Nat.one_le_pow E N (by omega))
        omega

      -- ===== CASE 2: C * N^E < a^E * D < 2 * C * N^E (single q0^k-progression density increment!) =====
      · have hlt2 : a ^ E * D < 2 * C * N ^ E := by omega
        let K := N / a + 1
        have hK2 : 2 ≤ K := by have := Nat.div_pos ha_le_N ha_pos; dsimp only [K]; omega
        have hN_lt_Ka : N < K * a := by
          have hdiv := Nat.div_add_mod N a; have hmod := Nat.mod_lt N ha_pos
          dsimp only [K]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / a) a]; omega
        have hKa_le_2N : K * a ≤ 2 * N := by
          have hdiv := Nat.div_add_mod N a
          dsimp only [K]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / a) a]; omega
        -- Deduce 64 * (B_loss + B_M_req) * K^E < D!
        have hD_lo_K : 64 * (B_loss_pow k + B_M_req_pow k) * K ^ E < D := by
          have hKaE : K ^ E * a ^ E ≤ 2 ^ E * N ^ E := by
            rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hKa_le_2N E
          have h1 : 64 * (B_loss_pow k + B_M_req_pow k) * K ^ E * a ^ E ≤ C * N ^ E := by
            dsimp only [C, C_FS_pow]
            calc 64 * (B_loss_pow k + B_M_req_pow k) * K ^ E * a ^ E
                = 64 * (B_loss_pow k + B_M_req_pow k) * (K ^ E * a ^ E) := Nat.mul_assoc ..
              _ ≤ 64 * (B_loss_pow k + B_M_req_pow k) * (2 ^ E * N ^ E) := Nat.mul_le_mul_left _ hKaE
              _ = 64 * 2 ^ E * (B_loss_pow k + B_M_req_pow k) * N ^ E := by grind
          have h2 : 64 * (B_loss_pow k + B_M_req_pow k) * K ^ E * a ^ E < D * a ^ E := by grind
          exact Nat.lt_of_mul_lt_mul_right h2
        have hD_split : 64 * (B_loss_pow k * K ^ E) + 64 * (B_M_req_pow k * K ^ E) < D := by
          have heq : 64 * (B_loss_pow k + B_M_req_pow k) * K ^ E =
              64 * (B_loss_pow k * K ^ E) + 64 * (B_M_req_pow k * K ^ E) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
          rwa [heq] at hD_lo_K
        have hBl_pos : 1 ≤ B_loss_pow k := by dsimp only [B_loss_pow]; omega
        have hBM_pos : 1 ≤ B_M_req_pow k := by dsimp only [B_M_req_pow]; omega
        have hKE_pos : 1 ≤ K ^ E := Nat.one_le_pow E K (by omega)
        have hBlKE_ge1 : 1 ≤ B_loss_pow k * K ^ E := Nat.mul_pos hBl_pos hKE_pos
        have hBMKE_ge1 : 1 ≤ B_M_req_pow k * K ^ E := Nat.mul_pos hBM_pos hKE_pos
        have hKE_le_BlKE : K ^ E ≤ B_loss_pow k * K ^ E := Nat.le_mul_of_pos_left _ hBl_pos
        have hK_le_BlKE : K + k + 5 ≤ B_loss_pow k * K ^ E := by
          have h1 : K + k + 5 ≤ (k + 6) * K ^ E := by
            have hKE_ge' : K ≤ K ^ E := by
              calc K = K ^ 1 := (Nat.pow_one K).symm
                _ ≤ K ^ E := Nat.pow_le_pow_right (by omega) (by omega)
            have : (k + 6) * K ^ E = K ^ E + (k + 5) * K ^ E := by
              rw [show k + 6 = 1 + (k + 5) by omega, Nat.add_mul, Nat.one_mul]
            have h2 : k + 5 ≤ (k + 5) * K ^ E := Nat.le_mul_of_pos_right _ hKE_pos
            omega
          have h2 : k + 6 ≤ B_loss_pow k := by dsimp only [B_loss_pow]; omega
          exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
        -- Case-2 parameters!
        let B_den := 1024 * (K * K)
        let S := weylC2 k * B_den ^ (2 ^ (k - 1))
        let Q := weylC3 k * B_den ^ (2 ^ k)
        let q0 := lcmRange Q
        let M := kthRoot k (a / 32)
        let Den_L := 6400 * q0 ^ k * Q * S ^ k * (K * K)
        let L := M ^ k / Den_L
        -- Basic bounds on K^E, B_den, S, Q, q0:
        have hKE_ge : K ≤ K ^ E := by
          calc K = K ^ 1 := (Nat.pow_one K).symm
            _ ≤ K ^ E := Nat.pow_le_pow_right (by omega) (by omega)
        have hK_pow2 : K ≤ 2 ^ K := nat_le_two_pow K
        have hB_den_bd : 1024 * N * N ≤ B_den * a * a := by
          have hN2 : N * N ≤ K * K * (a * a) := by
            have := Nat.mul_le_mul (Nat.le_of_lt hN_lt_Ka) (Nat.le_of_lt hN_lt_Ka); grind
          have := Nat.mul_le_mul_left 1024 hN2; dsimp only [B_den]; grind
        have hQ_pos : 1 ≤ Q := Nat.mul_pos (weylC3_pos k hk) (Nat.one_le_pow _ _ (by dsimp only [B_den]; have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega))
        have hS_pos : 1 ≤ S := Nat.mul_pos (weylC2_pos k) (Nat.one_le_pow _ _ (by dsimp only [B_den]; have := Nat.mul_pos (by omega : 0 < K) (by omega : 0 < K); omega))
        have hq0_pos : 1 ≤ q0 := lcmRange_pos Q
        -- Exact K^E growth of Q, Q^2, S:
        have h2k1_eq : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2k2_eq : 2 * 2 ^ (k + 1) = E := by
          dsimp only [E, E_FS_pow]; rw [Nat.pow_succ 2 (k + 1), Nat.mul_comm]
        have h2km1_eq : 2 * 2 ^ (k - 1) = 2 ^ k := by
          calc 2 * 2 ^ (k - 1) = 2 ^ (k - 1) * 2 := Nat.mul_comm _ _
            _ = 2 ^ ((k - 1) + 1) := (Nat.pow_succ 2 (k - 1)).symm
            _ = 2 ^ k := by rw [Nat.sub_add_cancel (by omega)]
        have hQ_eq : Q = (weylC3 k * 1024 ^ (2 ^ k)) * K ^ (2 ^ (k + 1)) := by
          dsimp only [Q, B_den]
          rw [Nat.mul_pow 1024 (K * K), show K * K = K ^ 2 by rw [Nat.pow_succ, Nat.pow_one],
              ← Nat.pow_mul K 2 (2 ^ k), h2k1_eq, Nat.mul_assoc]
        have hQ2_eq : Q * Q = (weylC3 k * 1024 ^ (2 ^ k)) ^ 2 * K ^ E := by
          rw [hQ_eq]
          have h1 : K ^ (2 ^ (k + 1)) * K ^ (2 ^ (k + 1)) = K ^ E := by
            rw [← Nat.pow_add, show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 * 2 ^ (k + 1) by omega, h2k2_eq]
          have h2 : (weylC3 k * 1024 ^ (2 ^ k)) ^ 2 = (weylC3 k * 1024 ^ (2 ^ k)) * (weylC3 k * 1024 ^ (2 ^ k)) := by
            rw [Nat.pow_succ, Nat.pow_one]
          rw [h2]; calc _ = ((weylC3 k * 1024 ^ 2 ^ k) * (weylC3 k * 1024 ^ 2 ^ k)) * (K ^ 2 ^ (k + 1) * K ^ 2 ^ (k + 1)) := by grind
            _ = _ := by rw [h1]
        have hS_le : S ≤ (weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E := by
          dsimp only [S, B_den]
          rw [Nat.mul_pow 1024 (K * K), show K * K = K ^ 2 by rw [Nat.pow_succ, Nat.pow_one],
              ← Nat.pow_mul K 2 (2 ^ (k - 1)), h2km1_eq, Nat.mul_assoc]
          have h2k_le_E : 2 ^ k ≤ E := by
            dsimp only [E, E_FS_pow]; exact Nat.pow_le_pow_right (by omega) (by omega)
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) hK2) h2k_le_E)
        have hS_pow2 : S ≤ 2 ^ ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E) :=
          Nat.le_trans (nat_le_two_pow S) (Nat.pow_le_pow_right (by omega) hS_le)
        -- Lower bound on a and M^k:
        have ha_lo : 2 ^ (D - K) ≤ a := by
          have h1 : 2 ^ D ≤ K * a := Nat.le_trans hN_ge_pow (Nat.le_of_lt hN_lt_Ka)
          have h2 : 2 ^ (D - K) * 2 ^ K = 2 ^ D := by
            rw [← Nat.pow_add, show D - K + K = D by dsimp only [K, D]; omega]
          have h3 : 2 ^ (D - K) * K ≤ a * K := by
            calc 2 ^ (D - K) * K ≤ 2 ^ (D - K) * 2 ^ K := Nat.mul_le_mul_left _ hK_pow2
              _ = 2 ^ D := h2
              _ ≤ K * a := h1
              _ = a * K := Nat.mul_comm _ _
          exact Nat.le_of_mul_le_mul_right h3 (by omega)
        have hM_spec := kthRoot_spec (k := k) (by omega) (a / 32)
        have hMk_a : 32 * M ^ k ≤ a := by
          have hdiv := Nat.div_add_mod a 32
          have := Nat.mul_le_mul_left 32 hM_spec.1; dsimp only [M]; omega
        have hMk_lo : 2 ^ (D - K - k - 5) ≤ M ^ k := by
          have ha32 : 2 ^ (D - K - 5) ≤ a / 32 := by
            have h1 : 2 ^ (D - K - 5) * 32 = 2 ^ (D - K) := by
              rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.pow_add, show D - K - 5 + 5 = D - K by omega]
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [h1]; exact ha_lo)
          have hM1 : 1 ≤ M := by
            by_cases hm0 : M = 0
            · exfalso
              have hlt1 : a / 32 < 1 := by
                have h := hM_spec.2; dsimp only [M] at hm0; rw [hm0] at h; simpa using h
              have h2_ge : 2 ^ 1 ≤ a / 32 := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) ha32
              omega
            · omega
          have h2Mk : a / 32 < 2 ^ k * M ^ k := by
            have h1 : M + 1 ≤ 2 * M := by omega
            have h2 : (M + 1) ^ k ≤ (2 * M) ^ k := Nat.pow_le_pow_left h1 k
            rw [Nat.mul_pow] at h2; exact Nat.lt_of_lt_of_le hM_spec.2 h2
          have h3 : 2 ^ (D - K - k - 5) * 2 ^ k = 2 ^ (D - K - 5) := by
            rw [← Nat.pow_add, show D - K - k - 5 + k = D - K - 5 by omega]
          have h4 : 2 ^ (D - K - k - 5) * 2 ^ k ≤ M ^ k * 2 ^ k := by rw [h3, Nat.mul_comm]; exact Nat.le_trans ha32 (Nat.le_of_lt h2Mk)
          exact Nat.le_of_mul_le_mul_right h4 (Nat.one_le_pow k 2 (by omega))
        -- Prove M^k ≥ 2 ^ (B_M_req_pow k * K^E) so ALL Weyl conditions hold!
        have hMk_huge : 2 ^ (B_M_req_pow k * K ^ E) ≤ M ^ k := by
          have hexp : B_M_req_pow k * K ^ E ≤ D - K - k - 5 := by
            have h1 : K + k + 5 ≤ (k + 6) * K ^ E := by
              have hK1 : 1 ≤ K ^ E := Nat.one_le_pow E K (by omega)
              have : (k + 6) * K ^ E = K ^ E + (k + 5) * K ^ E := by rw [show k + 6 = 1 + (k + 5) by omega, Nat.add_mul, Nat.one_mul]
              have h2 : k + 5 ≤ (k + 5) * K ^ E := Nat.le_mul_of_pos_right _ hK1
              omega
            have h2 : k + 6 ≤ B_loss_pow k := by dsimp only [B_loss_pow]; omega
            have h3 : K + k + 5 ≤ B_loss_pow k * K ^ E := Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
            omega
          exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) hMk_lo
        -- Clear all 5 M-side hypotheses from hMk_huge via nat_le_of_pow_le!
        have hM_ge16K : 16 * K ≤ M := by
          apply nat_le_of_pow_le (k := k) (by omega)
          have h1 : 16 * K ≤ 2 ^ (4 + K) := by
            rw [Nat.pow_add, show 2 ^ 4 = 16 by decide]; exact Nat.mul_le_mul_left 16 hK_pow2
          have h2 : (16 * K) ^ k ≤ 2 ^ ((4 + K) * k) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h1 k
          have h3 : (4 + K) * k ≤ B_M_req_pow k * K ^ E := by
            have h4 : 4 + K ≤ 5 * K ^ E := by have : 1 ≤ K ^ E := Nat.one_le_pow E K (by omega); omega
            have h5 : 5 * k ≤ B_M_req_pow k := by
              dsimp only [B_M_req_pow]
              have hE16' : 16 ≤ E_FS_pow k := hE16
              have h1' : 5 * k ≤ k * (weylC1 k + 12 * E_FS_pow k) := by
                rw [Nat.mul_comm 5 k]; exact Nat.mul_le_mul_left k (by omega)
              omega
            calc (4 + K) * k ≤ 5 * K ^ E * k := Nat.mul_le_mul_right k h4
              _ = 5 * k * K ^ E := by grind
              _ ≤ B_M_req_pow k * K ^ E := Nat.mul_le_mul_right _ h5
          exact Nat.le_trans h2 (Nat.le_trans (Nat.pow_le_pow_right (by omega) h3) hMk_huge)
        have hM_ge16 : 16 ≤ M := by omega
        have h16N_aM : 16 * N ≤ a * M := by
          calc 16 * N ≤ 16 * (K * a) := Nat.mul_le_mul_left 16 (Nat.le_of_lt hN_lt_Ka)
            _ = a * (16 * K) := by grind
            _ ≤ a * M := Nat.mul_le_mul_left a hM_ge16K
        have hReg1 : weylC1 k * B_den ^ (4 * 2 ^ k) ≤ M + 1 := by
          have hleM : weylC1 k * B_den ^ (4 * 2 ^ k) ≤ M := by
            apply nat_le_of_pow_le (k := k) (by omega)
            have h42k : 4 * 2 ^ k = E := by dsimp only [E, E_FS_pow]; rw [Nat.pow_succ, Nat.pow_succ]; grind
            rw [h42k]
            have hB2 : B_den ≤ 2 ^ (10 + 2 * K) := by
              dsimp only [B_den]; rw [Nat.pow_add, show 2 ^ 10 = 1024 by decide, show 2 * K = K + K by omega, Nat.pow_add]
              exact Nat.mul_le_mul_left 1024 (Nat.mul_le_mul hK_pow2 hK_pow2)
            have h1 : weylC1 k * B_den ^ E ≤ 2 ^ (weylC1 k + (10 + 2 * K) * E) := by
              rw [Nat.pow_add, Nat.pow_mul]
              exact Nat.mul_le_mul (nat_le_two_pow (weylC1 k)) (Nat.pow_le_pow_left hB2 E)
            have h2 : (weylC1 k * B_den ^ E) ^ k ≤ 2 ^ ((weylC1 k + (10 + 2 * K) * E) * k) := by
              rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h1 k
            have h3 : (weylC1 k + (10 + 2 * K) * E) * k ≤ B_M_req_pow k * K ^ E := by
              have h10_2K : 10 + 2 * K ≤ 12 * K ^ E := by have : 1 ≤ K ^ E := Nat.one_le_pow E K (by omega); omega
              have hw1 : weylC1 k ≤ weylC1 k * K ^ E := Nat.le_mul_of_pos_right _ (Nat.one_le_pow E K (by omega))
              have h4 : weylC1 k + (10 + 2 * K) * E ≤ (weylC1 k + 12 * E) * K ^ E := by
                have := Nat.mul_le_mul_right E h10_2K; grind
              have h5 : k * (weylC1 k + 12 * E) ≤ B_M_req_pow k := by dsimp only [B_M_req_pow, E]; omega
              calc (weylC1 k + (10 + 2 * K) * E) * k ≤ (weylC1 k + 12 * E) * K ^ E * k := Nat.mul_le_mul_right k h4
                _ = k * (weylC1 k + 12 * E) * K ^ E := by grind
                _ ≤ B_M_req_pow k * K ^ E := Nat.mul_le_mul_right _ h5
            exact Nat.le_trans h2 (Nat.le_trans (Nat.pow_le_pow_right (by omega) h3) hMk_huge)
          omega
        have hS_M : 2 * S ^ 4 ≤ M + 1 := by
          have hleM : 2 * S ^ 4 ≤ M := by
            apply nat_le_of_pow_le (k := k) (by omega)
            have h1 : 2 * S ^ 4 ≤ 2 ^ (1 + 4 * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) := by
              rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm 4, Nat.pow_mul]
              exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hS_pow2 4)
            have h2 : (2 * S ^ 4) ^ k ≤ 2 ^ ((1 + 4 * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) * k) := by
              rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h1 k
            have h3 : (1 + 4 * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) * k ≤ B_M_req_pow k * K ^ E := by
              have hKE1 : 1 ≤ K ^ E := Nat.one_le_pow E K (by omega)
              have h4 : 1 + 4 * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E) ≤
                  (1 + 4 * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) * K ^ E := by
                rw [Nat.add_mul 1, Nat.one_mul, Nat.mul_assoc 4]; exact Nat.add_le_add_right hKE1 _
              have h5 : (1 + 4 * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) * k ≤ B_M_req_pow k := by
                dsimp only [B_M_req_pow]
                have h6 : 4 * (weylC2 k * 1024 ^ (2 ^ (k - 1))) ≤ (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1))) :=
                  Nat.mul_le_mul_right _ (by omega)
                have h7 : 1 + 4 * (weylC2 k * 1024 ^ (2 ^ (k - 1))) ≤ 4 * (1 + fact k + (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) := by omega
                have h8 := Nat.mul_le_mul_left k h7; grind
              calc _ ≤ (1 + 4 * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) * K ^ E * k := Nat.mul_le_mul_right k h4
                _ = (1 + 4 * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) * k * K ^ E := by grind
                _ ≤ B_M_req_pow k * K ^ E := Nat.mul_le_mul_right _ h5
            exact Nat.le_trans h2 (Nat.le_trans (Nat.pow_le_pow_right (by omega) h3) hMk_huge)
          omega
        have hT_M : (2 * fact k * S ^ k) ^ 4 ≤ (M + 1) ^ 3 := by
          have hleM : (2 * fact k * S ^ k) ^ 4 ≤ M := by
            apply nat_le_of_pow_le (k := k) (by omega)
            have h1 : 2 * fact k * S ^ k ≤ 2 ^ (1 + fact k + k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) := by
              rw [Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_comm k, Nat.pow_mul]
              exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (nat_le_two_pow (fact k))) (Nat.pow_le_pow_left hS_pow2 k)
            have h2 : ((2 * fact k * S ^ k) ^ 4) ^ k ≤ 2 ^ ((1 + fact k + k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) * (4 * k)) := by
              calc ((2 * fact k * S ^ k) ^ 4) ^ k = (2 * fact k * S ^ k) ^ (4 * k) := (Nat.pow_mul _ 4 k).symm
                _ ≤ (2 ^ (1 + fact k + k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E))) ^ (4 * k) := Nat.pow_le_pow_left h1 (4 * k)
                _ = 2 ^ ((1 + fact k + k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) * (4 * k)) := (Nat.pow_mul 2 _ (4 * k)).symm
            have h3 : (1 + fact k + k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) * (4 * k) ≤ B_M_req_pow k * K ^ E := by
              have hKE1 : 1 ≤ K ^ E := Nat.one_le_pow E K (by omega)
              have h4 : 1 + fact k + k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E) ≤
                  (1 + fact k + (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) * K ^ E := by
                have h5 : 1 + fact k ≤ (1 + fact k) * K ^ E := Nat.le_mul_of_pos_right _ hKE1
                have h6 : k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E) ≤ (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E := by
                  rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
                rw [Nat.add_mul]; omega
              have h7 : 4 * k * (1 + fact k + (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) ≤ B_M_req_pow k := by
                dsimp only [B_M_req_pow]; omega
              calc _ ≤ (1 + fact k + (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) * K ^ E * (4 * k) := Nat.mul_le_mul_right _ h4
                _ = 4 * k * (1 + fact k + (k + 4) * (weylC2 k * 1024 ^ (2 ^ (k - 1)))) * K ^ E := by grind
                _ ≤ B_M_req_pow k * K ^ E := Nat.mul_le_mul_right _ h7
            exact Nat.le_trans h2 (Nat.le_trans (Nat.pow_le_pow_right (by omega) h3) hMk_huge)
          calc (2 * fact k * S ^ k) ^ 4 ≤ M := hleM
            _ ≤ M + 1 := by omega
            _ = (M + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (M + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        -- Upper bound Den_L ≤ 2 ^ ((B_loss_pow k - k - 10) * K^E)!
        have hDen_pos : 1 ≤ Den_L := by
          dsimp only [Den_L]
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow k q0 hq0_pos)) hQ_pos)
            (Nat.one_le_pow k S hS_pos)) (Nat.mul_pos (by omega) (by omega))
        have hDen_le : Den_L ≤ 2 ^ ((B_loss_pow k - k - 10) * K ^ E) := by
          have hq0k : q0 ^ k ≤ 2 ^ (k * ((weylC3 k * 1024 ^ (2 ^ k)) ^ 2 * K ^ E)) := by
            have h1 := lcmRange_le_pow2_sq hQ_pos
            rw [hQ2_eq] at h1
            have h2 := Nat.pow_le_pow_left h1 k
            rwa [← Nat.pow_mul, Nat.mul_comm _ k] at h2
          have hQ_pow : Q ≤ 2 ^ ((weylC3 k * 1024 ^ (2 ^ k)) ^ 2 * K ^ E) := by
            have h1 : Q ≤ Q * Q := Nat.le_mul_of_pos_right Q hQ_pos
            rw [hQ2_eq] at h1
            exact Nat.le_trans (nat_le_two_pow Q) (Nat.pow_le_pow_right (by omega) h1)
          have hSk : S ^ k ≤ 2 ^ (k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) := by
            have h1 := Nat.pow_le_pow_left hS_pow2 k
            rwa [← Nat.pow_mul, Nat.mul_comm _ k] at h1
          have h6400K2 : 6400 * (K * K) ≤ 2 ^ (13 + 2 * K) := by
            rw [Nat.pow_add, show 2 * K = K + K by omega, Nat.pow_add]
            have h6400 : 6400 ≤ 2 ^ 13 := by decide
            exact Nat.mul_le_mul h6400 (Nat.mul_le_mul hK_pow2 hK_pow2)
          have hprod : Den_L ≤ 2 ^ (13 + 2 * K + k * ((weylC3 k * 1024 ^ (2 ^ k)) ^ 2 * K ^ E) +
              ((weylC3 k * 1024 ^ (2 ^ k)) ^ 2 * K ^ E) + k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E)) := by
            dsimp only [Den_L]
            rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
            have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h6400K2 hq0k) hQ_pow) hSk
            have hcomm : 6400 * q0 ^ k * Q * S ^ k * (K * K) = 6400 * (K * K) * q0 ^ k * Q * S ^ k := by grind
            rw [hcomm]; exact h1
          have hexp : 13 + 2 * K + k * ((weylC3 k * 1024 ^ (2 ^ k)) ^ 2 * K ^ E) +
              ((weylC3 k * 1024 ^ (2 ^ k)) ^ 2 * K ^ E) + k * ((weylC2 k * 1024 ^ (2 ^ (k - 1))) * K ^ E) ≤
              (B_loss_pow k - k - 10) * K ^ E := by
            have hKE1 : 1 ≤ K ^ E := Nat.one_le_pow E K (by omega)
            have h13 : 13 + 2 * K ≤ 30 * K ^ E := by omega
            have hBsub : B_loss_pow k - k - 10 =
                (k + 1) * (weylC3 k * 1024 ^ (2 ^ k)) ^ 2 + k * (weylC2 k * 1024 ^ (2 ^ (k - 1))) + 30 := by
              dsimp only [B_loss_pow]; omega
            rw [hBsub, Nat.add_mul, Nat.add_mul, Nat.add_mul (k) 1, Nat.one_mul, Nat.add_mul]
            grind
          exact Nat.le_trans hprod (Nat.pow_le_pow_right (by omega) hexp)
        -- Lower bound L ≥ 2 ^ (D - B_loss_pow k * K^E) and log2 L ≥ D - B_loss_pow k * K^E!
        have hL_pow : 2 ^ (D - B_loss_pow k * K ^ E) ≤ L := by
          have hsub_exp : (D - B_loss_pow k * K ^ E) + (B_loss_pow k - k - 10) * K ^ E ≤ D - K - k - 5 := by
            have hKE1 : 1 ≤ K ^ E := Nat.one_le_pow E K (by omega)
            have h1 : K + k + 5 ≤ (k + 10) * K ^ E := by
              have : (k + 10) * K ^ E = K ^ E + (k + 9) * K ^ E := by rw [show k + 10 = 1 + (k + 9) by omega, Nat.add_mul, Nat.one_mul]
              have h2 : k + 5 ≤ (k + 9) * K ^ E := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hKE1)
              omega
            have h2 : (B_loss_pow k - k - 10) * K ^ E + (k + 10) * K ^ E = B_loss_pow k * K ^ E := by
              rw [← Nat.add_mul, show B_loss_pow k - k - 10 + (k + 10) = B_loss_pow k by dsimp only [B_loss_pow]; omega]
            omega
          have hmul : 2 ^ (D - B_loss_pow k * K ^ E) * Den_L ≤ M ^ k := by
            calc 2 ^ (D - B_loss_pow k * K ^ E) * Den_L
                ≤ 2 ^ (D - B_loss_pow k * K ^ E) * 2 ^ ((B_loss_pow k - k - 10) * K ^ E) := Nat.mul_le_mul_left _ hDen_le
              _ = 2 ^ ((D - B_loss_pow k * K ^ E) + (B_loss_pow k - k - 10) * K ^ E) := (Nat.pow_add ..).symm
              _ ≤ 2 ^ (D - K - k - 5) := Nat.pow_le_pow_right (by omega) hsub_exp
              _ ≤ M ^ k := hMk_lo
          exact (Nat.le_div_iff_mul_le hDen_pos).mpr hmul
        have hL_ge2 : 2 ≤ L := by
          have h1 : 1 ≤ D - B_loss_pow k * K ^ E := by omega
          exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.le_trans (Nat.pow_le_pow_right (by omega) h1) hL_pow)
        have hlogL : D - B_loss_pow k * K ^ E ≤ Nat.log2 L := nat_le_log2_of_pow_le hL_pow
        -- Clear L-conditions for sarkozy_all_k_density_increment_step!
        have h100_L : 100 * q0 ^ k * Q * S ^ k * L ≤ (M + 1) ^ k := by
          have h1 : 100 * q0 ^ k * Q * S ^ k ≤ Den_L := by
            dsimp only [Den_L]
            have hK2 : 1 ≤ K * K := Nat.mul_pos (by omega) (by omega)
            have h2 : 100 * (q0 ^ k * Q * S ^ k) ≤ 6400 * (q0 ^ k * Q * S ^ k) * (K * K) := by
              calc 100 * (q0 ^ k * Q * S ^ k) ≤ 6400 * (q0 ^ k * Q * S ^ k) := Nat.mul_le_mul_right _ (by omega)
                _ ≤ 6400 * (q0 ^ k * Q * S ^ k) * (K * K) := Nat.le_mul_of_pos_right _ hK2
            grind
          calc 100 * q0 ^ k * Q * S ^ k * L ≤ Den_L * L := Nat.mul_le_mul_right L h1
            _ ≤ M ^ k := Nat.mul_div_le (M ^ k) Den_L
            _ ≤ (M + 1) ^ k := Nat.pow_le_pow_left (by omega) k
        have h64_L : 64 * q0 ^ k * L * N ≤ a * a := by
          have h1 : 64 * q0 ^ k * (K * K) ≤ Den_L := by
            dsimp only [Den_L]
            have hQS : 1 ≤ Q * S ^ k := Nat.mul_pos hQ_pos (Nat.one_le_pow k S hS_pos)
            calc 64 * q0 ^ k * (K * K) ≤ 6400 * q0 ^ k * (K * K) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
              _ ≤ 6400 * q0 ^ k * (K * K) * (Q * S ^ k) := Nat.le_mul_of_pos_right _ hQS
              _ = 6400 * q0 ^ k * Q * S ^ k * (K * K) := by grind
          have h2 : 64 * q0 ^ k * (K * K) * L ≤ M ^ k :=
            Nat.le_trans (Nat.mul_le_mul_right L h1) (Nat.mul_div_le (M ^ k) Den_L)
          have h3 : 64 * q0 ^ k * (K * K) * L ≤ a := Nat.le_trans h2 (by omega)
          -- Multiply by N ≤ K * a: 64 * q0^k * L * N * K^2 ≤ a * N ≤ K * a^2 ≤ K^2 * a^2, cancel K^2!
          have h4 : (64 * q0 ^ k * L * N) * (K * K) ≤ (a * a) * (K * K) := by
            calc (64 * q0 ^ k * L * N) * (K * K)
                = (64 * q0 ^ k * (K * K) * L) * N := by grind
              _ ≤ a * N := Nat.mul_le_mul_right N h3
              _ ≤ a * (K * a) := Nat.mul_le_mul_left a (Nat.le_of_lt hN_lt_Ka)
              _ = (a * a) * K := by grind
              _ ≤ (a * a) * (K * K) := Nat.mul_le_mul_left (a * a) (Nat.le_mul_of_pos_right K (by omega))
          exact Nat.le_of_mul_le_mul_right h4 (Nat.mul_pos (by omega) (by omega))
        have hN32 : 32 ≤ N := by
          have : 2 ^ 5 ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        -- Fire sarkozy_all_k_density_increment_step!
        rcases sarkozy_all_k_density_increment_step hk hN32 hfree ha_pos hM_ge16 hMk_a h16N_aM
          hB_den_bd hReg1 (Nat.le_refl S) (Nat.le_refl Q) hS_M hT_M
          hq0_pos (fun q h1 h2 => dvd_lcmRange h1 h2) hL_ge2 h100_L h64_L with ⟨x0, hx0_bd, hinc⟩
        have hL_lt_N : L < N := by
          have hq1 : 1 ≤ q0 ^ k := Nat.one_le_pow k q0 hq0_pos
          have h2 : L ≤ q0 ^ k * L := Nat.le_mul_of_pos_left L hq1
          have h3 : q0 ^ k * L < N := by
            have h4 : 64 * (q0 ^ k * L) * N ≤ N * N :=
              Nat.le_trans (by grind : 64 * (q0 ^ k * L) * N ≤ 64 * q0 ^ k * L * N)
                (Nat.le_trans h64_L (Nat.mul_le_mul ha_le_N ha_le_N))
            have h5 : 64 * (q0 ^ k * L) ≤ N := Nat.le_of_mul_le_mul_right h4 (by omega)
            omega
          omega
        have hfree' : IsPowerDiffFree k (fun j => A (x0 + q0 ^ k * j)) L :=
          hfree.shift_scale_pow hq0_pos hx0_bd
        have hIH := ih L hL_lt_N hL_ge2 (fun j => A (x0 + q0 ^ k * j)) hfree'
        have hC_ge : 17 * 2 ^ E * B_loss_pow k ≤ C := by
          dsimp only [C, C_FS_pow]
          have h1 : 17 * 2 ^ E ≤ 64 * 2 ^ E := Nat.mul_le_mul_right _ (by omega)
          have h2 : B_loss_pow k ≤ B_loss_pow k + B_M_req_pow k := by omega
          exact Nat.mul_le_mul h1 h2
        exact nat_case2_contradiction_pow (by omega) hgt hKa_le_2N hC_ge (by omega) hinc hlogL hIH

/-- **ALL-DEGREE `k ≥ 2` DENSITY-ZERO COROLLARY (`furstenberg_sarkozy_all_k_density_zero`)**:
    For EVERY degree `k ≥ 2` and EVERY reciprocal density threshold `ε_den ≥ 1`, there exists
    `N0 ≥ 2` such that every `k`-th-power-difference-free subset `A ⊆ [0, N)` (`N ≥ N0`)
    has `countSet A N * ε_den ≤ N`! -/
theorem furstenberg_sarkozy_all_k_density_zero (k : Nat) (hk : 2 ≤ k) (ε_den : Nat) (_hε : 1 ≤ ε_den) :
    ∃ N0 : Nat, 2 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N → ∀ A : Nat → Bool,
      IsPowerDiffFree k A N → countSet A N * ε_den ≤ N := by
  let E := E_FS_pow k
  let D0 := C_FS_pow k * ε_den ^ E + 1
  refine ⟨2 ^ D0, ?_, ?_⟩
  · have hD0 : 1 ≤ D0 := by dsimp only [D0]; omega
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hD0)
  · intro N hN A hfree
    have hD_ge : D0 ≤ Nat.log2 N := nat_le_log2_of_pow_le hN
    have hN2 : 2 ≤ N := by
      have : 2 ≤ 2 ^ D0 := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by dsimp only [D0]; omega))
      omega
    have hq := furstenberg_sarkozy_all_k_quantitative_Z k hk N hN2 A hfree
    have hE1 : 1 ≤ E := by have := E_FS_pow_ge16 hk; omega
    apply nat_le_of_pow_le hE1
    rw [Nat.mul_pow]
    have h1 : (countSet A N) ^ E * (C_FS_pow k * ε_den ^ E) ≤ C_FS_pow k * N ^ E := by
      have h2 : C_FS_pow k * ε_den ^ E ≤ Nat.log2 N := by dsimp only [D0] at hD_ge; omega
      exact Nat.le_trans (Nat.mul_le_mul_left _ h2) hq
    have h2 : C_FS_pow k * ((countSet A N) ^ E * ε_den ^ E) ≤ C_FS_pow k * N ^ E := by grind
    exact Nat.le_of_mul_le_mul_left h2 (C_FS_pow_pos k)

/-- **CUBIC (`k = 3`) FURSTENBERG–SÁRKÖZY OVER `ℤ` (`furstenberg_sarkozy_cubic_Z`)**:
    Every cube-difference-free subset `A ⊆ [0, N)` (`x + d³ ≠ y`) satisfies
    `|A|^32 * log₂ N ≤ C_FS_pow 3 * N^32` (`|A| ≪ N / (log₂ N)^{1/32}`)! -/
theorem furstenberg_sarkozy_cubic_Z (N : Nat) (hN : 2 ≤ N)
    (A : Nat → Bool) (hfree : IsPowerDiffFree 3 A N) :
    (countSet A N) ^ 32 * Nat.log2 N ≤ C_FS_pow 3 * N ^ 32 :=
  furstenberg_sarkozy_all_k_quantitative_Z 3 (by decide) N hN A hfree

/-- **QUARTIC (`k = 4`) FURSTENBERG–SÁRKÖZY OVER `ℤ` (`furstenberg_sarkozy_quartic_Z`)**:
    Every fourth-power-difference-free subset `A ⊆ [0, N)` (`x + d⁴ ≠ y`) satisfies
    `|A|^64 * log₂ N ≤ C_FS_pow 4 * N^64` (`|A| ≪ N / (log₂ N)^{1/64}`)! -/
theorem furstenberg_sarkozy_quartic_Z (N : Nat) (hN : 2 ≤ N)
    (A : Nat → Bool) (hfree : IsPowerDiffFree 4 A N) :
    (countSet A N) ^ 64 * Nat.log2 N ≤ C_FS_pow 4 * N ^ 64 :=
  furstenberg_sarkozy_all_k_quantitative_Z 4 (by decide) N hN A hfree

end Wave8Apex.AllPowerSarkozyCrown
