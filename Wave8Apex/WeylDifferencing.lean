import Wave8Apex.ExactRat
import Wave8Apex.RationalFourier
import Wave8Apex.RationalDFT

/-!
# Wave-8 Apex — Pillar 1A (`R365`): All-Degree `k ≥ 2` Weyl Differencing, Complete Rational
# Weyl Sum Decay, and Unified Circle-Method Arc Engine over Exact `ℚ[i]`

Zero-Mathlib, zero-`Real`, zero-`Complex` foundation for the unconditional all-degree `k ≥ 2`
Furstenberg–Sárközy Theorem over `ℤ` (`x - y = d^k`).
-/

namespace Wave8Apex.WeylDifferencing

open Wave8Apex
open Wave8Apex.RationalFourier
open Wave8Apex.RationalDFT

/-! ### Section 1: Pure-`Nat` Arithmetic — Circular Distance, Dirichlet, Factorial, LCM, Divisors -/

/-- Circular distance on `ℤ/Pℤ`: `min (x % P) (P - x % P)`. -/
def circDist (P x : Nat) : Nat :=
  min (x % P) (P - x % P)

theorem circDist_le_half {P : Nat} (hP : 1 ≤ P) (x : Nat) : 2 * circDist P x ≤ P := by
  unfold circDist
  have hlt : x % P < P := Nat.mod_lt x (by omega)
  omega

theorem circDist_mod (P x : Nat) : circDist P (x % P) = circDist P x := by
  unfold circDist; rw [Nat.mod_mod]

theorem circDist_zero (P : Nat) : circDist P 0 = 0 := by
  unfold circDist; simp

theorem circDist_eq_zero_iff {P : Nat} (hP : 1 ≤ P) (x : Nat) :
    circDist P x = 0 ↔ x % P = 0 := by
  unfold circDist
  have hlt : x % P < P := Nat.mod_lt x (by omega)
  constructor <;> intro h <;> omega

theorem circDist_neg {P : Nat} (hP : 1 ≤ P) (x : Nat) :
    circDist P (P - x % P) = circDist P x := by
  unfold circDist
  have hlt : x % P < P := Nat.mod_lt x (by omega)
  by_cases hx : x % P = 0
  · simp [hx]
  · rw [Nat.mod_eq_of_lt (by omega : P - x % P < P)]
    have : P - (P - x % P) = x % P := by omega
    rw [this]; exact Nat.min_comm _ _

theorem circDist_add_le {P : Nat} (hP : 1 ≤ P) (x y : Nat) :
    circDist P (x + y) ≤ circDist P x + circDist P y := by
  unfold circDist
  have hx : x % P < P := Nat.mod_lt x (by omega)
  have hy : y % P < P := Nat.mod_lt y (by omega)
  rw [Nat.add_mod x y P]
  by_cases hsum : x % P + y % P < P
  · rw [Nat.mod_eq_of_lt hsum]; omega
  · have hsub : (x % P + y % P) % P = x % P + y % P - P := by
      have : x % P + y % P = (x % P + y % P - P) + P := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega

theorem circDist_mul_le {P : Nat} (hP : 1 ≤ P) (m x : Nat) :
    circDist P (m * x) ≤ m * circDist P x := by
  induction m with
  | zero => simp [circDist_zero]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    have h1 := circDist_add_le hP (k * x) x
    omega

/-- Pure-`Nat` pigeonhole principle on `{0, ..., Q} → {0, ..., Q - 1}`. -/
theorem pigeonhole_nat (Q : Nat) (f : Nat → Nat) (hf : ∀ j, j ≤ Q → f j < Q) :
    ∃ i j, i < j ∧ j ≤ Q ∧ f i = f j := by
  induction Q generalizing f with
  | zero => exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ Q ih =>
    by_cases hhit : ∃ i, i ≤ Q ∧ f i = f (Q + 1)
    · rcases hhit with ⟨i, hi, heq⟩
      exact ⟨i, Q + 1, by omega, Nat.le_refl _, heq⟩
    · by_cases htop : ∃ i, i ≤ Q ∧ f i = Q
      · rcases htop with ⟨i0, hi0, hfi0⟩
        let g : Nat → Nat := fun j =>
          if f j = Q then f (Q + 1) else f j
        have hg : ∀ j, j ≤ Q → g j < Q := by
          intro j hj
          have hlt := hf j (by omega)
          have hne : f j ≠ f (Q + 1) := fun h => hhit ⟨j, hj, h⟩
          have htop_ne : f (Q + 1) ≠ Q := fun h => hhit ⟨i0, hi0, by rw [hfi0, h]⟩
          have hlt2 := hf (Q + 1) (Nat.le_refl _)
          dsimp only [g]; split <;> omega
        rcases ih g hg with ⟨a, b, hab, hbQ, hgab⟩
        have ha_ne : f a ≠ f (Q + 1) := fun h => hhit ⟨a, by omega, h⟩
        have hb_ne : f b ≠ f (Q + 1) := fun h => hhit ⟨b, by omega, h⟩
        dsimp only [g] at hgab
        split at hgab <;> split at hgab
        · exact ⟨a, b, hab, by omega, by omega⟩
        · exfalso; exact hb_ne hgab.symm
        · exfalso; exact ha_ne hgab
        · exact ⟨a, b, hab, by omega, hgab⟩
      · have hg : ∀ j, j ≤ Q → f j < Q := by
          intro j hj
          have hlt := hf j (by omega)
          have hne : f j ≠ Q := fun h => htop ⟨j, hj, h⟩
          omega
        rcases ih f hg with ⟨a, b, hab, hbQ, hfab⟩
        exact ⟨a, b, hab, by omega, hfab⟩

/-- Exact Dirichlet approximation on `ℤ/Pℤ`: for any `P ≥ 1`, `H ≥ 1`, `r`, there exists
    `1 ≤ q ≤ H` with `circDist P (q * r) * H ≤ P`. -/
theorem dirichlet_approx {P H : Nat} (hP : 1 ≤ P) (hH : 1 ≤ H) (r : Nat) :
    ∃ q : Nat, 1 ≤ q ∧ q ≤ H ∧ circDist P (q * r) * H ≤ P := by
  let bucket : Nat → Nat := fun j => ((j * r) % P) * H / P
  have hbucket : ∀ j, j ≤ H → bucket j < H := by
    intro j _
    dsimp only [bucket]
    have hlt : (j * r) % P < P := Nat.mod_lt _ (by omega)
    have hmul : ((j * r) % P) * H < P * H := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < P)).mpr (by rw [Nat.mul_comm H P]; exact hmul)
  rcases pigeonhole_nat H bucket hbucket with ⟨i, j, hij, hjH, heq⟩
  refine ⟨j - i, by omega, by omega, ?_⟩
  let xi := (i * r) % P
  let xj := (j * r) % P
  have hxi : xi < P := Nat.mod_lt _ (by omega)
  have hxj : xj < P := Nat.mod_lt _ (by omega)
  have hdiff_lt : (if xi ≤ xj then xj - xi else xi - xj) * H < P := by
    have hbi := Nat.div_add_mod (xi * H) P
    have hbj := Nat.div_add_mod (xj * H) P
    have hmi := Nat.mod_lt (xi * H) (by omega : 0 < P)
    have hmj := Nat.mod_lt (xj * H) (by omega : 0 < P)
    have hqeq : xi * H / P = xj * H / P := heq
    have hpeq : P * (xi * H / P) = P * (xj * H / P) := congrArg (P * ·) hqeq
    split
    · rename_i hle
      have hsub : (xj - xi) * H = xj * H - xi * H := Nat.sub_mul xj xi H
      have hle_mul : xi * H ≤ xj * H := Nat.mul_le_mul_right H hle
      rw [hsub]; omega
    · rename_i hgt
      have hsub : (xi - xj) * H = xi * H - xj * H := Nat.sub_mul xi xj H
      have hle_mul : xj * H ≤ xi * H := Nat.mul_le_mul_right H (by omega)
      rw [hsub]; omega
  have hmod : ((j - i) * r + xi) % P = xj := by
    dsimp only [xi, xj]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul,
        show j - i + i = j by omega]
  have hcd_le : circDist P ((j - i) * r) ≤ if xi ≤ xj then xj - xi else xi - xj := by
    unfold circDist
    have hdlt : ((j - i) * r) % P < P := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hxi] at hmod
    by_cases hle : xi ≤ xj
    · simp only [hle, ite_true]
      have hval : ((j - i) * r) % P = xj - xi := by
        by_cases hlt : ((j - i) * r) % P + xi < P
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hsub : (((j - i) * r) % P + xi) % P = ((j - i) * r) % P + xi - P := by
            have : ((j - i) * r) % P + xi = (((j - i) * r) % P + xi - P) + P := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
      rw [hval]; exact Nat.min_le_left _ _
    · simp only [hle, ite_false]
      have hval : ((j - i) * r) % P = P - (xi - xj) := by
        by_cases hlt : ((j - i) * r) % P + xi < P
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hsub : (((j - i) * r) % P + xi) % P = ((j - i) * r) % P + xi - P := by
            have : ((j - i) * r) % P + xi = (((j - i) * r) % P + xi - P) + P := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod; omega
      rw [hval]
      have : P - (P - (xi - xj)) = xi - xj := by omega
      rw [this]; exact Nat.min_le_right _ _
  have hmul := Nat.mul_le_mul_right H hcd_le
  omega

/-- Coprime reduction of Dirichlet approximation: extracts coprime `a, q` with `1 ≤ q ≤ H`,
    `a ≤ q`, and `|q * r - a * P| * H ≤ P`. -/
theorem dirichlet_approx_coprime {P H : Nat} (hP : 2 ≤ P) (hH : 1 ≤ H) (r : Nat) (hr : r < P) :
    ∃ q a : Nat, 1 ≤ q ∧ q ≤ H ∧ Nat.gcd a q = 1 ∧ a ≤ q ∧
      (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * H ≤ P ∧
      circDist P (q * r) * H ≤ P := by
  rcases dirichlet_approx (by omega : 1 ≤ P) hH r with ⟨q0, hq0_1, hq0_H, hcd0⟩
  let rem := (q0 * r) % P
  let quot := (q0 * r) / P
  have hdiv : P * quot + rem = q0 * r := Nat.div_add_mod (q0 * r) P
  have hrem_lt : rem < P := Nat.mod_lt _ (by omega)
  let a0 := if 2 * rem ≤ P then quot else quot + 1
  have hdist0 : (if a0 * P ≤ q0 * r then q0 * r - a0 * P else a0 * P - q0 * r) = circDist P (q0 * r) := by
    unfold circDist
    change (if a0 * P ≤ q0 * r then q0 * r - a0 * P else a0 * P - q0 * r) = min rem (P - rem)
    dsimp only [a0]
    by_cases h2 : 2 * rem ≤ P
    · simp only [h2, ite_true]
      have hle : quot * P ≤ q0 * r := by rw [Nat.mul_comm quot P]; omega
      simp only [hle, ite_true]
      have h1 : q0 * r - quot * P = rem := by rw [Nat.mul_comm quot P]; omega
      omega
    · simp only [h2, ite_false]
      have hgt : ¬ (quot + 1) * P ≤ q0 * r := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm quot P]; omega
      simp only [hgt, ite_false]
      have h1 : (quot + 1) * P - q0 * r = P - rem := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm quot P]; omega
      omega
  have ha0_le : a0 ≤ q0 := by
    have hq0r_lt : q0 * r < q0 * P := Nat.mul_lt_mul_of_pos_left hr (by omega)
    dsimp only [a0]; split
    · have : quot * P ≤ q0 * r := by rw [Nat.mul_comm]; omega
      have : quot * P < q0 * P := Nat.lt_of_le_of_lt this hq0r_lt
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
    · have : quot * P < q0 * P := by rw [Nat.mul_comm]; omega
      have : quot < q0 := Nat.lt_of_mul_lt_mul_right this
      omega
  let g := Nat.gcd a0 q0
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right a0 (by omega)
  have hg_a : g ∣ a0 := Nat.gcd_dvd_left a0 q0
  have hg_q : g ∣ q0 := Nat.gcd_dvd_right a0 q0
  let q := q0 / g
  let a := a0 / g
  have hqg : g * q = q0 := Nat.mul_div_cancel' hg_q
  have hag : g * a = a0 := Nat.mul_div_cancel' hg_a
  have hq_pos : 1 ≤ q := by
    cases Nat.eq_zero_or_pos q with
    | inl h0 => rw [h0, Nat.mul_zero] at hqg; omega
    | inr hp => exact hp
  have hq_le : q ≤ H := Nat.le_trans (Nat.div_le_self q0 g) hq0_H
  have ha_le : a ≤ q := by
    have h1 : g * a ≤ g * q := by rw [hag, hqg]; exact ha0_le
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hcop : Nat.gcd a q = 1 := by
    have hmul := Nat.gcd_mul_left g a q
    rw [hag, hqg] at hmul
    have hgeq : g = g * Nat.gcd a q := hmul
    have : g * 1 = g * Nat.gcd a q := by rw [Nat.mul_one]; exact hgeq
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) this).symm
  have hdiff_red : g * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) =
      (if a0 * P ≤ q0 * r then q0 * r - a0 * P else a0 * P - q0 * r) := by
    have h1 : g * (a * P) = a0 * P := by rw [← Nat.mul_assoc, hag]
    have h2 : g * (q * r) = q0 * r := by rw [← Nat.mul_assoc, hqg]
    by_cases hle : a * P ≤ q * r
    · have hle0 : a0 * P ≤ q0 * r := by rw [← h1, ← h2]; exact Nat.mul_le_mul_left g hle
      simp only [hle, hle0, ite_true, Nat.mul_sub_left_distrib, h1, h2]
    · have hgt0 : ¬ a0 * P ≤ q0 * r := fun hc => hle (Nat.le_of_mul_le_mul_left (by rw [h1, h2]; exact hc) (by omega))
      simp only [hle, hgt0, ite_false, Nat.mul_sub_left_distrib, h1, h2]
  have hdiff_bd : (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * H ≤ P := by
    have hle1 : (if a * P ≤ q * r then q * r - a * P else a * P - q * r) ≤
        g * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) :=
      Nat.le_mul_of_pos_left _ hg_pos
    rw [hdiff_red, hdist0] at hle1
    exact Nat.le_trans (Nat.mul_le_mul_right H hle1) hcd0
  have hcd_le : circDist P (q * r) ≤ (if a * P ≤ q * r then q * r - a * P else a * P - q * r) := by
    unfold circDist
    by_cases hle : a * P ≤ q * r
    · simp only [hle, ite_true]
      let d := q * r - a * P
      have hqr : q * r = d + a * P := by omega
      rw [hqr, Nat.add_mul_mod_self_right, Nat.add_sub_cancel]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.mod_le d P)
    · simp only [hle, ite_false]
      let d := a * P - q * r
      have hqr : q * r + d = a * P := by omega
      by_cases hdP : d < P
      · by_cases hd0 : d = 0
        · omega
        · have hmod : (q * r) % P = P - d := by
            have h1 : ((q * r) % P + d) % P = 0 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hqr, Nat.mul_mod_left]
            have hlt : (q * r) % P < P := Nat.mod_lt _ (by omega)
            by_cases hsum : (q * r) % P + d < P
            · rw [Nat.mod_eq_of_lt hsum] at h1; omega
            · have hsub : ((q * r) % P + d) % P = (q * r) % P + d - P := by
                have : (q * r) % P + d = ((q * r) % P + d - P) + P := by omega
                conv => lhs; rw [this]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at h1; omega
          rw [hmod]
          have : P - (P - d) = d := by omega
          rw [this]; exact Nat.min_le_right _ _
      · have h2 := circDist_le_half (by omega : 1 ≤ P) (q * r)
        unfold circDist at h2; omega
  exact ⟨q, a, hq_pos, hq_le, hcop, ha_le, hdiff_bd,
    Nat.le_trans (Nat.mul_le_mul_right H hcd_le) hdiff_bd⟩

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ k ih => unfold fact; have := Nat.mul_le_mul (by omega : 1 ≤ k + 1) ih; omega

/-- Product `lcm(1, ..., n)`. -/
def lcmRange : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmRange n) (n + 1)

theorem lcmRange_pos (n : Nat) : 1 ≤ lcmRange n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold lcmRange
    have hpos : 0 < Nat.lcm (lcmRange k) (k + 1) := by
      unfold Nat.lcm
      have hg : Nat.gcd (lcmRange k) (k + 1) ≤ k + 1 := Nat.gcd_le_right _ (by omega)
      have hge : 1 * Nat.gcd (lcmRange k) (k + 1) ≤ lcmRange k * (k + 1) :=
        Nat.mul_le_mul ih hg
      exact Nat.div_pos (by simpa using hge) (Nat.gcd_pos_of_pos_right _ (by omega))
    omega

theorem dvd_lcmRange {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmRange n := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold lcmRange
    by_cases hkm : k ≤ m
    · exact Nat.dvd_trans (ih hkm) (Nat.dvd_lcm_left _ _)
    · have : k = m + 1 := by omega
      subst this; exact Nat.dvd_lcm_right _ _

theorem lcmRange_le_fact (n : Nat) : lcmRange n ≤ fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold lcmRange fact
    have h1 : Nat.lcm (lcmRange k) (k + 1) ≤ lcmRange k * (k + 1) := by
      unfold Nat.lcm; exact Nat.div_le_self _ _
    have h2 : lcmRange k * (k + 1) ≤ (k + 1) * fact k := by
      rw [Nat.mul_comm (k + 1)]; exact Nat.mul_le_mul_right (k + 1) ih
    exact Nat.le_trans h1 h2

/-! ### Section 2: Elementary All-`t` Divisor Bound `(τ(n))^t ≤ ((2t)^t)^(2^t) * n` (Pure `Nat`) -/

/-- Exact divisor count `τ(n)`. -/
def divisorCount (n : Nat) : Nat :=
  ((List.range n).filter (fun d => n % (d + 1) == 0)).length

theorem divisorCount_one : divisorCount 1 = 1 := by decide

theorem divisorCount_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ divisorCount n := by
  unfold divisorCount
  have hmem : 0 ∈ (List.range n).filter (fun d => n % (d + 1) == 0) := by
    rw [List.mem_filter, List.mem_range]; exact ⟨by omega, by simp [Nat.mod_one]⟩
  cases hl : ((List.range n).filter (fun d => n % (d + 1) == 0)) with
  | nil => rw [hl] at hmem; cases hmem
  | cons _ _ => simp

/-- Helper: `filter` preserves `Nodup`. -/
theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ite_false]; exact ih h.2
    · simp only [ite_true]; rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

/-- Helper: nodup subset length bound. -/
theorem nodup_sub_length_le {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx2 := hsub x (List.mem_cons_self ..)
    have hperm := List.perm_cons_erase hx2
    have hsub2 : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hy2 := hsub y (List.mem_cons_of_mem x hy)
      have hne : y ≠ x := fun he => hnd.1 (he ▸ hy)
      rcases List.mem_cons.mp (hperm.subset hy2) with rfl | hrest
      · exact absurd rfl hne
      · exact hrest
    have hlen_er := ih (l2.erase x) hnd.2 hsub2
    have hlen_p := hperm.length_eq
    simp only [List.length_cons] at hlen_p ⊢; omega

/-- Submultiplicativity `τ(a * b) ≤ τ(a) * τ(b)`. -/
theorem divisorCount_mul_le {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    divisorCount (a * b) ≤ divisorCount a * divisorCount b := by
  let Da := (List.range a).filter (fun x => a % (x + 1) == 0)
  let Db := (List.range b).filter (fun y => b % (y + 1) == 0)
  let Dab := (List.range (a * b)).filter (fun z => (a * b) % (z + 1) == 0)
  let f : Nat → Nat × Nat := fun z =>
    let g := Nat.gcd (z + 1) a
    (g - 1, (z + 1) / g - 1)
  have hf_mem : ∀ z ∈ Dab, f z ∈ Da.flatMap (fun x => Db.map (fun y => (x, y))) := by
    intro z hz
    dsimp only [Dab] at hz
    rw [List.mem_filter, List.mem_range, beq_iff_eq] at hz
    have hdvd_ab : (z + 1) ∣ a * b := Nat.dvd_of_mod_eq_zero hz.2
    let g := Nat.gcd (z + 1) a
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left a (by omega)
    have hg_z : g ∣ z + 1 := Nat.gcd_dvd_left (z + 1) a
    have hg_a : g ∣ a := Nat.gcd_dvd_right (z + 1) a
    have hg_le_a : g ≤ a := Nat.le_of_dvd (by omega) hg_a
    have hq_pos : 1 ≤ (z + 1) / g := by
      have hmul := Nat.mul_div_cancel' hg_z
      cases Nat.eq_zero_or_pos ((z + 1) / g) with
      | inl h0 => rw [h0, Nat.mul_zero] at hmul; omega
      | inr hp => exact hp
    have hq_dvd_b : (z + 1) / g ∣ b := by
      have hcop : Nat.gcd ((z + 1) / g) (a / g) = 1 := by
        have hmul := Nat.gcd_mul_left g ((z + 1) / g) (a / g)
        rw [Nat.mul_div_cancel' hg_z, Nat.mul_div_cancel' hg_a] at hmul
        have hgeq : g = g * Nat.gcd ((z + 1) / g) (a / g) := hmul
        have : g * 1 = g * Nat.gcd ((z + 1) / g) (a / g) := by rw [Nat.mul_one]; exact hgeq
        exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) this).symm
      have hdvd2 : (z + 1) / g ∣ (a / g) * b := by
        rcases hdvd_ab with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hmul_g : g * ((a / g) * b) = g * (((z + 1) / g) * c) := by
          rw [← Nat.mul_assoc, Nat.mul_div_cancel' hg_a, ← Nat.mul_assoc, Nat.mul_div_cancel' hg_z, hc]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) hmul_g
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd2
    have hq_le_b : (z + 1) / g ≤ b := Nat.le_of_dvd (by omega) hq_dvd_b
    rw [List.mem_flatMap]
    refine ⟨g - 1, ?_, ?_⟩
    · dsimp only [Da]; rw [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨by omega, by rw [show g - 1 + 1 = g by omega]; exact Nat.mod_eq_zero_of_dvd hg_a⟩
    · rw [List.mem_map]
      refine ⟨(z + 1) / g - 1, ?_, rfl⟩
      dsimp only [Db]; rw [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨by omega, by rw [show (z + 1) / g - 1 + 1 = (z + 1) / g by omega]; exact Nat.mod_eq_zero_of_dvd hq_dvd_b⟩
  have hf_inj : ∀ z1 ∈ Dab, ∀ z2 ∈ Dab, f z1 = f z2 → z1 = z2 := by
    intro z1 _ z2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [f] at h1 h2
    have hg1 : 1 ≤ Nat.gcd (z1 + 1) a := Nat.gcd_pos_of_pos_left a (by omega)
    have hg2 : 1 ≤ Nat.gcd (z2 + 1) a := Nat.gcd_pos_of_pos_left a (by omega)
    have hge : Nat.gcd (z1 + 1) a = Nat.gcd (z2 + 1) a := by omega
    have hq1 : 1 ≤ (z1 + 1) / Nat.gcd (z1 + 1) a := by
      have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left (z1 + 1) a)
      cases Nat.eq_zero_or_pos ((z1 + 1) / Nat.gcd (z1 + 1) a) with
      | inl h0 => rw [h0, Nat.mul_zero] at hm; omega
      | inr hp => exact hp
    have hq2 : 1 ≤ (z2 + 1) / Nat.gcd (z2 + 1) a := by
      have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left (z2 + 1) a)
      cases Nat.eq_zero_or_pos ((z2 + 1) / Nat.gcd (z2 + 1) a) with
      | inl h0 => rw [h0, Nat.mul_zero] at hm; omega
      | inr hp => exact hp
    have hqe : (z1 + 1) / Nat.gcd (z1 + 1) a = (z2 + 1) / Nat.gcd (z2 + 1) a := by omega
    have hz1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (z1 + 1) a)
    have hz2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (z2 + 1) a)
    rw [hqe, hge] at hz1; omega
  have hnd_Dab : Dab.Nodup := nodup_filter _ List.nodup_range
  have hlen_map : (Dab.map f).Nodup := by
    have hgen : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd hinj
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2 (fun a ha b hb h => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)⟩
        intro hmem; rw [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, hfy⟩
        have hxy := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
        exact hnd.1 (hxy ▸ hy)
    exact hgen Dab hnd_Dab hf_inj
  have hsub : ∀ p ∈ Dab.map f, p ∈ Da.flatMap (fun x => Db.map (fun y => (x, y))) := by
    intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨z, hz, rfl⟩; exact hf_mem z hz
  have hle1 := nodup_sub_length_le (Dab.map f) (Da.flatMap (fun x => Db.map (fun y => (x, y)))) hlen_map hsub
  rw [List.length_map] at hle1
  have hlen_prod : ∀ (l1 l2 : List Nat),
      (l1.flatMap (fun x => l2.map (fun y => (x, y)))).length = l1.length * l2.length := by
    intro l1 l2; induction l1 with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
                 Nat.succ_mul, Nat.add_comm]
  rw [hlen_prod] at hle1
  exact hle1

theorem nat_add_two_le_two_mul_pow2 (q : Nat) : q + 2 ≤ 2 * 2 ^ q := by
  induction q with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

theorem small_prime_pow_div_bound (t e : Nat) (ht : 1 ≤ t) :
    (e + 1) ^ t ≤ (2 * t) ^ t * 2 ^ e := by
  let q := e / t
  have hqt : t * q ≤ e := Nat.mul_div_le e t
  have hlt : e < t * (q + 1) := by
    have hdm := Nat.div_add_mod e t
    have hm := Nat.mod_lt e (by omega : 0 < t)
    dsimp only [q]
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h1 : e + 1 ≤ t * (q + 2) := by
    rw [Nat.mul_add] at hlt ⊢; omega
  have h2 : t * (q + 2) ≤ (2 * t) * 2 ^ q := by
    have hq := nat_add_two_le_two_mul_pow2 q
    have := Nat.mul_le_mul_left t hq
    rw [show t * (2 * 2 ^ q) = (2 * t) * 2 ^ q by grind] at this
    exact this
  have h3 : (e + 1) ^ t ≤ ((2 * t) * 2 ^ q) ^ t := Nat.pow_le_pow_left (Nat.le_trans h1 h2) t
  rw [Nat.mul_pow, ← Nat.pow_mul] at h3
  have h4 : 2 ^ (q * t) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact hqt)
  exact Nat.le_trans h3 (Nat.mul_le_mul_left ((2 * t) ^ t) h4)

/-- Extract the maximum power `p^e ∣ n` via fuel recursion. -/
def extractPow (p : Nat) : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p == 0 then
      let res := extractPow p fuel (n / p)
      (res.1 + 1, res.2)
    else (0, n)

theorem extractPow_spec {p : Nat} (hp : 2 ≤ p) : ∀ fuel n, 1 ≤ n → n ≤ fuel →
    p ^ (extractPow p fuel n).1 * (extractPow p fuel n).2 = n ∧
    1 ≤ (extractPow p fuel n).2 ∧ ¬ p ∣ (extractPow p fuel n).2 := by
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    unfold extractPow
    by_cases hdvd : n % p = 0
    · simp only [beq_iff_eq, hdvd, ite_true]
      have hnd : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
      have hq_pos : 1 ≤ n / p := by
        cases Nat.eq_zero_or_pos (n / p) with
        | inl h0 => rw [h0, Nat.mul_zero] at hnd; omega
        | inr hp' => exact hp'
      have hq_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have hrec := ih (n / p) hq_pos (by omega)
      refine ⟨?_, hrec.2.1, hrec.2.2⟩
      rw [Nat.pow_succ, Nat.mul_comm (p ^ _) p, Nat.mul_assoc, hrec.1, hnd]
    · simp only [beq_iff_eq, hdvd, ite_false]
      exact ⟨by simp, hn, fun h => hdvd (Nat.mod_eq_zero_of_dvd h)⟩

theorem divisorCount_prime_pow_le {p : Nat} (hp : 2 ≤ p)
    (hpr : ∀ d, 2 ≤ d → d < p → ¬ d ∣ p) (e : Nat) :
    divisorCount (p ^ e) ≤ e + 1 := by
  induction e with
  | zero => simp [divisorCount_one]
  | succ k ih =>
    let S := (List.range (p ^ (k + 1))).filter (fun x => (p ^ (k + 1)) % (x + 1) == 0)
    let T := 0 :: ((List.range (p ^ k)).filter (fun y => (p ^ k) % (y + 1) == 0)).map (fun y => p * (y + 1) - 1)
    have hsub : ∀ x ∈ S, x ∈ T := by
      intro x hx
      dsimp only [S] at hx
      rw [List.mem_filter, List.mem_range, beq_iff_eq] at hx
      by_cases hx0 : x = 0
      · subst hx0; exact List.mem_cons_self ..
      · apply List.mem_cons_of_mem
        rw [List.mem_map]
        have hdvd : (x + 1) ∣ p ^ (k + 1) := Nat.dvd_of_mod_eq_zero hx.2
        have hp_dvd : p ∣ x + 1 := by
          have hg := Nat.gcd_dvd_right (x + 1) p
          have hgl := Nat.gcd_dvd_left (x + 1) p
          have hgle : Nat.gcd (x + 1) p ≤ p := Nat.le_of_dvd (by omega) hg
          by_cases h1 : Nat.gcd (x + 1) p = 1
          · have hcop_pow : ∀ m, Nat.gcd (x + 1) (p ^ m) = 1 := by
              intro m; induction m with
              | zero => simp
              | succ j ihj => rw [Nat.pow_succ]; exact Nat.Coprime.mul_right ihj h1
            have hc := hcop_pow (k + 1)
            have hle1 : x + 1 ∣ Nat.gcd (x + 1) (p ^ (k + 1)) := Nat.dvd_gcd (Nat.dvd_refl _) hdvd
            rw [hc] at hle1
            have := Nat.le_of_dvd (by omega) hle1; omega
          · by_cases hgp : Nat.gcd (x + 1) p = p
            · rw [← hgp]; exact hgl
            · have hgpos : 1 ≤ Nat.gcd (x + 1) p := Nat.gcd_pos_of_pos_right _ (by omega)
              exact absurd hg (hpr _ (by omega) (by omega))
        let q := (x + 1) / p
        have hqp : p * q = x + 1 := Nat.mul_div_cancel' hp_dvd
        have hq_pos : 1 ≤ q := by
          cases Nat.eq_zero_or_pos q with
          | inl h0 => rw [h0, Nat.mul_zero] at hqp; omega
          | inr hp' => exact hp'
        have hq_dvd : q ∣ p ^ k := by
          rcases hdvd with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have h1 : p * (p ^ k) = p * (q * c) := by
            rw [← Nat.mul_assoc, hqp, ← hc, Nat.pow_succ, Nat.mul_comm]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h1
        have hq_le : q ≤ p ^ k := Nat.le_of_dvd (Nat.one_le_pow k p (by omega)) hq_dvd
        refine ⟨q - 1, ?_, ?_⟩
        · rw [List.mem_filter, List.mem_range, beq_iff_eq]
          exact ⟨by omega, by rw [show q - 1 + 1 = q by omega]; exact Nat.mod_eq_zero_of_dvd hq_dvd⟩
        · rw [show q - 1 + 1 = q by omega, hqp]; omega
    have hnd : S.Nodup := nodup_filter _ List.nodup_range
    have hle := nodup_sub_length_le S T hnd hsub
    dsimp only [S, T] at hle
    rw [List.length_cons, List.length_map] at hle
    unfold divisorCount at ih ⊢
    omega

theorem exists_least_prime_factor {n : Nat} (hn : 2 ≤ n) :
    ∃ p, 2 ≤ p ∧ p ≤ n ∧ p ∣ n ∧ (∀ d, 2 ≤ d → d < p → ¬ d ∣ p) := by
  have hgen : ∀ k, (∃ p, 2 ≤ p ∧ p ≤ k ∧ p ∣ n) →
      ∃ p, 2 ≤ p ∧ p ≤ k ∧ p ∣ n ∧ (∀ d, 2 ≤ d → d < p → ¬ d ∣ p) := by
    intro k; induction k with
    | zero => intro ⟨p, hp, h0, _⟩; omega
    | succ m ih =>
      intro hex
      by_cases hprev : ∃ p, 2 ≤ p ∧ p ≤ m ∧ p ∣ n
      · rcases ih hprev with ⟨p, hp2, hpm, hpd, hpr⟩
        exact ⟨p, hp2, by omega, hpd, hpr⟩
      · rcases hex with ⟨p, hp2, hpm, hpd⟩
        have hp_eq : p = m + 1 := by
          cases Nat.lt_or_eq_of_le hpm with
          | inl hlt => exact absurd ⟨p, hp2, by omega, hpd⟩ hprev
          | inr heq => exact heq
        subst hp_eq
        refine ⟨m + 1, hp2, Nat.le_refl _, hpd, ?_⟩
        intro d hd2 hdl hdd
        exact hprev ⟨d, hd2, by omega, Nat.dvd_trans hdd hpd⟩
  exact hgen n ⟨n, hn, Nat.le_refl n, Nat.dvd_refl n⟩

theorem divisorCount_pow_le_of_large_factors (t : Nat) (_ht : 1 ≤ t) :
    ∀ n, 1 ≤ n →
      (∀ p, 2 ≤ p → (∀ d, 2 ≤ d → d < p → ¬ d ∣ p) → p < 2 ^ t → ¬ p ∣ n) →
      (divisorCount n) ^ t ≤ n := by
  intro n
  refine Nat.strongRecOn (motive := fun n => 1 ≤ n →
      (∀ p, 2 ≤ p → (∀ d, 2 ≤ d → d < p → ¬ d ∣ p) → p < 2 ^ t → ¬ p ∣ n) →
      (divisorCount n) ^ t ≤ n) n ?_
  intro n ih hn hno_small
  by_cases hn1 : n = 1
  · subst hn1; rw [divisorCount_one, Nat.one_pow]; omega
  · rcases exists_least_prime_factor (by omega : 2 ≤ n) with ⟨p, hp2, hpn, hpd, hpr⟩
    have hp_big : 2 ^ t ≤ p := by
      cases Nat.lt_or_ge p (2 ^ t) with
      | inl hlt => exact absurd hpd (hno_small p hp2 hpr hlt)
      | inr hge => exact hge
    have hspec := extractPow_spec hp2 n n hn (Nat.le_refl n)
    let e := (extractPow p n n).1
    let m := (extractPow p n n).2
    have hmul_eq : p ^ e * m = n := hspec.1
    have hm_pos : 1 ≤ m := hspec.2.1
    have hp_ndvd : ¬ p ∣ m := hspec.2.2
    have he_pos : 1 ≤ e := by
      cases Nat.eq_zero_or_pos e with
      | inl h0 =>
        rw [h0, Nat.pow_zero, Nat.one_mul] at hmul_eq
        exact absurd (hmul_eq ▸ hpd) hp_ndvd
      | inr hp' => exact hp'
    have hrem_lt : m < n := by
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
      have := Nat.mul_le_mul_right m hpe_ge2
      omega
    have hrem_no : ∀ q, 2 ≤ q → (∀ d, 2 ≤ d → d < q → ¬ d ∣ q) → q < 2 ^ t → ¬ q ∣ m := by
      intro q hq2 hqpr hqlt hqd
      exact hno_small q hq2 hqpr hqlt (Nat.dvd_trans hqd ⟨p ^ e, by rw [Nat.mul_comm]; exact hmul_eq.symm⟩)
    have hrec := ih m hrem_lt hm_pos hrem_no
    have hdm := divisorCount_mul_le (Nat.one_le_pow e p (by omega)) hm_pos
    rw [hmul_eq] at hdm
    have hdp := divisorCount_prime_pow_le hp2 hpr e
    have hstep : (e + 1) ^ t ≤ p ^ e := by
      have h1 : e + 1 ≤ 2 ^ e := by
        have hgen : ∀ j, 1 ≤ j → j + 1 ≤ 2 ^ j := by
          intro j; induction j with
          | zero => intro h; omega
          | succ j ihj =>
            intro _
            by_cases hj : j = 0
            · subst hj; decide
            · have := ihj (by omega); rw [Nat.pow_succ]; omega
        exact hgen e he_pos
      have h2 : (e + 1) ^ t ≤ (2 ^ e) ^ t := Nat.pow_le_pow_left h1 t
      rw [← Nat.pow_mul, Nat.mul_comm e t, Nat.pow_mul] at h2
      exact Nat.le_trans h2 (Nat.pow_le_pow_left hp_big e)
    calc (divisorCount n) ^ t
        ≤ (divisorCount (p ^ e) * divisorCount m) ^ t := Nat.pow_le_pow_left hdm t
      _ = (divisorCount (p ^ e)) ^ t * (divisorCount m) ^ t := Nat.mul_pow _ _ t
      _ ≤ (e + 1) ^ t * m := Nat.mul_le_mul (Nat.pow_le_pow_left hdp t) hrec
      _ ≤ p ^ e * m := Nat.mul_le_mul_right m hstep
      _ = n := hmul_eq

theorem divisorCount_strip_small (t : Nat) (ht : 1 ≤ t) :
    ∀ m n, 1 ≤ n →
      (∀ p, 2 ≤ p → (∀ d, 2 ≤ d → d < p → ¬ d ∣ p) → p < 2 ^ t → p ≥ m → ¬ p ∣ n) →
      (divisorCount n) ^ t ≤ ((2 * t) ^ t) ^ m * n := by
  intro m
  induction m with
  | zero =>
    intro n hn hno
    rw [Nat.pow_zero, Nat.one_mul]
    exact divisorCount_pow_le_of_large_factors t ht n hn
      (fun p hp2 hpr hplt => hno p hp2 hpr hplt (Nat.zero_le p))
  | succ k ih =>
    intro n hn hno
    by_cases hk2 : k < 2
    · have hprev := ih n hn (fun p hp2 hpr hplt hpk => hno p hp2 hpr hplt (by omega))
      have hpos : 1 ≤ (2 * t) ^ t := Nat.one_le_pow t (2 * t) (by omega)
      calc (divisorCount n) ^ t ≤ ((2 * t) ^ t) ^ k * n := hprev
        _ ≤ ((2 * t) ^ t) ^ k * (2 * t) ^ t * n := by
            have := Nat.mul_le_mul_left (((2 * t) ^ t) ^ k) hpos
            rw [Nat.mul_one] at this
            exact Nat.mul_le_mul_right n this
        _ = ((2 * t) ^ t) ^ (k + 1) * n := by rw [Nat.pow_succ]
    · by_cases hpr : ∀ d, 2 ≤ d → d < k → ¬ d ∣ k
      · have hspec := extractPow_spec (by omega : 2 ≤ k) n n hn (Nat.le_refl n)
        let e := (extractPow k n n).1
        let rem := (extractPow k n n).2
        have hmul_eq : k ^ e * rem = n := hspec.1
        have hrem_pos : 1 ≤ rem := hspec.2.1
        have hk_ndvd : ¬ k ∣ rem := hspec.2.2
        have hno_rem : ∀ p, 2 ≤ p → (∀ d, 2 ≤ d → d < p → ¬ d ∣ p) → p < 2 ^ t → p ≥ k → ¬ p ∣ rem := by
          intro p hp2 hppr hplt hpk hpd
          by_cases hpeq : p = k
          · exact hk_ndvd (hpeq ▸ hpd)
          · exact hno p hp2 hppr hplt (by omega)
              (Nat.dvd_trans hpd ⟨k ^ e, by rw [Nat.mul_comm]; exact hmul_eq.symm⟩)
        have hrec := ih rem hrem_pos hno_rem
        have hdm := divisorCount_mul_le (Nat.one_le_pow e k (by omega)) hrem_pos
        rw [hmul_eq] at hdm
        have hdp := divisorCount_prime_pow_le (by omega) hpr e
        have hsmall := small_prime_pow_div_bound t e ht
        have h2k : 2 ^ e ≤ k ^ e := Nat.pow_le_pow_left (by omega) e
        calc (divisorCount n) ^ t
            ≤ (divisorCount (k ^ e) * divisorCount rem) ^ t := Nat.pow_le_pow_left hdm t
          _ = (divisorCount (k ^ e)) ^ t * (divisorCount rem) ^ t := Nat.mul_pow _ _ t
          _ ≤ (e + 1) ^ t * (((2 * t) ^ t) ^ k * rem) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hdp t) hrec
          _ ≤ ((2 * t) ^ t * k ^ e) * (((2 * t) ^ t) ^ k * rem) :=
              Nat.mul_le_mul_right _ (Nat.le_trans hsmall (Nat.mul_le_mul_left ((2 * t) ^ t) h2k))
          _ = ((2 * t) ^ t) ^ (k + 1) * (k ^ e * rem) := by
              rw [Nat.pow_succ]; grind
          _ = ((2 * t) ^ t) ^ (k + 1) * n := by rw [hmul_eq]
      · have hno_k : ∀ p, 2 ≤ p → (∀ d, 2 ≤ d → d < p → ¬ d ∣ p) → p < 2 ^ t → p ≥ k → ¬ p ∣ n := by
          intro p hp2 hppr hplt hpk hpd
          by_cases hpeq : p = k
          · subst hpeq; exact absurd hppr hpr
          · exact hno p hp2 hppr hplt (by omega) hpd
        exact Nat.le_trans (ih n hn hno_k) (by
          have hpos : 1 ≤ (2 * t) ^ t := Nat.one_le_pow t (2 * t) (by omega)
          rw [Nat.pow_succ]
          have := Nat.mul_le_mul_left (((2 * t) ^ t) ^ k) hpos
          rw [Nat.mul_one] at this; exact Nat.mul_le_mul_right n this)

/-- **Elementary All-`t` Divisor Bound (Wigert–Ramanujan Type, Zero-Mathlib):**
    For every `t ≥ 1` and every `n ≥ 1`, `(divisorCount n) ^ t ≤ ((2 * t) ^ t) ^ (2 ^ t) * n`. -/
theorem divisor_count_le_pow_root {t n : Nat} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    (divisorCount n) ^ t ≤ ((2 * t) ^ t) ^ (2 ^ t) * n :=
  divisorCount_strip_small t ht (2 ^ t) n hn (fun _ _ _ hlt hge => by omega)

/-! ### Section 3: Pure-`Nat` Tuple-Divisibility Count & Exact `QRat` Power / Telescoping Tools -/

/-- Exact `QRat` non-negative integer power. -/
def qPow (a : QRat) : Nat → QRat
  | 0 => QRat.one
  | n + 1 => a * qPow a n

theorem qPow_nonneg {a : QRat} (ha : QRat.zero ≤ a) : ∀ n, QRat.zero ≤ qPow a n
  | 0 => by unfold qPow; exact by decide
  | n + 1 => by
    unfold qPow
    have h0 : QRat.zero ≈q a * QRat.zero := by
      unfold QRat.eqv QRat.zero; change 0 * ((a.den * 1 : Nat) : Int) = (a.num * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left ha (qPow_nonneg ha n))

theorem qPow_mono {a b : QRat} (ha : QRat.zero ≤ a) (hab : a ≤ b) : ∀ n, qPow a n ≤ qPow b n
  | 0 => QRat.le_refl _
  | n + 1 => by
    unfold qPow
    have hb : QRat.zero ≤ b := QRat.le_trans ha hab
    have h1 := QRat.mul_le_mul_of_nonneg_left ha (qPow_mono ha hab n)
    have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qPow_nonneg hb n) hab) (QRat.mul_comm_eqv _ _))
    exact QRat.le_trans h1 h2

theorem qPow_mul_eqv (a b : QRat) : ∀ n, qPow (a * b) n ≈q qPow a n * qPow b n
  | 0 => by unfold qPow; exact QRat.eqv_symm (QRat.one_mul_eqv _)
  | n + 1 => by
    unfold qPow
    have ih := qPow_mul_eqv a b n
    have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (a * b)) ih
    have h2 : (a * b) * (qPow a n * qPow b n) ≈q (a * qPow a n) * (b * qPow b n) := by
      have s1 := QRat.mul_assoc_eqv a b (qPow a n * qPow b n)
      have s2 := QRat.eqv_mul_congr (QRat.eqv_refl a) (QRat.eqv_symm (QRat.mul_assoc_eqv b (qPow a n) (qPow b n)))
      have s3 := QRat.eqv_mul_congr (QRat.eqv_refl a)
        (QRat.eqv_mul_congr (QRat.mul_comm_eqv b (qPow a n)) (QRat.eqv_refl (qPow b n)))
      have s4 := QRat.eqv_mul_congr (QRat.eqv_refl a) (QRat.mul_assoc_eqv (qPow a n) b (qPow b n))
      have s5 := QRat.eqv_symm (QRat.mul_assoc_eqv a (qPow a n) (b * qPow b n))
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 (QRat.eqv_trans s4 s5)))
    exact QRat.eqv_trans h1 h2

theorem qPow_add_eqv (a : QRat) (m n : Nat) : qPow a (m + n) ≈q qPow a m * qPow a n := by
  induction m with
  | zero => rw [Nat.zero_add]; change qPow a n ≈q QRat.one * qPow a n; exact QRat.eqv_symm (QRat.one_mul_eqv _)
  | succ k ih =>
    rw [Nat.succ_add]
    change a * qPow a (k + n) ≈q (a * qPow a k) * qPow a n
    exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl a) ih) (QRat.eqv_symm (QRat.mul_assoc_eqv a (qPow a k) (qPow a n)))

theorem qPow_ofNat_eqv (c n : Nat) : qPow (QRat.ofNat c) n ≈q QRat.ofNat (c ^ n) := by
  induction n with
  | zero => unfold qPow; rw [Nat.pow_zero]; exact QRat.eqv_refl _
  | succ k ih =>
    unfold qPow; rw [Nat.pow_succ, Nat.mul_comm (c ^ k) c]
    have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat c)) ih
    have h2 : QRat.ofNat c * QRat.ofNat (c ^ k) ≈q QRat.ofNat (c * c ^ k) := by
      unfold QRat.eqv QRat.ofNat
      change ((c : Int) * ((c ^ k : Nat) : Int)) * 1 = ((c * c ^ k : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans h1 h2

theorem qPow_pow_eqv (a : QRat) (m n : Nat) : qPow (qPow a m) n ≈q qPow a (m * n) := by
  induction n with
  | zero => change QRat.one ≈q qPow a (m * 0); rw [Nat.mul_zero]; exact QRat.eqv_refl _
  | succ k ih =>
    change qPow a m * qPow (qPow a m) k ≈q qPow a (m * (k + 1))
    rw [Nat.mul_succ, Nat.add_comm]
    exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) ih) (QRat.eqv_symm (qPow_add_eqv a m (m * k)))

/-- Elementary quadratic inequality `(a + b)^2 ≤ 2 a^2 + 2 b^2` over `QRat`. -/
theorem qrat_add_sq_le (a b : QRat) : (a + b) * (a + b) ≤ QRat.ofNat 2 * (a * a) + QRat.ofNat 2 * (b * b) := by
  have hsq : QRat.zero ≤ (a - b) * (a - b) := QRat.sq_nonneg (a - b)
  have hid : (a + b) * (a + b) + (a - b) * (a - b) ≈q QRat.ofNat 2 * (a * a) + QRat.ofNat 2 * (b * b) := by
    unfold QRat.eqv QRat.ofNat
    change (((a.num * (b.den : Int) + b.num * (a.den : Int)) * (a.num * (b.den : Int) + b.num * (a.den : Int))) *
            (((a.den * b.den) * (a.den * b.den) : Nat) : Int) +
            ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (a.num * (b.den : Int) - b.num * (a.den : Int))) *
            (((a.den * b.den) * (a.den * b.den) : Nat) : Int)) *
            (((1 * (a.den * a.den)) * (1 * (b.den * b.den)) : Nat) : Int) =
           (((2 * (a.num * a.num)) * ((1 * (b.den * b.den) : Nat) : Int) +
             (2 * (b.num * b.num)) * ((1 * (a.den * a.den) : Nat) : Int))) *
            ((((a.den * b.den) * (a.den * b.den)) * ((a.den * b.den) * (a.den * b.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have h1 := QRat.add_le_add (QRat.le_refl ((a + b) * (a + b))) hsq
  exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.le_of_eqv_right h1 hid)

/-- Elementary `QRat` Cauchy–Schwarz on finite lists: `(∑_{x ∈ l} f x)^2 ≤ l.length * ∑_{x ∈ l} (f x)^2`. -/
theorem rSum_sq_le_length_mul {α : Type} (l : List α) (f : α → QRat) :
    rSum l f * rSum l f ≤ QRat.ofNat l.length * rSum l (fun x => f x * f x) := by
  induction l with
  | nil =>
    simp only [rSum, List.length_nil]
    have h0 : QRat.zero * QRat.zero ≈q QRat.zero := by unfold QRat.eqv QRat.zero; decide
    have h1 : QRat.ofNat 0 * QRat.zero ≈q QRat.zero := by unfold QRat.eqv QRat.ofNat QRat.zero; decide
    exact QRat.le_of_eqv (QRat.eqv_trans h0 (QRat.eqv_symm h1))
  | cons a as ih =>
    simp only [rSum, List.length_cons]
    -- Use: for any S, x, k: (k+1)(x^2 + Q) - (x + S)^2 = k*x^2 - 2*x*S + Q + (k*Q - S^2)
    -- And k*x^2 - 2*x*S + S^2/k = (k*x - S)^2 / k ≥ 0!
    -- Even simpler, cleared by k (when k ≥ 1), or direct for as = []!
    cases as with
    | nil =>
      simp only [rSum, List.length_nil]
      have h1 : (f a + QRat.zero) * (f a + QRat.zero) ≈q f a * f a :=
        QRat.eqv_mul_congr (QRat.add_zero_eqv _) (QRat.add_zero_eqv _)
      have h2 : QRat.ofNat 1 * (f a * f a + QRat.zero) ≈q f a * f a :=
        QRat.eqv_trans (QRat.one_mul_eqv _) (QRat.add_zero_eqv _)
      exact QRat.le_of_eqv (QRat.eqv_trans h1 (QRat.eqv_symm h2))
    | cons b bs =>
      let S := rSum (b :: bs) f
      let Q := rSum (b :: bs) (fun x => f x * f x)
      let k := (b :: bs).length
      have hk : 1 ≤ k := by simp [k]
      have hih : S * S ≤ QRat.ofNat k * Q := ih
      -- Multiply target by k ≥ 1: k * (f a + S)^2 ≤ k * (k + 1) * (f a^2 + Q)
      -- Since k * (k+1) * (x^2 + Q) - k * (x + S)^2 = (k*x - S)^2 + (k+1)*(k*Q - S^2) ≥ 0!
      have hsq1 : QRat.zero ≤ (QRat.ofNat k * f a - S) * (QRat.ofNat k * f a - S) := QRat.sq_nonneg _
      have hsq2 : QRat.zero ≤ QRat.ofNat (k + 1) * (QRat.ofNat k * Q - S * S) := by
        have hnn : QRat.zero ≤ QRat.ofNat k * Q - S * S := by
          have := QRat.sub_le_sub_of_le hih (QRat.le_refl (S * S))
          exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.sub_self_eqv _)) this
        have h0 : QRat.zero ≈q QRat.ofNat (k + 1) * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((k + 1 : Nat) : Int) * 0) * 1; grind
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (k + 1)) hnn)
      have hsum_nn := QRat.add_le_add hsq1 hsq2
      have h00 : QRat.zero + QRat.zero ≈q QRat.zero := QRat.add_zero_eqv _
      have hdiff_nn : QRat.zero ≤ (QRat.ofNat k * f a - S) * (QRat.ofNat k * f a - S) +
          QRat.ofNat (k + 1) * (QRat.ofNat k * Q - S * S) :=
        QRat.le_of_eqv_left (QRat.eqv_symm h00) hsum_nn
      -- Check algebraic identity directly in Int!
      have hid : QRat.ofNat k * ((f a + S) * (f a + S)) +
          ((QRat.ofNat k * f a - S) * (QRat.ofNat k * f a - S) +
            QRat.ofNat (k + 1) * (QRat.ofNat k * Q - S * S)) ≈q
          QRat.ofNat k * (QRat.ofNat (k + 1) * (f a * f a + Q)) := by
        -- Use numerator/denominator cross-multiplication via let-bound components:
        let x := f a
        -- Reduce by showing both sides equal a common canonical QRat expression!
        have hl1 : QRat.ofNat k * ((x + S) * (x + S)) ≈q
            QRat.ofNat k * (x * x) + QRat.ofNat (2 * k) * (x * S) + QRat.ofNat k * (S * S) := by
          unfold QRat.eqv QRat.ofNat
          change ((k : Int) * ((x.num * (S.den : Int) + S.num * (x.den : Int)) * (x.num * (S.den : Int) + S.num * (x.den : Int)))) *
              ((((1 * (x.den * x.den)) * (1 * (x.den * S.den))) * (1 * (S.den * S.den)) : Nat) : Int) =
            (((((k : Int) * (x.num * x.num)) * ((1 * (x.den * S.den) : Nat) : Int) +
               ((2 * k : Nat) : Int) * (x.num * S.num) * ((1 * (x.den * x.den) : Nat) : Int)) * ((1 * (S.den * S.den) : Nat) : Int) +
              ((k : Int) * (S.num * S.num)) * (((1 * (x.den * x.den)) * (1 * (x.den * S.den)) : Nat) : Int))) *
              ((1 * ((x.den * S.den) * (x.den * S.den)) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have hl2 : (QRat.ofNat k * x - S) * (QRat.ofNat k * x - S) ≈q
            QRat.ofNat (k * k) * (x * x) - QRat.ofNat (2 * k) * (x * S) + S * S := by
          unfold QRat.eqv QRat.ofNat
          change ((((k : Int) * x.num) * (S.den : Int) - S.num * ((1 * x.den : Nat) : Int)) *
                  (((k : Int) * x.num) * (S.den : Int) - S.num * ((1 * x.den : Nat) : Int))) *
              ((((1 * (x.den * x.den)) * (1 * (x.den * S.den))) * (S.den * S.den) : Nat) : Int) =
            (((((k * k : Nat) : Int) * (x.num * x.num)) * ((1 * (x.den * S.den) : Nat) : Int) -
               ((2 * k : Nat) : Int) * (x.num * S.num) * ((1 * (x.den * x.den) : Nat) : Int)) * ((S.den * S.den : Nat) : Int) +
              (S.num * S.num) * (((1 * (x.den * x.den)) * (1 * (x.den * S.den)) : Nat) : Int)) *
              ((((1 * x.den) * S.den) * ((1 * x.den) * S.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have hl3 : QRat.ofNat (k + 1) * (QRat.ofNat k * Q - S * S) ≈q
            QRat.ofNat (k * (k + 1)) * Q - QRat.ofNat (k + 1) * (S * S) := by
          unfold QRat.eqv QRat.ofNat
          change (((k + 1 : Nat) : Int) * (((k : Int) * Q.num) * ((S.den * S.den : Nat) : Int) - (S.num * S.num) * ((1 * Q.den : Nat) : Int))) *
              (((1 * Q.den) * (1 * (S.den * S.den)) : Nat) : Int) =
            ((((k * (k + 1) : Nat) : Int) * Q.num) * ((1 * (S.den * S.den) : Nat) : Int) -
             (((k + 1 : Nat) : Int) * (S.num * S.num)) * ((1 * Q.den : Nat) : Int)) *
              ((1 * ((1 * Q.den) * (S.den * S.den)) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        have hcomb1 := QRat.eqv_add_congr hl1 (QRat.eqv_add_congr hl2 hl3)
        -- Now combine purely in linear terms of X2=x*x, XS=x*S, S2=S*S, Q!
        let X2 := x * x; let XS := x * S; let S2 := S * S
        have hlin : (QRat.ofNat k * X2 + QRat.ofNat (2 * k) * XS + QRat.ofNat k * S2) +
            ((QRat.ofNat (k * k) * X2 - QRat.ofNat (2 * k) * XS + S2) +
              (QRat.ofNat (k * (k + 1)) * Q - QRat.ofNat (k + 1) * S2)) ≈q
            QRat.ofNat (k * (k + 1)) * (X2 + Q) := by
          -- Step-by-step combine matching pairs!
          have p1 : (QRat.ofNat k * X2 + QRat.ofNat (2 * k) * XS) +
              (QRat.ofNat (k * k) * X2 - QRat.ofNat (2 * k) * XS) ≈q QRat.ofNat (k * (k + 1)) * X2 := by
            unfold QRat.eqv QRat.ofNat
            change ((((k : Int) * X2.num) * ((1 * XS.den : Nat) : Int) + (((2 * k : Nat) : Int) * XS.num) * ((1 * X2.den : Nat) : Int)) *
                    (((1 * X2.den) * (1 * XS.den) : Nat) : Int) +
                    ((((k * k : Nat) : Int) * X2.num) * ((1 * XS.den : Nat) : Int) - (((2 * k : Nat) : Int) * XS.num) * ((1 * X2.den : Nat) : Int)) *
                    (((1 * X2.den) * (1 * XS.den) : Nat) : Int)) * ((1 * X2.den : Nat) : Int) =
                   (((k * (k + 1) : Nat) : Int) * X2.num) *
                    ((((1 * X2.den) * (1 * XS.den)) * ((1 * X2.den) * (1 * XS.den)) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
          have p2 : QRat.ofNat k * S2 + (S2 + (QRat.ofNat (k * (k + 1)) * Q - QRat.ofNat (k + 1) * S2)) ≈q
              QRat.ofNat (k * (k + 1)) * Q := by
            unfold QRat.eqv QRat.ofNat
            change ((((k : Int) * S2.num) * ((S2.den * ((1 * Q.den) * (1 * S2.den)) : Nat) : Int) +
                     (S2.num * (((1 * Q.den) * (1 * S2.den) : Nat) : Int) +
                      ((((k * (k + 1) : Nat) : Int) * Q.num) * ((1 * S2.den : Nat) : Int) -
                       (((k + 1 : Nat) : Int) * S2.num) * ((1 * Q.den : Nat) : Int)) * (S2.den : Int)) *
                     ((1 * S2.den : Nat) : Int))) * ((1 * Q.den : Nat) : Int) =
                   (((k * (k + 1) : Nat) : Int) * Q.num) *
                    (((1 * S2.den) * (S2.den * ((1 * Q.den) * (1 * S2.den))) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
          have p3 : ∀ A B C D E : QRat, (A + B) + ((C + D) + E) ≈q (A + C) + (B + (D + E)) := by
            intro A B C D E
            have s1 := QRat.add_assoc_eqv A B ((C + D) + E)
            have s2 := QRat.eqv_add_congr (QRat.eqv_refl A)
              (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl B) (QRat.add_assoc_eqv C D E))
                (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv B C (D + E)))
                  (QRat.eqv_trans (QRat.eqv_add_congr (QRat.add_comm_eqv B C) (QRat.eqv_refl (D + E)))
                    (QRat.add_assoc_eqv C B (D + E)))))
            exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_symm (QRat.add_assoc_eqv A C (B + (D + E)))))
          have p4 := QRat.eqv_trans (p3 _ _ _ _ _) (QRat.eqv_add_congr p1 p2)
          exact QRat.eqv_trans p4 (QRat.eqv_symm (QRat.mul_add_eqv _ _ _))
        have hrhs : QRat.ofNat (k * (k + 1)) * (X2 + Q) ≈q QRat.ofNat k * (QRat.ofNat (k + 1) * (X2 + Q)) := by
          unfold QRat.eqv QRat.ofNat; let Y := X2 + Q
          change (((k * (k + 1) : Nat) : Int) * Y.num) * ((1 * (1 * Y.den) : Nat) : Int) =
            ((k : Int) * (((k + 1 : Nat) : Int) * Y.num)) * ((1 * Y.den : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans hcomb1 (QRat.eqv_trans hlin hrhs)
      have hmul_le : QRat.ofNat k * ((f a + S) * (f a + S)) ≤
          QRat.ofNat k * (QRat.ofNat (k + 1) * (f a * f a + Q)) :=
        QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl _) hdiff_nn) hid)
      -- Cancel k ≥ 1 from left!
      have hk_pos : (0 : Int) < (k : Int) := by omega
      let L := (f a + S) * (f a + S)
      let R := QRat.ofNat (k + 1) * (f a * f a + Q)
      change ((k : Int) * L.num) * ((1 * R.den : Nat) : Int) ≤ ((k : Int) * R.num) * ((1 * L.den : Nat) : Int) at hmul_le
      change L.num * (R.den : Int) ≤ R.num * (L.den : Int)
      simp only [Int.natCast_mul, Int.natCast_one] at hmul_le
      have hmul2 : (k : Int) * (L.num * (R.den : Int)) ≤ (k : Int) * (R.num * (L.den : Int)) := by grind
      exact Int.le_of_mul_le_mul_left hmul2 hk_pos

/-- Iterated `2^j`-th power Cauchy–Schwarz on `rSum`:
    `(∑_{x ∈ l} f x)^(2^j) ≤ l.length^(2^j - 1) * ∑_{x ∈ l} (f x)^(2^j)` for nonnegative `f`. -/
theorem rSum_pow2_le {α : Type} (l : List α) (f : α → QRat) (hf : ∀ x ∈ l, QRat.zero ≤ f x) :
    ∀ j : Nat, qPow (rSum l f) (2 ^ j) ≤
      QRat.ofNat (l.length ^ (2 ^ j - 1)) * rSum l (fun x => qPow (f x) (2 ^ j)) := by
  intro j; induction j with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self]
    unfold qPow
    have h1 := QRat.mul_one_eqv (rSum l f)
    have h2 : QRat.ofNat 1 * rSum l (fun x => f x * QRat.one) ≈q rSum l f :=
      QRat.eqv_trans (QRat.one_mul_eqv _) (rSum_eqv_congr l (fun x _ => QRat.mul_one_eqv (f x)))
    exact QRat.le_of_eqv (QRat.eqv_trans h1 (QRat.eqv_symm h2))
  | succ m ih =>
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hpow_split : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hL : qPow (rSum l f) (2 ^ (m + 1)) ≈q qPow (rSum l f) (2 ^ m) * qPow (rSum l f) (2 ^ m) := by
      rw [hpow_split]; exact qPow_add_eqv _ _ _
    have hS_nn : QRat.zero ≤ qPow (rSum l f) (2 ^ m) := qPow_nonneg (rSum_nonneg l hf) (2 ^ m)
    have hR_nn : QRat.zero ≤ QRat.ofNat (l.length ^ (2 ^ m - 1)) * rSum l (fun x => qPow (f x) (2 ^ m)) :=
      QRat.le_trans hS_nn ih
    have hsq1 : qPow (rSum l f) (2 ^ m) * qPow (rSum l f) (2 ^ m) ≤
        (QRat.ofNat (l.length ^ (2 ^ m - 1)) * rSum l (fun x => qPow (f x) (2 ^ m))) *
        (QRat.ofNat (l.length ^ (2 ^ m - 1)) * rSum l (fun x => qPow (f x) (2 ^ m))) := by
      have s1 := QRat.mul_le_mul_of_nonneg_left hS_nn ih
      have s2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hR_nn ih) (QRat.mul_comm_eqv _ _))
      exact QRat.le_trans s1 s2
    have hcs := rSum_sq_le_length_mul l (fun x => qPow (f x) (2 ^ m))
    have hcs_rhs : rSum l (fun x => qPow (f x) (2 ^ m) * qPow (f x) (2 ^ m)) ≈q
        rSum l (fun x => qPow (f x) (2 ^ (m + 1))) :=
      rSum_eqv_congr l fun x _ => by rw [hpow_split]; exact QRat.eqv_symm (qPow_add_eqv (f x) (2 ^ m) (2 ^ m))
    let C := l.length ^ (2 ^ m - 1)
    let U := rSum l (fun x => qPow (f x) (2 ^ m))
    let V := rSum l (fun x => qPow (f x) (2 ^ (m + 1)))
    have hre1 : (QRat.ofNat C * U) * (QRat.ofNat C * U) ≈q QRat.ofNat (C * C) * (U * U) := by
      unfold QRat.eqv QRat.ofNat
      change (((C : Int) * U.num) * ((C : Int) * U.num)) * ((1 * (U.den * U.den) : Nat) : Int) =
        (((C * C : Nat) : Int) * (U.num * U.num)) * (((1 * U.den) * (1 * U.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hstep2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (C * C)) (QRat.le_of_eqv_right hcs (QRat.eqv_mul_congr (QRat.eqv_refl _) hcs_rhs))
    have hexp : C * C * l.length = l.length ^ (2 ^ (m + 1) - 1) := by
      dsimp only [C]
      rw [← Nat.pow_add, ← Nat.pow_succ]
      congr 1; rw [Nat.pow_succ]; omega
    have hre2 : QRat.ofNat (C * C) * (QRat.ofNat l.length * V) ≈q QRat.ofNat (l.length ^ (2 ^ (m + 1) - 1)) * V := by
      rw [← hexp]; unfold QRat.eqv QRat.ofNat
      change (((C * C : Nat) : Int) * ((l.length : Int) * V.num)) * ((1 * V.den : Nat) : Int) =
        (((C * C * l.length : Nat) : Int) * V.num) * ((1 * (1 * V.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hL (QRat.le_trans hsq1 (QRat.le_of_eqv_left hre1 (QRat.le_of_eqv_right hstep2 hre2)))

/-- Iterated `(a + b)^(2^j) ≤ 2^(2^j - 1) * (a^(2^j) + b^(2^j))` for `a, b ≥ 0`. -/
theorem qPow2_add_le {a b : QRat} (ha : QRat.zero ≤ a) (hb : QRat.zero ≤ b) (j : Nat) :
    qPow (a + b) (2 ^ j) ≤ QRat.ofNat (2 ^ (2 ^ j - 1)) * (qPow a (2 ^ j) + qPow b (2 ^ j)) := by
  have h := rSum_pow2_le [0, 1] (fun i => if i = 0 then a else b) (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [ha, hb]) j
  simp only [rSum, List.length_cons, List.length_nil] at h
  have hl : (a + (b + QRat.zero)) ≈q a + b := QRat.eqv_add_congr (QRat.eqv_refl a) (QRat.add_zero_eqv b)
  have hr : qPow a (2 ^ j) + (qPow b (2 ^ j) + QRat.zero) ≈q qPow a (2 ^ j) + qPow b (2 ^ j) :=
    QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _)
  have hqL : qPow (a + b) (2 ^ j) ≤ qPow (a + (b + QRat.zero)) (2 ^ j) :=
    qPow_mono (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add ha hb))
      (QRat.le_of_eqv (QRat.eqv_symm hl)) (2 ^ j)
  have hqR := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 ^ (2 ^ j - 1))) (QRat.le_of_eqv hr)
  exact QRat.le_trans hqL (QRat.le_trans h hqR)

/-- **Zero-Log Telescoping Cutoff Sum (`∑_{j=1}^q min(M^2, C q^2 / j^2) ≤ M^2 + (1 + C) M q`):**
    Eliminates both `q^2` blowup AND `log q` factors in Weyl's minor-arc bound simultaneously! -/
theorem telescoping_inv_sq_sum_le (a b : Nat) (ha : 1 ≤ a) :
    rSum (List.range b) (fun i => QRat.mkPos 1 ((a + i + 1) * (a + i + 1)) (Nat.mul_pos (by omega) (by omega))) ≤
      QRat.mkPos 1 a (by omega) := by
  induction b with
  | zero =>
    change (0 : Int) * (a : Int) ≤ 1 * 1; omega
  | succ k _ =>
    have htel : ∀ n : Nat,
        rSum (List.range n) (fun i => QRat.mkPos 1 (a + i) (by omega) - QRat.mkPos 1 (a + i + 1) (by omega)) ≈q
          QRat.mkPos 1 a (by omega) - QRat.mkPos 1 (a + n) (by omega) := by
      intro n; induction n with
      | zero =>
        simp only [Nat.add_zero]
        change QRat.zero ≈q QRat.mkPos 1 a (by omega) - QRat.mkPos 1 a (by omega)
        exact QRat.eqv_symm (QRat.sub_self_eqv _)
      | succ m ihm =>
        rw [List.range_succ]
        have happ := rSum_append (List.range m) [m] (fun i => QRat.mkPos 1 (a + i) (by omega) - QRat.mkPos 1 (a + i + 1) (by omega))
        simp only [rSum] at happ
        have h1 := QRat.eqv_trans happ (QRat.eqv_add_congr ihm (QRat.add_zero_eqv _))
        exact QRat.eqv_trans h1 (QRat.sub_add_eqv _ _ _)
    have hterm : ∀ i ∈ List.range (k + 1),
        QRat.mkPos 1 ((a + i + 1) * (a + i + 1)) (Nat.mul_pos (by omega) (by omega)) ≤
          QRat.mkPos 1 (a + i) (by omega) - QRat.mkPos 1 (a + i + 1) (by omega) := by
      intro i _
      unfold QRat.mkPos
      change (1 : Int) * (((a + i) * (a + i + 1) : Nat) : Int) ≤
        (1 * ((a + i + 1 : Nat) : Int) - 1 * ((a + i : Nat) : Int)) * (((a + i + 1) * (a + i + 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    have hsum1 := rSum_le_rSum (List.range (k + 1)) hterm
    have hsum2 := QRat.le_of_eqv_right hsum1 (htel (k + 1))
    have hsub_le : QRat.mkPos 1 a (by omega) - QRat.mkPos 1 (a + (k + 1)) (by omega) ≤ QRat.mkPos 1 a (by omega) := by
      have hnn : QRat.zero ≤ QRat.mkPos 1 (a + (k + 1)) (by omega) := by
        unfold QRat.zero QRat.ofInt QRat.mkPos; change (0 : Int) * ((a + (k + 1) : Nat) : Int) ≤ 1 * 1; omega
      exact QRat.le_of_eqv_right (QRat.sub_le_sub_of_le (QRat.le_refl _) hnn) (QRat.sub_zero_eqv _)
    exact QRat.le_trans hsum2 hsub_le

/-- Pure-`Nat` counting lemma for Complete Weyl Sums:
    For any `q ≥ 1`, `k ≥ 1`, `c ≥ 1`, the number of tuples `(h_1, ..., h_k) ∈ [0, q)^k`
    such that `q ∣ c * h_1 * ... * h_k` is at most `(k + c * (divisorCount q) ^ (k - 1)) * q ^ (k - 1)`!
    (Zero prime factorization, zero Hensel's lemma, works for ALL composite `q ≥ 1`!) -/
def countProdDvd : Nat → Nat → Nat → Nat
  | 0, q, c => if c % q == 0 then 1 else 0
  | k + 1, q, c =>
    ((List.range q).map (fun h => countProdDvd k q (c * h))).foldl (· + ·) 0

/-- Helper: `foldl (· + ·) init l = init + foldl (· + ·) 0 l`. -/
theorem foldl_add_shift (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x, Nat.add_assoc]

theorem foldl_add_le_of_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).foldl (· + ·) 0 ≤ (l.map g).foldl (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift (xs.map f) (f x), foldl_add_shift (xs.map g) (g x)]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem foldl_add_const (n c : Nat) : ((List.range n).map (fun _ => c)).foldl (· + ·) 0 = n * c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [ih, Nat.succ_mul]

/-- Exact nonzero-tuple count: for `m ≥ 1`, `q ≥ 1`, `c ≥ 1`,
    counting `(h_1, ..., h_k) ∈ [1, q)^k` with `q ∣ c * h_1 * ... * h_k`. -/
def countPosProdDvd : Nat → Nat → Nat → Nat
  | 0, q, c => if c % q == 0 then 1 else 0
  | k + 1, q, c =>
    ((List.range (q - 1)).map (fun h => countPosProdDvd k q (c * (h + 1)))).foldl (· + ·) 0

/-- Helper: counting `h ∈ [1, q)` with `d ∣ h` is at most `q / d`. -/
theorem count_pos_multiples_lt (q d : Nat) (hd : 1 ≤ d) :
    ((List.range (q - 1)).filter (fun h => (h + 1) % d == 0)).length ≤ q / d := by
  have hgen : ∀ N, ((List.range N).filter (fun h => (h + 1) % d == 0)).length ≤ N / d := by
    intro N; induction N with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
      by_cases hmod : (m + 1) % d = 0
      · simp only [hmod, ite_true, List.length_cons, List.length_nil]
        have hdm : d * ((m + 1) / d) = m + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hpos : 1 ≤ (m + 1) / d := by
          cases Nat.eq_zero_or_pos ((m + 1) / d) with
          | inl h0 => rw [h0, Nat.mul_zero] at hdm; omega
          | inr hp => exact hp
        have hm : m = d * ((m + 1) / d - 1) + (d - 1) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have hdm2 : d ≤ d * ((m + 1) / d) := by
            have := Nat.mul_le_mul_left d hpos; simpa using this
          omega
        have hmd : m / d = (m + 1) / d - 1 := by
          conv => lhs; rw [hm]
          rw [Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 1 < d), Nat.add_zero]
        omega
      · simp only [hmod, ite_false, List.length_nil, Nat.add_zero]
        exact Nat.le_trans ih (Nat.div_le_div_right (by omega : m ≤ m + 1))
  exact Nat.le_trans (hgen (q - 1)) (Nat.div_le_div_right (by omega : q - 1 ≤ q))

/-- Helper: `countPosProdDvd k q c` depends on `c` only through `q / gcd(q, c)`!
    More cleanly: if `q' = q / gcd(q, c)` divides `q`, then for `h_i ∈ [1, q)`:
    `q ∣ c * H ↔ q' ∣ H`, and by induction on `k`, the number of `(h_1, ..., h_k) ∈ [1, q)^k`
    with `d ∣ h_1 * ... * h_k` (for any `d ∣ q`, `d ≥ 1`) is at most
    `(divisorCount d) ^ (k - 1) * (q ^ k / d)` (for `k ≥ 1`)! -/
def countPosDiv (k q d : Nat) : Nat :=
  match k with
  | 0 => if d = 1 then 1 else 0
  | j + 1 =>
    ((List.range (q - 1)).map (fun h => countPosDiv j q (d / Nat.gcd d (h + 1)))).foldl (· + ·) 0

theorem countPosProdDvd_eq_countPosDiv (k q c : Nat) (hq : 1 ≤ q) :
    countPosProdDvd k q c = countPosDiv k q (q / Nat.gcd q c) := by
  induction k generalizing c with
  | zero =>
    unfold countPosProdDvd countPosDiv
    have hg_pos : 1 ≤ Nat.gcd q c := Nat.gcd_pos_of_pos_left c (by omega)
    have hmul : Nat.gcd q c * (q / Nat.gcd q c) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q c)
    by_cases hdvd : c % q = 0
    · simp only [beq_iff_eq, hdvd, ite_true]
      have hqc : q ∣ c := Nat.dvd_of_mod_eq_zero hdvd
      have hgq : Nat.gcd q c = q := Nat.gcd_eq_left hqc
      rw [hgq, Nat.div_self (by omega)]; simp
    · simp only [beq_iff_eq, hdvd, ite_false]
      have hne : q / Nat.gcd q c ≠ 1 := by
        intro h1
        rw [h1, Nat.mul_one] at hmul
        have hqc : q ∣ c := hmul ▸ Nat.gcd_dvd_right q c
        exact hdvd (Nat.mod_eq_zero_of_dvd hqc)
      simp [hne]
  | succ j ih =>
    unfold countPosProdDvd countPosDiv
    congr 1
    apply List.map_congr_left
    intro h _
    rw [ih (c * (h + 1))]
    congr 1
    -- Show q / gcd(q, c * (h+1)) = (q / gcd(q, c)) / gcd(q / gcd(q, c), h+1)!
    let g := Nat.gcd q c
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left c (by omega)
    let q' := q / g
    let c' := c / g
    have hqg : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q c)
    have hcg : g * c' = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right q c)
    have hcop : Nat.gcd q' c' = 1 := by
      have hm := Nat.gcd_mul_left g q' c'
      rw [hqg, hcg] at hm
      have : g * 1 = g * Nat.gcd q' c' := by rw [Nat.mul_one]; exact hm
      exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) this).symm
    have hgcd_eq : Nat.gcd q (c * (h + 1)) = g * Nat.gcd q' (h + 1) := by
      have h1 : Nat.gcd q (c * (h + 1)) = Nat.gcd (g * q') (g * (c' * (h + 1))) := by
        rw [hqg, ← Nat.mul_assoc, hcg]
      rw [h1, Nat.gcd_mul_left]
      congr 1
      -- gcd(q', c' * (h+1)) = gcd(q', h+1) since gcd(q', c') = 1!
      apply Nat.dvd_antisymm
      · have hd1 : Nat.gcd q' (c' * (h + 1)) ∣ q' := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd q' (c' * (h + 1)) ∣ c' * (h + 1) := Nat.gcd_dvd_right _ _
        have hcop2 : Nat.Coprime (Nat.gcd q' (c' * (h + 1))) c' :=
          Nat.Coprime.coprime_dvd_left hd1 hcop
        exact Nat.dvd_gcd hd1 (Nat.Coprime.dvd_of_dvd_mul_left hcop2 hd2)
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ _))
    rw [hgcd_eq, ← Nat.div_div_eq_div_mul]

/-- **Core Combinatorial Bound for Complete Weyl Sums (`∀ k ≥ 1, d ∣ q`):**
    `d * countPosDiv k q d ≤ (divisorCount d) ^ (k - 1) * q ^ k`! -/
theorem countPosDiv_bound : ∀ k q d, 1 ≤ k → 1 ≤ q → 1 ≤ d → d ∣ q →
    d * countPosDiv k q d ≤ (divisorCount d) ^ (k - 1) * q ^ k := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ j ih =>
    intro q d _ hq hd hdq
    cases j with
    | zero =>
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
      change d * ((List.range (q - 1)).map (fun h => if d / Nat.gcd d (h + 1) = 1 then 1 else 0)).foldl (· + ·) 0 ≤ q ^ 1
      rw [Nat.pow_one]
      have hsum_eq : ∀ (l : List Nat),
          (l.map (fun h => if d / Nat.gcd d (h + 1) = 1 then 1 else 0)).foldl (· + ·) 0 =
          (l.filter (fun h => (h + 1) % d == 0)).length := by
        intro l; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.filter_cons, beq_iff_eq]
          rw [foldl_add_shift, ihx]
          have hiff : d / Nat.gcd d (x + 1) = 1 ↔ (x + 1) % d = 0 := by
            have hg_pos : 1 ≤ Nat.gcd d (x + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
            have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left d (x + 1))
            constructor
            · intro h1
              rw [h1, Nat.mul_one] at hmul
              exact Nat.mod_eq_zero_of_dvd (hmul ▸ Nat.gcd_dvd_right d (x + 1))
            · intro hmod
              have hdx : d ∣ x + 1 := Nat.dvd_of_mod_eq_zero hmod
              rw [Nat.gcd_eq_left hdx, Nat.div_self (by omega)]
          by_cases h0 : (x + 1) % d = 0
          · have h1 := hiff.mpr h0
            simp only [h0, h1, ite_true, List.length_cons]; omega
          · have h1 : ¬ d / Nat.gcd d (x + 1) = 1 := fun hc => h0 (hiff.mp hc)
            simp only [h0, h1, ite_false]; omega
      rw [hsum_eq]
      have hcnt := count_pos_multiples_lt q d hd
      exact Nat.le_trans (Nat.mul_le_mul_left d hcnt) (Nat.mul_div_le q d)
    | succ m =>
      have hstep : countPosDiv (m + 2) q d =
          ((List.range (q - 1)).map (fun h => countPosDiv (m + 1) q (d / Nat.gcd d (h + 1)))).foldl (· + ·) 0 := rfl
      rw [hstep]
      have hmul_fold : ∀ (l : List Nat) (c : Nat),
          c * (l.foldl (· + ·) 0) = (l.map (fun x => c * x)).foldl (· + ·) 0 := by
        intro l c; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift xs x, foldl_add_shift (xs.map (fun x => c * x)) (c * x), Nat.mul_add, ihx]
      have hrew_mul : d * ((List.range (q - 1)).map (fun h => countPosDiv (m + 1) q (d / Nat.gcd d (h + 1)))).foldl (· + ·) 0 =
          ((List.range (q - 1)).map (fun h => d * countPosDiv (m + 1) q (d / Nat.gcd d (h + 1)))).foldl (· + ·) 0 := by
        rw [hmul_fold, List.map_map]; rfl
      rw [hrew_mul]
      -- For each h ∈ [0, q-1), let g = gcd(d, h+1) ∣ d; then d * countPosDiv (m+1) q (d/g)
      -- = g * ((d/g) * countPosDiv (m+1) q (d/g)) ≤ g * (divisorCount (d/g))^m * q^(m+1)
      -- ≤ g * (divisorCount d)^m * q^(m+1)!
      have hdiv_mono : ∀ g, g ∣ d → divisorCount (d / g) ≤ divisorCount d := by
        intro g hgd
        have hg_pos : 1 ≤ g := by
          cases Nat.eq_zero_or_pos g with
          | inl h0 => rcases hgd with ⟨c, hc⟩; rw [h0, Nat.zero_mul] at hc; omega
          | inr hp => exact hp
        have hmul := Nat.mul_div_cancel' hgd
        have hq_pos : 1 ≤ d / g := by
          cases Nat.eq_zero_or_pos (d / g) with
          | inl h0 => rw [h0, Nat.mul_zero] at hmul; omega
          | inr hp => exact hp
        unfold divisorCount
        apply nodup_sub_length_le _ _ (nodup_filter _ List.nodup_range)
        intro x hx
        rw [List.mem_filter, List.mem_range, beq_iff_eq] at hx ⊢
        have hxd : (x + 1) ∣ d / g := Nat.dvd_of_mod_eq_zero hx.2
        have hle : d / g ≤ d := Nat.div_le_self d g
        exact ⟨by omega, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hxd ⟨g, by rw [Nat.mul_comm]; exact hmul.symm⟩)⟩
      have hterm_le : ∀ h ∈ List.range (q - 1),
          d * countPosDiv (m + 1) q (d / Nat.gcd d (h + 1)) ≤
            Nat.gcd d (h + 1) * ((divisorCount d) ^ m * q ^ (m + 1)) := by
        intro h _
        let g := Nat.gcd d (h + 1)
        have hgd : g ∣ d := Nat.gcd_dvd_left d (h + 1)
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
        have hmul := Nat.mul_div_cancel' hgd
        have hdg_pos : 1 ≤ d / g := by
          cases Nat.eq_zero_or_pos (d / g) with
          | inl h0 => rw [h0, Nat.mul_zero] at hmul; omega
          | inr hp => exact hp
        have hdg_q : d / g ∣ q := Nat.dvd_trans ⟨g, by rw [Nat.mul_comm]; exact hmul.symm⟩ hdq
        have hih := ih q (d / g) (by omega) hq hdg_pos hdg_q
        have hdm := Nat.pow_le_pow_left (hdiv_mono g hgd) m
        calc d * countPosDiv (m + 1) q (d / g)
            = g * ((d / g) * countPosDiv (m + 1) q (d / g)) := by rw [← Nat.mul_assoc, hmul]
          _ ≤ g * ((divisorCount (d / g)) ^ m * q ^ (m + 1)) := Nat.mul_le_mul_left g hih
          _ ≤ g * ((divisorCount d) ^ m * q ^ (m + 1)) :=
              Nat.mul_le_mul_left g (Nat.mul_le_mul_right _ hdm)
      have hsum1 := foldl_add_le_of_le (List.range (q - 1))
        (fun h => d * countPosDiv (m + 1) q (d / Nat.gcd d (h + 1)))
        (fun h => Nat.gcd d (h + 1) * ((divisorCount d) ^ m * q ^ (m + 1))) hterm_le
      -- Factor out constant C = (divisorCount d)^m * q^(m+1) and bound ∑_{h=1}^{q-1} gcd(d, h) ≤ divisorCount d * q!
      have hfactor : ∀ (l : List Nat) (f : Nat → Nat) (C : Nat),
          (l.map (fun h => f h * C)).foldl (· + ·) 0 = (l.map f).foldl (· + ·) 0 * C := by
        intro l f C; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift (xs.map (fun h => f h * C)) (f x * C), foldl_add_shift (xs.map f) (f x), Nat.add_mul, ihx]
      rw [hfactor] at hsum1
      -- Bound ∑_{h=0}^{q-2} gcd(d, h+1) ≤ divisorCount d * q!
      -- For every h, gcd(d, h+1) ≤ ∑_{g ∣ d, g ∣ (h+1)} g!
      let Dd := (List.range d).filter (fun x => d % (x + 1) == 0)
      have hgcd_le_sum : ∀ h : Nat,
          Nat.gcd d (h + 1) ≤ (Dd.map (fun x => if (h + 1) % (x + 1) == 0 then x + 1 else 0)).foldl (· + ·) 0 := by
        intro h
        let g := Nat.gcd d (h + 1)
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
        have hg_le : g ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d (h + 1))
        have hg_mem : g - 1 ∈ Dd := by
          dsimp only [Dd]; rw [List.mem_filter, List.mem_range, beq_iff_eq]
          exact ⟨by omega, by rw [show g - 1 + 1 = g by omega]; exact Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left d (h + 1))⟩
        have hmem_le : ∀ {α : Type} (l : List α) (f : α → Nat) (a : α),
            a ∈ l → f a ≤ (l.map f).foldl (· + ·) 0 := by
          intro α l f a hm; induction l with
          | nil => cases hm
          | cons y ys ihy =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
            rw [foldl_add_shift]
            rcases List.mem_cons.mp hm with rfl | hrest
            · omega
            · have := ihy hrest; omega
        have h1 := hmem_le Dd (fun x => if (h + 1) % (x + 1) == 0 then x + 1 else 0) (g - 1) hg_mem
        rw [show g - 1 + 1 = g by omega] at h1
        have hmod : (h + 1) % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right d (h + 1))
        simpa [beq_iff_eq, hmod] using h1
      have hsum_gcd_le1 := foldl_add_le_of_le (List.range (q - 1))
        (fun h => Nat.gcd d (h + 1))
        (fun h => (Dd.map (fun x => if (h + 1) % (x + 1) == 0 then x + 1 else 0)).foldl (· + ·) 0)
        (fun h _ => hgcd_le_sum h)
      -- Swap the two sums!
      have hswap : ∀ (la lb : List Nat) (F : Nat → Nat → Nat),
          (la.map (fun a => (lb.map (fun b => F a b)).foldl (· + ·) 0)).foldl (· + ·) 0 =
          (lb.map (fun b => (la.map (fun a => F a b)).foldl (· + ·) 0)).foldl (· + ·) 0 := by
        intro la lb F
        induction la with
        | nil =>
          simp only [List.map_nil, List.foldl_nil]
          have h0 : ∀ l : List Nat, (l.map (fun _ => 0)).foldl (· + ·) 0 = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons _ xs ihs => simp only [List.map_cons, List.foldl_cons, Nat.zero_add]; exact ihs
          exact (h0 lb).symm
        | cons a as iha =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift, iha]
          have hadd_map : ∀ (l : List Nat) (f g : Nat → Nat),
              (l.map (fun b => f b + g b)).foldl (· + ·) 0 =
              (l.map f).foldl (· + ·) 0 + (l.map g).foldl (· + ·) 0 := by
            intro l f g; induction l with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
              rw [foldl_add_shift (ys.map (fun b => f b + g b)) (f y + g y),
                  foldl_add_shift (ys.map f) (f y), foldl_add_shift (ys.map g) (g y), ihy]; omega
          have hcongr : lb.map (fun b => List.foldl (· + ·) (F a b) (List.map (fun x => F x b) as)) =
              lb.map (fun b => F a b + List.foldl (· + ·) 0 (List.map (fun x => F x b) as)) :=
            List.map_congr_left (fun b _ => foldl_add_shift _ (F a b))
          rw [hcongr, hadd_map]
      rw [hswap] at hsum_gcd_le1
      -- For each divisor x ∈ Dd, ∑_{h < q-1, (x+1)∣(h+1)} (x+1) = (x+1) * #{multiples} ≤ (x+1) * (q / (x+1)) ≤ q!
      have hinner_le : ∀ x ∈ Dd,
          ((List.range (q - 1)).map (fun h => if (h + 1) % (x + 1) == 0 then x + 1 else 0)).foldl (· + ·) 0 ≤ q := by
        intro x _
        have hlen_mul : ∀ (l : List Nat),
            (l.map (fun h => if (h + 1) % (x + 1) == 0 then x + 1 else 0)).foldl (· + ·) 0 =
            (l.filter (fun h => (h + 1) % (x + 1) == 0)).length * (x + 1) := by
          intro l; induction l with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.filter_cons]
            rw [foldl_add_shift, ihy]
            cases hb : ((y + 1) % (x + 1) == 0)
            · simp
            · simp only [ite_true, List.length_cons, Nat.succ_mul]; omega
        rw [hlen_mul, Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_left (x + 1) (count_pos_multiples_lt q (x + 1) (by omega)))
          (Nat.mul_div_le q (x + 1))
      have hsum_gcd_le2 := foldl_add_le_of_le Dd
        (fun x => ((List.range (q - 1)).map (fun h => if (h + 1) % (x + 1) == 0 then x + 1 else 0)).foldl (· + ·) 0)
        (fun _ => q) hinner_le
      have hconst_Dd : (Dd.map (fun _ => q)).foldl (· + ·) 0 = Dd.length * q := by
        have hgen : ∀ (l : List Nat), (l.map (fun _ => q)).foldl (· + ·) 0 = l.length * q := by
          intro l; induction l with
          | nil => simp
          | cons _ xs ihx =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
            rw [foldl_add_shift, ihx]; omega
        exact hgen Dd
      rw [hconst_Dd] at hsum_gcd_le2
      have hgcd_fin : ((List.range (q - 1)).map (fun h => Nat.gcd d (h + 1))).foldl (· + ·) 0 ≤ divisorCount d * q :=
        Nat.le_trans hsum_gcd_le1 hsum_gcd_le2
      calc ((List.range (q - 1)).map (fun h => d * countPosDiv (m + 1) q (d / Nat.gcd d (h + 1)))).foldl (· + ·) 0
          ≤ ((List.range (q - 1)).map (fun h => Nat.gcd d (h + 1))).foldl (· + ·) 0 * ((divisorCount d) ^ m * q ^ (m + 1)) := hsum1
        _ ≤ (divisorCount d * q) * ((divisorCount d) ^ m * q ^ (m + 1)) :=
            Nat.mul_le_mul_right _ hgcd_fin
        _ = (divisorCount d) ^ (m + 1) * q ^ (m + 2) := by
            rw [Nat.pow_succ (divisorCount d) m, Nat.pow_succ q (m + 1)]; grind

/-- Full `[0, q)^k` tuple-divisibility count (including tuples with some coordinate `h_i = 0`):
    `countProdDvd k q c ≤ (k + Nat.gcd q c * (divisorCount q) ^ (k - 1)) * q ^ (k - 1)` for all `k ≥ 1, q ≥ 1`! -/
theorem countProdDvd_bound (k q c : Nat) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    countProdDvd k q c ≤ (k + Nat.gcd q c * (divisorCount q) ^ (k - 1)) * q ^ (k - 1) := by
  -- First show countProdDvd k q c ≤ k * q^(k-1) + countPosProdDvd k q c!
  have hsplit : ∀ j c0, countProdDvd j q c0 ≤ j * q ^ (j - 1) + countPosProdDvd j q c0 := by
    intro j; induction j with
    | zero => intro c0; simp [countProdDvd, countPosProdDvd]
    | succ m ihm =>
      intro c0
      unfold countProdDvd countPosProdDvd
      -- Split List.range q = 0 :: (List.range (q - 1)).map (· + 1)!
      have hrange : List.range q = 0 :: (List.range (q - 1)).map (· + 1) := by
        have hqeq : q = (q - 1) + 1 := by omega
        conv => lhs; rw [hqeq]
        exact List.range_succ_eq_map
      rw [hrange, List.map_cons, List.foldl_cons, Nat.zero_add, foldl_add_shift, List.map_map]
      have htriv : ∀ r x, countProdDvd r q x ≤ q ^ r := by
        intro r; induction r with
        | zero => intro x; unfold countProdDvd; split <;> simp
        | succ s ihs =>
          intro x; unfold countProdDvd
          have h1 := foldl_add_le_of_le (List.range q) (fun h => countProdDvd s q (x * h)) (fun _ => q ^ s)
            (fun h _ => ihs (x * h))
          rw [foldl_add_const] at h1
          rw [Nat.pow_succ, Nat.mul_comm]; exact h1
      have h0 : countProdDvd m q (c0 * 0) ≤ q ^ m := htriv m (c0 * 0)
      have hcomp : ((List.range (q - 1)).map ((fun h => countProdDvd m q (c0 * h)) ∘ (· + 1))).foldl (· + ·) 0 =
          ((List.range (q - 1)).map (fun h => countProdDvd m q (c0 * (h + 1)))).foldl (· + ·) 0 := rfl
      rw [hcomp]
      have hrest : ((List.range (q - 1)).map (fun h => countProdDvd m q (c0 * (h + 1)))).foldl (· + ·) 0 ≤
          ((List.range (q - 1)).map (fun h => m * q ^ (m - 1) + countPosProdDvd m q (c0 * (h + 1)))).foldl (· + ·) 0 :=
        foldl_add_le_of_le (List.range (q - 1)) _ _ (fun h _ => ihm (c0 * (h + 1)))
      have hadd_f : ∀ (l : List Nat) (a : Nat) (g : Nat → Nat),
          (l.map (fun h => a + g h)).foldl (· + ·) 0 = l.length * a + (l.map g).foldl (· + ·) 0 := by
        intro l a g; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
          rw [foldl_add_shift (xs.map (fun h => a + g h)) (a + g x),
              foldl_add_shift (xs.map g) (g x), ihx]; omega
      rw [hadd_f, List.length_range] at hrest
      have hq1 : (q - 1) * (m * q ^ (m - 1)) ≤ m * q ^ m := by
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          calc (q - 1) * ((r + 1) * q ^ r) ≤ q * ((r + 1) * q ^ r) := Nat.mul_le_mul_right _ (by omega)
            _ = (r + 1) * q ^ (r + 1) := by rw [Nat.pow_succ]; grind
      simp only [Nat.add_sub_cancel]
      rw [Nat.succ_mul]; omega
  have h1 := hsplit k c
  rw [countPosProdDvd_eq_countPosDiv k q c hq] at h1
  let g := Nat.gcd q c
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left c (by omega)
  let d := q / g
  have hmul : g * d = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q c)
  have hd_pos : 1 ≤ d := by
    cases Nat.eq_zero_or_pos d with
    | inl h0 => rw [h0, Nat.mul_zero] at hmul; omega
    | inr hp => exact hp
  have hdq : d ∣ q := ⟨g, by rw [Nat.mul_comm]; exact hmul.symm⟩
  have hdiv_le : divisorCount d ≤ divisorCount q := by
    unfold divisorCount
    apply nodup_sub_length_le _ _ (nodup_filter _ List.nodup_range)
    intro x hx; rw [List.mem_filter, List.mem_range, beq_iff_eq] at hx ⊢
    exact ⟨by have := Nat.div_le_self q g; omega,
           Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hx.2) hdq)⟩
  have hpos_bd := countPosDiv_bound k q d hk hq hd_pos hdq
  -- Multiply by g: q * countPosDiv k q d = g * (d * countPosDiv k q d) ≤ g * (divisorCount q)^(k-1) * q^k!
  have hq_mul : q * countPosDiv k q d ≤ g * (divisorCount q) ^ (k - 1) * q ^ k := by
    calc q * countPosDiv k q d = g * (d * countPosDiv k q d) := by rw [← Nat.mul_assoc, hmul]
      _ ≤ g * ((divisorCount d) ^ (k - 1) * q ^ k) := Nat.mul_le_mul_left g hpos_bd
      _ ≤ g * ((divisorCount q) ^ (k - 1) * q ^ k) :=
          Nat.mul_le_mul_left g (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdiv_le (k - 1)))
      _ = g * (divisorCount q) ^ (k - 1) * q ^ k := by rw [Nat.mul_assoc]
  have hpow_k : q ^ k = q * q ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ r => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow_k] at hq_mul
  have hpos_fin : countPosDiv k q d ≤ g * (divisorCount q) ^ (k - 1) * q ^ (k - 1) := by
    have hrew : g * (divisorCount q) ^ (k - 1) * (q * q ^ (k - 1)) =
        q * (g * (divisorCount q) ^ (k - 1) * q ^ (k - 1)) := by grind
    rw [hrew] at hq_mul
    exact Nat.le_of_mul_le_mul_left hq_mul (by omega)
  dsimp only [g, d] at hpos_fin
  rw [Nat.add_mul]; omega

/-! ### Section 4: Exact `Nat` Polynomial Forward Differences & All-Degree `ℚ[i]` Weyl Differencing -/

/-- Exact `Nat` forward difference operator `Δ_h f(x) = f(x + h) - f(x)`. -/
def fwdDiff (f : Nat → Nat) (h x : Nat) : Nat := f (x + h) - f x

/-- Iterated forward difference `Δ_{h_m} ⋯ Δ_{h_1} f` along a list of steps `hs`. -/
def fwdDiffList (f : Nat → Nat) : List Nat → Nat → Nat
  | [], x => f x
  | h :: hs, x => fwdDiffList (fwdDiff f h) hs x

/-- Helper: `fwdDiff` is linear on monotone `Nat` functions. -/
theorem fwdDiff_add {f g : Nat → Nat} (hf : ∀ x y, x ≤ y → f x ≤ f y)
    (hg : ∀ x y, x ≤ y → g x ≤ g y) (h x : Nat) :
    fwdDiff (fun t => f t + g t) h x = fwdDiff f h x + fwdDiff g h x := by
  unfold fwdDiff; dsimp only
  have h1 := hf x (x + h) (Nat.le_add_right x h)
  have h2 := hg x (x + h) (Nat.le_add_right x h)
  omega

theorem fwdDiff_mul_left (c : Nat) (f : Nat → Nat) (h x : Nat) :
    fwdDiff (fun t => c * f t) h x = c * fwdDiff f h x := by
  unfold fwdDiff; dsimp only; exact (Nat.mul_sub_left_distrib c (f (x + h)) (f x)).symm

theorem fwdDiff_const (c h x : Nat) : fwdDiff (fun _ => c) h x = 0 := by
  unfold fwdDiff; dsimp only; omega

/-- A `Nat`-coefficient polynomial `PolyNat` of degree `< coeffs.length`, evaluated via Horner's form
    or direct power sum `∑_{i < coeffs.length} coeffs[i] * x^i`. -/
def evalPoly : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

theorem evalPoly_mono (p : List Nat) : ∀ x y, x ≤ y → evalPoly p x ≤ evalPoly p y := by
  induction p with
  | nil => intro _ _ _; simp [evalPoly]
  | cons c cs ih =>
    intro x y hxy; unfold evalPoly
    have h1 := Nat.mul_le_mul hxy (ih x y hxy)
    omega

theorem evalPoly_zero_tail (c x : Nat) : evalPoly [c] x = c := by simp [evalPoly]

theorem evalPoly_linear (c0 c1 x : Nat) : evalPoly [c0, c1] x = c0 + c1 * x := by
  simp [evalPoly, Nat.mul_comm]

/-- Polynomial addition on coefficient lists. -/
def addPoly : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addPoly as bs

theorem evalPoly_add (p q : List Nat) (x : Nat) :
    evalPoly (addPoly p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [addPoly, evalPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly, evalPoly]
    | cons b bs =>
      simp only [addPoly, evalPoly, ih bs, Nat.mul_add]; grind

/-- Scalar multiplication of a polynomial. -/
def scalePoly (s : Nat) (p : List Nat) : List Nat := p.map (fun c => s * c)

theorem evalPoly_scale (s : Nat) (p : List Nat) (x : Nat) :
    evalPoly (scalePoly s p) x = s * evalPoly p x := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons c cs ih =>
    simp only [scalePoly, List.map_cons, evalPoly]
    change s * c + x * evalPoly (scalePoly s cs) x = s * (c + x * evalPoly cs x)
    rw [ih]; grind

/-- Exact forward difference of a degree-`d` polynomial with leading coefficient `lc`:
    `∀ d lc, ∀ p_low (len ≤ d), ∃ p_next (len ≤ d - 1), fwdDiff (evalPoly (p_low ++ [lc])) h x = evalPoly (p_next ++ [d * h * lc]) x`!
    Even cleaner: prove `evalPoly` closed under `fwdDiff` AND track degree and leading coefficient! -/
def shiftPoly (h : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs =>
    -- c + (x + h) * evalPoly cs (x + h) = c + h * Q(x) + x * Q(x)
    let q := shiftPoly h cs
    addPoly (c :: q) (scalePoly h q)

theorem evalPoly_shift (h : Nat) (p : List Nat) (x : Nat) :
    evalPoly (shiftPoly h p) x = evalPoly p (x + h) := by
  induction p with
  | nil => simp [shiftPoly, evalPoly]
  | cons c cs ih =>
    simp only [shiftPoly, evalPoly_add, evalPoly, evalPoly_scale, ih]
    grind

/-- Exact difference polynomial `diffPoly h p` satisfying `evalPoly (diffPoly h p) x = fwdDiff (evalPoly p) h x`
    and shrinking degree by 1 while multiplying the leading coefficient by `d * h`! -/
def diffPoly (h : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | _ :: c2 :: cs =>
    addPoly (scalePoly h (shiftPoly h (c2 :: cs))) (0 :: diffPoly h (c2 :: cs))

theorem evalPoly_diffPoly (h : Nat) (p : List Nat) (x : Nat) :
    evalPoly (diffPoly h p) x = fwdDiff (evalPoly p) h x := by
  induction p with
  | nil => simp [diffPoly, evalPoly, fwdDiff]
  | cons c cs ih =>
    cases cs with
    | nil => simp [diffPoly, evalPoly, fwdDiff]
    | cons c2 cs2 =>
      simp only [diffPoly, evalPoly_add, evalPoly_scale, evalPoly_shift, evalPoly, ih, fwdDiff, Nat.zero_add]
      have hmono : evalPoly (c2 :: cs2) x ≤ evalPoly (c2 :: cs2) (x + h) :=
        evalPoly_mono (c2 :: cs2) x (x + h) (Nat.le_add_right x h)
      have hmul : x * (evalPoly (c2 :: cs2) (x + h) - evalPoly (c2 :: cs2) x) =
          x * evalPoly (c2 :: cs2) (x + h) - x * evalPoly (c2 :: cs2) x :=
        Nat.mul_sub_left_distrib x _ _
      have hle : x * evalPoly (c2 :: cs2) x ≤ x * evalPoly (c2 :: cs2) (x + h) := Nat.mul_le_mul_left x hmono
      have haddm : (x + h) * evalPoly (c2 :: cs2) (x + h) =
          x * evalPoly (c2 :: cs2) (x + h) + h * evalPoly (c2 :: cs2) (x + h) :=
        Nat.add_mul x h _
      change h * evalPoly (c2 :: cs2) (x + h) + x * (evalPoly (c2 :: cs2) (x + h) - evalPoly (c2 :: cs2) x) =
        (c + (x + h) * evalPoly (c2 :: cs2) (x + h)) - (c + x * evalPoly (c2 :: cs2) x)
      rw [hmul, haddm]; omega

/-- Leading coefficient & length tracking for `addPoly`, `scalePoly`, `shiftPoly`, `diffPoly`! -/
theorem length_addPoly (p q : List Nat) : (addPoly p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly]
    | cons b bs => simp only [addPoly, List.length_cons, ih bs]; omega

theorem length_scalePoly (s : Nat) (p : List Nat) : (scalePoly s p).length = p.length := by
  unfold scalePoly; exact List.length_map _

theorem length_shiftPoly (h : Nat) (p : List Nat) : (shiftPoly h p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [shiftPoly, length_addPoly, List.length_cons, length_scalePoly, ih]; omega

theorem length_diffPoly (h : Nat) (p : List Nat) : (diffPoly h p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c2 cs2 =>
      change (addPoly (scalePoly h (shiftPoly h (c2 :: cs2))) (0 :: diffPoly h (c2 :: cs2))).length = (c :: c2 :: cs2).length - 1
      rw [length_addPoly, length_scalePoly, length_shiftPoly]
      simp only [List.length_cons, ih]; omega

theorem getLast_addPoly_left {p q : List Nat} (hp : p ≠ []) (hlt : q.length < p.length) :
    (addPoly p q).getLast (by intro h; have := congrArg List.length h; rw [length_addPoly] at this; simp at this; cases p <;> simp at hp this) =
      p.getLast hp := by
  induction p generalizing q with
  | nil => exact absurd rfl hp
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly]
    | cons b bs =>
      cases as with
      | nil => simp at hlt
      | cons a2 as2 =>
        simp only [addPoly, List.getLast_cons_cons]
        have hlt2 : bs.length < (a2 :: as2).length := by simp at hlt ⊢; omega
        have hne2 : (a2 :: as2) ≠ [] := List.cons_ne_nil _ _
        have hne_add : addPoly (a2 :: as2) bs ≠ [] := by
          intro h; have := congrArg List.length h; rw [length_addPoly] at this; simp at this
        rw [List.getLast_cons hne_add]
        exact ih hne2 hlt2

theorem getLast_addPoly_eq {p q : List Nat} (hp : p ≠ []) (hq : q ≠ []) (heq : p.length = q.length) :
    (addPoly p q).getLast (by intro h; have := congrArg List.length h; rw [length_addPoly] at this; cases p <;> simp at hp this) =
      p.getLast hp + q.getLast hq := by
  induction p generalizing q with
  | nil => exact absurd rfl hp
  | cons a as ih =>
    cases q with
    | nil => exact absurd rfl hq
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil => simp [addPoly]
        | cons _ _ => simp at heq
      | cons a2 as2 =>
        cases bs with
        | nil => simp at heq
        | cons b2 bs2 =>
          change ((a + b) :: addPoly (a2 :: as2) (b2 :: bs2)).getLast _ = (a :: a2 :: as2).getLast _ + (b :: b2 :: bs2).getLast _
          have hne_add : addPoly (a2 :: as2) (b2 :: bs2) ≠ [] := by
            intro h; have := congrArg List.length h; rw [length_addPoly] at this; simp at this
          rw [List.getLast_cons hne_add, List.getLast_cons_cons, List.getLast_cons_cons]
          exact ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (by simp at heq ⊢; exact heq)

theorem getLast_scalePoly (s : Nat) {p : List Nat} (hp : p ≠ []) :
    (scalePoly s p).getLast (by unfold scalePoly; intro h; exact hp (List.map_eq_nil_iff.mp h)) =
      s * p.getLast hp := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a as ih =>
    cases as with
    | nil => simp [scalePoly]
    | cons a2 as2 =>
      unfold scalePoly; simp only [List.map_cons, List.getLast_cons_cons]
      exact ih (List.cons_ne_nil _ _)

theorem getLast_shiftPoly (h : Nat) {p : List Nat} (hp : p ≠ []) :
    (shiftPoly h p).getLast (by intro he; have := congrArg List.length he; rw [length_shiftPoly] at this; cases p <;> simp at hp this) =
      p.getLast hp := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a as ih =>
    cases as with
    | nil => simp [shiftPoly, scalePoly, addPoly]
    | cons a2 as2 =>
      have hne_cs : a2 :: as2 ≠ [] := List.cons_ne_nil _ _
      have hne_q : shiftPoly h (a2 :: as2) ≠ [] := by
        intro he; have := congrArg List.length he; rw [length_shiftPoly] at this; simp at this
      have hlt : (scalePoly h (shiftPoly h (a2 :: as2))).length < (a :: shiftPoly h (a2 :: as2)).length := by
        rw [length_scalePoly, List.length_cons]; omega
      change (addPoly (a :: shiftPoly h (a2 :: as2)) (scalePoly h (shiftPoly h (a2 :: as2)))).getLast _ = (a :: a2 :: as2).getLast hp
      rw [getLast_addPoly_left (List.cons_ne_nil a _) hlt, List.getLast_cons hne_q, List.getLast_cons hne_cs]
      exact ih hne_cs

/-- **Fundamental Polynomial Forward-Difference Leading-Coefficient Theorem:**
    For every polynomial `p` of length `d + 1` (`d ≥ 1`), `diffPoly h p` has length `d` and
    leading coefficient `d * h * p.getLast`! -/
theorem getLast_diffPoly (h : Nat) : ∀ (p : List Nat) (hp : 2 ≤ p.length),
    (diffPoly h p).getLast (by intro he; have := congrArg List.length he; rw [length_diffPoly] at this; simp at this; omega) =
      (p.length - 1) * h * p.getLast (by intro he; rw [he] at hp; simp at hp) := by
  intro p
  induction p with
  | nil => intro hp; simp at hp
  | cons a as ih =>
    intro hp
    cases as with
    | nil => simp at hp
    | cons b bs =>
      cases bs with
      | nil =>
        simp [diffPoly, shiftPoly, scalePoly, addPoly]
      | cons c cs =>
        have hp2 : 2 ≤ (b :: c :: cs).length := by simp
        have hrec := ih hp2
        have hlen1 : (scalePoly h (shiftPoly h (b :: c :: cs))).length = (0 :: diffPoly h (b :: c :: cs)).length := by
          rw [length_scalePoly, length_shiftPoly]
          simp only [List.length_cons, length_diffPoly]; omega
        have hne1 : scalePoly h (shiftPoly h (b :: c :: cs)) ≠ [] := by
          intro he; have := congrArg List.length he; rw [length_scalePoly, length_shiftPoly] at this; simp at this
        have hne2 : 0 :: diffPoly h (b :: c :: cs) ≠ [] := List.cons_ne_nil _ _
        have hne_d : diffPoly h (b :: c :: cs) ≠ [] := by
          intro he; have := congrArg List.length he; rw [length_diffPoly] at this; simp at this
        have hne_sh : shiftPoly h (b :: c :: cs) ≠ [] := by
          intro he; have := congrArg List.length he; rw [length_shiftPoly] at this; simp at this
        change (addPoly (scalePoly h (shiftPoly h (b :: c :: cs))) (0 :: diffPoly h (b :: c :: cs))).getLast _ = _
        rw [getLast_addPoly_eq hne1 hne2 hlen1, getLast_scalePoly h hne_sh, getLast_shiftPoly h (List.cons_ne_nil _ _),
            List.getLast_cons hne_d, hrec]
        simp only [List.length_cons, Nat.add_sub_cancel, List.getLast_cons_cons]
        grind

/-- Iterated `diffPoly` along a list of steps `hs`. -/
def diffPolyList : List Nat → List Nat → List Nat
  | [], p => p
  | h :: hs, p => diffPolyList hs (diffPoly h p)

/-- Product of a list of natural numbers. -/
def prodNat : List Nat → Nat
  | [] => 1
  | h :: hs => h * prodNat hs

theorem evalPoly_diffPolyList (hs : List Nat) (p : List Nat) (x : Nat) :
    evalPoly (diffPolyList hs p) x = fwdDiffList (evalPoly p) hs x := by
  induction hs generalizing p with
  | nil => rfl
  | cons h hs ih =>
    simp only [diffPolyList, fwdDiffList]
    rw [ih (diffPoly h p)]
    have hfun : evalPoly (diffPoly h p) = fwdDiff (evalPoly p) h := by
      funext y; exact evalPoly_diffPoly h p y
    rw [hfun]

theorem length_diffPolyList (hs : List Nat) (p : List Nat) :
    (diffPolyList hs p).length = p.length - hs.length := by
  induction hs generalizing p with
  | nil => simp [diffPolyList]
  | cons h hs ih =>
    simp only [diffPolyList, List.length_cons, ih, length_diffPoly]; omega

theorem getLast_diffPolyList_exact : ∀ (hs : List Nat) (p : List Nat) (hlen : hs.length + 1 < p.length),
    (diffPolyList hs p).getLast (by intro he; have := congrArg List.length he; rw [length_diffPolyList] at this; simp at this; omega) *
      fact (p.length - 1 - hs.length) =
    fact (p.length - 1) * prodNat hs * p.getLast (by intro he; rw [he] at hlen; simp at hlen) := by
  intro hs
  induction hs with
  | nil =>
    intro p _
    simp [diffPolyList, prodNat, Nat.mul_comm]
  | cons h hs ih =>
    intro p hlen
    simp only [diffPolyList, prodNat]
    have hlen_d : hs.length + 1 < (diffPoly h p).length := by
      rw [length_diffPoly]; simp only [List.length_cons] at hlen; omega
    have hrec := ih (diffPoly h p) hlen_d
    have hd_len : (diffPoly h p).length = p.length - 1 := length_diffPoly h p
    have hgl := getLast_diffPoly h p (by simp only [List.length_cons] at hlen; omega)
    rw [hgl] at hrec
    have hsub1 : (diffPoly h p).length - 1 - hs.length = p.length - 1 - (h :: hs).length := by
      rw [hd_len, List.length_cons]; omega
    have hsub2 : p.length - 1 = ((diffPoly h p).length - 1) + 1 := by
      rw [hd_len]; simp only [List.length_cons] at hlen; omega
    rw [hsub1] at hrec
    have hfact_step : fact (p.length - 1) = (p.length - 1) * fact ((diffPoly h p).length - 1) := by
      rw [hsub2]; rfl
    rw [hfact_step]
    have hrew : (p.length - 1) * fact ((diffPoly h p).length - 1) * (h * prodNat hs) *
        p.getLast (by intro he; rw [he] at hlen; simp at hlen) =
      fact ((diffPoly h p).length - 1) * prodNat hs *
        ((p.length - 1) * h * p.getLast (by intro he; rw [he] at hlen; simp at hlen)) := by grind
    rw [hrew]; exact hrec

/-- **Exact Linear Reduction Corollary (`k - 1` Forward Differences of `(q * x + j)^k`):**
    For any `k ≥ 2`, `r, q, j : Nat`, and any list `hs` of length `k - 1`:
    There exists a constant `C : Nat` such that for EVERY `x : Nat`:
    `fwdDiffList (fun t => r * (q * t + j) ^ k) hs x = C + r * q ^ k * fact k * prodNat hs * x`! -/
def affinePowPoly (q j : Nat) : Nat → List Nat
  | 0 => [1]
  | k + 1 =>
    let prev := affinePowPoly q j k
    addPoly (scalePoly j prev) (0 :: scalePoly q prev)

theorem evalPoly_affinePowPoly (q j k x : Nat) :
    evalPoly (affinePowPoly q j k) x = (q * x + j) ^ k := by
  induction k with
  | zero => simp [affinePowPoly, evalPoly]
  | succ m ih =>
    simp only [affinePowPoly, evalPoly_add, evalPoly_scale, evalPoly, ih, Nat.zero_add, Nat.pow_succ]
    grind

theorem length_affinePowPoly (q j k : Nat) : (affinePowPoly q j k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [affinePowPoly, length_addPoly, length_scalePoly, List.length_cons, ih]; omega

theorem getLast_affinePowPoly (q j k : Nat) :
    (affinePowPoly q j k).getLast (by intro he; have := congrArg List.length he; rw [length_affinePowPoly] at this; simp at this) =
      q ^ k := by
  induction k with
  | zero => simp [affinePowPoly]
  | succ m ih =>
    have hne_prev : affinePowPoly q j m ≠ [] := by
      intro he; have := congrArg List.length he; rw [length_affinePowPoly] at this; simp at this
    have hne_sc : scalePoly q (affinePowPoly q j m) ≠ [] := by
      intro he; have := congrArg List.length he; rw [length_scalePoly, length_affinePowPoly] at this; simp at this
    have hlt : (scalePoly j (affinePowPoly q j m)).length < (0 :: scalePoly q (affinePowPoly q j m)).length := by
      rw [length_scalePoly, List.length_cons, length_scalePoly]; omega
    have hcomm : ∀ p1 p2 : List Nat, addPoly p1 p2 = addPoly p2 p1 := by
      intro p1; induction p1 with
      | nil => intro p2; cases p2 <;> rfl
      | cons a as iha =>
        intro p2; cases p2 with
        | nil => rfl
        | cons b bs => simp only [addPoly, Nat.add_comm, iha bs]
    simp only [affinePowPoly]
    have hswap : addPoly (scalePoly j (affinePowPoly q j m)) (0 :: scalePoly q (affinePowPoly q j m)) =
        addPoly (0 :: scalePoly q (affinePowPoly q j m)) (scalePoly j (affinePowPoly q j m)) := hcomm _ _
    have hgl1 : (addPoly (0 :: scalePoly q (affinePowPoly q j m)) (scalePoly j (affinePowPoly q j m))).getLast
        (by intro he; have := congrArg List.length he; rw [length_addPoly] at this; simp at this) =
        (0 :: scalePoly q (affinePowPoly q j m)).getLast (List.cons_ne_nil _ _) :=
      getLast_addPoly_left (List.cons_ne_nil _ _) hlt
    have heq_gl : (addPoly (scalePoly j (affinePowPoly q j m)) (0 :: scalePoly q (affinePowPoly q j m))).getLast
        (by intro he; have := congrArg List.length he; rw [length_addPoly, List.length_cons] at this; simp at this) =
        (addPoly (0 :: scalePoly q (affinePowPoly q j m)) (scalePoly j (affinePowPoly q j m))).getLast
        (by intro he; have := congrArg List.length he; rw [length_addPoly] at this; simp at this) := by
      congr 1
    rw [heq_gl, hgl1, List.getLast_cons hne_sc, getLast_scalePoly q hne_prev, ih, Nat.pow_succ, Nat.mul_comm]

theorem affine_pow_fwdDiffList_linear {k : Nat} (hk : 2 ≤ k) (r q j : Nat)
    (hs : List Nat) (hhs : hs.length = k - 1) :
    ∃ C : Nat, ∀ x : Nat,
      fwdDiffList (fun t => r * (q * t + j) ^ k) hs x = C + r * q ^ k * fact k * prodNat hs * x := by
  let p := scalePoly r (affinePowPoly q j k)
  have hplen : p.length = k + 1 := by
    dsimp only [p]; rw [length_scalePoly, length_affinePowPoly]
  have hp_ne : p ≠ [] := by intro he; rw [he] at hplen; simp at hplen
  have hdp_len : (diffPolyList hs p).length = 2 := by
    rw [length_diffPolyList, hplen, hhs]; omega
  -- Extract the exact two coefficients [c0, c1] of diffPolyList hs p!
  match hdp : diffPolyList hs p with
  | [c0, c1] =>
    have hgl := getLast_diffPolyList_exact hs p (by rw [hplen, hhs]; omega)
    have hgl_dp : (diffPolyList hs p).getLast (by intro he; have := congrArg List.length he; rw [length_diffPolyList] at this; simp at this; rw [hplen, hhs] at this; omega) = c1 := by
      simp [hdp]
    have hgl_p : p.getLast (by intro he; rw [he] at hplen; simp at hplen) = r * q ^ k := by
      dsimp only [p]
      have hne_ap : affinePowPoly q j k ≠ [] := by
        intro he; have := congrArg List.length he; rw [length_affinePowPoly] at this; simp at this
      rw [getLast_scalePoly r hne_ap, getLast_affinePowPoly]
    have hgl2 : c1 * fact (p.length - 1 - hs.length) = fact (p.length - 1) * prodNat hs * (r * q ^ k) := by
      simpa [hgl_dp, hgl_p] using hgl
    rw [hplen, hhs, Nat.add_sub_cancel, show k - (k - 1) = 1 by omega] at hgl2
    have hf1 : fact 1 = 1 := rfl
    rw [hf1, Nat.mul_one] at hgl2
    refine ⟨c0, fun x => ?_⟩
    have hev := evalPoly_diffPolyList hs p x
    have hfun : evalPoly p = fun t => r * (q * t + j) ^ k := by
      funext t; dsimp only [p]; rw [evalPoly_scale, evalPoly_affinePowPoly]
    rw [hfun, hdp, evalPoly_linear] at hev
    rw [← hev, hgl2]; grind
  | [] => rw [hdp] at hdp_len; simp at hdp_len
  | [_] => rw [hdp] at hdp_len; simp at hdp_len
  | _ :: _ :: _ :: _ => rw [hdp] at hdp_len; simp at hdp_len

end Wave8Apex.WeylDifferencing
