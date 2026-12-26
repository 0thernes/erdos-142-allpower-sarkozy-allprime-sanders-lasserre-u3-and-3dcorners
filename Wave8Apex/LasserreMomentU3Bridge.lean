/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Wave8Apex.FpVectorSpace

/-!
# Pillar 4 (`R368` — Closing Blindspot `B23`):
# All-`k`, All-Prime Convex Hierarchy Separation (`SOS_2 < SA_k = LP_1`)
# and Degree-3 / Degree-4 Lasserre SOS `→` Exact Gowers `U^2` / `U^3` Bridges

Zero Mathlib, zero floats, zero `sorry`, zero `native_decide`, zero `maxHeartbeats` overrides.

## Principal Results
1. **Universal Level-`k` Sherali–Adams Blindness (`sa_k_blindness_all_k_all_prime`)**:
   For EVERY `k ≥ 3` and EVERY prime `p ≥ k`, the full level-`k` Sherali–Adams LP relaxation
   for cyclic `k`-APs on `ℤ/pℤ` admits an exact family of locally consistent probability
   distributions on `{0, 1}^|T|` (all `|T| ≤ k`) assigning probability `0` to `1^k` on every
   `k`-AP and achieving value `(k - 1) / k = LP_1(k, p)`.
2. **Exact Degree-2 Lasserre PSD Value & Strict Separation (`sos2_kap_upper_all_k_all_prime`,
   `sos2_kap_exact_witness_all_k_all_prime`, `convex_hierarchy_strict_separation_all_k_all_prime`)**:
   For EVERY `k ≥ 3` and EVERY prime `p > k`, EVERY (arbitrary, non-symmetric) degree-2
   Lasserre PSD moment matrix `M_1 ≽ 0` satisfying the pairwise `k`-AP linearization has
   density at most `(k - 2) / (k - 1) + 1 / (p * (k - 1))`, this bound is attained by an
   explicit exact-SOS PSD moment matrix, and it strictly beats full level-`k` Sherali–Adams:
   `SOS_2(k, p) = (p*(k - 2) + 1) / (p*(k - 1)) < (k - 1) / k = SA_k(k, p) = LP_1(k, p)`.
3. **Exact Integer Gowers `U^2` / `U^3` Engine on `ℤ/pℤ`**:
   Exact integer `u2Norm4Zp`, `u3Norm8Zp`, monotonicity `U^2_4(f)^2 ≤ p^2 * U^3_8(f)`
   (`gowers_u2_le_u3_zp`), 3-point Generalized von Neumann (`gvn_3pt_u2_zp`), and 4-point
   Generalized von Neumann (`gvn_4pt_u3_zp`).
4. **Degree-3 Lasserre SOS `→ U^2` Bridge for 4-APs (`lasserre_deg3_4ap_forces_u2_zp`)**:
   For EVERY prime `p ≥ 5` and EVERY 4-AP-free `A ⊆ ℤ/pℤ` with `2 * |A| > p`, the degree-3
   nonnegative SOS polynomial `Q_4(c) = (3 - c)(c - 1)(c - 2) / 6 = 1 - e_1 + e_2 - e_3 ≥ 0`
   breaks the `SOS_2` `2/3` barrier all the way to `1/2` and unconditionally forces
   `((2*|A| - p) * ((p - |A|)^2 + |A|^2 - p))^4 ≤ 256 * |A|^5 * U^2_4(p · 1_A - |A|)`.
5. **Degree-4 Lasserre SOS `→ U^3` Bridge for 5-APs (`lasserre_deg4_5ap_forces_u3_zp`)**:
   For EVERY prime `p ≥ 5` and EVERY 5-AP-free `A ⊆ ℤ/pℤ` with `2 * |A| ≥ p + 2`, the degree-4
   nonnegative SOS polynomial `P_5(c) = c(4 - c)(c - 2)(c - 3) / 6 = e_1 - 2e_2 + 3e_3 - 4e_4 ≥ 0`
   breaks the `SOS_2` `3/4` barrier all the way to `1/2` and unconditionally forces
   `(5 * |A| * ((2*|A| - p) * ((p - |A|)^2 + |A|^2) - p^2))^8 ≤ 70^8 * p^20 * U^3_8(p · 1_A - |A|)`.
-/

namespace Wave8Apex.LasserreMomentU3Bridge

open Wave8Apex
open Wave8Apex.RationalDFT
open Wave8Apex.FpVectorSpace

/-! ### Section 1: Exact Integer Summation, Cauchy–Schwarz, & `ℤ/pℤ` Modular Bijections -/

def zSum {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + zSum xs f

theorem zSum_congr {α : Type} (l : List α) {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    zSum l f = zSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [zSum]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem zSum_add {α : Type} (l : List α) (f g : α → Int) :
    zSum l (fun x => f x + g x) = zSum l f + zSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [zSum, ih]; omega

theorem zSum_sub {α : Type} (l : List α) (f g : α → Int) :
    zSum l (fun x => f x - g x) = zSum l f - zSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [zSum, ih]; omega

theorem zSum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    zSum l (fun x => c * f x) = c * zSum l f := by
  induction l with
  | nil => simp [zSum]
  | cons x xs ih => simp only [zSum, ih, Int.mul_add]

theorem zSum_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    zSum l (fun x => f x * c) = zSum l f * c := by
  induction l with
  | nil => simp [zSum]
  | cons x xs ih => simp only [zSum, ih, Int.add_mul]

theorem zSum_const {α : Type} (l : List α) (c : Int) :
    zSum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [zSum]
  | cons x xs ih =>
    simp only [zSum, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul, Int.add_comm]

theorem zSum_zero {α : Type} (l : List α) : zSum l (fun _ => 0) = 0 := by
  rw [zSum_const, Int.mul_zero]

theorem zSum_nonneg {α : Type} (l : List α) {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ zSum l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [zSum]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem zSum_le_zSum {α : Type} (l : List α) {f g : α → Int} (h : ∀ x ∈ l, f x ≤ g x) :
    zSum l f ≤ zSum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [zSum]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem zSum_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    zSum (l1 ++ l2) f = zSum l1 f + zSum l2 f := by
  induction l1 with
  | nil => simp [zSum]
  | cons x xs ih => simp only [List.cons_append, zSum, ih]; omega

theorem zSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    zSum la (fun a => zSum lb (fun b => f a b)) =
    zSum lb (fun b => zSum la (fun a => f a b)) := by
  induction la with
  | nil => simp [zSum, zSum_zero]
  | cons a as iha => simp only [zSum, iha, zSum_add]

theorem zSum_perm {α : Type} {l1 l2 : List α} (hperm : l1.Perm l2) (f : α → Int) :
    zSum l1 f = zSum l2 f := by
  induction hperm with
  | nil => rfl
  | cons x _ ih => simp only [zSum, ih]
  | swap x y xs => simp only [zSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem zSum_map {α β : Type} (l : List α) (σ : α → β) (f : β → Int) :
    zSum (l.map σ) f = zSum l (fun x => f (σ x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, zSum, ih]

theorem zSum_reindex_range (P : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ x, x < P → σ x < P) (hτ : ∀ y, y < P → τ y < P)
    (hστ : ∀ x, x < P → τ (σ x) = x) (hτσ : ∀ y, y < P → σ (τ y) = y)
    (f : Nat → Int) :
    zSum (List.range P) (fun x => f (σ x)) = zSum (List.range P) f := by
  rw [← zSum_map]
  apply zSum_perm
  have hnd1 : ((List.range P).map σ).Nodup := by
    have hmap : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < P) → (l.map σ).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd hlt
        rw [List.map_cons, List.nodup_cons]
        have hxlt : x < P := hlt x (List.mem_cons_self ..)
        have hxsl : ∀ y ∈ xs, y < P := fun y hy => hlt y (List.mem_cons_of_mem x hy)
        constructor
        · intro hmem; rw [List.mem_map] at hmem
          rcases hmem with ⟨y, hy, hyx⟩
          have h1 := congrArg τ hyx
          rw [hστ y (hxsl y hy), hστ x hxlt] at h1
          subst h1; exact (List.nodup_cons.mp hnd).1 hy
        · exact ih (List.nodup_cons.mp hnd).2 hxsl
    exact hmap (List.range P) List.nodup_range (fun x hx => List.mem_range.mp hx)
  exact (List.perm_ext_iff_of_nodup hnd1 List.nodup_range).mpr fun y => by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hσ x hx
    · intro hy; exact ⟨τ y, hτ y hy, hτσ y hy⟩

/-- Exact Lagrange / Cauchy–Schwarz identity over `Int`:
    `(∑ f g)^2 ≤ (∑ f^2) * (∑ g^2)`. -/
theorem zSum_cauchy_schwarz {α : Type} (l : List α) (f g : α → Int) :
    zSum l (fun x => f x * g x) * zSum l (fun x => f x * g x) ≤
    zSum l (fun x => f x * f x) * zSum l (fun x => g x * g x) := by
  have hdiff : zSum l (fun x => zSum l (fun y =>
      (f x * g y - f y * g x) * (f x * g y - f y * g x))) =
      2 * (zSum l (fun x => f x * f x) * zSum l (fun x => g x * g x) -
           zSum l (fun x => f x * g x) * zSum l (fun x => f x * g x)) := by
    have hstep1 : ∀ x : α, zSum l (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x)) =
        f x * f x * zSum l (fun y => g y * g y) -
        2 * (f x * g x) * zSum l (fun y => f y * g y) +
        g x * g x * zSum l (fun y => f y * f y) := by
      intro x
      have hexp : ∀ y ∈ l, (f x * g y - f y * g x) * (f x * g y - f y * g x) =
          (f x * f x * (g y * g y) - 2 * (f x * g x) * (f y * g y)) + g x * g x * (f y * f y) := by
        intro y _; grind
      rw [zSum_congr l hexp, zSum_add, zSum_sub, zSum_mul_left, zSum_mul_left, zSum_mul_left]
    rw [zSum_congr l (fun x _ => hstep1 x), zSum_add, zSum_sub,
        zSum_mul_right, zSum_mul_right, zSum_mul_right, zSum_mul_left]
    grind
  have hnn : 0 ≤ zSum l (fun x => zSum l (fun y =>
      (f x * g y - f y * g x) * (f x * g y - f y * g x))) :=
    zSum_nonneg l fun x _ => zSum_nonneg l fun y _ => int_sq_nonneg _
  omega

theorem zSum_sq_le_len_mul {α : Type} (l : List α) (f : α → Int) :
    zSum l f * zSum l f ≤ (l.length : Int) * zSum l (fun x => f x * f x) := by
  have hcs := zSum_cauchy_schwarz l (fun _ => 1) f
  have h1 : zSum l (fun x => (1 : Int) * f x) = zSum l f :=
    zSum_congr l fun x _ => Int.one_mul (f x)
  have h2 : zSum l (fun _ => (1 : Int) * 1) = (l.length : Int) := by
    rw [show (1 : Int) * 1 = 1 by decide, zSum_const, Int.mul_one]
  rw [h1, h2] at hcs; exact hcs

theorem zSum_pow4_le_len3_mul {α : Type} (l : List α) (f : α → Int) :
    let S := zSum l f
    (S * S) * (S * S) ≤
      (l.length : Int) * (l.length : Int) * (l.length : Int) *
      zSum l (fun x => (f x * f x) * (f x * f x)) := by
  dsimp only
  have h1 := zSum_sq_le_len_mul l f
  have h2 := zSum_sq_le_len_mul l (fun x => f x * f x)
  have hlen : (0 : Int) ≤ (l.length : Int) := Int.natCast_nonneg _
  have hS2_nn : 0 ≤ zSum l f * zSum l f := int_sq_nonneg _
  have hsq : (zSum l f * zSum l f) * (zSum l f * zSum l f) ≤
      ((l.length : Int) * zSum l (fun x => f x * f x)) *
      ((l.length : Int) * zSum l (fun x => f x * f x)) :=
    Int.mul_le_mul h1 h1 hS2_nn (Int.mul_nonneg hlen (zSum_nonneg l fun _ _ => int_sq_nonneg _))
  have hre : ((l.length : Int) * zSum l (fun x => f x * f x)) *
      ((l.length : Int) * zSum l (fun x => f x * f x)) =
      ((l.length : Int) * (l.length : Int)) *
      (zSum l (fun x => f x * f x) * zSum l (fun x => f x * f x)) := by grind
  rw [hre] at hsq
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg hlen hlen)
  have hre2 : (l.length : Int) * (l.length : Int) *
      ((l.length : Int) * zSum l (fun x => (f x * f x) * (f x * f x))) =
      (l.length : Int) * (l.length : Int) * (l.length : Int) *
      zSum l (fun x => (f x * f x) * (f x * f x)) := by grind
  rw [hre2] at h3
  exact Int.le_trans hsq h3

theorem int_pow_le_pow_of_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ m : Nat, a ^ m ≤ b ^ m := by
  intro m; induction m with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have ha_k : 0 ≤ a ^ k := Int.pow_nonneg ha
    exact Int.mul_le_mul ih hab ha (Int.le_trans ha_k ih)

theorem int_sq_le_of_abs_le {a B : Int} (h1 : -B ≤ a) (h2 : a ≤ B) : a * a ≤ B * B := by
  have h : 0 ≤ (B - a) * (B + a) := Int.mul_nonneg (by omega) (by omega)
  grind

theorem int_pow4_eq (z : Int) : z ^ 4 = (z * z) * (z * z) := by
  simp only [Int.pow_succ, Int.pow_zero]; grind

theorem int_pow8_eq (z : Int) : z ^ 8 = ((z * z) * (z * z)) * ((z * z) * (z * z)) := by
  simp only [Int.pow_succ, Int.pow_zero]; grind

/-- Modular bijections on `List.range p` for prime `p`. -/
theorem zpShift_reindex {p : Nat} (hp : 1 ≤ p) (c : Nat) (f : Nat → Int) :
    zSum (List.range p) (fun x => f ((x + c) % p)) = zSum (List.range p) f := by
  let c' := c % p
  have hcongr : ∀ x ∈ List.range p, f ((x + c) % p) = f ((x + c') % p) := by
    intro x _; congr 1; dsimp only [c']; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [zSum_congr (List.range p) hcongr]
  refine zSum_reindex_range p (fun x => (x + c') % p) (fun y => (y + (p - c')) % p)
    (fun x _ => Nat.mod_lt _ (by omega)) (fun y _ => Nat.mod_lt _ (by omega)) ?_ ?_ f
  · intro x hx
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hc' : c' < p := Nat.mod_lt c (by omega)
    rw [show c' + (p - c') = p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · intro y hy
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hc' : c' < p := Nat.mod_lt c (by omega)
    rw [show p - c' + c' = p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

theorem zpShift_reindex_qrat {p : Nat} (hp : 1 ≤ p) (c : Nat) (f : Nat → QRat) :
    rSum (List.range p) (fun x => f ((x + c) % p)) ≈q rSum (List.range p) f := by
  let c' := c % p
  have hcongr : ∀ x ∈ List.range p, f ((x + c) % p) ≈q f ((x + c') % p) := by
    intro x _; have : (x + c) % p = (x + c') % p := by
      dsimp only [c']; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this]; exact QRat.eqv_refl _
  refine QRat.eqv_trans (rSum_eqv_congr (List.range p) hcongr) ?_
  refine rSum_reindex_range p (fun x => (x + c') % p) (fun y => (y + (p - c')) % p)
    (fun x _ => Nat.mod_lt _ (by omega)) (fun y _ => Nat.mod_lt _ (by omega)) ?_ ?_ f
  · intro x hx
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hc' : c' < p := Nat.mod_lt c (by omega)
    rw [show c' + (p - c') = p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · intro y hy
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hc' : c' < p := Nat.mod_lt c (by omega)
    rw [show p - c' + c' = p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

theorem zpScale_reindex {p a : Nat} (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) (f : Nat → Int) :
    zSum (List.range p) (fun x => f ((a * x) % p)) = zSum (List.range p) f := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let inv := fpInv p a
  have hmul : (a * inv) % p = 1 := fpInv_mul_mod hp ha1 hap
  have hmul' : (inv * a) % p = 1 := by rw [Nat.mul_comm]; exact hmul
  refine zSum_reindex_range p (fun x => (a * x) % p) (fun y => (inv * y) % p)
    (fun x _ => Nat.mod_lt _ (by omega)) (fun y _ => Nat.mod_lt _ (by omega)) ?_ ?_ f
  · intro x hx
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (inv * a) x p, hmul', Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  · intro y hy
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (a * inv) y p, hmul, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]

theorem zpScale_reindex_qrat {p a : Nat} (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) (f : Nat → QRat) :
    rSum (List.range p) (fun x => f ((a * x) % p)) ≈q rSum (List.range p) f := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let inv := fpInv p a
  have hmul : (a * inv) % p = 1 := fpInv_mul_mod hp ha1 hap
  have hmul' : (inv * a) % p = 1 := by rw [Nat.mul_comm]; exact hmul
  refine rSum_reindex_range p (fun x => (a * x) % p) (fun y => (inv * y) % p)
    (fun x _ => Nat.mod_lt _ (by omega)) (fun y _ => Nat.mod_lt _ (by omega)) ?_ ?_ f
  · intro x hx
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (inv * a) x p, hmul', Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  · intro y hy
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (a * inv) y p, hmul, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]

theorem zpNeg_reindex {p : Nat} (hp : 1 ≤ p) (f : Nat → Int) :
    zSum (List.range p) (fun x => f ((p - x) % p)) = zSum (List.range p) f := by
  refine zSum_reindex_range p (fun x => (p - x) % p) (fun x => (p - x) % p)
    (fun x _ => Nat.mod_lt _ (by omega)) (fun x _ => Nat.mod_lt _ (by omega)) ?_ ?_ f
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Nat.mod_eq_of_lt (by omega : p - x < p), show p - (p - x) = x by omega, Nat.mod_eq_of_lt hx]
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Nat.mod_eq_of_lt (by omega : p - x < p), show p - (p - x) = x by omega, Nat.mod_eq_of_lt hx]

theorem zpShift_left_reindex {p : Nat} (hp : 1 ≤ p) (c : Nat) (f : Nat → Int) :
    zSum (List.range p) (fun x => f ((c + x) % p)) = zSum (List.range p) f := by
  rw [zSum_congr (List.range p) (fun x _ => by rw [Nat.add_comm c x])]
  exact zpShift_reindex hp c f

theorem prime_mul_mod_ne_zero {p a b : Nat} (hp : IsPrimeNat p)
    (ha1 : 1 ≤ a) (hap : a < p) (hb1 : 1 ≤ b) (hbp : b < p) : (a * b) % p ≠ 0 := by
  intro h0
  have hinv := fpInv_mul_mod hp ha1 hap
  have h1 : b % p = ((fpInv p a * a) % p * b) % p := by
    rw [Nat.mul_comm (fpInv p a) a, hinv, Nat.one_mul]
  have h2 : ((fpInv p a * a) % p * b) % p = (fpInv p a * ((a * b) % p)) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h2, h0, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hbp] at h1
  omega

theorem zp_mod_add_cancel {p c u v : Nat} (hp : 1 ≤ p)
    (huv : (u + c) % p = (v + c) % p) : u % p = v % p := by
  have hlt1 : u % p < p := Nat.mod_lt u (by omega)
  have hlt2 : v % p < p := Nat.mod_lt v (by omega)
  have hltc : c % p < p := Nat.mod_lt c (by omega)
  rw [Nat.add_mod u c, Nat.add_mod v c] at huv
  have hstep : ∀ s : Nat, s < 2 * p → s % p = if s < p then s else s - p := by
    intro s hs; split
    · rename_i hlt; exact Nat.mod_eq_of_lt hlt
    · rename_i hge
      have hsub : s = (s - p) + p := by omega
      conv => lhs; rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hstep (u % p + c % p) (by omega), hstep (v % p + c % p) (by omega)] at huv
  split at huv <;> split at huv <;> omega

/-- Exact range-splitting helper: `List.range p = 0 :: nonzero` (`1..p-1`). -/
def nzRange (p : Nat) : List Nat := (List.range p).tail

theorem range_eq_zero_cons_nzRange {p : Nat} (hp : 1 ≤ p) :
    List.range p = 0 :: nzRange p := by
  cases p with
  | zero => omega
  | succ m =>
    have h : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
    unfold nzRange; rw [h]; rfl

theorem mem_nzRange_iff {p d : Nat} (hp : 1 ≤ p) :
    d ∈ nzRange p ↔ 1 ≤ d ∧ d < p := by
  cases p with
  | zero => omega
  | succ m =>
    have h : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
    unfold nzRange; rw [h, List.tail_cons, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; rw [List.mem_range] at ha; omega
    · intro hd; refine ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩

theorem nzRange_length {p : Nat} (hp : 1 ≤ p) : (nzRange p).length = p - 1 := by
  have h := congrArg List.length (range_eq_zero_cons_nzRange hp)
  rw [List.length_range, List.length_cons] at h; omega

theorem zSum_range_eq_zero_add_nz {p : Nat} (hp : 1 ≤ p) (f : Nat → Int) :
    zSum (List.range p) f = f 0 + zSum (nzRange p) f := by
  conv => lhs; rw [range_eq_zero_cons_nzRange hp]
  rfl

theorem rSum_range_eq_zero_add_nz {p : Nat} (hp : 1 ≤ p) (f : Nat → QRat) :
    rSum (List.range p) f ≈q f 0 + rSum (nzRange p) f := by
  conv => lhs; rw [range_eq_zero_cons_nzRange hp]
  exact QRat.eqv_refl _

/-- Exact pair bijection over `ℤ/pℤ`: for prime `p` and distinct offsets `r, s < p`,
    summing `F((a + r*d)%p, (a + s*d)%p)` over `a < p, 1 ≤ d < p` equals
    summing `F(u, v)` over ALL ordered pairs `u < p, v < p, u ≠ v`! -/
theorem zp_ordered_pair_sum_qrat {p r s : Nat} (hp : IsPrimeNat p)
    (hr : r < p) (hs : s < p) (hne : r ≠ s) (F : Nat → Nat → QRat) :
    rSum (List.range p) (fun a => rSum (nzRange p) (fun d => F ((a + r * d) % p) ((a + s * d) % p))) ≈q
    rSum (List.range p) (fun u => rSum (List.range p) (fun v => if u == v then QRat.zero else F u v)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  -- Swap sums to outer `d ∈ nzRange p`, inner `a < p`, then shift `u = (a + r*d) % p`!
  have h1 := rSum_swap (List.range p) (nzRange p) (fun a d => F ((a + r * d) % p) ((a + s * d) % p))
  -- Compute delta := (s + p - r) % p ∈ [1, p-1]!
  let δ := (s + p - r) % p
  have hδ1 : 1 ≤ δ := by
    dsimp only [δ]
    by_cases hrs : r < s
    · rw [show s + p - r = (s - r) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : s + p - r < p)]; omega
  have hδp : δ < p := Nat.mod_lt _ (by omega)
  have hmod_step : ∀ a d : Nat, ((a + r * d) % p + δ * d) % p = (a + s * d) % p := by
    intro a d
    have h1' : (r + δ) % p = s := by
      dsimp only [δ]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r + (s + p - r) = s + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul,
        Nat.add_mod a ((r + δ) * d), Nat.mul_mod (r + δ) d p, h1', ← Nat.mod_eq_of_lt hs, ← Nat.mul_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hs]
  -- For each fixed `d`, reindex `a ↦ u = (a + r*d) % p`!
  have h2 : rSum (nzRange p) (fun d => rSum (List.range p) (fun a => F ((a + r * d) % p) ((a + s * d) % p))) ≈q
      rSum (nzRange p) (fun d => rSum (List.range p) (fun u => F u ((u + δ * d) % p))) := by
    apply rSum_eqv_congr (nzRange p); intro d _
    have hrew : ∀ a ∈ List.range p, F ((a + r * d) % p) ((a + s * d) % p) ≈q
        F ((a + r * d) % p) (((a + r * d) % p + δ * d) % p) := by
      intro a _; rw [hmod_step a d]; exact QRat.eqv_refl _
    exact QRat.eqv_trans (rSum_eqv_congr (List.range p) hrew)
      (zpShift_reindex_qrat hp1 (r * d) (fun u => F u ((u + δ * d) % p)))
  -- Swap back to outer `u < p`, inner `d ∈ nzRange p`, then add `0` term (`d = 0`) and reindex `d' = (δ * d) % p`!
  have h3 := rSum_swap (nzRange p) (List.range p) (fun d u => F u ((u + δ * d) % p))
  have h4 : rSum (List.range p) (fun u => rSum (nzRange p) (fun d => F u ((u + δ * d) % p))) ≈q
      rSum (List.range p) (fun u => rSum (List.range p) (fun v => if u == v then QRat.zero else F u v)) := by
    apply rSum_eqv_congr (List.range p); intro u hu
    have hu_lt := List.mem_range.mp hu
    -- Pad `d = 0` with `QRat.zero` using `G(x) := if x == 0 then 0 else F u ((u + x) % p)`!
    let G : Nat → QRat := fun x => if x == 0 then QRat.zero else F u ((u + x) % p)
    have hpad : rSum (nzRange p) (fun d => F u ((u + δ * d) % p)) ≈q
        rSum (List.range p) (fun d => G ((δ * d) % p)) := by
      have hr0 := rSum_range_eq_zero_add_nz hp1 (fun d => G ((δ * d) % p))
      have hG0 : G ((δ * 0) % p) = QRat.zero := by simp [G]
      have hnz : ∀ d ∈ nzRange p, G ((δ * d) % p) ≈q F u ((u + δ * d) % p) := by
        intro d hd
        have hd_bd := (mem_nzRange_iff hp1).mp hd
        have hnz' : (δ * d) % p ≠ 0 := prime_mul_mod_ne_zero hp hδ1 hδp hd_bd.1 hd_bd.2
        have hmod : (u + (δ * d) % p) % p = (u + δ * d) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simp only [G, beq_iff_eq, hnz', ↓reduceIte, hmod]; exact QRat.eqv_refl _
      refine QRat.eqv_symm (QRat.eqv_trans hr0 ?_)
      rw [hG0]
      exact QRat.eqv_trans (QRat.zero_add_eqv _) (rSum_eqv_congr (nzRange p) hnz)
    -- Reindex `d ↦ x = (δ * d) % p`, then reindex `x ↦ v = (u + x) % p`!
    have hsc := zpScale_reindex_qrat hp hδ1 hδp G
    have hshift : rSum (List.range p) G ≈q
        rSum (List.range p) (fun v => if u == v then QRat.zero else F u v) := by
      have hrew : ∀ x ∈ List.range p, G x ≈q
          (if u == (x + u) % p then QRat.zero else F u ((x + u) % p)) := by
        intro x hx; have hx_lt := List.mem_range.mp hx
        have hiff : (u == (x + u) % p) = (x == 0) := by
          by_cases hx0 : x = 0
          · subst hx0; simp [Nat.mod_eq_of_lt hu_lt]
          · have hne' : u ≠ (x + u) % p := by
              intro heq
              by_cases hsum : x + u < p
              · rw [Nat.mod_eq_of_lt hsum] at heq; omega
              · have : (x + u) % p = x + u - p := by
                  have hsub : x + u = (x + u - p) + p := by omega
                  conv => lhs; rw [hsub]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [this] at heq; omega
            rw [beq_false_of_ne hne', beq_false_of_ne hx0]
        simp only [G, hiff, Nat.add_comm u x]; exact QRat.eqv_refl _
      exact QRat.eqv_trans (rSum_eqv_congr (List.range p) hrew)
        (zpShift_reindex_qrat hp1 u (fun v => if u == v then QRat.zero else F u v))
    exact QRat.eqv_trans hpad (QRat.eqv_trans hsc hshift)
  exact QRat.eqv_trans h1 (QRat.eqv_trans h2 (QRat.eqv_trans h3 h4))

/-- Integer version of the exact ordered-pair bijection over `ℤ/pℤ`. -/
theorem zp_ordered_pair_sum_int {p r s : Nat} (hp : IsPrimeNat p)
    (hr : r < p) (hs : s < p) (hne : r ≠ s) (F : Nat → Nat → Int) :
    zSum (List.range p) (fun a => zSum (nzRange p) (fun d => F ((a + r * d) % p) ((a + s * d) % p))) =
    zSum (List.range p) (fun u => zSum (List.range p) (fun v => if u == v then 0 else F u v)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  rw [zSum_swap]
  let δ := (s + p - r) % p
  have hδ1 : 1 ≤ δ := by
    dsimp only [δ]
    by_cases hrs : r < s
    · rw [show s + p - r = (s - r) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : s + p - r < p)]; omega
  have hδp : δ < p := Nat.mod_lt _ (by omega)
  have hmod_step : ∀ a d : Nat, ((a + r * d) % p + δ * d) % p = (a + s * d) % p := by
    intro a d
    have h1' : (r + δ) % p = s := by
      dsimp only [δ]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r + (s + p - r) = s + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul,
        Nat.add_mod a ((r + δ) * d), Nat.mul_mod (r + δ) d p, h1', ← Nat.mod_eq_of_lt hs, ← Nat.mul_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hs]
  have h2 : zSum (nzRange p) (fun d => zSum (List.range p) (fun a => F ((a + r * d) % p) ((a + s * d) % p))) =
      zSum (nzRange p) (fun d => zSum (List.range p) (fun u => F u ((u + δ * d) % p))) := by
    apply zSum_congr (nzRange p); intro d _
    rw [zSum_congr (List.range p) (fun a _ => by rw [← hmod_step a d])]
    exact zpShift_reindex hp1 (r * d) (fun u => F u ((u + δ * d) % p))
  rw [h2, zSum_swap]
  apply zSum_congr (List.range p); intro u hu
  have hu_lt := List.mem_range.mp hu
  let G : Nat → Int := fun x => if x == 0 then 0 else F u ((u + x) % p)
  have hpad : zSum (nzRange p) (fun d => F u ((u + δ * d) % p)) =
      zSum (List.range p) (fun d => G ((δ * d) % p)) := by
    rw [zSum_range_eq_zero_add_nz hp1]
    have hG0 : G ((δ * 0) % p) = 0 := by simp [G]
    rw [hG0, Int.zero_add]
    apply zSum_congr (nzRange p); intro d hd
    have hd_bd := (mem_nzRange_iff hp1).mp hd
    have hnz' : (δ * d) % p ≠ 0 := prime_mul_mod_ne_zero hp hδ1 hδp hd_bd.1 hd_bd.2
    have hmod : (u + (δ * d) % p) % p = (u + δ * d) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simp only [G, beq_iff_eq, hnz', ↓reduceIte, hmod]
  rw [hpad, zpScale_reindex hp hδ1 hδp G]
  have hrew : ∀ x ∈ List.range p, G x =
      (if u == (x + u) % p then 0 else F u ((x + u) % p)) := by
    intro x hx; have hx_lt := List.mem_range.mp hx
    have hiff : (u == (x + u) % p) = (x == 0) := by
      by_cases hx0 : x = 0
      · subst hx0; simp [Nat.mod_eq_of_lt hu_lt]
      · have hne' : u ≠ (x + u) % p := by
          intro heq
          by_cases hsum : x + u < p
          · rw [Nat.mod_eq_of_lt hsum] at heq; omega
          · have : (x + u) % p = x + u - p := by
              have hsub : x + u = (x + u - p) + p := by omega
              conv => lhs; rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this] at heq; omega
        rw [beq_false_of_ne hne', beq_false_of_ne hx0]
    simp only [G, hiff, Nat.add_comm u x]
  rw [zSum_congr (List.range p) hrew]
  exact zpShift_reindex hp1 u (fun v => if u == v then 0 else F u v)

/-! ### Section 2: Universal Convex Hierarchy Separation `SOS_2 < SA_k = LP_1` (ALL `k ≥ 3`, ALL primes `p > k`) -/

/-- Exact rational level-1 LP feasibility for cyclic `k`-APs on `ℤ/pℤ`. -/
def ValidLP1 (p k : Nat) (x : Nat → QRat) : Prop :=
  (∀ i < p, QRat.zero ≤ x i ∧ x i ≤ QRat.one) ∧
  (∀ a < p, ∀ d, 1 ≤ d → d < p →
    rSum (List.range k) (fun j => x ((a + j * d) % p)) ≤ QRat.ofNat (k - 1))

/-- **Exact `LP_1` Value for ALL `k ≥ 3` and ALL primes `p ≥ k`**:
    Every feasible `LP_1` solution has `k * ∑_{i<p} x_i ≤ (k - 1) * p`,
    and the uniform vector `x_i = (k - 1) / k` attains exact equality! -/
theorem lp1_kap_exact_all_k_all_prime {p k : Nat} (hp : IsPrimeNat p) (hk : 3 ≤ k) (_hpk : k ≤ p) :
    (∀ x, ValidLP1 p k x → QRat.ofNat k * rSum (List.range p) x ≤ QRat.ofNat (p * (k - 1))) ∧
    (let xStar : Nat → QRat := fun _ => QRat.mkPos ((k - 1 : Nat) : Int) k (by omega)
     ValidLP1 p k xStar ∧
     QRat.ofNat k * rSum (List.range p) xStar ≈q QRat.ofNat (p * (k - 1))) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  constructor
  · intro x hx
    -- Average the `k`-AP constraint over `a < p` (for fixed `d = 1`)!
    have hsum := rSum_le_rSum (List.range p) (fun a ha =>
      hx.2 a (List.mem_range.mp ha) 1 (by omega) (by have := hp.1; omega))
    have hsw : rSum (List.range p) (fun a => rSum (List.range k) (fun j => x ((a + j * 1) % p))) ≈q
        QRat.ofNat k * rSum (List.range p) x := by
      have s1 := rSum_swap (List.range p) (List.range k) (fun a j => x ((a + j * 1) % p))
      have s2 : rSum (List.range k) (fun j => rSum (List.range p) (fun a => x ((a + j * 1) % p))) ≈q
          rSum (List.range k) (fun _ => rSum (List.range p) x) :=
        rSum_eqv_congr (List.range k) fun j _ => zpShift_reindex_qrat hp1 (j * 1) x
      have s3 := rSum_const (List.range k) (rSum (List.range p) x)
      rw [List.length_range] at s3
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    have hrhs : rSum (List.range p) (fun _ => QRat.ofNat (k - 1)) ≈q QRat.ofNat (p * (k - 1)) := by
      have s1 := rSum_const (List.range p) (QRat.ofNat (k - 1))
      rw [List.length_range] at s1
      have s2 : QRat.ofNat p * QRat.ofNat (k - 1) ≈q QRat.ofNat (p * (k - 1)) := by
        unfold QRat.eqv QRat.ofNat
        change ((p : Int) * ((k - 1 : Nat) : Int)) * 1 = ((p * (k - 1) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans s1 s2
    exact QRat.le_of_eqv_left (QRat.eqv_symm hsw) (QRat.le_of_eqv_right hsum hrhs)
  · dsimp only
    let cStar : QRat := QRat.mkPos ((k - 1 : Nat) : Int) k (by omega)
    constructor
    · refine ⟨fun _ _ => ⟨?_, ?_⟩, fun _ _ _ _ _ => ?_⟩
      · change (0 : Int) * (k : Int) ≤ ((k - 1 : Nat) : Int) * 1; omega
      · change ((k - 1 : Nat) : Int) * 1 ≤ (1 : Int) * (k : Int); omega
      · have h1 := rSum_const (List.range k) cStar
        rw [List.length_range] at h1
        have h2 : QRat.ofNat k * cStar ≈q QRat.ofNat (k - 1) := by
          unfold QRat.eqv QRat.ofNat cStar QRat.mkPos
          change ((k : Int) * ((k - 1 : Nat) : Int)) * 1 = ((k - 1 : Nat) : Int) * ((1 * k : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_of_eqv (QRat.eqv_trans h1 h2)
    · have h1 := rSum_const (List.range p) cStar
      rw [List.length_range] at h1
      have h2 : QRat.ofNat k * (QRat.ofNat p * cStar) ≈q QRat.ofNat (p * (k - 1)) := by
        unfold QRat.eqv QRat.ofNat cStar QRat.mkPos
        change ((k : Int) * ((p : Int) * ((k - 1 : Nat) : Int))) * 1 =
          ((p * (k - 1) : Nat) : Int) * ((1 * (1 * k) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h1) h2

/-- All Boolean vectors of length `m` (`{0, 1}^m`). -/
def bitVecs : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (bitVecs m).map (false :: ·) ++ (bitVecs m).map (true :: ·)

def bitWeight (v : List Bool) : Nat := (v.filter (· == true)).length

def allTrueAt (v : List Bool) (I : List Nat) : Bool :=
  I.all (fun idx => v.getD idx false)

/-- Local joint probability distribution characterization of **full level-`k` Sherali–Adams**
    (`ValidSAkLocal p k x y`):
    For EVERY `m ≤ k` and EVERY `Nodup` list `T` of length `m` in `[0, p)`, there exists a
    probability distribution `P_T` on `{0, 1}^m` whose exact marginals on every index subset
    `I ⊆ [0, m)` equal the global pseudo-moment `y (I.map (T.getD · 0))`, matching `y [i] = x i`
    and assigning probability `0` to `1^k` on every cyclic `k`-AP! -/
def ValidSAkLocal (p k : Nat) (x : Nat → QRat) (y : List Nat → QRat) : Prop :=
  (∀ i < p, y [i] ≈q x i) ∧
  (∀ (m : Nat) (T : List Nat), m ≤ k → T.length = m → T.Nodup → (∀ t ∈ T, t < p) →
    ∃ P : List Bool → QRat,
      (∀ v ∈ bitVecs m, QRat.zero ≤ P v) ∧
      rSum (bitVecs m) P ≈q QRat.one ∧
      (∀ I : List Nat, I.Nodup → (∀ idx ∈ I, idx < m) →
        rSum (bitVecs m) (fun v => if allTrueAt v I then P v else QRat.zero) ≈q
          y (I.map (fun idx => T.getD idx 0))) ∧
      (m = k → (∃ a < p, ∃ d, 1 ≤ d ∧ d < p ∧ T = (List.range k).map (fun j => (a + j * d) % p)) →
        P (List.replicate k true) ≈q QRat.zero))

private theorem bitVecs_len : ∀ (m : Nat) (v : List Bool), v ∈ bitVecs m → v.length = m := by
  intro m; induction m with
  | zero => intro v hv; simp [bitVecs] at hv; subst hv; rfl
  | succ s ih =>
    intro v hv; simp only [bitVecs, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [ih w hw]

/-- Count of weight-`m` and weight-`(m - 1)` Boolean vectors in `{0, 1}^m` having all `1`s on `I`. -/
private theorem bitVecs_top2_count :
    ∀ (m : Nat) (I : List Nat), I.Nodup → (∀ idx ∈ I, idx < m) →
      (rSum (bitVecs m) (fun v => if allTrueAt v I && (bitWeight v == m) then QRat.one else QRat.zero) ≈q QRat.one) ∧
      (rSum (bitVecs m) (fun v => if allTrueAt v I && (bitWeight v + 1 == m) then QRat.one else QRat.zero) ≈q
        QRat.ofNat (m - I.length)) := by
  intro m; induction m with
  | zero =>
    intro I _ hI
    have hI0 : I = [] := by
      cases I with
      | nil => rfl
      | cons a _ => have := hI a (List.mem_cons_self ..); omega
    subst hI0
    constructor <;> (simp only [bitVecs, rSum, allTrueAt, bitWeight, List.all_nil, List.filter_nil, List.length_nil]; decide)
  | succ s ih =>
    intro I hInd hI
    -- Split `I` according to whether `0 ∈ I`, shifting remaining indices down by `1`!
    let I' := (I.filter (· != 0)).map (· - 1)
    have hI'_nd : I'.Nodup := by
      have hf : (I.filter (· != 0)).Nodup := by
        have hgen : ∀ l : List Nat, l.Nodup → (l.filter (· != 0)).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a t iht =>
            intro hnd; rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
            split
            · rw [List.nodup_cons]; exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, iht hnd.2⟩
            · exact iht hnd.2
        exact hgen I hInd
      have hmap : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x ≠ 0) → (l.map (· - 1)).Nodup := by
        intro l; induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons a t iht =>
          intro hnd hnz; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
          constructor
          · intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyx⟩
            have ha := hnz a (List.mem_cons_self ..); have hy0 := hnz y (List.mem_cons_of_mem a hy)
            have : a = y := by omega
            subst this; exact hnd.1 hy
          · exact iht hnd.2 (fun y hy => hnz y (List.mem_cons_of_mem a hy))
      exact hmap _ hf (fun x hx => by
        have := (List.mem_filter.mp hx).2; simp only [bne_iff_ne, ne_eq] at this; exact this)
    have hI'_lt : ∀ idx ∈ I', idx < s := by
      intro idx hidx; rw [List.mem_map] at hidx; rcases hidx with ⟨a, ha, rfl⟩
      have ha1 := List.mem_filter.mp ha
      have ha_lt := hI a ha1.1
      have ha_ne : a ≠ 0 := by have := ha1.2; simp only [bne_iff_ne, ne_eq] at this; exact this
      omega
    have hI'_len : I'.length = if 0 ∈ I then I.length - 1 else I.length := by
      have hgen : ∀ l : List Nat, l.Nodup → (l.filter (· != 0)).length = if 0 ∈ l then l.length - 1 else l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t iht =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.filter_cons]
          by_cases ha0 : a = 0
          · subst ha0
            have hnot : ¬(0 ∈ t) := hnd.1
            simp only [bne_self_eq_false, Bool.false_eq_true, List.mem_cons, true_or, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
            rw [iht hnd.2]; simp [hnot]
          · have ha0' : ¬(0 = a) := fun h => ha0 h.symm
            simp only [bne_iff_ne, ne_eq, ha0, not_false_eq_true, ↓reduceIte, List.length_cons, List.mem_cons, ha0', false_or]
            rw [iht hnd.2]
            split
            · rename_i hm
              have ht_pos : 1 ≤ t.length := by cases t with | nil => cases hm | cons _ _ => simp
              omega
            · rfl
      dsimp only [I']; rw [List.length_map, hgen I hInd]
    have hI_le : I.length ≤ s + 1 := by
      have hsub : ∀ x ∈ I, x ∈ List.range (s + 1) := fun x hx => List.mem_range.mpr (hI x hx)
      have hgen : ∀ l1 l2 : List Nat, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
        intro l1; induction l1 with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a t iht =>
          intro l2 hnd hsub'
          rw [List.nodup_cons] at hnd
          have ha2 : a ∈ l2 := hsub' a (List.mem_cons_self ..)
          have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
            (List.mem_erase_of_ne (fun h => by subst h; exact hnd.1 hx)).mpr (hsub' x (List.mem_cons_of_mem a hx))
          have hle := iht (l2.erase a) hnd.2 hsub_t
          have her : (l2.erase a).length + 1 = l2.length := by
            rw [List.length_erase_of_mem ha2]
            have : 1 ≤ l2.length := by cases l2 with | nil => cases ha2 | cons _ _ => simp
            omega
          simp only [List.length_cons]; omega
      have := hgen I (List.range (s + 1)) hInd hsub; rwa [List.length_range] at this
    -- Relate `allTrueAt (b :: w) I` to `allTrueAt w I'`!
    have hall_true : ∀ w : List Bool, allTrueAt (true :: w) I = allTrueAt w I' := by
      intro w; apply Bool.eq_iff_iff.mpr
      simp only [allTrueAt, List.all_eq_true, I', List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
      constructor
      · rintro h _ ⟨a, ⟨haI, ha0⟩, rfl⟩
        have h1 := h a haI
        cases a with
        | zero => exact absurd rfl ha0
        | succ a' => simpa [List.getD] using h1
      · intro h a haI
        cases a with
        | zero => rfl
        | succ a' =>
          have h1 := h a' ⟨a' + 1, ⟨haI, by omega⟩, by omega⟩
          simpa [List.getD] using h1
    have hall_false : ∀ w : List Bool, allTrueAt (false :: w) I = (decide (0 ∉ I) && allTrueAt w I') := by
      intro w; apply Bool.eq_iff_iff.mpr
      simp only [allTrueAt, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        I', List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
      constructor
      · intro h
        refine ⟨fun h0 => by have := h 0 h0; simp [List.getD] at this, ?_⟩
        rintro _ ⟨a, ⟨haI, ha0⟩, rfl⟩
        cases a with
        | zero => exact absurd rfl ha0
        | succ a' => simpa [List.getD] using h (a' + 1) haI
      · rintro ⟨hnot0, h⟩ a haI
        cases a with
        | zero => exact absurd haI hnot0
        | succ a' => simpa [List.getD] using h a' ⟨a' + 1, ⟨haI, by omega⟩, by omega⟩
    have hw_false : ∀ w : List Bool, bitWeight (false :: w) = bitWeight w := fun _ => rfl
    have hw_true : ∀ w : List Bool, bitWeight (true :: w) = bitWeight w + 1 := fun _ => rfl
    have hbw_le : ∀ w ∈ bitVecs s, bitWeight w ≤ s := fun w hw => by
      have h1 : bitWeight w ≤ w.length := List.length_filter_le ..
      rw [bitVecs_len s w hw] at h1; exact h1
    obtain ⟨ih1, ih2⟩ := ih I' hI'_nd hI'_lt
    constructor
    · -- Weight `s + 1`: `false :: w` has weight `≤ s < s + 1` (zero!), `true :: w` matches weight `s`!
      simp only [bitVecs]
      refine QRat.eqv_trans (rSum_append _ _ _) ?_
      rw [rSum_map, rSum_map]
      have hz : rSum (bitVecs s) (fun w => if allTrueAt (false :: w) I && (bitWeight (false :: w) == s + 1) then QRat.one else QRat.zero) ≈q QRat.zero := by
        have hc : ∀ w ∈ bitVecs s, (if allTrueAt (false :: w) I && (bitWeight (false :: w) == s + 1) then QRat.one else QRat.zero) ≈q QRat.zero := by
          intro w hw; have := hbw_le w hw
          rw [hw_false]; have hne : (bitWeight w == s + 1) = false := beq_false_of_ne (by omega)
          simp [hne]; exact QRat.eqv_refl _
        have hconst := rSum_const (bitVecs s) QRat.zero
        have hm0 : QRat.ofNat (bitVecs s).length * QRat.zero ≈q QRat.zero := by
          unfold QRat.eqv QRat.ofNat QRat.zero; change (((bitVecs s).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
        exact QRat.eqv_trans (rSum_eqv_congr (bitVecs s) hc) (QRat.eqv_trans hconst hm0)
      have ht : rSum (bitVecs s) (fun w => if allTrueAt (true :: w) I && (bitWeight (true :: w) == s + 1) then QRat.one else QRat.zero) ≈q QRat.one := by
        have hc : ∀ w ∈ bitVecs s, (if allTrueAt (true :: w) I && (bitWeight (true :: w) == s + 1) then QRat.one else QRat.zero) ≈q
            (if allTrueAt w I' && (bitWeight w == s) then QRat.one else QRat.zero) := by
          intro w _; rw [hall_true, hw_true]
          have : (bitWeight w + 1 == s + 1) = (bitWeight w == s) := by
            by_cases h : bitWeight w = s <;> simp [h]
          rw [this]; exact QRat.eqv_refl _
        exact QRat.eqv_trans (rSum_eqv_congr (bitVecs s) hc) ih1
      exact QRat.eqv_trans (QRat.eqv_add_congr hz ht) (QRat.zero_add_eqv _)
    · -- Weight `s`: `false :: w` contributes `1` if `0 ∉ I` (else `0`), `true :: w` contributes `s - I'.length`!
      simp only [bitVecs]
      refine QRat.eqv_trans (rSum_append _ _ _) ?_
      rw [rSum_map, rSum_map]
      have ht : rSum (bitVecs s) (fun w => if allTrueAt (true :: w) I && (bitWeight (true :: w) + 1 == s + 1) then QRat.one else QRat.zero) ≈q
          QRat.ofNat (s - I'.length) := by
        have hc : ∀ w ∈ bitVecs s, (if allTrueAt (true :: w) I && (bitWeight (true :: w) + 1 == s + 1) then QRat.one else QRat.zero) ≈q
            (if allTrueAt w I' && (bitWeight w + 1 == s) then QRat.one else QRat.zero) := by
          intro w _; rw [hall_true, hw_true]
          have : (bitWeight w + 1 + 1 == s + 1) = (bitWeight w + 1 == s) := by
            by_cases h : bitWeight w + 1 = s <;> simp [h]
          rw [this]; exact QRat.eqv_refl _
        exact QRat.eqv_trans (rSum_eqv_congr (bitVecs s) hc) ih2
      by_cases h0 : 0 ∈ I
      · have hf : rSum (bitVecs s) (fun w => if allTrueAt (false :: w) I && (bitWeight (false :: w) + 1 == s + 1) then QRat.one else QRat.zero) ≈q QRat.zero := by
          have hc : ∀ w ∈ bitVecs s, (if allTrueAt (false :: w) I && (bitWeight (false :: w) + 1 == s + 1) then QRat.one else QRat.zero) ≈q QRat.zero := by
            intro w _; rw [hall_false]; simp [h0]; exact QRat.eqv_refl _
          have hconst := rSum_const (bitVecs s) QRat.zero
          have hm0 : QRat.ofNat (bitVecs s).length * QRat.zero ≈q QRat.zero := by
            unfold QRat.eqv QRat.ofNat QRat.zero; change (((bitVecs s).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
          exact QRat.eqv_trans (rSum_eqv_congr (bitVecs s) hc) (QRat.eqv_trans hconst hm0)
        have hlen_eq : s - I'.length = s + 1 - I.length := by
          rw [hI'_len]; simp only [h0, ↓reduceIte]
          have hpos : 1 ≤ I.length := by cases I with | nil => cases h0 | cons _ _ => simp
          omega
        rw [hlen_eq] at ht
        exact QRat.eqv_trans (QRat.eqv_add_congr hf ht) (QRat.zero_add_eqv _)
      · have hf : rSum (bitVecs s) (fun w => if allTrueAt (false :: w) I && (bitWeight (false :: w) + 1 == s + 1) then QRat.one else QRat.zero) ≈q QRat.one := by
          have hc : ∀ w ∈ bitVecs s, (if allTrueAt (false :: w) I && (bitWeight (false :: w) + 1 == s + 1) then QRat.one else QRat.zero) ≈q
              (if allTrueAt w I' && (bitWeight w == s) then QRat.one else QRat.zero) := by
            intro w _; rw [hall_false, hw_false]
            have : (bitWeight w + 1 == s + 1) = (bitWeight w == s) := by
              by_cases h : bitWeight w = s <;> simp [h]
            simp only [h0, not_false_eq_true, decide_true, Bool.true_and, this]; exact QRat.eqv_refl _
          exact QRat.eqv_trans (rSum_eqv_congr (bitVecs s) hc) ih1
        have hlen_eq : 1 + (s - I'.length) = s + 1 - I.length := by
          rw [hI'_len]; simp only [h0, ↓reduceIte]
          have hI_le_s : I.length ≤ s := by
            -- `0 ∉ I` and all elements `< s + 1`, so `I' = I.map (· - 1)` has `I'.length ≤ s`!
            have hsub : ∀ x ∈ I', x ∈ List.range s := fun x hx => List.mem_range.mpr (hI'_lt x hx)
            have hgen : ∀ l1 l2 : List Nat, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
              intro l1; induction l1 with
              | nil => intro _ _ _; exact Nat.zero_le _
              | cons a t iht =>
                intro l2 hnd hsub'
                rw [List.nodup_cons] at hnd
                have ha2 : a ∈ l2 := hsub' a (List.mem_cons_self ..)
                have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
                  (List.mem_erase_of_ne (fun h => by subst h; exact hnd.1 hx)).mpr (hsub' x (List.mem_cons_of_mem a hx))
                have hle := iht (l2.erase a) hnd.2 hsub_t
                have her : (l2.erase a).length + 1 = l2.length := by
                  rw [List.length_erase_of_mem ha2]
                  have : 1 ≤ l2.length := by cases l2 with | nil => cases ha2 | cons _ _ => simp
                  omega
                simp only [List.length_cons]; omega
            have hbd := hgen I' (List.range s) hI'_nd hsub
            rw [List.length_range, hI'_len] at hbd; simp only [h0, ↓reduceIte] at hbd; exact hbd
          omega
        have hadd : QRat.one + QRat.ofNat (s - I'.length) ≈q QRat.ofNat (s + 1 - I.length) := by
          rw [← hlen_eq]; unfold QRat.eqv QRat.one QRat.ofNat QRat.ofInt
          change (1 * 1 + ((s - I'.length : Nat) : Int) * 1) * 1 =
            (((1 + (s - I'.length) : Nat) : Int)) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_add, Int.natCast_one]; grind
        exact QRat.eqv_trans (QRat.eqv_add_congr hf ht) hadd

/-- **Full Level-`k` Sherali–Adams Blindness Theorem (`sa_k_blindness_all_k_all_prime`)**:
    For EVERY `k ≥ 3` and EVERY prime `p ≥ k`, there exist `(x, y)` satisfying
    `ValidSAkLocal p k x y` with `x_i = (k - 1) / k` for ALL `i < p`
    (so `SA_k(k, p) = LP_1(k, p) = (k - 1) / k` — arbitrarily deep level-`k` Sherali–Adams LP
    is 100% blind to cyclic `k`-APs over `ℤ/pℤ`)! -/
theorem sa_k_blindness_all_k_all_prime {p k : Nat} (_hp : IsPrimeNat p) (hk : 3 ≤ k) (_hpk : k ≤ p) :
    let xStar : Nat → QRat := fun _ => QRat.mkPos ((k - 1 : Nat) : Int) k (by omega)
    let yStar : List Nat → QRat := fun S =>
      if S.length ≤ k then QRat.mkPos ((k - S.length : Nat) : Int) k (by omega) else QRat.zero
    ValidSAkLocal p k xStar yStar ∧
    QRat.ofNat k * rSum (List.range p) xStar ≈q QRat.ofNat (p * (k - 1)) := by
  dsimp only
  let cStar : QRat := QRat.mkPos ((k - 1 : Nat) : Int) k (by omega)
  let xStar : Nat → QRat := fun _ => cStar
  let yStar : List Nat → QRat := fun S =>
    if S.length ≤ k then QRat.mkPos ((k - S.length : Nat) : Int) k (by omega) else QRat.zero
  constructor
  · refine ⟨fun _ _ => ?_, fun m T hm_le _ _ _ => ?_⟩
    · dsimp only [yStar, xStar, cStar]
      simp only [List.length_singleton, show 1 ≤ k by omega, ↓reduceIte]
      exact QRat.eqv_refl _
    · -- Explicit local probability distribution on `{0, 1}^m`:
      -- weight `m` gets `(k - m) / k`, weight `m - 1` gets `1 / k`, all other weights get `0`!
      let wTop : QRat := QRat.mkPos ((k - m : Nat) : Int) k (by omega)
      let wSub : QRat := QRat.mkPos 1 k (by omega)
      let P : List Bool → QRat := fun v =>
        if bitWeight v == m then wTop else if bitWeight v + 1 == m then wSub else QRat.zero
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · -- Nonnegativity of `P v`:
        intro v _; dsimp only [P]
        split
        · change (0 : Int) * (k : Int) ≤ ((k - m : Nat) : Int) * 1; omega
        · split
          · change (0 : Int) * (k : Int) ≤ (1 : Int) * 1; omega
          · exact QRat.le_refl _
      · -- Total probability `∑ P v = 1`:
        obtain ⟨hc1, hc2⟩ := bitVecs_top2_count m [] List.nodup_nil (fun _ h => by cases h)
        simp only [List.length_nil, Nat.sub_zero] at hc2
        have hdecomp : ∀ v ∈ bitVecs m, P v ≈q
            wTop * (if allTrueAt v [] && (bitWeight v == m) then QRat.one else QRat.zero) +
            wSub * (if allTrueAt v [] && (bitWeight v + 1 == m) then QRat.one else QRat.zero) := by
          intro v _; dsimp only [P, allTrueAt]; simp only [List.all_nil, Bool.true_and]
          by_cases h1 : bitWeight v = m
          · have h2 : ¬(m + 1 = m) := by omega
            simp only [beq_iff_eq, h1, h2, ↓reduceIte]
            have hz : wSub * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.zero; change (wSub.num * 0) * 1 = 0 * ((wSub.den * 1 : Nat) : Int); grind
            exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_add_congr (QRat.mul_one_eqv _) hz) (QRat.add_zero_eqv _))
          · by_cases h2 : bitWeight v + 1 = m
            · simp only [beq_iff_eq, h1, h2, ↓reduceIte]
              have hz : wTop * QRat.zero ≈q QRat.zero := by
                unfold QRat.eqv QRat.zero; change (wTop.num * 0) * 1 = 0 * ((wTop.den * 1 : Nat) : Int); grind
              exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_add_congr hz (QRat.mul_one_eqv _)) (QRat.zero_add_eqv _))
            · simp only [beq_iff_eq, h1, h2, ↓reduceIte]
              have hz1 : wTop * QRat.zero ≈q QRat.zero := by
                unfold QRat.eqv QRat.zero; change (wTop.num * 0) * 1 = 0 * ((wTop.den * 1 : Nat) : Int); grind
              have hz2 : wSub * QRat.zero ≈q QRat.zero := by
                unfold QRat.eqv QRat.zero; change (wSub.num * 0) * 1 = 0 * ((wSub.den * 1 : Nat) : Int); grind
              exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_add_congr hz1 hz2) (QRat.add_zero_eqv _))
        have hs1 := rSum_eqv_congr (bitVecs m) hdecomp
        have hs2 := rSum_add (bitVecs m)
          (fun v => wTop * (if allTrueAt v [] && (bitWeight v == m) then QRat.one else QRat.zero))
          (fun v => wSub * (if allTrueAt v [] && (bitWeight v + 1 == m) then QRat.one else QRat.zero))
        have hs3 := QRat.eqv_add_congr
          (QRat.eqv_trans (rSum_mul_left (bitVecs m) wTop _)
            (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hc1) (QRat.mul_one_eqv _)))
          (QRat.eqv_trans (rSum_mul_left (bitVecs m) wSub _)
            (QRat.eqv_mul_congr (QRat.eqv_refl _) hc2))
        have hs4 : wTop + wSub * QRat.ofNat m ≈q QRat.one := by
          unfold QRat.eqv wTop wSub QRat.mkPos QRat.ofNat QRat.one QRat.ofInt
          change (((k - m : Nat) : Int) * ((k * 1 : Nat) : Int) + (1 * (m : Int)) * (k : Int)) * 1 =
            1 * ((k * (k * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]
          have : ((k - m : Nat) : Int) + (m : Int) = (k : Int) := by omega
          grind
        exact QRat.eqv_trans hs1 (QRat.eqv_trans hs2 (QRat.eqv_trans hs3 hs4))
      · -- Exact marginal consistency on EVERY index subset `I ⊆ [0, m)`:
        intro I hInd hI
        obtain ⟨hc1, hc2⟩ := bitVecs_top2_count m I hInd hI
        have hI_le_m : I.length ≤ m := by
          have hsub : ∀ x ∈ I, x ∈ List.range m := fun x hx => List.mem_range.mpr (hI x hx)
          have hgen : ∀ l1 l2 : List Nat, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
            intro l1; induction l1 with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a t iht =>
              intro l2 hnd hsub'
              rw [List.nodup_cons] at hnd
              have ha2 : a ∈ l2 := hsub' a (List.mem_cons_self ..)
              have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
                (List.mem_erase_of_ne (fun h => by subst h; exact hnd.1 hx)).mpr (hsub' x (List.mem_cons_of_mem a hx))
              have hle := iht (l2.erase a) hnd.2 hsub_t
              have her : (l2.erase a).length + 1 = l2.length := by
                rw [List.length_erase_of_mem ha2]
                have : 1 ≤ l2.length := by cases l2 with | nil => cases ha2 | cons _ _ => simp
                omega
              simp only [List.length_cons]; omega
          have := hgen I (List.range m) hInd hsub; rwa [List.length_range] at this
        have hdecomp : ∀ v ∈ bitVecs m, (if allTrueAt v I then P v else QRat.zero) ≈q
            wTop * (if allTrueAt v I && (bitWeight v == m) then QRat.one else QRat.zero) +
            wSub * (if allTrueAt v I && (bitWeight v + 1 == m) then QRat.one else QRat.zero) := by
          intro v _; dsimp only [P]
          cases hA : allTrueAt v I
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hz1 : wTop * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.zero; change (wTop.num * 0) * 1 = 0 * ((wTop.den * 1 : Nat) : Int); grind
            have hz2 : wSub * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.zero; change (wSub.num * 0) * 1 = 0 * ((wSub.den * 1 : Nat) : Int); grind
            exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_add_congr hz1 hz2) (QRat.add_zero_eqv _))
          · simp only [Bool.true_and, ↓reduceIte]
            by_cases h1 : bitWeight v = m
            · have h2 : ¬(m + 1 = m) := by omega
              simp only [beq_iff_eq, h1, h2, ↓reduceIte]
              have hz : wSub * QRat.zero ≈q QRat.zero := by
                unfold QRat.eqv QRat.zero; change (wSub.num * 0) * 1 = 0 * ((wSub.den * 1 : Nat) : Int); grind
              exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_add_congr (QRat.mul_one_eqv _) hz) (QRat.add_zero_eqv _))
            · by_cases h2 : bitWeight v + 1 = m
              · simp only [beq_iff_eq, h1, h2, ↓reduceIte]
                have hz : wTop * QRat.zero ≈q QRat.zero := by
                  unfold QRat.eqv QRat.zero; change (wTop.num * 0) * 1 = 0 * ((wTop.den * 1 : Nat) : Int); grind
                exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_add_congr hz (QRat.mul_one_eqv _)) (QRat.zero_add_eqv _))
              · simp only [beq_iff_eq, h1, h2, ↓reduceIte]
                have hz1 : wTop * QRat.zero ≈q QRat.zero := by
                  unfold QRat.eqv QRat.zero; change (wTop.num * 0) * 1 = 0 * ((wTop.den * 1 : Nat) : Int); grind
                have hz2 : wSub * QRat.zero ≈q QRat.zero := by
                  unfold QRat.eqv QRat.zero; change (wSub.num * 0) * 1 = 0 * ((wSub.den * 1 : Nat) : Int); grind
                exact QRat.eqv_symm (QRat.eqv_trans (QRat.eqv_add_congr hz1 hz2) (QRat.add_zero_eqv _))
        have hs1 := rSum_eqv_congr (bitVecs m) hdecomp
        have hs2 := rSum_add (bitVecs m)
          (fun v => wTop * (if allTrueAt v I && (bitWeight v == m) then QRat.one else QRat.zero))
          (fun v => wSub * (if allTrueAt v I && (bitWeight v + 1 == m) then QRat.one else QRat.zero))
        have hs3 := QRat.eqv_add_congr
          (QRat.eqv_trans (rSum_mul_left (bitVecs m) wTop _)
            (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hc1) (QRat.mul_one_eqv _)))
          (QRat.eqv_trans (rSum_mul_left (bitVecs m) wSub _)
            (QRat.eqv_mul_congr (QRat.eqv_refl _) hc2))
        have hs4 : wTop + wSub * QRat.ofNat (m - I.length) ≈q yStar (I.map (fun idx => T.getD idx 0)) := by
          simp only [yStar, List.length_map, show I.length ≤ k by omega, ↓reduceIte]
          unfold QRat.eqv wTop wSub QRat.mkPos QRat.ofNat
          change (((k - m : Nat) : Int) * ((k * 1 : Nat) : Int) + (1 * ((m - I.length : Nat) : Int)) * (k : Int)) * (k : Int) =
            ((k - I.length : Nat) : Int) * ((k * (k * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]
          have : ((k - m : Nat) : Int) + ((m - I.length : Nat) : Int) = ((k - I.length : Nat) : Int) := by omega
          grind
        exact QRat.eqv_trans hs1 (QRat.eqv_trans hs2 (QRat.eqv_trans hs3 hs4))
      · -- On every `k`-AP (`m = k`), `P (replicate k true) = (k - k) / k = 0`!
        intro hmk _
        have hbw : bitWeight (List.replicate k true) = k := by
          unfold bitWeight
          have hgen : ∀ n : Nat, ((List.replicate n true).filter (· == true)).length = n := by
            intro n; induction n with
            | zero => rfl
            | succ s _ => simp [List.replicate_succ]
          exact hgen k
        dsimp only [P, wTop]; rw [hbw, hmk, Nat.sub_self]; simp only [beq_self_eq_true, ↓reduceIte]
        unfold QRat.eqv QRat.mkPos QRat.zero; change (0 : Int) * 1 = 0 * (k : Int); grind
  · have h1 := rSum_const (List.range p) cStar
    rw [List.length_range] at h1
    have h2 : QRat.ofNat k * (QRat.ofNat p * cStar) ≈q QRat.ofNat (p * (k - 1)) := by
      unfold QRat.eqv QRat.ofNat cStar QRat.mkPos
      change ((k : Int) * ((p : Int) * ((k - 1 : Nat) : Int))) * 1 =
        ((p * (k - 1) : Nat) : Int) * ((1 * (1 * k) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h1) h2

/-- **Degree-2 Lasserre / Sum-of-Squares PSD Moment-Matrix Relaxation (`ValidSOS2`)**:
    Arbitrary (NO symmetry assumption!) `(1 + p) × (1 + p)` exact rational moment matrix `M_1`
    with diagonal `Y i i = x i`, pairwise SA_2 `k`-AP linearizations, and exact rational PSD
    condition `c^T M_1 c ≥ 0` for ALL `(c0, c) ∈ ℚ^{1 + p}`! -/
def ValidSOS2 (p k : Nat) (x : Nat → QRat) (Y : Nat → Nat → QRat) : Prop :=
  (∀ i < p, QRat.zero ≤ x i ∧ x i ≤ QRat.one ∧ Y i i ≈q x i) ∧
  (∀ i < p, ∀ j < p, Y i j ≈q Y j i ∧ QRat.zero ≤ Y i j ∧ Y i j ≤ x i ∧ x i + x j - QRat.one ≤ Y i j) ∧
  (∀ a < p, ∀ d, 1 ≤ d → d < p → ∀ r < k,
    rSum (List.range k) (fun s => if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p)) ≤
      QRat.ofNat (k - 2) * x ((a + r * d) % p)) ∧
  (∀ (c0 : QRat) (c : Nat → QRat),
    QRat.zero ≤
      c0 * c0 +
      QRat.ofInt 2 * c0 * rSum (List.range p) (fun i => c i * x i) +
      rSum (List.range p) (fun i => rSum (List.range p) (fun j => c i * c j * Y i j)))

/-- **Universal Degree-2 Lasserre PSD Upper Bound (`sos2_kap_upper_all_k_all_prime`)**:
    For EVERY `k ≥ 3`, EVERY prime `p ≥ k`, and EVERY (arbitrary, non-symmetric!)
    `ValidSOS2 p k x Y`:
    `(k - 1) * ∑_{i < p} x_i ≤ p * (k - 2) + 1`,
    i.e., density `α ≤ (k - 2) / (k - 1) + 1 / (p * (k - 1))`! -/
theorem sos2_kap_upper_all_k_all_prime {p k : Nat} (hp : IsPrimeNat p) (hk : 3 ≤ k) (hpk : k ≤ p)
    {x : Nat → QRat} {Y : Nat → Nat → QRat} (h : ValidSOS2 p k x Y) :
    QRat.ofNat (k - 1) * rSum (List.range p) x ≤ QRat.ofNat (p * (k - 2) + 1) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let S := rSum (List.range p) x
  let Off := rSum (List.range p) (fun u => rSum (List.range p) (fun v => if u == v then QRat.zero else Y u v))
  have hS_nn : QRat.zero ≤ S := rSum_nonneg (List.range p) (fun i hi => (h.1 i (List.mem_range.mp hi)).1)
  -- Step 1: Test PSD with `c0 = -S`, `c i = 1` to obtain `S^2 ≤ S + Off`!
  have hpsd_raw := h.2.2.2 (-S) (fun _ => QRat.one)
  have h1S : rSum (List.range p) (fun i => QRat.one * x i) ≈q S :=
    rSum_eqv_congr (List.range p) (fun i _ => QRat.one_mul_eqv (x i))
  have hY_split : rSum (List.range p) (fun i => rSum (List.range p) (fun j => QRat.one * QRat.one * Y i j)) ≈q
      S + Off := by
    have hterm : ∀ i ∈ List.range p, rSum (List.range p) (fun j => QRat.one * QRat.one * Y i j) ≈q
        x i + rSum (List.range p) (fun j => if i == j then QRat.zero else Y i j) := by
      intro i hi; have hi_lt := List.mem_range.mp hi
      have hs : ∀ j ∈ List.range p, QRat.one * QRat.one * Y i j ≈q
          (if i == j then x i else QRat.zero) + (if i == j then QRat.zero else Y i j) := by
        intro j _
        by_cases hij : i = j
        · subst hij; simp only [beq_self_eq_true, ↓reduceIte]
          exact QRat.eqv_trans (QRat.eqv_trans (QRat.eqv_mul_congr (by decide : QRat.one * QRat.one ≈q QRat.one) (QRat.eqv_refl _))
            (QRat.eqv_trans (QRat.one_mul_eqv _) (h.1 i hi_lt).2.2)) (QRat.eqv_symm (QRat.add_zero_eqv _))
        · simp only [beq_iff_eq, hij, ↓reduceIte]
          exact QRat.eqv_trans (QRat.eqv_trans (QRat.eqv_mul_congr (by decide : QRat.one * QRat.one ≈q QRat.one) (QRat.eqv_refl _))
            (QRat.one_mul_eqv _)) (QRat.eqv_symm (QRat.zero_add_eqv _))
      have hdiag : rSum (List.range p) (fun j => if i == j then x i else QRat.zero) ≈q x i := by
        have hgen : ∀ (l : List Nat), l.Nodup → rSum l (fun j => if i == j then x i else QRat.zero) ≈q
            if i ∈ l then x i else QRat.zero := by
          intro l; induction l with
          | nil => intro _; simp [rSum]; exact QRat.eqv_refl _
          | cons a t iht =>
            intro hnd; rw [List.nodup_cons] at hnd; simp only [rSum, List.mem_cons]
            by_cases hia : i = a
            · subst hia
              have h1 := iht hnd.2; simp only [hnd.1, ↓reduceIte] at h1
              simp only [beq_self_eq_true, true_or, ↓reduceIte]
              exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) h1) (QRat.add_zero_eqv _)
            · rw [beq_false_of_ne hia]
              simp only [Bool.false_eq_true, hia, false_or, ↓reduceIte]
              exact QRat.eqv_trans (QRat.zero_add_eqv _) (iht hnd.2)
        have hd := hgen (List.range p) List.nodup_range
        simp only [List.mem_range, hi_lt, ↓reduceIte] at hd; exact hd
      exact QRat.eqv_trans (rSum_eqv_congr (List.range p) hs)
        (QRat.eqv_trans (rSum_add (List.range p) _ _) (QRat.eqv_add_congr hdiag (QRat.eqv_refl _)))
    exact QRat.eqv_trans (rSum_eqv_congr (List.range p) hterm) (rSum_add (List.range p) _ _)
  have hS2_le : S * S ≤ S + Off := by
    have heqv : (-S) * (-S) + QRat.ofInt 2 * (-S) * rSum (List.range p) (fun i => QRat.one * x i) +
        rSum (List.range p) (fun i => rSum (List.range p) (fun j => QRat.one * QRat.one * Y i j)) ≈q
        (S + Off) - S * S := by
      have s1 := QRat.eqv_add_congr
        (QRat.eqv_add_congr (QRat.eqv_refl ((-S) * (-S))) (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofInt 2 * (-S))) h1S))
        hY_split
      have s2 : (-S) * (-S) + QRat.ofInt 2 * (-S) * S + (S + Off) ≈q (S + Off) - S * S := by
        unfold QRat.eqv QRat.ofInt
        change ((((-S.num) * (-S.num)) * (((1 * S.den) * S.den : Nat) : Int) +
            ((2 * (-S.num)) * S.num) * ((S.den * S.den : Nat) : Int)) * ((S.den * Off.den : Nat) : Int) +
            (S.num * (Off.den : Int) + Off.num * (S.den : Int)) * (((S.den * S.den) * ((1 * S.den) * S.den) : Nat) : Int)) *
            (((S.den * Off.den) * (S.den * S.den) : Nat) : Int) =
          ((S.num * (Off.den : Int) + Off.num * (S.den : Int)) * ((S.den * S.den : Nat) : Int) -
            (S.num * S.num) * ((S.den * Off.den : Nat) : Int)) *
            ((((S.den * S.den) * ((1 * S.den) * S.den)) * (S.den * Off.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans s1 s2
    have h0le := QRat.le_of_eqv_right hpsd_raw heqv
    change (0 : Int) * (((S.den * Off.den) * (S.den * S.den) : Nat) : Int) ≤
      ((S.num * (Off.den : Int) + Off.num * (S.den : Int)) * ((S.den * S.den : Nat) : Int) -
        (S.num * S.num) * ((S.den * Off.den : Nat) : Int)) * 1 at h0le
    change (S.num * S.num) * ((S.den * Off.den : Nat) : Int) ≤
      (S.num * (Off.den : Int) + Off.num * (S.den : Int)) * ((S.den * S.den : Nat) : Int)
    omega
  -- Step 2: Sum pairwise `k`-AP constraint over `a < p`, `d ∈ nzRange p`, `r < k`!
  -- Yields `k * (k - 1) * Off ≤ k * (p - 1) * (k - 2) * S`, hence `(k - 1) * Off ≤ (p - 1) * (k - 2) * S`!
  have hOff_le : QRat.ofNat (k - 1) * Off ≤ QRat.ofNat ((p - 1) * (k - 2)) * S := by
    have hpair_raw : rSum (List.range k) (fun r =>
        rSum (List.range p) (fun a => rSum (nzRange p) (fun d =>
          rSum (List.range k) (fun s => if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p))))) ≤
        rSum (List.range k) (fun r =>
          rSum (List.range p) (fun a => rSum (nzRange p) (fun d =>
            QRat.ofNat (k - 2) * x ((a + r * d) % p)))) :=
      rSum_le_rSum (List.range k) fun r hr =>
        rSum_le_rSum (List.range p) fun a ha =>
          rSum_le_rSum (nzRange p) fun d hd => by
            have hd_bd := (mem_nzRange_iff hp1).mp hd
            exact h.2.2.1 a (List.mem_range.mp ha) d hd_bd.1 hd_bd.2 r (List.mem_range.mp hr)
    -- Evaluate LHS = `k * (k - 1) * Off`!
    have hlhs : rSum (List.range k) (fun r =>
        rSum (List.range p) (fun a => rSum (nzRange p) (fun d =>
          rSum (List.range k) (fun s => if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p))))) ≈q
        QRat.ofNat (k * (k - 1)) * Off := by
      have hinner : ∀ r ∈ List.range k,
          rSum (List.range p) (fun a => rSum (nzRange p) (fun d =>
            rSum (List.range k) (fun s => if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p)))) ≈q
          QRat.ofNat (k - 1) * Off := by
        intro r hr; have hr_lt := List.mem_range.mp hr
        have sw1 : rSum (List.range p) (fun a => rSum (nzRange p) (fun d =>
            rSum (List.range k) (fun s => if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p)))) ≈q
            rSum (List.range k) (fun s => rSum (List.range p) (fun a => rSum (nzRange p) (fun d =>
              if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p)))) := by
          have t1 := rSum_eqv_congr (List.range p) fun a _ =>
            rSum_swap (nzRange p) (List.range k) (fun d s => if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p))
          exact QRat.eqv_trans t1 (rSum_swap (List.range p) (List.range k) _)
        have hterm_s : ∀ s ∈ List.range k,
            rSum (List.range p) (fun a => rSum (nzRange p) (fun d =>
              if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p))) ≈q
            if s == r then QRat.zero else Off := by
          intro s hs; have hs_lt := List.mem_range.mp hs
          by_cases hsr : s = r
          · subst hsr; simp only [beq_self_eq_true, ↓reduceIte]
            have hz : ∀ a ∈ List.range p, rSum (nzRange p) (fun _ => QRat.zero) ≈q QRat.zero := fun _ _ => by
              have hc := rSum_const (nzRange p) QRat.zero
              have hm0 : QRat.ofNat (nzRange p).length * QRat.zero ≈q QRat.zero := by
                unfold QRat.eqv QRat.ofNat QRat.zero; change (((nzRange p).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
              exact QRat.eqv_trans hc hm0
            have hc2 := rSum_const (List.range p) QRat.zero
            have hm02 : QRat.ofNat (List.range p).length * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.ofNat QRat.zero; change (((List.range p).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
            exact QRat.eqv_trans (rSum_eqv_congr (List.range p) hz) (QRat.eqv_trans hc2 hm02)
          · simp only [beq_iff_eq, hsr, ↓reduceIte]
            exact zp_ordered_pair_sum_qrat hp (by omega) (by omega) (fun h => hsr h.symm) Y
        have hcount : rSum (List.range k) (fun s => if s == r then QRat.zero else Off) ≈q QRat.ofNat (k - 1) * Off := by
          have hgen : ∀ (l : List Nat), l.Nodup → rSum l (fun s => if s == r then QRat.zero else Off) ≈q
              QRat.ofNat (if r ∈ l then l.length - 1 else l.length) * Off := by
            intro l; induction l with
            | nil => intro _; simp [rSum]; unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * Off.den : Nat) : Int) = (0 * Off.num) * 1; grind
            | cons a t iht =>
              intro hnd; rw [List.nodup_cons] at hnd; simp only [rSum, List.mem_cons]
              by_cases har : a = r
              · subst har
                have h1 := iht hnd.2; simp only [hnd.1, ↓reduceIte] at h1
                simp only [beq_self_eq_true, true_or, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
                exact QRat.eqv_trans (QRat.zero_add_eqv _) h1
              · have har' : ¬(r = a) := fun h => har h.symm
                rw [beq_false_of_ne har]
                simp only [Bool.false_eq_true, har', false_or, ↓reduceIte, List.length_cons]
                have h1 := iht hnd.2
                have hstep : Off + QRat.ofNat (if r ∈ t then t.length - 1 else t.length) * Off ≈q
                    QRat.ofNat (if r ∈ t then t.length + 1 - 1 else t.length + 1) * Off := by
                  split
                  · rename_i hm
                    have ht1 : 1 ≤ t.length := by cases t with | nil => cases hm | cons _ _ => simp
                    unfold QRat.eqv QRat.ofNat
                    change (Off.num * ((1 * Off.den : Nat) : Int) + (((t.length - 1 : Nat) : Int) * Off.num) * (Off.den : Int)) * ((1 * Off.den : Nat) : Int) =
                      (((t.length + 1 - 1 : Nat) : Int) * Off.num) * ((Off.den * (1 * Off.den) : Nat) : Int)
                    simp only [Int.natCast_mul, Int.natCast_one]
                    have : 1 + ((t.length - 1 : Nat) : Int) = ((t.length + 1 - 1 : Nat) : Int) := by omega
                    grind
                  · unfold QRat.eqv QRat.ofNat
                    change (Off.num * ((1 * Off.den : Nat) : Int) + ((t.length : Int) * Off.num) * (Off.den : Int)) * ((1 * Off.den : Nat) : Int) =
                      (((t.length + 1 : Nat) : Int) * Off.num) * ((Off.den * (1 * Off.den) : Nat) : Int)
                    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
                exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) h1) hstep
          have hc := hgen (List.range k) List.nodup_range
          simp only [List.mem_range, hr_lt, ↓reduceIte, List.length_range] at hc; exact hc
        exact QRat.eqv_trans sw1 (QRat.eqv_trans (rSum_eqv_congr (List.range k) hterm_s) hcount)
      have hc := rSum_const (List.range k) (QRat.ofNat (k - 1) * Off)
      rw [List.length_range] at hc
      have hmul : QRat.ofNat k * (QRat.ofNat (k - 1) * Off) ≈q QRat.ofNat (k * (k - 1)) * Off := by
        unfold QRat.eqv QRat.ofNat
        change ((k : Int) * (((k - 1 : Nat) : Int) * Off.num)) * ((1 * Off.den : Nat) : Int) =
          (((k * (k - 1) : Nat) : Int) * Off.num) * ((1 * (1 * Off.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans (rSum_eqv_congr (List.range k) hinner) (QRat.eqv_trans hc hmul)
    -- Evaluate RHS = `k * (p - 1) * (k - 2) * S`!
    have hrhs : rSum (List.range k) (fun r =>
        rSum (List.range p) (fun a => rSum (nzRange p) (fun d => QRat.ofNat (k - 2) * x ((a + r * d) % p)))) ≈q
        QRat.ofNat (k * ((p - 1) * (k - 2))) * S := by
      have hinner : ∀ r ∈ List.range k,
          rSum (List.range p) (fun a => rSum (nzRange p) (fun d => QRat.ofNat (k - 2) * x ((a + r * d) % p))) ≈q
          QRat.ofNat ((p - 1) * (k - 2)) * S := by
        intro r _
        have sw := rSum_swap (List.range p) (nzRange p) (fun a d => QRat.ofNat (k - 2) * x ((a + r * d) % p))
        have hd_eval : ∀ d ∈ nzRange p,
            rSum (List.range p) (fun a => QRat.ofNat (k - 2) * x ((a + r * d) % p)) ≈q QRat.ofNat (k - 2) * S := fun d _ =>
          QRat.eqv_trans (rSum_mul_left (List.range p) (QRat.ofNat (k - 2)) (fun a => x ((a + r * d) % p)))
            (QRat.eqv_mul_congr (QRat.eqv_refl _) (zpShift_reindex_qrat hp1 (r * d) x))
        have hc := rSum_const (nzRange p) (QRat.ofNat (k - 2) * S)
        rw [nzRange_length hp1] at hc
        have hm : QRat.ofNat (p - 1) * (QRat.ofNat (k - 2) * S) ≈q QRat.ofNat ((p - 1) * (k - 2)) * S := by
          unfold QRat.eqv QRat.ofNat
          change (((p - 1 : Nat) : Int) * (((k - 2 : Nat) : Int) * S.num)) * ((1 * S.den : Nat) : Int) =
            ((((p - 1) * (k - 2) : Nat) : Int) * S.num) * ((1 * (1 * S.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans sw (QRat.eqv_trans (rSum_eqv_congr (nzRange p) hd_eval) (QRat.eqv_trans hc hm))
      have hc := rSum_const (List.range k) (QRat.ofNat ((p - 1) * (k - 2)) * S)
      rw [List.length_range] at hc
      have hm : QRat.ofNat k * (QRat.ofNat ((p - 1) * (k - 2)) * S) ≈q QRat.ofNat (k * ((p - 1) * (k - 2))) * S := by
        unfold QRat.eqv QRat.ofNat
        change ((k : Int) * ((((p - 1) * (k - 2) : Nat) : Int) * S.num)) * ((1 * S.den : Nat) : Int) =
          (((k * ((p - 1) * (k - 2)) : Nat) : Int) * S.num) * ((1 * (1 * S.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans (rSum_eqv_congr (List.range k) hinner) (QRat.eqv_trans hc hm)
    -- Cancel positive factor `k`!
    have hcomb := QRat.le_of_eqv_left (QRat.eqv_symm hlhs) (QRat.le_of_eqv_right hpair_raw hrhs)
    change (((k * (k - 1) : Nat) : Int) * Off.num) * ((1 * S.den : Nat) : Int) ≤
      (((k * ((p - 1) * (k - 2)) : Nat) : Int) * S.num) * ((1 * Off.den : Nat) : Int) at hcomb
    change (((k - 1 : Nat) : Int) * Off.num) * ((1 * S.den : Nat) : Int) ≤
      ((((p - 1) * (k - 2) : Nat) : Int) * S.num) * ((1 * Off.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one] at hcomb ⊢
    have hk_pos : (0 : Int) < (k : Int) := by omega
    have hfact : (k : Int) * (((k - 1 : Nat) : Int) * Off.num * (S.den : Int)) ≤
        (k : Int) * ((((p - 1 : Nat) : Int) * ((k - 2 : Nat) : Int)) * S.num * (Off.den : Int)) := by grind
    have hres := Int.le_of_mul_le_mul_left hfact hk_pos
    grind
  -- Step 3: Combine `(k - 1) * S^2 ≤ (k - 1) * S + (k - 1) * Off ≤ (p * (k - 2) + 1) * S`!
  have hS2_km1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (k - 1)) hS2_le
  have hdist : QRat.ofNat (k - 1) * (S + Off) ≈q QRat.ofNat (k - 1) * S + QRat.ofNat (k - 1) * Off :=
    QRat.mul_add_eqv _ _ _
  have hcomb2 := QRat.le_trans (QRat.le_of_eqv_right hS2_km1 hdist)
    (QRat.add_le_add (QRat.le_refl _) hOff_le)
  have hmerge : QRat.ofNat (k - 1) * S + QRat.ofNat ((p - 1) * (k - 2)) * S ≈q
      QRat.ofNat (p * (k - 2) + 1) * S := by
    unfold QRat.eqv QRat.ofNat
    change ((((k - 1 : Nat) : Int) * S.num) * ((1 * S.den : Nat) : Int) +
        ((((p - 1) * (k - 2) : Nat) : Int) * S.num) * ((1 * S.den : Nat) : Int)) * ((1 * S.den : Nat) : Int) =
      (((p * (k - 2) + 1 : Nat) : Int) * S.num) * (((1 * S.den) * (1 * S.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    have hcoef : ((k - 1 : Nat) : Int) + ((p - 1 : Nat) : Int) * ((k - 2 : Nat) : Int) =
        (p : Int) * ((k - 2 : Nat) : Int) + 1 := by
      have : ((k - 1 : Nat) : Int) = ((k - 2 : Nat) : Int) + 1 := by omega
      have : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
      grind
    grind
  have hquad := QRat.le_of_eqv_right hcomb2 hmerge
  -- Case split on `S.num = 0` vs `S.num > 0`!
  change (0 : Int) * (S.den : Int) ≤ S.num * 1 at hS_nn
  by_cases hS0 : S.num = 0
  · change (((k - 1 : Nat) : Int) * S.num) * 1 ≤ ((p * (k - 2) + 1 : Nat) : Int) * ((1 * S.den : Nat) : Int)
    rw [hS0, Int.mul_zero, Int.zero_mul]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · have hSpos : (0 : Int) < S.num := by omega
    change (((k - 1 : Nat) : Int) * (S.num * S.num)) * ((1 * S.den : Nat) : Int) ≤
      (((p * (k - 2) + 1 : Nat) : Int) * S.num) * ((1 * (S.den * S.den) : Nat) : Int) at hquad
    change (((k - 1 : Nat) : Int) * S.num) * 1 ≤ ((p * (k - 2) + 1 : Nat) : Int) * ((1 * S.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one] at hquad ⊢
    have hfac : (S.num * (S.den : Int)) * (((k - 1 : Nat) : Int) * S.num) ≤
        (S.num * (S.den : Int)) * (((p * (k - 2) + 1 : Nat) : Int) * (S.den : Int)) := by grind
    have hpos : (0 : Int) < S.num * (S.den : Int) := Int.mul_pos hSpos (QRat.den_int_pos S)
    have hfin := Int.le_of_mul_le_mul_left hfac hpos
    grind

/-- **Exact Degree-2 Lasserre PSD Witness Attaining `SOS_2(k, p) = (p*(k-2)+1) / (p*(k-1))`**
    (`sos2_kap_exact_witness_all_k_all_prime`):
    For EVERY `k ≥ 3` and EVERY prime `p > k`, the symmetric moment matrix with
    `α = (p*(k - 2) + 1) / (p*(k - 1))`, `β = (k - 2) / (k - 1) * α` satisfies `ValidSOS2 p k x Y`
    with exact equality `(k - 1) * ∑ x_i = p*(k - 2) + 1`! -/
theorem sos2_kap_exact_witness_all_k_all_prime {p k : Nat} (hp : IsPrimeNat p) (hk : 3 ≤ k) (hpk : k < p) :
    let α : QRat := QRat.mkPos ((p * (k - 2) + 1 : Nat) : Int) (p * (k - 1)) (Nat.mul_pos (by have := hp.1; omega) (by omega))
    let β : QRat := QRat.mkPos ((k - 2 : Nat) : Int) (k - 1) (by omega) * α
    let x : Nat → QRat := fun _ => α
    let Y : Nat → Nat → QRat := fun i j => if i == j then α else β
    ValidSOS2 p k x Y ∧
    QRat.ofNat (k - 1) * rSum (List.range p) x ≈q QRat.ofNat (p * (k - 2) + 1) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  dsimp only
  let α : QRat := QRat.mkPos ((p * (k - 2) + 1 : Nat) : Int) (p * (k - 1)) (Nat.mul_pos (by omega) (by omega))
  let β : QRat := QRat.mkPos ((k - 2 : Nat) : Int) (k - 1) (by omega) * α
  let x : Nat → QRat := fun _ => α
  let Y : Nat → Nat → QRat := fun i j => if i == j then α else β
  have hα_bd : QRat.zero ≤ α ∧ α ≤ QRat.one := by
    constructor
    · change (0 : Int) * ((p * (k - 1) : Nat) : Int) ≤ ((p * (k - 2) + 1 : Nat) : Int) * 1; omega
    · change ((p * (k - 2) + 1 : Nat) : Int) * 1 ≤ 1 * ((p * (k - 1) : Nat) : Int)
      have : p * (k - 2) + 1 ≤ p * (k - 1) := by
        rw [show k - 1 = (k - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]; omega
      omega
  have hβ_bd : QRat.zero ≤ β ∧ β ≤ α ∧ α + α - QRat.one ≤ β := by
    refine ⟨?_, ?_, ?_⟩
    · change (0 : Int) * (((k - 1) * (p * (k - 1)) : Nat) : Int) ≤
        (((k - 2 : Nat) : Int) * ((p * (k - 2) + 1 : Nat) : Int)) * 1
      rw [Int.zero_mul, Int.mul_one]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · change (((k - 2 : Nat) : Int) * ((p * (k - 2) + 1 : Nat) : Int)) * ((p * (k - 1) : Nat) : Int) ≤
        ((p * (k - 2) + 1 : Nat) : Int) * (((k - 1) * (p * (k - 1)) : Nat) : Int)
      simp only [Int.natCast_mul]
      have h1 : ((k - 2 : Nat) : Int) ≤ ((k - 1 : Nat) : Int) := by omega
      have h2 : (0 : Int) ≤ ((p * (k - 2) + 1 : Nat) : Int) * ((p : Int) * ((k - 1 : Nat) : Int)) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      have := Int.mul_le_mul_of_nonneg_right h1 h2; grind
    · -- `2α - 1 ≤ β <==> p*(k-1)^2 - k*(p*(k-2) + 1) = p - k ≥ 0`!
      change (((((p * (k - 2) + 1 : Nat) : Int) * ((p * (k - 1) : Nat) : Int) +
          ((p * (k - 2) + 1 : Nat) : Int) * ((p * (k - 1) : Nat) : Int)) * 1 -
          1 * (((p * (k - 1)) * (p * (k - 1)) : Nat) : Int)) * (((k - 1) * (p * (k - 1)) : Nat) : Int)) ≤
        (((k - 2 : Nat) : Int) * ((p * (k - 2) + 1 : Nat) : Int)) *
          ((((p * (k - 1)) * (p * (k - 1))) * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      have hkm1 : ((k - 1 : Nat) : Int) = ((k - 2 : Nat) : Int) + 1 := by omega
      have hpk' : ((k - 2 : Nat) : Int) + 2 < (p : Int) := by omega
      have hpos : (0 : Int) ≤ ((p : Int) * ((k - 1 : Nat) : Int)) * ((p : Int) * ((k - 1 : Nat) : Int)) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))
      -- Factor out `(p*(k-1))^2`: residual is `p - k > 0`!
      have hres : (0 : Int) ≤ ((p : Int) - (((k - 2 : Nat) : Int) + 2)) *
          (((p : Int) * ((k - 1 : Nat) : Int)) * ((p : Int) * ((k - 1 : Nat) : Int))) :=
        Int.mul_nonneg (by omega) hpos
      rw [hkm1] at hres ⊢; grind
  constructor
  · refine ⟨fun i _ => ⟨hα_bd.1, hα_bd.2, by simp [QRat.eqv_refl]⟩,
            fun i _ j _ => ?_, fun a _ d hd1 hdp r hr => ?_, fun c0 c => ?_⟩
    · by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨QRat.eqv_refl _, hα_bd.1, QRat.le_refl _, ?_⟩
        exact QRat.le_trans hβ_bd.2.2 hβ_bd.2.1
      · have hji : j ≠ i := fun h => hij h.symm
        simp only [beq_iff_eq, hij, hji, ↓reduceIte]
        exact ⟨QRat.eqv_refl _, hβ_bd.1, hβ_bd.2.1, hβ_bd.2.2⟩
    · -- Pairwise `k`-AP constraint: every `s ≠ r` has distinct vertex `(a + s*d)%p ≠ (a + r*d)%p`,
      -- so sum = `(k - 1) * β = (k - 2) * α`!
      have hterm : ∀ s ∈ List.range k,
          (if s == r then QRat.zero else Y ((a + r * d) % p) ((a + s * d) % p)) ≈q
          (if s == r then QRat.zero else β) := by
        intro s hs; have hs_lt := List.mem_range.mp hs
        by_cases hsr : s = r
        · subst hsr; simp [QRat.eqv_refl]
        · simp only [beq_iff_eq, hsr, ↓reduceIte, Y]
          have hne_v : (a + r * d) % p ≠ (a + s * d) % p := by
            intro heq
            have hmod_eq : (r * d) % p = (s * d) % p := by
              rw [Nat.add_comm a (r * d), Nat.add_comm a (s * d)] at heq
              exact zp_mod_add_cancel hp1 heq
            let gap := if r < s then s - r else r - s
            have hgap1 : 1 ≤ gap := by dsimp only [gap]; split <;> omega
            have hgapp : gap < p := by dsimp only [gap]; split <;> omega
            have hdiff : (gap * d) % p = 0 := by
              dsimp only [gap]; split
              · rename_i hrs
                have hadd : (s - r) * d + r * d = s * d := by rw [← Nat.add_mul, show s - r + r = s by omega]
                have h1 : ((s - r) * d + r * d) % p = (0 + r * d) % p := by rw [hadd, Nat.zero_add, hmod_eq]
                have h2 := zp_mod_add_cancel hp1 h1; simpa using h2
              · rename_i hrs
                have hadd : (r - s) * d + s * d = r * d := by rw [← Nat.add_mul, show r - s + s = r by omega]
                have h1 : ((r - s) * d + s * d) % p = (0 + s * d) % p := by rw [hadd, Nat.zero_add, ← hmod_eq]
                have h2 := zp_mod_add_cancel hp1 h1; simpa using h2
            exact prime_mul_mod_ne_zero hp hgap1 hgapp hd1 hdp hdiff
          simp only [hne_v, ↓reduceIte]; exact QRat.eqv_refl _
      have hcount : rSum (List.range k) (fun s => if s == r then QRat.zero else β) ≈q QRat.ofNat (k - 1) * β := by
        have hgen : ∀ (l : List Nat), l.Nodup → rSum l (fun s => if s == r then QRat.zero else β) ≈q
            QRat.ofNat (if r ∈ l then l.length - 1 else l.length) * β := by
          intro l; induction l with
          | nil => intro _; simp [rSum]; unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * β.den : Nat) : Int) = (0 * β.num) * 1; grind
          | cons a t iht =>
            intro hnd; rw [List.nodup_cons] at hnd; simp only [rSum, List.mem_cons]
            by_cases har : a = r
            · subst har
              have h1 := iht hnd.2; simp only [hnd.1, ↓reduceIte] at h1
              simp only [beq_self_eq_true, true_or, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
              exact QRat.eqv_trans (QRat.zero_add_eqv _) h1
            · have har' : ¬(r = a) := fun h => har h.symm
              rw [beq_false_of_ne har]
              simp only [Bool.false_eq_true, har', false_or, ↓reduceIte, List.length_cons]
              have h1 := iht hnd.2
              have hstep : β + QRat.ofNat (if r ∈ t then t.length - 1 else t.length) * β ≈q
                  QRat.ofNat (if r ∈ t then t.length + 1 - 1 else t.length + 1) * β := by
                split
                · rename_i hm
                  have ht1 : 1 ≤ t.length := by cases t with | nil => cases hm | cons _ _ => simp
                  unfold QRat.eqv QRat.ofNat
                  change (β.num * ((1 * β.den : Nat) : Int) + (((t.length - 1 : Nat) : Int) * β.num) * (β.den : Int)) * ((1 * β.den : Nat) : Int) =
                    (((t.length + 1 - 1 : Nat) : Int) * β.num) * ((β.den * (1 * β.den) : Nat) : Int)
                  simp only [Int.natCast_mul, Int.natCast_one]
                  have : 1 + ((t.length - 1 : Nat) : Int) = ((t.length + 1 - 1 : Nat) : Int) := by omega
                  grind
                · unfold QRat.eqv QRat.ofNat
                  change (β.num * ((1 * β.den : Nat) : Int) + ((t.length : Int) * β.num) * (β.den : Int)) * ((1 * β.den : Nat) : Int) =
                    (((t.length + 1 : Nat) : Int) * β.num) * ((β.den * (1 * β.den) : Nat) : Int)
                  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
              exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) h1) hstep
        have hc := hgen (List.range k) List.nodup_range
        simp only [List.mem_range, hr, ↓reduceIte, List.length_range] at hc; exact hc
      have hkm1β : QRat.ofNat (k - 1) * β ≈q QRat.ofNat (k - 2) * α := by
        unfold QRat.eqv β QRat.ofNat QRat.mkPos
        change (((k - 1 : Nat) : Int) * (((k - 2 : Nat) : Int) * α.num)) * ((1 * α.den : Nat) : Int) =
          (((k - 2 : Nat) : Int) * α.num) * ((1 * ((k - 1) * α.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv (QRat.eqv_trans (rSum_eqv_congr (List.range k) hterm) (QRat.eqv_trans hcount hkm1β))
    · -- Exact Sum-of-Squares PSD proof:
      -- `c0^2 + 2 c0 α T + (α - β) Q + β T^2 = (c0 + α T)^2 + ((α - β) / p) * (p Q - T^2) ≥ 0`!
      let T := rSum (List.range p) c
      let Q := rSum (List.range p) (fun i => c i * c i)
      -- First prove `T^2 ≤ p * Q` via exact SOS `∑_i ∑_j (c i - c j)^2 = 2 * (p * Q - T^2) ≥ 0`!
      have hT2_le_pQ : T * T ≤ QRat.ofNat p * Q := by
        have h2sos : rSum (List.range p) (fun i => rSum (List.range p) (fun j => (c i - c j) * (c i - c j))) ≈q
            QRat.ofInt 2 * (QRat.ofNat p * Q - T * T) := by
          have hinner : ∀ i ∈ List.range p,
              rSum (List.range p) (fun j => (c i - c j) * (c i - c j)) ≈q
              QRat.ofNat p * (c i * c i) - QRat.ofInt 2 * c i * T + Q := by
            intro i _
            have hexp : ∀ j ∈ List.range p, (c i - c j) * (c i - c j) ≈q
                (c i * c i - QRat.ofInt 2 * c i * c j) + c j * c j := by
              intro j _; let a := c i; let b := c j
              unfold QRat.eqv QRat.ofInt
              change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (a.num * (b.den : Int) - b.num * (a.den : Int))) *
                  ((((a.den * a.den) * ((1 * a.den) * b.den)) * (b.den * b.den) : Nat) : Int) =
                (((a.num * a.num) * (((1 * a.den) * b.den : Nat) : Int) -
                  ((2 * a.num) * b.num) * ((a.den * a.den : Nat) : Int)) * ((b.den * b.den : Nat) : Int) +
                  (b.num * b.num) * (((a.den * a.den) * ((1 * a.den) * b.den) : Nat) : Int)) *
                  (((a.den * b.den) * (a.den * b.den) : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_one]; grind
            have s1 := rSum_eqv_congr (List.range p) hexp
            have s2 := rSum_add (List.range p) (fun j => c i * c i - QRat.ofInt 2 * c i * c j) (fun j => c j * c j)
            have s3 := rSum_sub (List.range p) (fun _ => c i * c i) (fun j => QRat.ofInt 2 * c i * c j)
            have s4 := rSum_const (List.range p) (c i * c i); rw [List.length_range] at s4
            have s5 := rSum_mul_left (List.range p) (QRat.ofInt 2 * c i) c
            exact QRat.eqv_trans s1 (QRat.eqv_trans s2
              (QRat.eqv_add_congr (QRat.eqv_trans s3 (QRat.eqv_sub_congr s4 s5)) (QRat.eqv_refl Q)))
          have hs1 := rSum_eqv_congr (List.range p) hinner
          have hs2 := rSum_add (List.range p) (fun i => QRat.ofNat p * (c i * c i) - QRat.ofInt 2 * c i * T) (fun _ => Q)
          have hs3 := rSum_sub (List.range p) (fun i => QRat.ofNat p * (c i * c i)) (fun i => QRat.ofInt 2 * c i * T)
          have hs4 := rSum_mul_left (List.range p) (QRat.ofNat p) (fun i => c i * c i)
          have hs5 : rSum (List.range p) (fun i => QRat.ofInt 2 * c i * T) ≈q QRat.ofInt 2 * (T * T) := by
            have ha : ∀ i ∈ List.range p, QRat.ofInt 2 * c i * T ≈q (QRat.ofInt 2 * T) * c i := fun i _ => by
              unfold QRat.eqv QRat.ofInt; let a := c i
              change ((2 * a.num) * T.num) * (((1 * T.den) * a.den : Nat) : Int) =
                ((2 * T.num) * a.num) * (((1 * a.den) * T.den : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_one]; grind
            have hb := rSum_mul_left (List.range p) (QRat.ofInt 2 * T) c
            have hc : (QRat.ofInt 2 * T) * T ≈q QRat.ofInt 2 * (T * T) := by
              unfold QRat.eqv QRat.ofInt
              change ((2 * T.num) * T.num) * ((1 * (T.den * T.den) : Nat) : Int) =
                (2 * (T.num * T.num)) * (((1 * T.den) * T.den : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_one]; grind
            exact QRat.eqv_trans (rSum_eqv_congr (List.range p) ha) (QRat.eqv_trans hb hc)
          have hs6 := rSum_const (List.range p) Q; rw [List.length_range] at hs6
          have hs7 : (QRat.ofNat p * Q - QRat.ofInt 2 * (T * T)) + QRat.ofNat p * Q ≈q
              QRat.ofInt 2 * (QRat.ofNat p * Q - T * T) := by
            let A := QRat.ofNat p * Q; let B := T * T
            unfold QRat.eqv QRat.ofInt
            change ((A.num * ((1 * B.den : Nat) : Int) - (2 * B.num) * (A.den : Int)) * (A.den : Int) +
                A.num * ((A.den * (1 * B.den) : Nat) : Int)) * ((1 * (A.den * B.den) : Nat) : Int) =
              (2 * (A.num * (B.den : Int) - B.num * (A.den : Int))) * (((A.den * (1 * B.den)) * A.den : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.eqv_trans hs1 (QRat.eqv_trans hs2
            (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_trans hs3 (QRat.eqv_sub_congr hs4 hs5)) hs6) hs7))
        have hnn : QRat.zero ≤ rSum (List.range p) (fun i => rSum (List.range p) (fun j => (c i - c j) * (c i - c j))) :=
          rSum_nonneg (List.range p) fun i _ => rSum_nonneg (List.range p) fun j _ => QRat.sq_nonneg _
        have h0le := QRat.le_of_eqv_right hnn h2sos
        change (0 : Int) * ((1 * ((1 * Q.den) * (T.den * T.den)) : Nat) : Int) ≤
          (2 * (((p : Int) * Q.num) * ((T.den * T.den : Nat) : Int) -
            (T.num * T.num) * ((1 * Q.den : Nat) : Int))) * 1 at h0le
        change (T.num * T.num) * ((1 * Q.den : Nat) : Int) ≤ ((p : Int) * Q.num) * ((T.den * T.den : Nat) : Int)
        omega
      -- Simplify quadratic form to `(c0 + α T)^2 + ((α - β) / p) * (p Q - T^2)`!
      have hlin : rSum (List.range p) (fun i => c i * α) ≈q α * T :=
        QRat.eqv_trans (rSum_eqv_congr (List.range p) fun i _ => QRat.mul_comm_eqv (c i) α) (rSum_mul_left (List.range p) α c)
      have hquad : rSum (List.range p) (fun i => rSum (List.range p) (fun j => c i * c j * Y i j)) ≈q
          (α - β) * Q + β * (T * T) := by
        have hinner : ∀ i ∈ List.range p,
            rSum (List.range p) (fun j => c i * c j * Y i j) ≈q
            (α - β) * (c i * c i) + β * (c i * T) := by
          intro i hi; have hi_lt := List.mem_range.mp hi
          have hsp : ∀ j ∈ List.range p, c i * c j * Y i j ≈q
              (if i == j then (α - β) * (c i * c i) else QRat.zero) + (β * c i) * c j := by
            intro j _
            by_cases hij : i = j
            · subst hij; simp only [Y, beq_self_eq_true, ↓reduceIte]
              let a := c i
              unfold QRat.eqv
              change ((a.num * a.num) * α.num) * (((((α.den * β.den) * (a.den * a.den)) * ((β.den * a.den) * a.den)) : Nat) : Int) =
                (((α.num * (β.den : Int) - β.num * (α.den : Int)) * (a.num * a.num)) * (((β.den * a.den) * a.den : Nat) : Int) +
                  ((β.num * a.num) * a.num) * (((α.den * β.den) * (a.den * a.den) : Nat) : Int)) *
                  (((a.den * a.den) * α.den : Nat) : Int)
              simp only [Int.natCast_mul]; grind
            · simp only [Y, beq_iff_eq, hij, ↓reduceIte]
              have h1 : c i * c j * β ≈q (β * c i) * c j := by
                unfold QRat.eqv; let a := c i; let b := c j
                change ((a.num * b.num) * β.num) * (((β.den * a.den) * b.den : Nat) : Int) =
                  ((β.num * a.num) * b.num) * (((a.den * b.den) * β.den : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              exact QRat.eqv_trans h1 (QRat.eqv_symm (QRat.zero_add_eqv _))
          have hdiag : rSum (List.range p) (fun j => if i == j then (α - β) * (c i * c i) else QRat.zero) ≈q
              (α - β) * (c i * c i) := by
            have hgen : ∀ (l : List Nat), l.Nodup → rSum l (fun j => if i == j then (α - β) * (c i * c i) else QRat.zero) ≈q
                if i ∈ l then (α - β) * (c i * c i) else QRat.zero := by
              intro l; induction l with
              | nil => intro _; simp [rSum]; exact QRat.eqv_refl _
              | cons a t iht =>
                intro hnd; rw [List.nodup_cons] at hnd; simp only [rSum, List.mem_cons]
                by_cases hia : i = a
                · subst hia; have h1 := iht hnd.2; simp only [hnd.1, ↓reduceIte] at h1
                  simp only [beq_self_eq_true, true_or, ↓reduceIte]
                  exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) h1) (QRat.add_zero_eqv _)
                · rw [beq_false_of_ne hia]
                  simp only [Bool.false_eq_true, hia, false_or, ↓reduceIte]
                  exact QRat.eqv_trans (QRat.zero_add_eqv _) (iht hnd.2)
            have hd := hgen (List.range p) List.nodup_range
            simp only [List.mem_range, hi_lt, ↓reduceIte] at hd; exact hd
          have hmul2 : rSum (List.range p) (fun j => (β * c i) * c j) ≈q β * (c i * T) :=
            QRat.eqv_trans (rSum_mul_left (List.range p) (β * c i) c) (QRat.mul_assoc_eqv β (c i) T)
          exact QRat.eqv_trans (rSum_eqv_congr (List.range p) hsp)
            (QRat.eqv_trans (rSum_add (List.range p) _ _) (QRat.eqv_add_congr hdiag hmul2))
        have hs1 := rSum_eqv_congr (List.range p) hinner
        have hs2 := rSum_add (List.range p) (fun i => (α - β) * (c i * c i)) (fun i => β * (c i * T))
        have hs3 := rSum_mul_left (List.range p) (α - β) (fun i => c i * c i)
        have hs4 : rSum (List.range p) (fun i => β * (c i * T)) ≈q β * (T * T) := by
          have ha : ∀ i ∈ List.range p, β * (c i * T) ≈q (β * T) * c i := fun i _ => by
            unfold QRat.eqv; let a := c i
            change (β.num * (a.num * T.num)) * (((β.den * T.den) * a.den : Nat) : Int) =
              ((β.num * T.num) * a.num) * ((β.den * (a.den * T.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          have hb := rSum_mul_left (List.range p) (β * T) c
          exact QRat.eqv_trans (rSum_eqv_congr (List.range p) ha) (QRat.eqv_trans hb (QRat.mul_assoc_eqv β T T))
        exact QRat.eqv_trans hs1 (QRat.eqv_trans hs2 (QRat.eqv_add_congr hs3 hs4))
      -- Crucial exact parameter identity: `p * (β - α^2) = -(α - β)`, i.e. `p * α^2 = α + (p - 1) * β`!
      have hparam : QRat.ofNat p * (β - α * α) ≈q -(α - β) := by
        unfold QRat.eqv α β QRat.ofNat QRat.mkPos
        change ((p : Int) * ((((k - 2 : Nat) : Int) * ((p * (k - 2) + 1 : Nat) : Int)) *
            (((p * (k - 1)) * (p * (k - 1)) : Nat) : Int) -
            (((p * (k - 2) + 1 : Nat) : Int) * ((p * (k - 2) + 1 : Nat) : Int)) *
            (((k - 1) * (p * (k - 1)) : Nat) : Int))) *
            (((p * (k - 1)) * ((k - 1) * (p * (k - 1))) : Nat) : Int) =
          (-(((p * (k - 2) + 1 : Nat) : Int) * (((k - 1) * (p * (k - 1)) : Nat) : Int) -
            (((k - 2 : Nat) : Int) * ((p * (k - 2) + 1 : Nat) : Int)) * ((p * (k - 1) : Nat) : Int))) *
            ((1 * (((k - 1) * (p * (k - 1))) * ((p * (k - 1)) * (p * (k - 1)))) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
        have hkm1 : ((k - 1 : Nat) : Int) = ((k - 2 : Nat) : Int) + 1 := by omega
        rw [hkm1]; grind
      -- Multiply total quadratic form by `p`: `p * QF = p * (c0 + α T)^2 + (α - β) * (p Q - T^2) ≥ 0`!
      have hQF_eq : QRat.ofNat p * (c0 * c0 + QRat.ofInt 2 * c0 * rSum (List.range p) (fun i => c i * α) +
          rSum (List.range p) (fun i => rSum (List.range p) (fun j => c i * c j * Y i j))) ≈q
          QRat.ofNat p * ((c0 + α * T) * (c0 + α * T)) + (α - β) * (QRat.ofNat p * Q - T * T) := by
        have s1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat p))
          (QRat.eqv_add_congr (QRat.eqv_add_congr (QRat.eqv_refl (c0 * c0)) (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofInt 2 * c0)) hlin)) hquad)
        -- Pure rational identity using `hparam`:
        have s2 : QRat.ofNat p * (c0 * c0 + QRat.ofInt 2 * c0 * (α * T) + ((α - β) * Q + β * (T * T))) ≈q
            QRat.ofNat p * ((c0 + α * T) * (c0 + α * T)) + (α - β) * (QRat.ofNat p * Q) +
            (QRat.ofNat p * (β - α * α)) * (T * T) := by
          unfold QRat.eqv QRat.ofNat QRat.ofInt
          let pI : Int := (p : Int)
          -- Expand cross-multiplied integer polynomials via `grind`!
          change (pI * (((c0.num * c0.num) * (((1 * c0.den) * (α.den * T.den) : Nat) : Int) +
              ((2 * c0.num) * (α.num * T.num)) * ((c0.den * c0.den : Nat) : Int)) *
              ((((α.den * β.den) * Q.den) * (β.den * (T.den * T.den)) : Nat) : Int) +
              (((α.num * (β.den : Int) - β.num * (α.den : Int)) * Q.num) * ((β.den * (T.den * T.den) : Nat) : Int) +
                (β.num * (T.num * T.num)) * (((α.den * β.den) * Q.den : Nat) : Int)) *
              (((c0.den * c0.den) * ((1 * c0.den) * (α.den * T.den)) : Nat) : Int))) *
              ((((1 * ((c0.den * (α.den * T.den)) * (c0.den * (α.den * T.den)))) *
                ((α.den * β.den) * (1 * Q.den))) *
                ((1 * (β.den * (α.den * α.den))) * (T.den * T.den)) : Nat) : Int) =
            ((((pI * ((c0.num * ((α.den * T.den : Nat) : Int) + (α.num * T.num) * (c0.den : Int)) *
                  (c0.num * ((α.den * T.den : Nat) : Int) + (α.num * T.num) * (c0.den : Int)))) *
                (((α.den * β.den) * (1 * Q.den) : Nat) : Int) +
                ((α.num * (β.den : Int) - β.num * (α.den : Int)) * (pI * Q.num)) *
                ((1 * ((c0.den * (α.den * T.den)) * (c0.den * (α.den * T.den))) : Nat) : Int)) *
                (((1 * (β.den * (α.den * α.den))) * (T.den * T.den) : Nat) : Int)) +
              ((pI * (β.num * ((α.den * α.den : Nat) : Int) - (α.num * α.num) * (β.den : Int))) * (T.num * T.num)) *
                (((1 * ((c0.den * (α.den * T.den)) * (c0.den * (α.den * T.den)))) *
                  ((α.den * β.den) * (1 * Q.den)) : Nat) : Int)) *
              ((1 * (((c0.den * c0.den) * ((1 * c0.den) * (α.den * T.den))) *
                (((α.den * β.den) * Q.den) * (β.den * (T.den * T.den)))) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have s3 := QRat.eqv_add_congr (QRat.eqv_refl (QRat.ofNat p * ((c0 + α * T) * (c0 + α * T)) + (α - β) * (QRat.ofNat p * Q)))
          (QRat.eqv_mul_congr hparam (QRat.eqv_refl (T * T)))
        have s4 : QRat.ofNat p * ((c0 + α * T) * (c0 + α * T)) + (α - β) * (QRat.ofNat p * Q) +
            (-(α - β)) * (T * T) ≈q
            QRat.ofNat p * ((c0 + α * T) * (c0 + α * T)) + (α - β) * (QRat.ofNat p * Q - T * T) := by
          let A := QRat.ofNat p * ((c0 + α * T) * (c0 + α * T))
          let D := α - β; let U := QRat.ofNat p * Q; let V := T * T
          unfold QRat.eqv
          change (((A.num * ((D.den * U.den : Nat) : Int) + (D.num * U.num) * (A.den : Int)) * ((D.den * V.den : Nat) : Int) +
              ((-D.num) * V.num) * ((A.den * (D.den * U.den) : Nat) : Int)) * ((A.den * (D.den * (U.den * V.den)) : Nat) : Int)) =
            (A.num * ((D.den * (U.den * V.den) : Nat) : Int) +
              (D.num * (U.num * (V.den : Int) - V.num * (U.den : Int))) * (A.den : Int)) *
              (((A.den * (D.den * U.den)) * (D.den * V.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 s4))
      have hterm1 : QRat.zero ≤ QRat.ofNat p * ((c0 + α * T) * (c0 + α * T)) := by
        have h0 : QRat.zero ≈q QRat.ofNat p * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = ((p : Int) * 0) * 1; grind
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg p) (QRat.sq_nonneg _))
      have hD_nn : QRat.zero ≤ α - β := by
        have := hβ_bd.2.1
        change β.num * (α.den : Int) ≤ α.num * (β.den : Int) at this
        change (0 : Int) * ((α.den * β.den : Nat) : Int) ≤ (α.num * (β.den : Int) - β.num * (α.den : Int)) * 1
        omega
      have hPQ_nn : QRat.zero ≤ QRat.ofNat p * Q - T * T := by
        change (T.num * T.num) * ((1 * Q.den : Nat) : Int) ≤ ((p : Int) * Q.num) * ((T.den * T.den : Nat) : Int) at hT2_le_pQ
        change (0 : Int) * (((1 * Q.den) * (T.den * T.den) : Nat) : Int) ≤
          (((p : Int) * Q.num) * ((T.den * T.den : Nat) : Int) - (T.num * T.num) * ((1 * Q.den : Nat) : Int)) * 1
        omega
      have hterm2 : QRat.zero ≤ (α - β) * (QRat.ofNat p * Q - T * T) := by
        have h0 : QRat.zero ≈q (α - β) * QRat.zero := by
          unfold QRat.eqv QRat.zero; change 0 * (((α - β).den * 1 : Nat) : Int) = ((α - β).num * 0) * 1; grind
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left hD_nn hPQ_nn)
      have hpQF_nn : QRat.zero ≤ QRat.ofNat p * (c0 * c0 + QRat.ofInt 2 * c0 * rSum (List.range p) (fun i => c i * α) +
          rSum (List.range p) (fun i => rSum (List.range p) (fun j => c i * c j * Y i j))) :=
        QRat.le_of_eqv_right
          (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv QRat.zero)) (QRat.add_le_add hterm1 hterm2))
          (QRat.eqv_symm hQF_eq)
      let QF := c0 * c0 + QRat.ofInt 2 * c0 * rSum (List.range p) (fun i => c i * α) +
          rSum (List.range p) (fun i => rSum (List.range p) (fun j => c i * c j * Y i j))
      change (0 : Int) * ((1 * QF.den : Nat) : Int) ≤ ((p : Int) * QF.num) * 1 at hpQF_nn
      change (0 : Int) * (QF.den : Int) ≤ QF.num * 1
      have hp_pos : (0 : Int) < (p : Int) := by omega
      have h0le : (p : Int) * 0 ≤ (p : Int) * QF.num := by omega
      have := Int.le_of_mul_le_mul_left h0le hp_pos; omega
  · have h1 := rSum_const (List.range p) α; rw [List.length_range] at h1
    have h2 : QRat.ofNat (k - 1) * (QRat.ofNat p * α) ≈q QRat.ofNat (p * (k - 2) + 1) := by
      unfold QRat.eqv α QRat.ofNat QRat.mkPos
      change (((k - 1 : Nat) : Int) * ((p : Int) * ((p * (k - 2) + 1 : Nat) : Int))) * 1 =
        ((p * (k - 2) + 1 : Nat) : Int) * ((1 * (1 * (p * (k - 1))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) h1) h2

/-- **CROWN THEOREM 4.1 (`R368a`, All-`k`, All-Prime Strict Convex Hierarchy Separation `SOS_2 < SA_k = LP_1`)**:
    For EVERY `k ≥ 3` and EVERY prime `p > k`:
    1. Full level-`k` Sherali–Adams equals `LP_1`: `SA_k(k, p) = LP_1(k, p) = (k - 1) / k`;
    2. Degree-2 Lasserre PSD equals `SOS_2(k, p) = (p * (k - 2) + 1) / (p * (k - 1))`;
    3. Strict universal gap: `SOS_2(k, p) < SA_k(k, p)` with exact separation
       `SA_k(k, p) - SOS_2(k, p) = (p - k) / (p * k * (k - 1)) > 0`! -/
theorem convex_hierarchy_strict_separation_all_k_all_prime {p k : Nat}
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
    (∃ x y, ValidSAkLocal p k x y ∧ rSum (List.range p) x ≈q QRat.ofNat p * val_SAk) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  dsimp only
  let val_SOS2 : QRat := QRat.mkPos ((p * (k - 2) + 1 : Nat) : Int) (p * (k - 1)) (Nat.mul_pos (by omega) (by omega))
  let val_SAk : QRat := QRat.mkPos ((k - 1 : Nat) : Int) k (by omega)
  let gap : QRat := QRat.mkPos ((p - k : Nat) : Int) (p * k * (k - 1)) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `val_SOS2 < val_SAk`!
    change ((p * (k - 2) + 1 : Nat) : Int) * (k : Int) < ((k - 1 : Nat) : Int) * ((p * (k - 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    have hkm1 : ((k - 1 : Nat) : Int) = ((k - 2 : Nat) : Int) + 1 := by omega
    have hk_eq : (k : Int) = ((k - 2 : Nat) : Int) + 2 := by omega
    rw [hkm1, hk_eq]; grind
  · -- Exact gap `(p - k) / (p * k * (k - 1))`!
    unfold QRat.eqv QRat.mkPos
    change (((k - 1 : Nat) : Int) * ((p * (k - 1) : Nat) : Int) - ((p * (k - 2) + 1 : Nat) : Int) * (k : Int)) *
        ((p * k * (k - 1) : Nat) : Int) =
      ((p - k : Nat) : Int) * ((k * (p * (k - 1)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    have hkm1 : ((k - 1 : Nat) : Int) = ((k - 2 : Nat) : Int) + 1 := by omega
    have hk_eq : (k : Int) = ((k - 2 : Nat) : Int) + 2 := by omega
    have hpk_sub : ((p - k : Nat) : Int) = (p : Int) - (k : Int) := by omega
    rw [hpk_sub, hkm1, hk_eq]; grind
  · -- Upper bound on `ValidSOS2`:
    intro x Y hSOS
    have hup := sos2_kap_upper_all_k_all_prime hp hk (by omega) hSOS
    let S := rSum (List.range p) x
    change (((k - 1 : Nat) : Int) * S.num) * 1 ≤ ((p * (k - 2) + 1 : Nat) : Int) * ((1 * S.den : Nat) : Int) at hup
    change S.num * ((1 * (p * (k - 1)) : Nat) : Int) ≤ ((p : Int) * ((p * (k - 2) + 1 : Nat) : Int)) * (S.den : Int)
    simp only [Int.natCast_mul, Int.natCast_one] at hup ⊢
    have hmul := Int.mul_le_mul_of_nonneg_left hup (show (0 : Int) ≤ (p : Int) by omega)
    grind
  · -- Exact witness for `ValidSOS2`:
    obtain ⟨hW, _⟩ := sos2_kap_exact_witness_all_k_all_prime hp hk hpk
    refine ⟨_, _, hW, ?_⟩
    have hc := rSum_const (List.range p) val_SOS2; rw [List.length_range] at hc; exact hc
  · -- Exact witness for `ValidSAkLocal`:
    obtain ⟨hSA, _⟩ := sa_k_blindness_all_k_all_prime hp hk (by omega)
    refine ⟨_, _, hSA, ?_⟩
    have hc := rSum_const (List.range p) val_SAk; rw [List.length_range] at hc; exact hc

/-! ### Section 3: Exact Integer Gowers `U^2` / `U^3` Norms, Monotonicity, & 3- and 4-Point GvN over `ℤ/pℤ` -/

/-- Exact integer `L²`-norm squared over `ℤ/pℤ`. -/
def l2NormSqZp (p : Nat) (f : Nat → Int) : Int :=
  zSum (List.range p) (fun x => f x * f x)

/-- Exact integer `U²` Gowers 4th-power norm over `ℤ/pℤ`:
    `U²_4(f) := ∑_{h < p} (∑_{x < p} f(x) * f((x + h) % p))²`. -/
def u2Norm4Zp (p : Nat) (f : Nat → Int) : Int :=
  zSum (List.range p) (fun h =>
    let s := zSum (List.range p) (fun x => f x * f ((x + h) % p))
    s * s)

/-- Exact integer `U³` Gowers 8th-power norm over `ℤ/pℤ`:
    `U³_8(f) := ∑_{h1 < p} U²_4(x ↦ f(x) * f((x + h1) % p))`. -/
def u3Norm8Zp (p : Nat) (f : Nat → Int) : Int :=
  zSum (List.range p) (fun h1 => u2Norm4Zp p (fun x => f x * f ((x + h1) % p)))

theorem l2NormSqZp_nonneg (p : Nat) (f : Nat → Int) : 0 ≤ l2NormSqZp p f :=
  zSum_nonneg (List.range p) fun _ _ => int_sq_nonneg _

theorem u2Norm4Zp_nonneg (p : Nat) (f : Nat → Int) : 0 ≤ u2Norm4Zp p f :=
  zSum_nonneg (List.range p) fun _ _ => int_sq_nonneg _

theorem u3Norm8Zp_nonneg (p : Nat) (f : Nat → Int) : 0 ≤ u3Norm8Zp p f :=
  zSum_nonneg (List.range p) fun _ _ => u2Norm4Zp_nonneg p _

theorem l2NormSqZp_le_of_abs_le_one (p : Nat) (f : Nat → Int)
    (hf : ∀ x < p, -1 ≤ f x ∧ f x ≤ 1) : l2NormSqZp p f ≤ (p : Int) := by
  have h1 : l2NormSqZp p f ≤ zSum (List.range p) (fun _ => (1 : Int)) :=
    zSum_le_zSum (List.range p) fun x hx => by
      have hb := hf x (List.mem_range.mp hx)
      exact int_sq_le_of_abs_le hb.1 hb.2
  rw [zSum_const, List.length_range, Int.mul_one] at h1; exact h1

private theorem int_mul_abs_le_one {a b : Int} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -1 ≤ a * b ∧ a * b ≤ 1 := by
  have ha3 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb3 : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;> decide

theorem u2Norm4Zp_le_of_abs_le_one (p : Nat) (f : Nat → Int)
    (hf : ∀ x < p, -1 ≤ f x ∧ f x ≤ 1) : u2Norm4Zp p f ≤ (p : Int) * (p : Int) * (p : Int) := by
  have h1 : u2Norm4Zp p f ≤ zSum (List.range p) (fun _ => (p : Int) * (p : Int)) := by
    apply zSum_le_zSum (List.range p); intro h _
    have hbd : -(p : Int) ≤ zSum (List.range p) (fun x => f x * f ((x + h) % p)) ∧
        zSum (List.range p) (fun x => f x * f ((x + h) % p)) ≤ (p : Int) := by
      have hp0 : ∀ x ∈ List.range p, -(1 : Int) ≤ f x * f ((x + h) % p) ∧ f x * f ((x + h) % p) ≤ 1 := by
        intro x hx
        have hx_lt := List.mem_range.mp hx
        have h1' := hf x hx_lt
        have h2' := hf ((x + h) % p) (Nat.mod_lt _ (by omega))
        exact int_mul_abs_le_one h1' h2'
      constructor
      · have := zSum_le_zSum (List.range p) (fun x hx => (hp0 x hx).1)
        rw [zSum_const, List.length_range] at this; omega
      · have := zSum_le_zSum (List.range p) (fun x hx => (hp0 x hx).2)
        rw [zSum_const, List.length_range] at this; omega
    exact int_sq_le_of_abs_le hbd.1 hbd.2
  rw [zSum_const, List.length_range] at h1; grind

/-- Exact helper: `(∑_{x < p} g x)^4 ≤ p * U^2_4(g)`. -/
theorem zSum_pow4_le_p_mul_u2 {p : Nat} (hp : 1 ≤ p) (g : Nat → Int) :
    let S := zSum (List.range p) g
    (S * S) * (S * S) ≤ (p : Int) * u2Norm4Zp p g := by
  dsimp only
  -- Rewrite `(∑ g)^2 = ∑_{h < p} ∑_{x < p} g x * g ((x + h) % p)`!
  have hsq : zSum (List.range p) g * zSum (List.range p) g =
      zSum (List.range p) (fun h => zSum (List.range p) (fun x => g x * g ((x + h) % p))) := by
    calc zSum (List.range p) g * zSum (List.range p) g
        = zSum (List.range p) (fun x => g x * zSum (List.range p) g) := (zSum_mul_right (List.range p) g _).symm
      _ = zSum (List.range p) (fun x => g x * zSum (List.range p) (fun h => g ((x + h) % p))) := by
          apply zSum_congr (List.range p); intro x _
          congr 1; exact (zpShift_left_reindex hp x g).symm
      _ = zSum (List.range p) (fun x => zSum (List.range p) (fun h => g x * g ((x + h) % p))) := by
          apply zSum_congr (List.range p); intro x _; exact (zSum_mul_left (List.range p) (g x) _).symm
      _ = zSum (List.range p) (fun h => zSum (List.range p) (fun x => g x * g ((x + h) % p))) :=
          zSum_swap (List.range p) (List.range p) _
  rw [hsq]
  have hcs := zSum_sq_le_len_mul (List.range p) (fun h => zSum (List.range p) (fun x => g x * g ((x + h) % p)))
  rw [List.length_range] at hcs; exact hcs

/-- **Exact Integer Gowers Norm Monotonicity (`gowers_u2_le_u3_zp`)**:
    For EVERY modulus `p ≥ 1` and EVERY `f : Nat → Int`:
    `U^2_4(f)^2 ≤ p^2 * U^3_8(f)`! -/
theorem gowers_u2_le_u3_zp {p : Nat} (hp : 1 ≤ p) (f : Nat → Int) :
    u2Norm4Zp p f * u2Norm4Zp p f ≤ (p : Int) * (p : Int) * u3Norm8Zp p f := by
  have h1 := zSum_sq_le_len_mul (List.range p) (fun h1 =>
    let s := zSum (List.range p) (fun x => f x * f ((x + h1) % p))
    s * s)
  rw [List.length_range] at h1
  have h2 : zSum (List.range p) (fun h1 =>
      let s := zSum (List.range p) (fun x => f x * f ((x + h1) % p))
      (s * s) * (s * s)) ≤ (p : Int) * u3Norm8Zp p f := by
    unfold u3Norm8Zp
    rw [← zSum_mul_left]
    exact zSum_le_zSum (List.range p) fun h1 _ => zSum_pow4_le_p_mul_u2 hp (fun x => f x * f ((x + h1) % p))
  have h3 := Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg p))
  have hre : (p : Int) * ((p : Int) * u3Norm8Zp p f) = (p : Int) * (p : Int) * u3Norm8Zp p f := by grind
  rw [hre] at h3; exact h3

/-- **Exact Integer 3-Point Generalized von Neumann Inequality (`gvn_3pt_u2_zp`)**:
    For EVERY prime `p`, EVERY `0 < a < b < p`, and EVERY `f0, f1, f2 : Nat → Int`:
    `(∑_{x, d < p} f0(x) * f1(x + a*d) * f2(x + b*d))^4 ≤ ‖f0‖_2^4 * U^2_4(f1) * U^2_4(f2)`! -/
theorem gvn_3pt_u2_zp {p a b : Nat} (hp : IsPrimeNat p) (ha : 1 ≤ a) (hab : a < b) (hb : b < p)
    (f0 f1 f2 : Nat → Int) :
    let S := zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      f0 x * f1 ((x + a * d) % p) * f2 ((x + b * d) % p)))
    (S * S) * (S * S) ≤
      (l2NormSqZp p f0 * l2NormSqZp p f0) * u2Norm4Zp p f1 * u2Norm4Zp p f2 := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  dsimp only
  -- Step 1: Cauchy–Schwarz over `x < p`!
  let G (x : Nat) : Int := zSum (List.range p) (fun d => f1 ((x + a * d) % p) * f2 ((x + b * d) % p))
  have hS_rew : zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      f0 x * f1 ((x + a * d) % p) * f2 ((x + b * d) % p))) =
      zSum (List.range p) (fun x => f0 x * G x) := by
    apply zSum_congr (List.range p); intro x _
    have hc : ∀ d ∈ List.range p, f0 x * f1 ((x + a * d) % p) * f2 ((x + b * d) % p) =
        f0 x * (f1 ((x + a * d) % p) * f2 ((x + b * d) % p)) := fun _ _ => Int.mul_assoc ..
    rw [zSum_congr (List.range p) hc, zSum_mul_left]
  rw [hS_rew]
  have hcs1 := zSum_cauchy_schwarz (List.range p) f0 G
  -- Step 2: Factor `∑_x G(x)^2 = ∑_{h < p} (Δ_{ah} f1) * (Δ_{bh} f2)`!
  have hG2_eq : zSum (List.range p) (fun x => G x * G x) =
      zSum (List.range p) (fun h =>
        zSum (List.range p) (fun y => f1 y * f1 ((y + a * h) % p)) *
        zSum (List.range p) (fun z => f2 z * f2 ((z + b * h) % p))) := by
    -- Expand `G x * G x = ∑_{d1} ∑_{h} f1(x + a*d1) f1(x + a*(d1+h)) f2(x + b*d1) f2(x + b*(d1+h))`!
    have hexp : ∀ x ∈ List.range p, G x * G x =
        zSum (List.range p) (fun h => zSum (List.range p) (fun d1 =>
          f1 ((x + a * d1) % p) * f1 ((x + a * d1 + a * h) % p) *
          (f2 ((x + b * d1) % p) * f2 ((x + b * d1 + b * h) % p)))) := by
      intro x _
      dsimp only [G]
      calc zSum (List.range p) (fun d1 => f1 ((x + a * d1) % p) * f2 ((x + b * d1) % p)) *
           zSum (List.range p) (fun d2 => f1 ((x + a * d2) % p) * f2 ((x + b * d2) % p))
          = zSum (List.range p) (fun d1 =>
              (f1 ((x + a * d1) % p) * f2 ((x + b * d1) % p)) *
              zSum (List.range p) (fun d2 => f1 ((x + a * d2) % p) * f2 ((x + b * d2) % p))) :=
            (zSum_mul_right ..).symm
        _ = zSum (List.range p) (fun d1 =>
              (f1 ((x + a * d1) % p) * f2 ((x + b * d1) % p)) *
              zSum (List.range p) (fun h => f1 ((x + a * ((d1 + h) % p)) % p) * f2 ((x + b * ((d1 + h) % p)) % p))) := by
            apply zSum_congr (List.range p); intro d1 _; congr 1
            exact (zpShift_left_reindex hp1 d1 (fun d2 => f1 ((x + a * d2) % p) * f2 ((x + b * d2) % p))).symm
        _ = zSum (List.range p) (fun d1 => zSum (List.range p) (fun h =>
              f1 ((x + a * d1) % p) * f1 ((x + a * d1 + a * h) % p) *
              (f2 ((x + b * d1) % p) * f2 ((x + b * d1 + b * h) % p)))) := by
            apply zSum_congr (List.range p); intro d1 _
            rw [← zSum_mul_left]
            apply zSum_congr (List.range p); intro h _
            have hm1 : (x + a * ((d1 + h) % p)) % p = (x + a * d1 + a * h) % p := by
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_add, Nat.add_assoc]
            have hm2 : (x + b * ((d1 + h) % p)) % p = (x + b * d1 + b * h) % p := by
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_add, Nat.add_assoc]
            rw [hm1, hm2]; grind
        _ = zSum (List.range p) (fun h => zSum (List.range p) (fun d1 =>
              f1 ((x + a * d1) % p) * f1 ((x + a * d1 + a * h) % p) *
              (f2 ((x + b * d1) % p) * f2 ((x + b * d1 + b * h) % p)))) :=
            zSum_swap ..
    rw [zSum_congr (List.range p) hexp, zSum_swap]
    apply zSum_congr (List.range p); intro h _
    -- Swap `(x, d1)` to `(d1, x)`, shift `x ↦ y = (x + a * d1) % p`!
    rw [zSum_swap]
    have hshift_x : ∀ d1 ∈ List.range p,
        zSum (List.range p) (fun x =>
          f1 ((x + a * d1) % p) * f1 ((x + a * d1 + a * h) % p) *
          (f2 ((x + b * d1) % p) * f2 ((x + b * d1 + b * h) % p))) =
        zSum (List.range p) (fun y =>
          f1 y * f1 ((y + a * h) % p) *
          (f2 ((y + (b - a) * d1) % p) * f2 (((y + (b - a) * d1) % p + b * h) % p))) := by
      intro d1 _
      have hrew : ∀ x ∈ List.range p,
          f1 ((x + a * d1) % p) * f1 ((x + a * d1 + a * h) % p) *
          (f2 ((x + b * d1) % p) * f2 ((x + b * d1 + b * h) % p)) =
          f1 ((x + a * d1) % p) * f1 (((x + a * d1) % p + a * h) % p) *
          (f2 (((x + a * d1) % p + (b - a) * d1) % p) *
           f2 ((((x + a * d1) % p + (b - a) * d1) % p + b * h) % p)) := by
        intro x _
        have e1 : ((x + a * d1) % p + a * h) % p = (x + a * d1 + a * h) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have e2 : ((x + a * d1) % p + (b - a) * d1) % p = (x + b * d1) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul,
              show a + (b - a) = b by omega]
        have e3 : (((x + a * d1) % p + (b - a) * d1) % p + b * h) % p = (x + b * d1 + b * h) % p := by
          rw [e2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [e3, e1, e2]
      rw [zSum_congr (List.range p) hrew]
      exact zpShift_reindex hp1 (a * d1) (fun y =>
        f1 y * f1 ((y + a * h) % p) *
        (f2 ((y + (b - a) * d1) % p) * f2 (((y + (b - a) * d1) % p + b * h) % p)))
    rw [zSum_congr (List.range p) hshift_x, zSum_swap]
    -- Factor out `f1 y * f1 ((y + a*h)%p)`, reindex `d1 ↦ (b - a)*d1` then shift by `y`!
    have hfac_y : ∀ y ∈ List.range p,
        zSum (List.range p) (fun d1 =>
          f1 y * f1 ((y + a * h) % p) *
          (f2 ((y + (b - a) * d1) % p) * f2 (((y + (b - a) * d1) % p + b * h) % p))) =
        (f1 y * f1 ((y + a * h) % p)) * zSum (List.range p) (fun z => f2 z * f2 ((z + b * h) % p)) := by
      intro y _
      rw [zSum_mul_left]; congr 1
      have hm : ∀ d1 ∈ List.range p,
          f2 ((y + (b - a) * d1) % p) * f2 (((y + (b - a) * d1) % p + b * h) % p) =
          f2 ((y + ((b - a) * d1) % p) % p) * f2 (((y + ((b - a) * d1) % p) % p + b * h) % p) := by
        intro d1 _
        have : (y + ((b - a) * d1) % p) % p = (y + (b - a) * d1) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [this]
      rw [zSum_congr (List.range p) hm,
          zpScale_reindex hp (by omega : 1 ≤ b - a) (by omega : b - a < p)
            (fun t => f2 ((y + t) % p) * f2 (((y + t) % p + b * h) % p))]
      have hcomm : ∀ t ∈ List.range p,
          f2 ((y + t) % p) * f2 (((y + t) % p + b * h) % p) =
          f2 ((t + y) % p) * f2 (((t + y) % p + b * h) % p) := fun t _ => by rw [Nat.add_comm y t]
      rw [zSum_congr (List.range p) hcomm]
      exact zpShift_reindex hp1 y (fun z => f2 z * f2 ((z + b * h) % p))
    rw [zSum_congr (List.range p) hfac_y, zSum_mul_right]
  -- Step 3: Cauchy–Schwarz over `h < p` + scale reindex `h ↦ a*h`, `h ↦ b*h`!
  have hcs2 := zSum_cauchy_schwarz (List.range p)
    (fun h => zSum (List.range p) (fun y => f1 y * f1 ((y + a * h) % p)))
    (fun h => zSum (List.range p) (fun z => f2 z * f2 ((z + b * h) % p)))
  have hu1 : zSum (List.range p) (fun h =>
      zSum (List.range p) (fun y => f1 y * f1 ((y + a * h) % p)) *
      zSum (List.range p) (fun y => f1 y * f1 ((y + a * h) % p))) = u2Norm4Zp p f1 := by
    have hm : ∀ h ∈ List.range p,
        zSum (List.range p) (fun y => f1 y * f1 ((y + a * h) % p)) *
        zSum (List.range p) (fun y => f1 y * f1 ((y + a * h) % p)) =
        zSum (List.range p) (fun y => f1 y * f1 ((y + (a * h) % p) % p)) *
        zSum (List.range p) (fun y => f1 y * f1 ((y + (a * h) % p) % p)) := by
      intro h _
      have he : ∀ y ∈ List.range p, f1 y * f1 ((y + a * h) % p) = f1 y * f1 ((y + (a * h) % p) % p) := by
        intro y _; congr 2; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [zSum_congr (List.range p) he]
    rw [zSum_congr (List.range p) hm]
    exact zpScale_reindex hp ha (by omega)
      (fun h' => zSum (List.range p) (fun y => f1 y * f1 ((y + h') % p)) *
                 zSum (List.range p) (fun y => f1 y * f1 ((y + h') % p)))
  have hu2 : zSum (List.range p) (fun h =>
      zSum (List.range p) (fun z => f2 z * f2 ((z + b * h) % p)) *
      zSum (List.range p) (fun z => f2 z * f2 ((z + b * h) % p))) = u2Norm4Zp p f2 := by
    have hm : ∀ h ∈ List.range p,
        zSum (List.range p) (fun z => f2 z * f2 ((z + b * h) % p)) *
        zSum (List.range p) (fun z => f2 z * f2 ((z + b * h) % p)) =
        zSum (List.range p) (fun z => f2 z * f2 ((z + (b * h) % p) % p)) *
        zSum (List.range p) (fun z => f2 z * f2 ((z + (b * h) % p) % p)) := by
      intro h _
      have he : ∀ z ∈ List.range p, f2 z * f2 ((z + b * h) % p) = f2 z * f2 ((z + (b * h) % p) % p) := by
        intro z _; congr 2; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [zSum_congr (List.range p) he]
    rw [zSum_congr (List.range p) hm]
    exact zpScale_reindex hp (by omega) hb
      (fun h' => zSum (List.range p) (fun z => f2 z * f2 ((z + h') % p)) *
                 zSum (List.range p) (fun z => f2 z * f2 ((z + h') % p)))
  rw [← hG2_eq, hu1, hu2] at hcs2
  -- Square `hcs1` and apply `hcs2`!
  have hS2_nn : 0 ≤ zSum (List.range p) (fun x => f0 x * G x) * zSum (List.range p) (fun x => f0 x * G x) :=
    int_sq_nonneg _
  have hRHS1_nn : 0 ≤ l2NormSqZp p f0 * zSum (List.range p) (fun x => G x * G x) :=
    Int.mul_nonneg (l2NormSqZp_nonneg p f0) (zSum_nonneg (List.range p) fun _ _ => int_sq_nonneg _)
  have hsq1 : (zSum (List.range p) (fun x => f0 x * G x) * zSum (List.range p) (fun x => f0 x * G x)) *
      (zSum (List.range p) (fun x => f0 x * G x) * zSum (List.range p) (fun x => f0 x * G x)) ≤
      (l2NormSqZp p f0 * zSum (List.range p) (fun x => G x * G x)) *
      (l2NormSqZp p f0 * zSum (List.range p) (fun x => G x * G x)) :=
    Int.mul_le_mul hcs1 hcs1 hS2_nn hRHS1_nn
  have hre : (l2NormSqZp p f0 * zSum (List.range p) (fun x => G x * G x)) *
      (l2NormSqZp p f0 * zSum (List.range p) (fun x => G x * G x)) =
      (l2NormSqZp p f0 * l2NormSqZp p f0) *
      (zSum (List.range p) (fun x => G x * G x) * zSum (List.range p) (fun x => G x * G x)) := by grind
  rw [hre] at hsq1
  have hmul2 := Int.mul_le_mul_of_nonneg_left hcs2 (int_sq_nonneg (l2NormSqZp p f0))
  have hre2 : (l2NormSqZp p f0 * l2NormSqZp p f0) * (u2Norm4Zp p f1 * u2Norm4Zp p f2) =
      (l2NormSqZp p f0 * l2NormSqZp p f0) * u2Norm4Zp p f1 * u2Norm4Zp p f2 := by grind
  rw [hre2] at hmul2
  exact Int.le_trans hsq1 hmul2

/-- **Exact Integer 4-Point Generalized von Neumann Inequality (`gvn_4pt_u3_zp`)**:
    For EVERY prime `p`, EVERY `0 < a < b < c < p`, and `f0, f1, f2, f3 : Nat → Int` with
    `|f0|, |f1|, |f2| ≤ 1`:
    `(∑_{x, d < p} f0(x) * f1(x + a*d) * f2(x + b*d) * f3(x + c*d))^8 ≤ p^12 * U^3_8(f3)`! -/
theorem gvn_4pt_u3_zp {p a b c : Nat} (hp : IsPrimeNat p)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < p)
    (f0 f1 f2 f3 : Nat → Int)
    (hf0 : ∀ x < p, -1 ≤ f0 x ∧ f0 x ≤ 1)
    (hf1 : ∀ x < p, -1 ≤ f1 x ∧ f1 x ≤ 1)
    (hf2 : ∀ x < p, -1 ≤ f2 x ∧ f2 x ≤ 1) :
    let S := zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      f0 x * f1 ((x + a * d) % p) * f2 ((x + b * d) % p) * f3 ((x + c * d) % p)))
    S ^ 8 ≤ (p : Int) ^ 12 * u3Norm8Zp p f3 := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  dsimp only
  -- Step 1: Cauchy–Schwarz on `x < p`!
  let G (x : Nat) : Int := zSum (List.range p) (fun d =>
    f1 ((x + a * d) % p) * f2 ((x + b * d) % p) * f3 ((x + c * d) % p))
  have hS_rew : zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      f0 x * f1 ((x + a * d) % p) * f2 ((x + b * d) % p) * f3 ((x + c * d) % p))) =
      zSum (List.range p) (fun x => f0 x * G x) := by
    apply zSum_congr (List.range p); intro x _
    have hc' : ∀ d ∈ List.range p,
        f0 x * f1 ((x + a * d) % p) * f2 ((x + b * d) % p) * f3 ((x + c * d) % p) =
        f0 x * (f1 ((x + a * d) % p) * f2 ((x + b * d) % p) * f3 ((x + c * d) % p)) := fun _ _ => by grind
    rw [zSum_congr (List.range p) hc', zSum_mul_left]
  rw [hS_rew]
  have hcs1 := zSum_cauchy_schwarz (List.range p) f0 G
  have hf0_l2 : l2NormSqZp p f0 ≤ (p : Int) := l2NormSqZp_le_of_abs_le_one p f0 hf0
  have hS2_le : zSum (List.range p) (fun x => f0 x * G x) * zSum (List.range p) (fun x => f0 x * G x) ≤
      (p : Int) * zSum (List.range p) (fun x => G x * G x) :=
    Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_right hf0_l2 (zSum_nonneg (List.range p) fun _ _ => int_sq_nonneg _))
  -- Step 2: Expand `∑_x G(x)^2 = ∑_{h < p} I(h)` where each `I(h)` is a 3-point pattern `(b - a, c - a)`!
  let Δ1 (h y : Nat) : Int := f1 y * f1 ((y + a * h) % p)
  let Δ2 (h y : Nat) : Int := f2 y * f2 ((y + b * h) % p)
  let Δ3 (h y : Nat) : Int := f3 y * f3 ((y + c * h) % p)
  let Ih (h : Nat) : Int := zSum (List.range p) (fun y => zSum (List.range p) (fun d1 =>
    Δ1 h y * Δ2 h ((y + (b - a) * d1) % p) * Δ3 h ((y + (c - a) * d1) % p)))
  have hG2_eq : zSum (List.range p) (fun x => G x * G x) = zSum (List.range p) Ih := by
    have hexp : ∀ x ∈ List.range p, G x * G x =
        zSum (List.range p) (fun h => zSum (List.range p) (fun d1 =>
          Δ1 h ((x + a * d1) % p) *
          Δ2 h ((x + b * d1) % p) *
          Δ3 h ((x + c * d1) % p))) := by
      intro x _; dsimp only [G, Δ1, Δ2, Δ3]
      calc zSum (List.range p) (fun d1 => f1 ((x + a * d1) % p) * f2 ((x + b * d1) % p) * f3 ((x + c * d1) % p)) *
           zSum (List.range p) (fun d2 => f1 ((x + a * d2) % p) * f2 ((x + b * d2) % p) * f3 ((x + c * d2) % p))
          = zSum (List.range p) (fun d1 =>
              (f1 ((x + a * d1) % p) * f2 ((x + b * d1) % p) * f3 ((x + c * d1) % p)) *
              zSum (List.range p) (fun d2 => f1 ((x + a * d2) % p) * f2 ((x + b * d2) % p) * f3 ((x + c * d2) % p))) :=
            (zSum_mul_right ..).symm
        _ = zSum (List.range p) (fun d1 =>
              (f1 ((x + a * d1) % p) * f2 ((x + b * d1) % p) * f3 ((x + c * d1) % p)) *
              zSum (List.range p) (fun h =>
                f1 ((x + a * ((d1 + h) % p)) % p) * f2 ((x + b * ((d1 + h) % p)) % p) * f3 ((x + c * ((d1 + h) % p)) % p))) := by
            apply zSum_congr (List.range p); intro d1 _; congr 1
            exact (zpShift_left_reindex hp1 d1 (fun d2 =>
              f1 ((x + a * d2) % p) * f2 ((x + b * d2) % p) * f3 ((x + c * d2) % p))).symm
        _ = zSum (List.range p) (fun d1 => zSum (List.range p) (fun h =>
              (f1 ((x + a * d1) % p) * f1 (((x + a * d1) % p + a * h) % p)) *
              (f2 ((x + b * d1) % p) * f2 (((x + b * d1) % p + b * h) % p)) *
              (f3 ((x + c * d1) % p) * f3 (((x + c * d1) % p + c * h) % p)))) := by
            apply zSum_congr (List.range p); intro d1 _; rw [← zSum_mul_left]
            apply zSum_congr (List.range p); intro h _
            have hm1 : (x + a * ((d1 + h) % p)) % p = ((x + a * d1) % p + a * h) % p := by
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_add, ← Nat.add_assoc]
              symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hm2 : (x + b * ((d1 + h) % p)) % p = ((x + b * d1) % p + b * h) % p := by
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_add, ← Nat.add_assoc]
              symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hm3 : (x + c * ((d1 + h) % p)) % p = ((x + c * d1) % p + c * h) % p := by
              rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mul_add, ← Nat.add_assoc]
              symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hm1, hm2, hm3]; grind
        _ = zSum (List.range p) (fun h => zSum (List.range p) (fun d1 =>
              (f1 ((x + a * d1) % p) * f1 (((x + a * d1) % p + a * h) % p)) *
              (f2 ((x + b * d1) % p) * f2 (((x + b * d1) % p + b * h) % p)) *
              (f3 ((x + c * d1) % p) * f3 (((x + c * d1) % p + c * h) % p)))) :=
            zSum_swap ..
    rw [zSum_congr (List.range p) hexp, zSum_swap]
    apply zSum_congr (List.range p); intro h _
    rw [zSum_swap]
    have hshift : ∀ d1 ∈ List.range p,
        zSum (List.range p) (fun x => Δ1 h ((x + a * d1) % p) * Δ2 h ((x + b * d1) % p) * Δ3 h ((x + c * d1) % p)) =
        zSum (List.range p) (fun y => Δ1 h y * Δ2 h ((y + (b - a) * d1) % p) * Δ3 h ((y + (c - a) * d1) % p)) := by
      intro d1 _
      have hrew : ∀ x ∈ List.range p,
          Δ1 h ((x + a * d1) % p) * Δ2 h ((x + b * d1) % p) * Δ3 h ((x + c * d1) % p) =
          Δ1 h ((x + a * d1) % p) * Δ2 h (((x + a * d1) % p + (b - a) * d1) % p) *
          Δ3 h (((x + a * d1) % p + (c - a) * d1) % p) := by
        intro x _
        have e2 : ((x + a * d1) % p + (b - a) * d1) % p = (x + b * d1) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul, show a + (b - a) = b by omega]
        have e3 : ((x + a * d1) % p + (c - a) * d1) % p = (x + c * d1) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul, show a + (c - a) = c by omega]
        rw [e2, e3]
      rw [zSum_congr (List.range p) hrew]
      exact zpShift_reindex hp1 (a * d1) (fun y => Δ1 h y * Δ2 h ((y + (b - a) * d1) % p) * Δ3 h ((y + (c - a) * d1) % p))
    rw [zSum_congr (List.range p) hshift, zSum_swap]
  -- Step 3: Bound each `Ih(h)^4 ≤ p^5 * U^2_4(Δ3 h)` via `gvn_3pt_u2_zp`!
  have hΔ_bd : ∀ (f : Nat → Int) (hf : ∀ x < p, -1 ≤ f x ∧ f x ≤ 1) (m h y : Nat), y < p →
      -1 ≤ f y * f ((y + m * h) % p) ∧ f y * f ((y + m * h) % p) ≤ 1 := by
    intro f hf m h y hy
    have h1 := hf y hy; have h2 := hf ((y + m * h) % p) (Nat.mod_lt _ (by omega))
    have : f y = -1 ∨ f y = 0 ∨ f y = 1 := by omega
    have : f ((y + m * h) % p) = -1 ∨ f ((y + m * h) % p) = 0 ∨ f ((y + m * h) % p) = 1 := by omega
    rcases ‹f y = -1 ∨ f y = 0 ∨ f y = 1› with ha' | ha' | ha' <;>
    rcases ‹f ((y + m * h) % p) = -1 ∨ f ((y + m * h) % p) = 0 ∨ f ((y + m * h) % p) = 1› with hb' | hb' | hb' <;>
    (rw [ha', hb']; decide)
  have hIh4 : ∀ h ∈ List.range p, (Ih h * Ih h) * (Ih h * Ih h) ≤
      (p : Int) * (p : Int) * (p : Int) * (p : Int) * (p : Int) * u2Norm4Zp p (Δ3 h) := by
    intro h _
    have hg := gvn_3pt_u2_zp hp (by omega : 1 ≤ b - a) (by omega : b - a < c - a) (by omega : c - a < p)
      (Δ1 h) (Δ2 h) (Δ3 h)
    have h1 : l2NormSqZp p (Δ1 h) ≤ (p : Int) := l2NormSqZp_le_of_abs_le_one p (Δ1 h) (hΔ_bd f1 hf1 a h)
    have h2 : u2Norm4Zp p (Δ2 h) ≤ (p : Int) * (p : Int) * (p : Int) :=
      u2Norm4Zp_le_of_abs_le_one p (Δ2 h) (hΔ_bd f2 hf2 b h)
    have h1sq : l2NormSqZp p (Δ1 h) * l2NormSqZp p (Δ1 h) ≤ (p : Int) * (p : Int) :=
      Int.mul_le_mul h1 h1 (l2NormSqZp_nonneg p _) (Int.natCast_nonneg p)
    have hprod : (l2NormSqZp p (Δ1 h) * l2NormSqZp p (Δ1 h)) * u2Norm4Zp p (Δ2 h) ≤
        ((p : Int) * (p : Int)) * ((p : Int) * (p : Int) * (p : Int)) :=
      Int.mul_le_mul h1sq h2 (u2Norm4Zp_nonneg p _) (Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg p))
    have hfin := Int.le_trans hg (Int.mul_le_mul_of_nonneg_right hprod (u2Norm4Zp_nonneg p _))
    have hre : ((p : Int) * (p : Int)) * ((p : Int) * (p : Int) * (p : Int)) * u2Norm4Zp p (Δ3 h) =
        (p : Int) * (p : Int) * (p : Int) * (p : Int) * (p : Int) * u2Norm4Zp p (Δ3 h) := by grind
    rwa [hre] at hfin
  -- Step 4: Power-mean on `∑_{h < p} Ih(h)` + scale reindex `h ↦ c * h`!
  have hpm := zSum_pow4_le_len3_mul (List.range p) Ih
  rw [List.length_range] at hpm
  have hsum_u3 : zSum (List.range p) (fun h => u2Norm4Zp p (Δ3 h)) = u3Norm8Zp p f3 := by
    have hm : ∀ h ∈ List.range p, u2Norm4Zp p (Δ3 h) = u2Norm4Zp p (fun y => f3 y * f3 ((y + (c * h) % p) % p)) := by
      intro h _; unfold u2Norm4Zp Δ3
      apply zSum_congr (List.range p); intro h2 _
      have he : ∀ x ∈ List.range p,
          (f3 x * f3 ((x + c * h) % p)) * (f3 ((x + h2) % p) * f3 (((x + h2) % p + c * h) % p)) =
          (f3 x * f3 ((x + (c * h) % p) % p)) * (f3 ((x + h2) % p) * f3 (((x + h2) % p + (c * h) % p) % p)) := by
        intro x _
        have e1 : (x + (c * h) % p) % p = (x + c * h) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have e2 : ((x + h2) % p + (c * h) % p) % p = ((x + h2) % p + c * h) % p := by
          rw [Nat.add_mod ((x + h2) % p) ((c * h) % p), Nat.mod_mod (c * h), ← Nat.add_mod]
        rw [e1, e2]
      rw [zSum_congr (List.range p) he]
    rw [zSum_congr (List.range p) hm]
    exact zpScale_reindex hp (by omega : 1 ≤ c) hc (fun h' => u2Norm4Zp p (fun y => f3 y * f3 ((y + h') % p)))
  have hIh_sum : zSum (List.range p) (fun h => (Ih h * Ih h) * (Ih h * Ih h)) ≤
      (p : Int) * (p : Int) * (p : Int) * (p : Int) * (p : Int) * u3Norm8Zp p f3 := by
    rw [← hsum_u3, ← zSum_mul_left]
    exact zSum_le_zSum (List.range p) hIh4
  have hG4 : (zSum (List.range p) Ih * zSum (List.range p) Ih) *
      (zSum (List.range p) Ih * zSum (List.range p) Ih) ≤ (p : Int) ^ 8 * u3Norm8Zp p f3 := by
    have hnn3 : 0 ≤ (p : Int) * (p : Int) * (p : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg p)) (Int.natCast_nonneg p)
    have h1 := Int.le_trans hpm (Int.mul_le_mul_of_nonneg_left hIh_sum hnn3)
    have hre : (p : Int) * (p : Int) * (p : Int) *
        ((p : Int) * (p : Int) * (p : Int) * (p : Int) * (p : Int) * u3Norm8Zp p f3) =
        (p : Int) ^ 8 * u3Norm8Zp p f3 := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rwa [hre] at h1
  -- Step 5: Raise `S^2 ≤ p * ∑ Ih` to the 4th power!
  rw [hG2_eq] at hS2_le
  have hS_pow8 : (zSum (List.range p) (fun x => f0 x * G x)) ^ 8 =
      (zSum (List.range p) (fun x => f0 x * G x) * zSum (List.range p) (fun x => f0 x * G x)) ^ 4 := by
    rw [int_pow8_eq, int_pow4_eq]
  rw [hS_pow8]
  have h4 := int_pow_le_pow_of_nonneg (int_sq_nonneg _) hS2_le 4
  have hp4 : ((p : Int) * zSum (List.range p) Ih) ^ 4 =
      (p : Int) ^ 4 * ((zSum (List.range p) Ih * zSum (List.range p) Ih) *
                       (zSum (List.range p) Ih * zSum (List.range p) Ih)) := by
    rw [int_pow4_eq, int_pow4_eq]; grind
  rw [hp4] at h4
  have hfin := Int.le_trans h4 (Int.mul_le_mul_of_nonneg_left hG4 (Int.pow_nonneg (Int.natCast_nonneg p)))
  have hp12 : (p : Int) ^ 4 * ((p : Int) ^ 8 * u3Norm8Zp p f3) = (p : Int) ^ 12 * u3Norm8Zp p f3 := by
    simp only [Int.pow_succ, Int.pow_zero]; grind
  rwa [hp12] at hfin

/-! ### Section 4: Degree-3 SOS `→ U^2` Bridge (4-APs) & Degree-4 SOS `→ U^3` Bridge (5-APs) -/

/-- Exact cardinality of `A ⊆ ℤ/pℤ`. -/
def setCardZp (p : Nat) (A : Nat → Bool) : Nat := ((List.range p).filter A).length

/-- Exact `{0, 1}` indicator and centered `Int`-scaled balanced function `p · 1_A - |A|` on `ℤ/pℤ`. -/
def indZp (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0
def balZp (p : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  (if A x then (p : Int) else 0) - (setCardZp p A : Int)

/-- `A ⊆ ℤ/pℤ` contains no nontrivial `k`-term arithmetic progression (`d ∈ [1, p - 1]`). -/
def IsKapFreeZp (p k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x < p, ∀ d, 1 ≤ d → d < p → ∃ j < k, A ((x + j * d) % p) = false

theorem zSum_indZp (p : Nat) (A : Nat → Bool) :
    zSum (List.range p) (indZp A) = (setCardZp p A : Int) := by
  unfold setCardZp indZp
  have hgen : ∀ l : List Nat, zSum l (fun x => if A x then (1 : Int) else 0) = ((l.filter A).length : Int) := by
    intro l; induction l with
    | nil => rfl
    | cons a t iht =>
      simp only [zSum, List.filter_cons]
      cases A a <;> simp [iht, Int.add_comm]
  exact hgen (List.range p)

theorem setCardZp_le (p : Nat) (A : Nat → Bool) : setCardZp p A ≤ p := by
  have := List.length_filter_le A (List.range p); rwa [List.length_range] at this

theorem zSum_balZp_zero (p : Nat) (A : Nat → Bool) :
    zSum (List.range p) (balZp p A) = 0 := by
  unfold balZp
  rw [zSum_sub, zSum_const, List.length_range]
  have h1 : zSum (List.range p) (fun x => if A x then (p : Int) else 0) = (p : Int) * (setCardZp p A : Int) := by
    rw [← zSum_indZp p A, ← zSum_mul_left]
    apply zSum_congr (List.range p); intro x _; unfold indZp; cases A x <;> simp
  rw [h1]; omega

/-- Exact nontrivial 3-point pattern count `T_{r,s}(A) = #{(x, d) : d ≠ 0, x, x+rd, x+sd ∈ A}`. -/
def tripleCountZp (p r s : Nat) (A : Nat → Bool) : Int :=
  zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
    indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p)))

/-- Exact nontrivial 4-point pattern count `T_{r,s,t}(A)`. -/
def quadCountZp (p r s t : Nat) (A : Nat → Bool) : Int :=
  zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
    indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p) * indZp A ((x + t * d) % p)))

/-- Exact 3-point telescoping & `U^2` bound: for EVERY prime `p`, EVERY `0 < r < s < p`,
    and EVERY `A ⊆ ℤ/pℤ` of size `a = setCardZp p A`:
    `p * (T_{r,s}(A) + a) - a^3 = ∑_{x, d < p} 1_A(x) * 1_A(x + rd) * balZp(x + sd)`,
    and `(p * (T_{r,s}(A) + a) - a^3)^4 ≤ a^5 * U^2_4(balZp p A)`! -/
theorem triple_dev_u2_bound_zp {p r s : Nat} (hp : IsPrimeNat p) (hr : 1 ≤ r) (hrs : r < s) (hs : s < p)
    (A : Nat → Bool) :
    let a : Int := (setCardZp p A : Int)
    let dev : Int := (p : Int) * (tripleCountZp p r s A + a) - a * a * a
    (dev * dev) * (dev * dev) ≤ (a * a * a * a * a) * u2Norm4Zp p (balZp p A) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  dsimp only
  let a : Int := (setCardZp p A : Int)
  -- Step 1: Full `(x, d)` count equals `tripleCountZp p r s A + a`!
  have hfull : zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p))) =
      tripleCountZp p r s A + a := by
    have hsplit : ∀ x ∈ List.range p,
        zSum (List.range p) (fun d => indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p)) =
        indZp A x + zSum (nzRange p) (fun d => indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p)) := by
      intro x hx; have hx_lt := List.mem_range.mp hx
      rw [zSum_range_eq_zero_add_nz hp1]
      congr 1; simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hx_lt]
      unfold indZp; cases A x <;> decide
    rw [zSum_congr (List.range p) hsplit, zSum_add, zSum_indZp, Int.add_comm]; rfl
  -- Step 2: `∑_{x, d} 1_A(x) * 1_A(x + rd) = a^2`!
  have hpair_full : zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      indZp A x * indZp A ((x + r * d) % p))) = a * a := by
    have hinner : ∀ x ∈ List.range p,
        zSum (List.range p) (fun d => indZp A x * indZp A ((x + r * d) % p)) = indZp A x * a := by
      intro x _; rw [zSum_mul_left]; congr 1
      have hm : ∀ d ∈ List.range p, indZp A ((x + r * d) % p) = indZp A ((x + (r * d) % p) % p) := by
        intro d _; congr 1; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [zSum_congr (List.range p) hm, zpScale_reindex hp hr (by omega) (fun t => indZp A ((x + t) % p))]
      have hc : ∀ t ∈ List.range p, indZp A ((x + t) % p) = indZp A ((t + x) % p) := fun t _ => by rw [Nat.add_comm]
      rw [zSum_congr (List.range p) hc, zpShift_reindex hp1 x (indZp A), zSum_indZp]
    rw [zSum_congr (List.range p) hinner, zSum_mul_right, zSum_indZp]
  -- Step 3: Exact telescoping `p * (T + a) - a^3 = ∑_{x, d} 1_A(x) * 1_A(x + rd) * balZp(x + sd)`!
  have htele : (p : Int) * (tripleCountZp p r s A + a) - a * a * a =
      zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
        indZp A x * indZp A ((x + r * d) % p) * balZp p A ((x + s * d) % p))) := by
    rw [← hfull, ← zSum_mul_left]
    have hsub : zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
        indZp A x * indZp A ((x + r * d) % p) * balZp p A ((x + s * d) % p))) =
        zSum (List.range p) (fun x => (p : Int) * zSum (List.range p) (fun d =>
          indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p))) -
        a * zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
          indZp A x * indZp A ((x + r * d) % p))) := by
      rw [← zSum_mul_left (List.range p) a, ← zSum_sub]
      apply zSum_congr (List.range p); intro x _
      rw [← zSum_mul_left, ← zSum_mul_left, ← zSum_sub]
      apply zSum_congr (List.range p); intro d _
      unfold balZp indZp; cases A ((x + s * d) % p) <;> grind
    rw [hsub, hpair_full]; grind
  rw [htele]
  -- Step 4: Apply `gvn_3pt_u2_zp` and bound `‖1_A‖_2^2 = a`, `U^2_4(1_A) ≤ a^3`!
  have hgvn := gvn_3pt_u2_zp hp hr hrs hs (indZp A) (indZp A) (balZp p A)
  have hl2 : l2NormSqZp p (indZp A) = a := by
    unfold l2NormSqZp
    have hsq : ∀ x ∈ List.range p, indZp A x * indZp A x = indZp A x := by
      intro x _; unfold indZp; cases A x <;> decide
    rw [zSum_congr (List.range p) hsq, zSum_indZp]
  have hu2_ind : u2Norm4Zp p (indZp A) ≤ a * a * a := by
    unfold u2Norm4Zp
    have hle1 : ∀ h ∈ List.range p,
        zSum (List.range p) (fun x => indZp A x * indZp A ((x + h) % p)) *
        zSum (List.range p) (fun x => indZp A x * indZp A ((x + h) % p)) ≤
        a * zSum (List.range p) (fun x => indZp A x * indZp A ((x + h) % p)) := by
      intro h _
      have hterm_le : zSum (List.range p) (fun x => indZp A x * indZp A ((x + h) % p)) ≤ a := by
        dsimp only [a]; rw [← zSum_indZp p A]
        apply zSum_le_zSum (List.range p); intro x _
        unfold indZp; cases A x <;> cases A ((x + h) % p) <;> decide
      have hterm_nn : 0 ≤ zSum (List.range p) (fun x => indZp A x * indZp A ((x + h) % p)) :=
        zSum_nonneg (List.range p) fun x _ => by unfold indZp; cases A x <;> cases A ((x + h) % p) <;> decide
      exact Int.mul_le_mul_of_nonneg_right hterm_le hterm_nn
    have hsum_eq : zSum (List.range p) (fun h => zSum (List.range p) (fun x => indZp A x * indZp A ((x + h) % p))) = a * a := by
      rw [zSum_swap]
      have hinner : ∀ x ∈ List.range p, zSum (List.range p) (fun h => indZp A x * indZp A ((x + h) % p)) = indZp A x * a := by
        intro x _; rw [zSum_mul_left]; congr 1
        have hc : ∀ h ∈ List.range p, indZp A ((x + h) % p) = indZp A ((h + x) % p) := fun h _ => by rw [Nat.add_comm]
        rw [zSum_congr (List.range p) hc, zpShift_reindex hp1 x (indZp A), zSum_indZp]
      rw [zSum_congr (List.range p) hinner, zSum_mul_right, zSum_indZp]
    calc u2Norm4Zp p (indZp A)
        ≤ zSum (List.range p) (fun h => a * zSum (List.range p) (fun x => indZp A x * indZp A ((x + h) % p))) :=
          zSum_le_zSum (List.range p) hle1
      _ = a * (a * a) := by rw [zSum_mul_left, hsum_eq]
      _ = a * a * a := by grind
  rw [hl2] at hgvn
  have hprod : (a * a) * u2Norm4Zp p (indZp A) ≤ a * a * a * a * a := by
    have h1 := Int.mul_le_mul_of_nonneg_left hu2_ind (int_sq_nonneg a)
    have hre : a * a * (a * a * a) = a * a * a * a * a := by grind
    rwa [hre] at h1
  exact Int.le_trans hgvn (Int.mul_le_mul_of_nonneg_right hprod (u2Norm4Zp_nonneg p _))

/-- Exact 4-point telescoping & `U^3` decomposition:
    `p^2 * (T_{r,s,t}(A) + a) - a^4 = a * (p * (T_{r,s}(A) + a) - a^3) + p * ∑_{x, d} 1_A(x) 1_A(x+rd) 1_A(x+sd) balZp(x+td)`,
    where BOTH terms satisfy `X^8 ≤ p^20 * U^3_8(balZp p A)`! -/
theorem quad_dev_u3_split_zp {p r s t : Nat} (hp : IsPrimeNat p)
    (hr : 1 ≤ r) (hrs : r < s) (hst : s < t) (ht : t < p) (A : Nat → Bool) :
    let a : Int := (setCardZp p A : Int)
    let X1 : Int := a * ((p : Int) * (tripleCountZp p r s A + a) - a * a * a)
    let X2 : Int := (p : Int) * zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p) * balZp p A ((x + t * d) % p)))
    (p : Int) * (p : Int) * (quadCountZp p r s t A + a) - a * a * a * a = X1 + X2 ∧
    X1 ^ 8 ≤ (p : Int) ^ 20 * u3Norm8Zp p (balZp p A) ∧
    X2 ^ 8 ≤ (p : Int) ^ 20 * u3Norm8Zp p (balZp p A) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  dsimp only
  let a : Int := (setCardZp p A : Int)
  have ha_le_p : a ≤ (p : Int) := by dsimp only [a]; have := setCardZp_le p A; omega
  have ha_nn : 0 ≤ a := Int.natCast_nonneg _
  have hp_nn : (0 : Int) ≤ (p : Int) := Int.natCast_nonneg p
  -- Step 1: Full `(x, d)` counts for 3-pt and 4-pt!
  have hfull3 : zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p))) =
      tripleCountZp p r s A + a := by
    have hsplit : ∀ x ∈ List.range p,
        zSum (List.range p) (fun d => indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p)) =
        indZp A x + zSum (nzRange p) (fun d => indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p)) := by
      intro x hx; have hx_lt := List.mem_range.mp hx
      rw [zSum_range_eq_zero_add_nz hp1]; congr 1
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hx_lt]; unfold indZp; cases A x <;> decide
    rw [zSum_congr (List.range p) hsplit, zSum_add, zSum_indZp, Int.add_comm]; rfl
  have hfull4 : zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p) * indZp A ((x + t * d) % p))) =
      quadCountZp p r s t A + a := by
    have hsplit : ∀ x ∈ List.range p,
        zSum (List.range p) (fun d => indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p) * indZp A ((x + t * d) % p)) =
        indZp A x + zSum (nzRange p) (fun d => indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p) * indZp A ((x + t * d) % p)) := by
      intro x hx; have hx_lt := List.mem_range.mp hx
      rw [zSum_range_eq_zero_add_nz hp1]; congr 1
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hx_lt]; unfold indZp; cases A x <;> decide
    rw [zSum_congr (List.range p) hsplit, zSum_add, zSum_indZp, Int.add_comm]; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Exact telescoping identity!
    have hbal_eq : zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
        indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p) * balZp p A ((x + t * d) % p))) =
        (p : Int) * (quadCountZp p r s t A + a) - a * (tripleCountZp p r s A + a) := by
      rw [← hfull4, ← hfull3, ← zSum_mul_left (List.range p) (p : Int), ← zSum_mul_left (List.range p) a, ← zSum_sub]
      apply zSum_congr (List.range p); intro x _
      rw [← zSum_mul_left, ← zSum_mul_left, ← zSum_sub]
      apply zSum_congr (List.range p); intro d _
      unfold balZp indZp; cases A ((x + t * d) % p) <;> grind
    rw [hbal_eq]; grind
  · -- `X1^8 ≤ p^20 * U^3_8(balZp p A)`!
    let dev := (p : Int) * (tripleCountZp p r s A + a) - a * a * a
    have hdev4 := triple_dev_u2_bound_zp hp hr hrs (by omega) A
    have hdev8 : dev ^ 8 ≤ (p : Int) ^ 12 * u3Norm8Zp p (balZp p A) := by
      rw [int_pow8_eq]
      have hsq := Int.mul_le_mul hdev4 hdev4
        (Int.mul_nonneg (int_sq_nonneg dev) (int_sq_nonneg dev))
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha_nn ha_nn) ha_nn) ha_nn) ha_nn) (u2Norm4Zp_nonneg p _))
      have ha10 : (a * a * a * a * a) * (a * a * a * a * a) ≤ (p : Int) ^ 10 := by
        have h1 : a ^ 10 ≤ (p : Int) ^ 10 := int_pow_le_pow_of_nonneg ha_nn ha_le_p 10
        have h2 : a ^ 10 = (a * a * a * a * a) * (a * a * a * a * a) := by simp only [Int.pow_succ, Int.pow_zero]; grind
        rwa [h2] at h1
      have hre : ((a * a * a * a * a) * u2Norm4Zp p (balZp p A)) *
          ((a * a * a * a * a) * u2Norm4Zp p (balZp p A)) =
          ((a * a * a * a * a) * (a * a * a * a * a)) * (u2Norm4Zp p (balZp p A) * u2Norm4Zp p (balZp p A)) := by grind
      rw [hre] at hsq
      have hmon := gowers_u2_le_u3_zp hp1 (balZp p A)
      have hstep := Int.mul_le_mul ha10 hmon (int_sq_nonneg _) (Int.pow_nonneg hp_nn)
      have hp12 : (p : Int) ^ 10 * ((p : Int) * (p : Int) * u3Norm8Zp p (balZp p A)) =
          (p : Int) ^ 12 * u3Norm8Zp p (balZp p A) := by simp only [Int.pow_succ, Int.pow_zero]; grind
      rw [hp12] at hstep
      exact Int.le_trans hsq hstep
    have ha8 : a ^ 8 ≤ (p : Int) ^ 8 := int_pow_le_pow_of_nonneg ha_nn ha_le_p 8
    have hmul : (a * dev) ^ 8 = a ^ 8 * dev ^ 8 := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [hmul]
    have hcomb := Int.mul_le_mul ha8 hdev8 (by rw [int_pow8_eq]; exact int_sq_nonneg _) (Int.pow_nonneg hp_nn)
    have hp20 : (p : Int) ^ 8 * ((p : Int) ^ 12 * u3Norm8Zp p (balZp p A)) =
        (p : Int) ^ 20 * u3Norm8Zp p (balZp p A) := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rwa [hp20] at hcomb
  · -- `X2^8 ≤ p^20 * U^3_8(balZp p A)` directly from `gvn_4pt_u3_zp`!
    have hind_bd : ∀ x < p, -1 ≤ indZp A x ∧ indZp A x ≤ 1 := fun x _ => by unfold indZp; cases A x <;> decide
    have hgvn4 := gvn_4pt_u3_zp hp hr hrs hst ht (indZp A) (indZp A) (indZp A) (balZp p A) hind_bd hind_bd hind_bd
    let S4 := zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
      indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p) * balZp p A ((x + t * d) % p)))
    have hmul : ((p : Int) * S4) ^ 8 = (p : Int) ^ 8 * S4 ^ 8 := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [hmul]
    have hcomb := Int.mul_le_mul_of_nonneg_left hgvn4 (Int.pow_nonneg (m := 8) hp_nn)
    have hp20 : (p : Int) ^ 8 * ((p : Int) ^ 12 * u3Norm8Zp p (balZp p A)) =
        (p : Int) ^ 20 * u3Norm8Zp p (balZp p A) := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rwa [hp20] at hcomb

/-- **Exact Degree-3 Lasserre SOS Pointwise Identity for 4-APs**:
    For `x0, x1, x2, x3 ∈ {0, 1}` not all `1`:
    `1 - (x0 + x1 + x2 + x3) + (x0 x1 + x0 x2 + x0 x3 + x1 x2 + x1 x3 + x2 x3) - (x0 x1 x2 + x1 x2 x3 + x0 x1 x3 + x0 x2 x3) ≥ 0`! -/
theorem deg3_sos_4ap_pointwise (b0 b1 b2 b3 : Bool) (hfree : ¬(b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true)) :
    let x0 : Int := if b0 then 1 else 0
    let x1 : Int := if b1 then 1 else 0
    let x2 : Int := if b2 then 1 else 0
    let x3 : Int := if b3 then 1 else 0
    0 ≤ 1 - (x0 + x1 + x2 + x3) +
        (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3) -
        (x0 * x1 * x2 + x1 * x2 * x3 + x0 * x1 * x3 + x0 * x2 * x3) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals first | decide | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hfree

/-- Exact symmetry: shifted triple counts over `ℤ/pℤ` match canonical `(r, s)` types. -/
private theorem triple_shift_eq {p : Nat} (hp : 1 ≤ p) (A : Nat → Bool) (r1 r2 r3 : Nat) :
    zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A ((x + r1 * d) % p) * indZp A ((x + r2 * d) % p) * indZp A ((x + r3 * d) % p))) =
    zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A x * indZp A ((x + (r2 + p - r1 % p) * d) % p) * indZp A ((x + (r3 + p - r1 % p) * d) % p))) := by
  rw [zSum_swap, zSum_swap (List.range p) (nzRange p)]
  apply zSum_congr (nzRange p); intro d _
  have hr1_lt : r1 % p < p := Nat.mod_lt r1 (by omega)
  have hrew : ∀ x ∈ List.range p,
      indZp A ((x + r1 * d) % p) * indZp A ((x + r2 * d) % p) * indZp A ((x + r3 * d) % p) =
      indZp A ((x + r1 * d) % p) *
      indZp A (((x + r1 * d) % p + (r2 + p - r1 % p) * d) % p) *
      indZp A (((x + r1 * d) % p + (r3 + p - r1 % p) * d) % p) := by
    intro x _
    have hstep : ∀ s : Nat, ((x + r1 * d) % p + (s + p - r1 % p) * d) % p = (x + s * d) % p := by
      intro s
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul]
      have hmod : (r1 + (s + p - r1 % p)) % p = s % p := by
        symm
        calc s % p = (s + p) % p := (Nat.add_mod_right s p).symm
          _ = (r1 % p + (s + p - r1 % p)) % p := by rw [show r1 % p + (s + p - r1 % p) = s + p by omega]
          _ = (r1 + (s + p - r1 % p)) % p := Nat.mod_add_mod r1 p _
      rw [Nat.add_mod x _, Nat.mul_mod _ d p, hmod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hstep r2, hstep r3]
  rw [zSum_congr (List.range p) hrew]
  exact zpShift_reindex hp (r1 * d) (fun y =>
    indZp A y * indZp A ((y + (r2 + p - r1 % p) * d) % p) * indZp A ((y + (r3 + p - r1 % p) * d) % p))

private theorem triple_023_eq_013 {p : Nat} (hp : 1 ≤ p) (A : Nat → Bool) :
    zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A x * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p))) =
    tripleCountZp p 1 3 A := by
  unfold tripleCountZp
  rw [zSum_swap, zSum_swap (List.range p) (nzRange p)]
  -- Reindex `d ∈ nzRange p` by `d' = p - d` (using full `range p` with 0-padded function)!
  let F1 (d : Nat) : Int := if d == 0 then 0 else zSum (List.range p) (fun x =>
    indZp A x * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p))
  let F2 (d : Nat) : Int := if d == 0 then 0 else zSum (List.range p) (fun x =>
    indZp A x * indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p))
  have h1 : zSum (nzRange p) (fun d => zSum (List.range p) (fun x =>
      indZp A x * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p))) = zSum (List.range p) F1 := by
    rw [zSum_range_eq_zero_add_nz hp]; simp only [F1, beq_self_eq_true, ↓reduceIte, Int.zero_add]
    apply zSum_congr (nzRange p); intro d hd
    have hne : d ≠ 0 := by have := (mem_nzRange_iff hp).mp hd; omega
    simp [hne]
  have h2 : zSum (nzRange p) (fun d => zSum (List.range p) (fun x =>
      indZp A x * indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p))) = zSum (List.range p) F2 := by
    rw [zSum_range_eq_zero_add_nz hp]; simp only [F2, beq_self_eq_true, ↓reduceIte, Int.zero_add]
    apply zSum_congr (nzRange p); intro d hd
    have hne : d ≠ 0 := by have := (mem_nzRange_iff hp).mp hd; omega
    simp [hne]
  rw [h1, h2, ← zpNeg_reindex hp F1]
  apply zSum_congr (List.range p); intro d hd
  have hd_lt := List.mem_range.mp hd
  by_cases hd0 : d = 0
  · subst hd0; simp [F1, F2]
  · have hnd_lt : p - d < p := by omega
    have hnd_ne : p - d ≠ 0 := by omega
    simp only [F1, F2, beq_iff_eq, hd0, ↓reduceIte, Nat.mod_eq_of_lt hnd_lt, hnd_ne]
    -- Shift `x ↦ y = (x + 3*(p - d)) % p`: then `y + 1*d = x + 2*(p-d)` and `y + 3*d = x`!
    have hrew : ∀ x ∈ List.range p,
        indZp A x * indZp A ((x + 2 * (p - d)) % p) * indZp A ((x + 3 * (p - d)) % p) =
        indZp A ((x + 3 * (p - d)) % p) *
        indZp A (((x + 3 * (p - d)) % p + 1 * d) % p) *
        indZp A (((x + 3 * (p - d)) % p + 3 * d) % p) := by
      intro x hx; have hx_lt := List.mem_range.mp hx
      have e1 : ((x + 3 * (p - d)) % p + 1 * d) % p = (x + 2 * (p - d)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
            show 3 * (p - d) + 1 * d = 2 * (p - d) + p by omega,
            ← Nat.add_assoc, Nat.add_mod_right]
      have e2 : ((x + 3 * (p - d)) % p + 3 * d) % p = x := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
            show 3 * (p - d) + 3 * d = 3 * p by omega,
            show x + 3 * p = x + p * 3 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx_lt]
      rw [e1, e2]; grind
    rw [zSum_congr (List.range p) hrew]
    exact zpShift_reindex hp (3 * (p - d)) (fun y =>
      indZp A y * indZp A ((y + 1 * d) % p) * indZp A ((y + 3 * d) % p))

/-- **CROWN THEOREM 4.2 (`R368b`, Degree-3 Lasserre SOS `→` Exact Gowers `U^2` Bridge for 4-APs)**:
    For EVERY prime `p ≥ 5` and EVERY 4-AP-free subset `A ⊆ ℤ/pℤ` with `2 * |A| > p`:
    letting `a = |A|` and `R = (2a - p) * ((p - a)^2 + a^2 - p)`:
    1. `0 < R` (strictly positive with ZERO finite-`p` threshold — breaking `SOS_2 = 2/3` to `1/2`!);
    2. `R ≤ 2 * (a^3 - p*(T_{1,2}(A) + a)) + 2 * (a^3 - p*(T_{1,3}(A) + a))`;
    3. `R ^ 4 ≤ 256 * a ^ 5 * U^2_4(p · 1_A - a)` (and `0 < U^2_4(p · 1_A - a)`)! -/
theorem lasserre_deg3_4ap_forces_u2_zp {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (A : Nat → Bool) (hfree : IsKapFreeZp p 4 A) (hdens : p < 2 * setCardZp p A) :
    let a : Int := (setCardZp p A : Int)
    let R : Int := (2 * a - (p : Int)) * (((p : Int) - a) * ((p : Int) - a) + a * a - (p : Int))
    let D12 : Int := a * a * a - (p : Int) * (tripleCountZp p 1 2 A + a)
    let D13 : Int := a * a * a - (p : Int) * (tripleCountZp p 1 3 A + a)
    0 < R ∧
    R ≤ 2 * D12 + 2 * D13 ∧
    R ^ 4 ≤ 256 * a ^ 5 * u2Norm4Zp p (balZp p A) ∧
    0 < u2Norm4Zp p (balZp p A) := by
  have hp1 : 1 ≤ p := by omega
  dsimp only
  let a : Int := (setCardZp p A : Int)
  let R : Int := (2 * a - (p : Int)) * (((p : Int) - a) * ((p : Int) - a) + a * a - (p : Int))
  let D12 : Int := a * a * a - (p : Int) * (tripleCountZp p 1 2 A + a)
  let D13 : Int := a * a * a - (p : Int) * (tripleCountZp p 1 3 A + a)
  -- Step 1: `0 < R`!
  have hR_pos : 0 < R := by
    have h1 : 0 < 2 * a - (p : Int) := by dsimp only [a]; omega
    have h2 : 0 < ((p : Int) - a) * ((p : Int) - a) + a * a - (p : Int) := by
      have hsq : 0 ≤ ((p : Int) - 2 * a) * ((p : Int) - 2 * a) := int_sq_nonneg _
      have hp2 : (0 : Int) < (p : Int) * ((p : Int) - 2) := Int.mul_pos (by omega) (by omega)
      have hid : 2 * (((p : Int) - a) * ((p : Int) - a) + a * a - (p : Int)) =
          ((p : Int) - 2 * a) * ((p : Int) - 2 * a) + (p : Int) * ((p : Int) - 2) := by grind
      omega
    exact Int.mul_pos h1 h2
  -- Step 2: Sum `deg3_sos_4ap_pointwise` over all `x < p`, `d ∈ nzRange p`!
  have hsos : 0 ≤ zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      let x0 := indZp A ((x + 0 * d) % p)
      let x1 := indZp A ((x + 1 * d) % p)
      let x2 := indZp A ((x + 2 * d) % p)
      let x3 := indZp A ((x + 3 * d) % p)
      1 - (x0 + x1 + x2 + x3) +
      (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3) -
      (x0 * x1 * x2 + x1 * x2 * x3 + x0 * x1 * x3 + x0 * x2 * x3))) := by
    apply zSum_nonneg (List.range p); intro x hx
    apply zSum_nonneg (nzRange p); intro d hd
    have hx_lt := List.mem_range.mp hx
    have hd_bd := (mem_nzRange_iff hp1).mp hd
    apply deg3_sos_4ap_pointwise
    rintro ⟨h0, h1, h2, h3⟩
    rcases hfree x hx_lt d hd_bd.1 hd_bd.2 with ⟨j, hj4, hjf⟩
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp_all
  -- Evaluate each term of the sum!
  have hS1 : ∀ r < 4, zSum (List.range p) (fun x => zSum (nzRange p) (fun d => indZp A ((x + r * d) % p))) =
      ((p - 1 : Nat) : Int) * a := by
    intro r _
    rw [zSum_swap]
    have hi : ∀ d ∈ nzRange p, zSum (List.range p) (fun x => indZp A ((x + r * d) % p)) = a := fun d _ => by
      rw [zpShift_reindex hp1 (r * d) (indZp A), zSum_indZp]
    rw [zSum_congr (nzRange p) hi, zSum_const, nzRange_length hp1]
  have hS2 : ∀ r s, r < 4 → s < 4 → r ≠ s →
      zSum (List.range p) (fun x => zSum (nzRange p) (fun d => indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p))) =
      a * (a - 1) := by
    intro r s hr hs hne
    rw [zp_ordered_pair_sum_int hp (by omega) (by omega) hne (fun u v => indZp A u * indZp A v)]
    have hdiag : ∀ u ∈ List.range p,
        zSum (List.range p) (fun v => if u == v then 0 else indZp A u * indZp A v) =
        indZp A u * (a - indZp A u) := by
      intro u hu; have hu_lt := List.mem_range.mp hu
      have hsp : zSum (List.range p) (fun v => if u == v then 0 else indZp A u * indZp A v) +
          indZp A u * indZp A u = indZp A u * a := by
        have h1 : zSum (List.range p) (fun v => (if u == v then 0 else indZp A u * indZp A v) +
            (if u == v then indZp A u * indZp A u else 0)) = indZp A u * a := by
          have hc : ∀ v ∈ List.range p, (if u == v then 0 else indZp A u * indZp A v) +
              (if u == v then indZp A u * indZp A u else 0) = indZp A u * indZp A v := by
            intro v _; by_cases huv : u = v <;> simp [huv]
          rw [zSum_congr (List.range p) hc, zSum_mul_left, zSum_indZp]
        rw [zSum_add] at h1
        have hpick : zSum (List.range p) (fun v => if u == v then indZp A u * indZp A u else 0) = indZp A u * indZp A u := by
          have hgen : ∀ l : List Nat, l.Nodup → zSum l (fun v => if u == v then indZp A u * indZp A u else 0) =
              if u ∈ l then indZp A u * indZp A u else 0 := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons b t iht =>
              intro hnd; rw [List.nodup_cons] at hnd; simp only [zSum, List.mem_cons]
              by_cases hub : u = b
              · subst hub; rw [iht hnd.2]; simp [hnd.1]
              · rw [beq_false_of_ne hub]
                simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, hub, false_or]
                exact iht hnd.2
          have := hgen (List.range p) List.nodup_range
          simp only [List.mem_range.mpr hu_lt, ↓reduceIte] at this; exact this
        rw [hpick] at h1; exact h1
      grind
    rw [zSum_congr (List.range p) hdiag]
    have hsq : ∀ u ∈ List.range p, indZp A u * (a - indZp A u) = indZp A u * (a - 1) := by
      intro u _; unfold indZp; cases A u <;> simp
    rw [zSum_congr (List.range p) hsq, zSum_mul_right, zSum_indZp]
  have hT012 : zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p))) = tripleCountZp p 1 2 A := by
    unfold tripleCountZp
    apply zSum_congr (List.range p); intro x hx; have hx_lt := List.mem_range.mp hx
    apply zSum_congr (nzRange p); intro d _; simp [Nat.mod_eq_of_lt hx_lt]
  have hT123 : zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p))) = tripleCountZp p 1 2 A := by
    rw [triple_shift_eq hp1 A 1 2 3]
    unfold tripleCountZp
    apply zSum_congr (List.range p); intro x _
    apply zSum_congr (nzRange p); intro d _
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    have e1 : (x + (2 + p - 1 % p) * d) % p = (x + 1 * d) % p := by
      rw [h1, show 2 + p - 1 = 1 + p by omega, Nat.add_mul, ← Nat.add_assoc,
          show x + 1 * d + p * d = (x + 1 * d) + p * d by rfl, Nat.add_mul_mod_self_left]
    have e2 : (x + (3 + p - 1 % p) * d) % p = (x + 2 * d) % p := by
      rw [h1, show 3 + p - 1 = 2 + p by omega, Nat.add_mul, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    rw [e1, e2]
  have hT013 : zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p))) = tripleCountZp p 1 3 A := by
    unfold tripleCountZp
    apply zSum_congr (List.range p); intro x hx; have hx_lt := List.mem_range.mp hx
    apply zSum_congr (nzRange p); intro d _; simp [Nat.mod_eq_of_lt hx_lt]
  have hT023 : zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A ((x + 0 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p))) = tripleCountZp p 1 3 A := by
    rw [← triple_023_eq_013 hp1 A]
    apply zSum_congr (List.range p); intro x hx; have hx_lt := List.mem_range.mp hx
    apply zSum_congr (nzRange p); intro d _; simp [Nat.mod_eq_of_lt hx_lt]
  have hconst1 : zSum (List.range p) (fun _ => zSum (nzRange p) (fun _ => (1 : Int))) = (p : Int) * ((p - 1 : Nat) : Int) := by
    have hi : ∀ x ∈ List.range p, zSum (nzRange p) (fun _ => (1 : Int)) = ((p - 1 : Nat) : Int) := fun _ _ => by
      rw [zSum_const, nzRange_length hp1, Int.mul_one]
    rw [zSum_congr (List.range p) hi, zSum_const, List.length_range]
  -- Assemble the exact sum!
  have hsos_eval : 0 ≤ (p : Int) * ((p - 1 : Nat) : Int) - 4 * (((p - 1 : Nat) : Int) * a) + 6 * (a * (a - 1)) -
      (2 * tripleCountZp p 1 2 A + 2 * tripleCountZp p 1 3 A) := by
    have hsplit_inner : ∀ x ∈ List.range p,
        zSum (nzRange p) (fun d =>
          let x0 := indZp A ((x + 0 * d) % p); let x1 := indZp A ((x + 1 * d) % p)
          let x2 := indZp A ((x + 2 * d) % p); let x3 := indZp A ((x + 3 * d) % p)
          1 - (x0 + x1 + x2 + x3) +
          (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3) -
          (x0 * x1 * x2 + x1 * x2 * x3 + x0 * x1 * x3 + x0 * x2 * x3)) =
        zSum (nzRange p) (fun _ => (1 : Int)) -
        (zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p)) + zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 2 * d) % p)) + zSum (nzRange p) (fun d => indZp A ((x + 3 * d) % p))) +
        (zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 2 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 3 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p))) -
        (zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p)) +
         zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p))) := by
      intro x _
      simp only [zSum_sub, zSum_add]
    rw [zSum_congr (List.range p) hsplit_inner] at hsos
    simp only [zSum_sub, zSum_add] at hsos
    rw [hconst1, hS1 0 (by omega), hS1 1 (by omega), hS1 2 (by omega), hS1 3 (by omega),
        hS2 0 1 (by omega) (by omega) (by omega), hS2 0 2 (by omega) (by omega) (by omega),
        hS2 0 3 (by omega) (by omega) (by omega), hS2 1 2 (by omega) (by omega) (by omega),
        hS2 1 3 (by omega) (by omega) (by omega), hS2 2 3 (by omega) (by omega) (by omega),
        hT012, hT123, hT013, hT023] at hsos
    omega
  -- Step 3: Exact Miracle Identity 1: `R ≤ 2 * D12 + 2 * D13`!
  have hdef : R ≤ 2 * D12 + 2 * D13 := by
    have hmul := Int.mul_le_mul_of_nonneg_left hsos_eval (show (0 : Int) ≤ (p : Int) by omega)
    rw [Int.mul_zero] at hmul
    have hpm1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    rw [hpm1] at hmul
    dsimp only [R, D12, D13]
    grind
  -- Step 4: Extract `R^4 ≤ 256 * a^5 * U^2_4(balZp p A)` via `triple_dev_u2_bound_zp`!
  have hbd12 := triple_dev_u2_bound_zp hp (r := 1) (s := 2) (by decide) (by decide) (by omega) A
  have hbd13 := triple_dev_u2_bound_zp hp (r := 1) (s := 3) (by decide) (by decide) (by omega) A
  have hpow4 : R ^ 4 ≤ 256 * a ^ 5 * u2Norm4Zp p (balZp p A) := by
    have hcase : R ≤ 4 * D12 ∨ R ≤ 4 * D13 := by omega
    have ha5 : a ^ 5 = a * a * a * a * a := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [ha5, int_pow4_eq]
    rcases hcase with h1 | h2
    · have h4 := int_pow_le_pow_of_nonneg (Int.le_of_lt hR_pos) h1 4
      rw [int_pow4_eq, int_pow4_eq] at h4
      have hneg : (4 * D12 * (4 * D12)) * (4 * D12 * (4 * D12)) =
          256 * (((-D12) * (-D12)) * ((-D12) * (-D12))) := by grind
      have hD12_eq : -D12 = (p : Int) * (tripleCountZp p 1 2 A + a) - a * a * a := by dsimp only [D12]; omega
      rw [hneg, hD12_eq] at h4
      have hfin := Int.le_trans h4 (Int.mul_le_mul_of_nonneg_left hbd12 (by decide : (0 : Int) ≤ 256))
      grind
    · have h4 := int_pow_le_pow_of_nonneg (Int.le_of_lt hR_pos) h2 4
      rw [int_pow4_eq, int_pow4_eq] at h4
      have hneg : (4 * D13 * (4 * D13)) * (4 * D13 * (4 * D13)) =
          256 * (((-D13) * (-D13)) * ((-D13) * (-D13))) := by grind
      have hD13_eq : -D13 = (p : Int) * (tripleCountZp p 1 3 A + a) - a * a * a := by dsimp only [D13]; omega
      rw [hneg, hD13_eq] at h4
      have hfin := Int.le_trans h4 (Int.mul_le_mul_of_nonneg_left hbd13 (by decide : (0 : Int) ≤ 256))
      grind
  have hu2_pos : 0 < u2Norm4Zp p (balZp p A) := by
    have hR4_pos : 0 < R ^ 4 := by rw [int_pow4_eq]; exact Int.mul_pos (Int.mul_pos hR_pos hR_pos) (Int.mul_pos hR_pos hR_pos)
    exact Classical.byContradiction fun hle => by
      have h0 : u2Norm4Zp p (balZp p A) = 0 := by have := u2Norm4Zp_nonneg p (balZp p A); omega
      rw [h0, Int.mul_zero] at hpow4; omega
  exact ⟨hR_pos, hdef, hpow4, hu2_pos⟩

/-- **Exact Degree-4 Lasserre SOS Pointwise Identity for 5-APs**:
    For `x0, x1, x2, x3, x4 ∈ {0, 1}` not all `1`, `P_5(c) / 6 = e_1 - 2e_2 + 3e_3 - 4e_4 ≥ 0`! -/
theorem deg4_sos_5ap_pointwise (b0 b1 b2 b3 b4 : Bool)
    (hfree : ¬(b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true)) :
    let x0 : Int := if b0 then 1 else 0
    let x1 : Int := if b1 then 1 else 0
    let x2 : Int := if b2 then 1 else 0
    let x3 : Int := if b3 then 1 else 0
    let x4 : Int := if b4 then 1 else 0
    let e1 := x0 + x1 + x2 + x3 + x4
    let e2 := x0*x1 + x0*x2 + x0*x3 + x0*x4 + x1*x2 + x1*x3 + x1*x4 + x2*x3 + x2*x4 + x3*x4
    let e3 := x0*x1*x2 + x0*x1*x3 + x0*x1*x4 + x0*x2*x3 + x0*x2*x4 +
              x0*x3*x4 + x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x2*x3*x4
    let e4 := x0*x1*x2*x3 + x0*x1*x2*x4 + x0*x1*x3*x4 + x0*x2*x3*x4 + x1*x2*x3*x4
    0 ≤ e1 - 2 * e2 + 3 * e3 - 4 * e4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  all_goals first | decide | exact absurd ⟨rfl, rfl, rfl, rfl, rfl⟩ hfree

/-- Helper: shift any quadruple `(r1, r2, r3, r4)` by `-r1` to canonical `(0, r2-r1, r3-r1, r4-r1)`. -/
private theorem quad_shift_eq {p : Nat} (hp : 1 ≤ p) (A : Nat → Bool) (r1 r2 r3 r4 : Nat)
    (h12 : r1 < r2) (h23 : r2 < r3) (h34 : r3 < r4) (_h4p : r4 < p) :
    zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A ((x + r1 * d) % p) * indZp A ((x + r2 * d) % p) *
      indZp A ((x + r3 * d) % p) * indZp A ((x + r4 * d) % p))) =
    quadCountZp p (r2 - r1) (r3 - r1) (r4 - r1) A := by
  unfold quadCountZp
  rw [zSum_swap, zSum_swap (List.range p) (nzRange p)]
  apply zSum_congr (nzRange p); intro d _
  have hrew : ∀ x ∈ List.range p,
      indZp A ((x + r1 * d) % p) * indZp A ((x + r2 * d) % p) *
      indZp A ((x + r3 * d) % p) * indZp A ((x + r4 * d) % p) =
      indZp A ((x + r1 * d) % p) *
      indZp A (((x + r1 * d) % p + (r2 - r1) * d) % p) *
      indZp A (((x + r1 * d) % p + (r3 - r1) * d) % p) *
      indZp A (((x + r1 * d) % p + (r4 - r1) * d) % p) := by
    intro x _
    have hstep : ∀ s, r1 < s → ((x + r1 * d) % p + (s - r1) * d) % p = (x + s * d) % p := fun s hs => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul, show r1 + (s - r1) = s by omega]
    rw [hstep r2 h12, hstep r3 (by omega), hstep r4 (by omega)]
  rw [zSum_congr (List.range p) hrew]
  exact zpShift_reindex hp (r1 * d) (fun y =>
    indZp A y * indZp A ((y + (r2 - r1) * d) % p) *
    indZp A ((y + (r3 - r1) * d) % p) * indZp A ((y + (r4 - r1) * d) % p))

private theorem triple_shift_sub_eq {p : Nat} (hp : 1 ≤ p) (A : Nat → Bool) (r1 r2 r3 : Nat)
    (h12 : r1 < r2) (h23 : r2 < r3) :
    zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      indZp A ((x + r1 * d) % p) * indZp A ((x + r2 * d) % p) * indZp A ((x + r3 * d) % p))) =
    tripleCountZp p (r2 - r1) (r3 - r1) A := by
  unfold tripleCountZp
  rw [zSum_swap, zSum_swap (List.range p) (nzRange p)]
  apply zSum_congr (nzRange p); intro d _
  have hrew : ∀ x ∈ List.range p,
      indZp A ((x + r1 * d) % p) * indZp A ((x + r2 * d) % p) * indZp A ((x + r3 * d) % p) =
      indZp A ((x + r1 * d) % p) *
      indZp A (((x + r1 * d) % p + (r2 - r1) * d) % p) *
      indZp A (((x + r1 * d) % p + (r3 - r1) * d) % p) := by
    intro x _
    have hstep : ∀ s, r1 < s → ((x + r1 * d) % p + (s - r1) * d) % p = (x + s * d) % p := fun s hs => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul, show r1 + (s - r1) = s by omega]
    rw [hstep r2 h12, hstep r3 (by omega)]
  rw [zSum_congr (List.range p) hrew]
  exact zpShift_reindex hp (r1 * d) (fun y =>
    indZp A y * indZp A ((y + (r2 - r1) * d) % p) * indZp A ((y + (r3 - r1) * d) % p))

/-- Exact helper: if `0 < R ≤ ∑_{i ∈ l} w_i * X_i` where `w_i ≥ 0` and every `X_i ^ 8 ≤ M`,
    then `R ^ 8 ≤ (∑ w_i) ^ 8 * M`! -/
private theorem pow8_weighted_sum_bound (M : Int) (hM : 0 ≤ M) :
    ∀ (ws xs : List Int), ws.length = xs.length →
      (∀ w ∈ ws, 0 ≤ w) →
      (∀ x ∈ xs, x ^ 8 ≤ M) →
      ∀ R : Int, 0 ≤ R → R ≤ zSum (ws.zip xs) (fun p => p.1 * p.2) →
      R ^ 8 ≤ (zSum ws id) ^ 8 * M := by
  -- Prove stronger bound via max: if `∀ x ∈ xs, x^8 ≤ M` then `∃ x* ∈ xs` (or empty) bounding all `x`,
  -- OR simply prove by induction on `ws, xs` using `∀ x ∈ xs, x ≤ B`? No, `B` isn't an integer (`M^(1/8)`).
  -- Instead, compare directly on the max of `|x_i|` over `xs` (exact integer `maxAbs`!)!
  intro ws xs hlen hwnn hx8 R hR hRle
  -- Find `B := max_{x ∈ xs} |x|`: then `B ≥ 0`, `B^8 ≤ M`, and `zSum (ws.zip xs) (w * x) ≤ (zSum ws id) * B`!
  have hmax : ∃ B : Int, 0 ≤ B ∧ B ^ 8 ≤ M ∧ ∀ x ∈ xs, x ≤ B := by
    clear ws hlen hwnn R hR hRle
    induction xs with
    | nil => exact ⟨0, Int.le_refl 0, by simpa using hM, fun _ h => by cases h⟩
    | cons a t iht =>
      obtain ⟨B, hBnn, hB8, hBt⟩ := iht (fun x hx => hx8 x (List.mem_cons_of_mem a hx))
      have ha8 : a ^ 8 ≤ M := hx8 a (List.mem_cons_self ..)
      let aAbs : Int := (a.natAbs : Int)
      have haAbs_nn : 0 ≤ aAbs := Int.natCast_nonneg _
      have ha_le : a ≤ aAbs := by dsimp only [aAbs]; omega
      have haAbs8 : aAbs ^ 8 ≤ M := by
        have heq : aAbs ^ 8 = a ^ 8 := by
          rw [int_pow8_eq, int_pow8_eq]
          have hsq : aAbs * aAbs = a * a := by
            dsimp only [aAbs]
            by_cases h : 0 ≤ a
            · have : (a.natAbs : Int) = a := by omega
              rw [this]
            · have : (a.natAbs : Int) = -a := by omega
              rw [this]; exact Int.neg_mul_neg a a
          rw [hsq]
        rw [heq]; exact ha8
      by_cases hcmp : aAbs ≤ B
      · exact ⟨B, hBnn, hB8, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | ht
          · omega
          · exact hBt x ht⟩
      · exact ⟨aAbs, haAbs_nn, haAbs8, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | ht
          · exact ha_le
          · have := hBt x ht; omega⟩
  obtain ⟨B, hBnn, hB8, hB_all⟩ := hmax
  have hsum_le : zSum (ws.zip xs) (fun p => p.1 * p.2) ≤ zSum ws id * B := by
    have hgen : ∀ (l1 l2 : List Int), l1.length = l2.length →
        (∀ w ∈ l1, 0 ≤ w) → (∀ x ∈ l2, x ≤ B) →
        zSum (l1.zip l2) (fun p => p.1 * p.2) ≤ zSum l1 id * B := by
      intro l1; induction l1 with
      | nil => intro l2 _ _ _; simp [zSum]
      | cons w tw iht =>
        intro l2 hl hw hx
        cases l2 with
        | nil => simp at hl
        | cons x tx =>
          simp only [List.zip_cons_cons, zSum, id, Int.add_mul]
          have h1 : w * x ≤ w * B := Int.mul_le_mul_of_nonneg_left (hx x (List.mem_cons_self ..)) (hw w (List.mem_cons_self ..))
          have h2 := iht tx (by simp at hl; exact hl) (fun u hu => hw u (List.mem_cons_of_mem w hu))
            (fun u hu => hx u (List.mem_cons_of_mem x hu))
          omega
    exact hgen ws xs hlen hwnn hB_all
  have hR_le_WB : R ≤ zSum ws id * B := Int.le_trans hRle hsum_le
  have h8 := int_pow_le_pow_of_nonneg hR hR_le_WB 8
  have hpow_mul : (zSum ws id * B) ^ 8 = (zSum ws id) ^ 8 * B ^ 8 := by simp only [Int.pow_succ, Int.pow_zero]; grind
  rw [hpow_mul] at h8
  have hw_nn : 0 ≤ (zSum ws id) ^ 8 := by rw [int_pow8_eq]; exact int_sq_nonneg _
  exact Int.le_trans h8 (Int.mul_le_mul_of_nonneg_left hB8 hw_nn)

/-- Helper: sum of all 10 triple counts and 5 quadruple counts across `(x, d)` in a 5-AP. -/
private theorem deg4_sos_5ap_sum_ineq {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
    (A : Nat → Bool) (hfree : IsKapFreeZp p 5 A) :
    let a : Int := (setCardZp p A : Int)
    let S3 : Int :=
      tripleCountZp p 1 2 A + tripleCountZp p 1 3 A + tripleCountZp p 1 4 A +
      tripleCountZp p 2 3 A + tripleCountZp p 2 4 A + tripleCountZp p 3 4 A +
      tripleCountZp p 1 2 A + tripleCountZp p 1 3 A + tripleCountZp p 2 3 A + tripleCountZp p 1 2 A
    let S4 : Int :=
      quadCountZp p 1 2 3 A + quadCountZp p 1 2 4 A + quadCountZp p 1 3 4 A +
      quadCountZp p 2 3 4 A + quadCountZp p 1 2 3 A
    0 ≤ 5 * (((p - 1 : Nat) : Int) * a) - 20 * (a * (a - 1)) + 3 * S3 - 4 * S4 := by
  have hp1 : 1 ≤ p := by omega
  dsimp only
  let a : Int := (setCardZp p A : Int)
  have hsos : 0 ≤ zSum (List.range p) (fun x => zSum (nzRange p) (fun d =>
      let x0 := indZp A ((x + 0 * d) % p); let x1 := indZp A ((x + 1 * d) % p)
      let x2 := indZp A ((x + 2 * d) % p); let x3 := indZp A ((x + 3 * d) % p)
      let x4 := indZp A ((x + 4 * d) % p)
      let e1 := x0 + x1 + x2 + x3 + x4
      let e2 := x0*x1 + x0*x2 + x0*x3 + x0*x4 + x1*x2 + x1*x3 + x1*x4 + x2*x3 + x2*x4 + x3*x4
      let e3 := x0*x1*x2 + x0*x1*x3 + x0*x1*x4 + x0*x2*x3 + x0*x2*x4 +
                x0*x3*x4 + x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x2*x3*x4
      let e4 := x0*x1*x2*x3 + x0*x1*x2*x4 + x0*x1*x3*x4 + x0*x2*x3*x4 + x1*x2*x3*x4
      e1 - 2 * e2 + 3 * e3 - 4 * e4)) := by
    apply zSum_nonneg (List.range p); intro x hx
    apply zSum_nonneg (nzRange p); intro d hd
    have hx_lt := List.mem_range.mp hx
    have hd_bd := (mem_nzRange_iff hp1).mp hd
    apply deg4_sos_5ap_pointwise
    rintro ⟨h0, h1, h2, h3, h4⟩
    rcases hfree x hx_lt d hd_bd.1 hd_bd.2 with ⟨j, hj5, hjf⟩
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hS1 : ∀ r < 5, zSum (List.range p) (fun x => zSum (nzRange p) (fun d => indZp A ((x + r * d) % p))) =
      ((p - 1 : Nat) : Int) * a := by
    intro r _; rw [zSum_swap]
    have hi : ∀ d ∈ nzRange p, zSum (List.range p) (fun x => indZp A ((x + r * d) % p)) = a := fun d _ => by
      rw [zpShift_reindex hp1 (r * d) (indZp A), zSum_indZp]
    rw [zSum_congr (nzRange p) hi, zSum_const, nzRange_length hp1]
  have hS2 : ∀ r s, r < 5 → s < 5 → r ≠ s →
      zSum (List.range p) (fun x => zSum (nzRange p) (fun d => indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p))) =
      a * (a - 1) := by
    intro r s hr hs hne
    rw [zp_ordered_pair_sum_int hp (by omega) (by omega) hne (fun u v => indZp A u * indZp A v)]
    have hdiag : ∀ u ∈ List.range p,
        zSum (List.range p) (fun v => if u == v then 0 else indZp A u * indZp A v) = indZp A u * (a - 1) := by
      intro u hu; have hu_lt := List.mem_range.mp hu
      have hsp : zSum (List.range p) (fun v => if u == v then 0 else indZp A u * indZp A v) +
          indZp A u * indZp A u = indZp A u * a := by
        have h1 : zSum (List.range p) (fun v => (if u == v then 0 else indZp A u * indZp A v) +
            (if u == v then indZp A u * indZp A u else 0)) = indZp A u * a := by
          have hc : ∀ v ∈ List.range p, (if u == v then 0 else indZp A u * indZp A v) +
              (if u == v then indZp A u * indZp A u else 0) = indZp A u * indZp A v := by
            intro v _; by_cases huv : u = v <;> simp [huv]
          rw [zSum_congr (List.range p) hc, zSum_mul_left, zSum_indZp]
        rw [zSum_add] at h1
        have hpick : zSum (List.range p) (fun v => if u == v then indZp A u * indZp A u else 0) = indZp A u * indZp A u := by
          have hgen : ∀ l : List Nat, l.Nodup → zSum l (fun v => if u == v then indZp A u * indZp A u else 0) =
              if u ∈ l then indZp A u * indZp A u else 0 := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons b t iht =>
              intro hnd; rw [List.nodup_cons] at hnd; simp only [zSum, List.mem_cons]
              by_cases hub : u = b
              · subst hub; rw [iht hnd.2]; simp [hnd.1]
              · rw [beq_false_of_ne hub]
                simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, hub, false_or]
                exact iht hnd.2
          have := hgen (List.range p) List.nodup_range
          simp only [List.mem_range.mpr hu_lt, ↓reduceIte] at this; exact this
        rw [hpick] at h1; exact h1
      have hsq : indZp A u * indZp A u = indZp A u := by unfold indZp; cases A u <;> decide
      grind
    rw [zSum_congr (List.range p) hdiag, zSum_mul_right, zSum_indZp]
  have hsplit : ∀ x ∈ List.range p,
      zSum (nzRange p) (fun d =>
        let x0 := indZp A ((x + 0 * d) % p); let x1 := indZp A ((x + 1 * d) % p)
        let x2 := indZp A ((x + 2 * d) % p); let x3 := indZp A ((x + 3 * d) % p)
        let x4 := indZp A ((x + 4 * d) % p)
        (x0 + x1 + x2 + x3 + x4) -
        2 * (x0*x1 + x0*x2 + x0*x3 + x0*x4 + x1*x2 + x1*x3 + x1*x4 + x2*x3 + x2*x4 + x3*x4) +
        3 * (x0*x1*x2 + x0*x1*x3 + x0*x1*x4 + x0*x2*x3 + x0*x2*x4 +
             x0*x3*x4 + x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x2*x3*x4) -
        4 * (x0*x1*x2*x3 + x0*x1*x2*x4 + x0*x1*x3*x4 + x0*x2*x3*x4 + x1*x2*x3*x4)) =
      (zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p)) +
       zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p)) +
       zSum (nzRange p) (fun d => indZp A ((x + 2 * d) % p)) +
       zSum (nzRange p) (fun d => indZp A ((x + 3 * d) % p)) +
       zSum (nzRange p) (fun d => indZp A ((x + 4 * d) % p))) -
      2 * (zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 2 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 3 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 2 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 3 * d) % p) * indZp A ((x + 4 * d) % p))) +
      3 * (zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 3 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p) * indZp A ((x + 4 * d) % p))) -
      4 * (zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 1 * d) % p) * indZp A ((x + 3 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 0 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p) * indZp A ((x + 4 * d) % p)) +
           zSum (nzRange p) (fun d => indZp A ((x + 1 * d) % p) * indZp A ((x + 2 * d) % p) * indZp A ((x + 3 * d) % p) * indZp A ((x + 4 * d) % p))) := by
    intro x _; simp only [zSum_sub, zSum_add, zSum_mul_left]
  rw [zSum_congr (List.range p) hsplit] at hsos
  simp only [zSum_sub, zSum_add, zSum_mul_left] at hsos
  rw [hS1 0 (by omega), hS1 1 (by omega), hS1 2 (by omega), hS1 3 (by omega), hS1 4 (by omega),
      hS2 0 1 (by omega) (by omega) (by omega), hS2 0 2 (by omega) (by omega) (by omega),
      hS2 0 3 (by omega) (by omega) (by omega), hS2 0 4 (by omega) (by omega) (by omega),
      hS2 1 2 (by omega) (by omega) (by omega), hS2 1 3 (by omega) (by omega) (by omega),
      hS2 1 4 (by omega) (by omega) (by omega), hS2 2 3 (by omega) (by omega) (by omega),
      hS2 2 4 (by omega) (by omega) (by omega), hS2 3 4 (by omega) (by omega) (by omega),
      triple_shift_sub_eq hp1 A 0 1 2 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 0 1 3 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 0 1 4 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 0 2 3 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 0 2 4 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 0 3 4 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 1 2 3 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 1 2 4 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 1 3 4 (by omega) (by omega),
      triple_shift_sub_eq hp1 A 2 3 4 (by omega) (by omega),
      quad_shift_eq hp1 A 0 1 2 3 (by omega) (by omega) (by omega) (by omega),
      quad_shift_eq hp1 A 0 1 2 4 (by omega) (by omega) (by omega) (by omega),
      quad_shift_eq hp1 A 0 1 3 4 (by omega) (by omega) (by omega) (by omega),
      quad_shift_eq hp1 A 0 2 3 4 (by omega) (by omega) (by omega) (by omega),
      quad_shift_eq hp1 A 1 2 3 4 (by omega) (by omega) (by omega) (by omega)] at hsos
  simp only [Nat.sub_zero, show 2 - 1 = 1 by decide, show 3 - 1 = 2 by decide,
    show 4 - 1 = 3 by decide] at hsos
  dsimp only [a] at hsos; omega

/-- **CROWN THEOREM 4.3 (`R368c`, Degree-4 Lasserre SOS `→` Exact Gowers `U^3` Bridge for 5-APs, CLOSES `B23`!)**:
    For EVERY prime `p ≥ 5` and EVERY 5-AP-free subset `A ⊆ ℤ/pℤ` with `2 * |A| ≥ p + 2`:
    letting `a = |A|` and `R5 = 5 * a * ((2a - p) * ((p - a)^2 + a^2) - p^2)`:
    1. `20 * a ≤ R5` (strictly positive — breaking `SOS_2 = 3/4` all the way to `1/2`!);
    2. `R5 ≤ 3 * p * E3_dev + 4 * E4_dev` (exact 3-point & 4-point correlation deficit!);
    3. `R5 ^ 8 ≤ 70 ^ 8 * p ^ 20 * U^3_8(p · 1_A - a)` (and `0 < U^3_8(p · 1_A - a)`)! -/
theorem lasserre_deg4_5ap_forces_u3_zp {p : Nat} (hp : IsPrimeNat p) (hp5 : 5 ≤ p)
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
    0 < u3Norm8Zp p (balZp p A) := by
  have hp1 : 1 ≤ p := by omega
  dsimp only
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
  have ha_pos : 0 < a := by dsimp only [a]; omega
  -- Step 1: `20 * a ≤ R5`!
  have hR5_ge : 20 * a ≤ R5 := by
    have hgap : 2 ≤ 2 * a - (p : Int) := by dsimp only [a]; omega
    have hinner : 4 ≤ (2 * a - (p : Int)) * (((p : Int) - a) * ((p : Int) - a) + a * a) - (p : Int) * (p : Int) := by
      -- `2 * ((p-a)^2 + a^2) = (2a-p)^2 + p^2`, so `2 * LHS = (2a-p)^3 + (2a-p-2)*p^2 ≥ 8`!
      let d : Int := 2 * a - (p : Int)
      have hd2 : 2 ≤ d := hgap
      have hsq : 4 ≤ d * d := Int.mul_le_mul hd2 hd2 (by decide) (by omega)
      have hcub : 8 ≤ d * (d * d) := Int.mul_le_mul hd2 hsq (by decide) (by omega)
      have hp2 : 0 ≤ (d - 2) * ((p : Int) * (p : Int)) := Int.mul_nonneg (by omega) (int_sq_nonneg _)
      have hid : 2 * (d * (((p : Int) - a) * ((p : Int) - a) + a * a) - (p : Int) * (p : Int)) =
          d * (d * d) + (d - 2) * ((p : Int) * (p : Int)) := by dsimp only [d]; grind
      dsimp only [d] at hcub hp2 hid; omega
    have := Int.mul_le_mul_of_nonneg_left hinner (show 0 ≤ 5 * a by omega)
    dsimp only [R5]; omega
  -- Step 2: Miracle Identity 2: `R5 ≤ 3 * p * E3_dev + 4 * E4_dev`!
  have hineq := deg4_sos_5ap_sum_ineq hp hp5 A hfree
  have hdef : R5 ≤ 3 * (p : Int) * E3_dev + 4 * E4_dev := by
    have hmul := Int.mul_le_mul_of_nonneg_left hineq (int_sq_nonneg (p : Int))
    rw [Int.mul_zero] at hmul
    have hpm1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    rw [hpm1] at hmul
    dsimp only [R5, E3_dev, E4_dev, S3, S4] at hmul ⊢
    grind
  -- Step 3: Bound every triple term and quadruple split term by `M := p^20 * U^3_8(balZp p A)`!
  let M : Int := (p : Int) ^ 20 * u3Norm8Zp p (balZp p A)
  have hM_nn : 0 ≤ M := Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg p)) (u3Norm8Zp_nonneg p _)
  have htri_bd : ∀ r s, 1 ≤ r → r < s → s < p →
      ((p : Int) * ((p : Int) * (tripleCountZp p r s A + a) - a * a * a)) ^ 8 ≤ M := by
    intro r s hr hrs hs
    have hdev4 := triple_dev_u2_bound_zp hp hr hrs hs A
    let dev := (p : Int) * (tripleCountZp p r s A + a) - a * a * a
    have ha_le_p : a ≤ (p : Int) := by dsimp only [a]; have := setCardZp_le p A; omega
    have ha_nn : 0 ≤ a := Int.natCast_nonneg _
    have hp_nn : (0 : Int) ≤ (p : Int) := Int.natCast_nonneg p
    have hdev8 : dev ^ 8 ≤ (p : Int) ^ 12 * u3Norm8Zp p (balZp p A) := by
      rw [int_pow8_eq]
      have hsq := Int.mul_le_mul hdev4 hdev4
        (Int.mul_nonneg (int_sq_nonneg dev) (int_sq_nonneg dev))
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha_nn ha_nn) ha_nn) ha_nn) ha_nn) (u2Norm4Zp_nonneg p _))
      have ha10 : (a * a * a * a * a) * (a * a * a * a * a) ≤ (p : Int) ^ 10 := by
        have h1 : a ^ 10 ≤ (p : Int) ^ 10 := int_pow_le_pow_of_nonneg ha_nn ha_le_p 10
        have h2 : a ^ 10 = (a * a * a * a * a) * (a * a * a * a * a) := by simp only [Int.pow_succ, Int.pow_zero]; grind
        rwa [h2] at h1
      have hre : ((a * a * a * a * a) * u2Norm4Zp p (balZp p A)) *
          ((a * a * a * a * a) * u2Norm4Zp p (balZp p A)) =
          ((a * a * a * a * a) * (a * a * a * a * a)) * (u2Norm4Zp p (balZp p A) * u2Norm4Zp p (balZp p A)) := by grind
      rw [hre] at hsq
      have hstep := Int.mul_le_mul ha10 (gowers_u2_le_u3_zp hp1 (balZp p A)) (int_sq_nonneg _) (Int.pow_nonneg hp_nn)
      have hp12 : (p : Int) ^ 10 * ((p : Int) * (p : Int) * u3Norm8Zp p (balZp p A)) =
          (p : Int) ^ 12 * u3Norm8Zp p (balZp p A) := by simp only [Int.pow_succ, Int.pow_zero]; grind
      rw [hp12] at hstep; exact Int.le_trans hsq hstep
    have hmul : ((p : Int) * dev) ^ 8 = (p : Int) ^ 8 * dev ^ 8 := by simp only [Int.pow_succ, Int.pow_zero]; grind
    rw [hmul]
    have hcomb := Int.mul_le_mul_of_nonneg_left hdev8 (Int.pow_nonneg (m := 8) hp_nn)
    have hp20 : (p : Int) ^ 8 * ((p : Int) ^ 12 * u3Norm8Zp p (balZp p A)) = M := by
      dsimp only [M]; simp only [Int.pow_succ, Int.pow_zero]; grind
    rwa [hp20] at hcomb
  -- Extract the 5 quadruple decompositions!
  have hq123 := quad_dev_u3_split_zp hp (r := 1) (s := 2) (t := 3) (by decide) (by decide) (by decide) (by omega) A
  have hq124 := quad_dev_u3_split_zp hp (r := 1) (s := 2) (t := 4) (by decide) (by decide) (by decide) (by omega) A
  have hq134 := quad_dev_u3_split_zp hp (r := 1) (s := 3) (t := 4) (by decide) (by decide) (by decide) (by omega) A
  have hq234 := quad_dev_u3_split_zp hp (r := 2) (s := 3) (t := 4) (by decide) (by decide) (by decide) (by omega) A
  let dT (r s : Nat) : Int := (p : Int) * ((p : Int) * (tripleCountZp p r s A + a) - a * a * a)
  let qX1 (r s : Nat) : Int := -(a * ((p : Int) * (tripleCountZp p r s A + a) - a * a * a))
  let qX2 (r s t : Nat) : Int := -((p : Int) * zSum (List.range p) (fun x => zSum (List.range p) (fun d =>
    indZp A x * indZp A ((x + r * d) % p) * indZp A ((x + s * d) % p) * balZp p A ((x + t * d) % p))))
  -- Total weight = `3*3 + 3*2 + 3*1 + 3*2 + 3*1 + 3*1` (= 30) + `4*(2+1+1+1)*2` (= 40) = 70!
  let ws : List Int := [9, 6, 3, 6, 3, 3, 8, 8, 4, 4, 4, 4, 4, 4]
  let xs : List Int := [dT 1 2, dT 1 3, dT 1 4, dT 2 3, dT 2 4, dT 3 4,
                        qX1 1 2, qX2 1 2 3, qX1 1 2, qX2 1 2 4, qX1 1 3, qX2 1 3 4, qX1 2 3, qX2 2 3 4]
  have hsum_ws : zSum ws id = 70 := by decide
  have hmatch : zSum (ws.zip xs) (fun q => q.1 * q.2) = 3 * (p : Int) * E3_dev + 4 * E4_dev := by
    simp only [ws, xs, List.zip_cons_cons, List.zip_nil_right, zSum]
    dsimp only [dT, qX1, qX2, E3_dev, E4_dev, S3, S4]
    have e123 := hq123.1; have e124 := hq124.1; have e134 := hq134.1; have e234 := hq234.1
    grind
  have hneg8 : ∀ z : Int, (-z) ^ 8 = z ^ 8 := fun z => by
    rw [int_pow8_eq, int_pow8_eq, Int.neg_mul_neg]
  have hx8 : ∀ x ∈ xs, x ^ 8 ≤ M := by
    intro x hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact htri_bd 1 2 (by decide) (by decide) (by omega)
    · exact htri_bd 1 3 (by decide) (by decide) (by omega)
    · exact htri_bd 1 4 (by decide) (by decide) (by omega)
    · exact htri_bd 2 3 (by decide) (by decide) (by omega)
    · exact htri_bd 2 4 (by decide) (by decide) (by omega)
    · exact htri_bd 3 4 (by decide) (by decide) (by omega)
    · rw [hneg8]; exact hq123.2.1
    · rw [hneg8]; exact hq123.2.2
    · rw [hneg8]; exact hq124.2.1
    · rw [hneg8]; exact hq124.2.2
    · rw [hneg8]; exact hq134.2.1
    · rw [hneg8]; exact hq134.2.2
    · rw [hneg8]; exact hq234.2.1
    · rw [hneg8]; exact hq234.2.2
  have hpow8 := pow8_weighted_sum_bound M hM_nn ws xs rfl (by intro w hw; simp [ws] at hw; omega) hx8
    R5 (by omega) (by rw [hmatch]; exact hdef)
  rw [hsum_ws] at hpow8
  have hpow8' : R5 ^ 8 ≤ (70 : Int) ^ 8 * (p : Int) ^ 20 * u3Norm8Zp p (balZp p A) := by
    dsimp only [M] at hpow8; rwa [Int.mul_assoc]
  have hu3_pos : 0 < u3Norm8Zp p (balZp p A) := by
    have hR5_pos : 0 < R5 := by omega
    have hR5_8_pos : 0 < R5 ^ 8 := by
      rw [int_pow8_eq]
      have h2 := Int.mul_pos hR5_pos hR5_pos
      have h4 := Int.mul_pos h2 h2
      exact Int.mul_pos h4 h4
    exact Classical.byContradiction fun hle => by
      have h0 : u3Norm8Zp p (balZp p A) = 0 := by have := u3Norm8Zp_nonneg p (balZp p A); omega
      dsimp only [M] at hpow8; rw [h0, Int.mul_zero, Int.mul_zero] at hpow8; omega
  exact ⟨hR5_ge, hdef, hpow8', hu3_pos⟩

end Wave8Apex.LasserreMomentU3Bridge
