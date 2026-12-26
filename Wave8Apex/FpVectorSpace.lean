/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Wave8Apex.RationalDFT

/-!
# Finite Vector Spaces `𝔽_p^n` & Exact `ℚ[i]` Fourier Analysis for ALL Primes `p ≥ 2`

Provides the shared, zero-Mathlib algebraic and analytic foundation over `𝔽_p^n`
(encoded canonically as base-`p` natural numbers `< p ^ n`) for every prime `p ≥ 2`:
1. Primality predicate `IsPrimeNat p` + constructive modular inverse `fpInv p hp a`
   via Bézout/Fermat (zero Mathlib, zero `sorry`).
2. Vector-space arithmetic (`fpCoord`, `fpAdd`, `fpNeg`, `fpSub`, `fpScale`, `fpDot`),
   abelian-group laws, bilinearity, and orthogonal complement subspaces `fpPerp p n Λ`.
3. Constructive Gram–Schmidt **Dual Basis Theorem** (`exists_dual_basis_fp`) for every
   `𝔽_p`-linearly independent list `Λ ⊆ 𝔽_p^n`, yielding:
   - Exact fiber-counting identity `p ^ |Λ| * |Λ^⊥| = p ^ n` (`fpPerp_card_mul_pow`),
   - Exact moment-transfer identity `p ^ |Λ| * ∑_{x ∈ 𝔽_p^n} Ψ(φ_Λ(x)) = p ^ n * ∑_{u ∈ 𝔽_p^d} Ψ(u)`,
   - Maximal linearly independent spanning sublist (`exists_maximal_fpIndep_span`),
   - Affine hyperplane isomorphism `𝔽_p^{n-1} ≃ H_t` preserving 3-APs (`hyperplane_3ap_iso`).
4. Unified all-prime `p ≥ 2` rational root of unity `FpRoot p E` (`ω = -1` at `p = 2`,
   `RatRootOfUnity p E` at all odd primes `p ≥ 3`), giving `fpChi`, `fpDft`, approximate
   Parseval (`fpDft_parseval_approx`), Fourier inversion (`fpDft_inversion_approx`),
   convolution (`fpDft_conv_approx`), and the 3-AP Fourier counting identity (`fpDft_3ap_approx`).
-/

namespace Wave8Apex.FpVectorSpace

open Wave8Apex
open Wave8Apex.RationalFourier
open Wave8Apex.RationalDFT

/-! ### Section 1: Primality & Constructive Modular Inverse mod `p` -/

/-- Elementary primality predicate (zero Mathlib). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬(d ∣ p)

theorem isPrimeNat_two : IsPrimeNat 2 :=
  ⟨by decide, fun d h1 h2 _ => by omega⟩

theorem isPrimeNat_three : IsPrimeNat 3 :=
  ⟨by decide, fun d h1 h2 hd => by
    have : d = 2 := by omega
    subst this; rcases hd with ⟨k, hk⟩; omega⟩

theorem isPrimeNat_five : IsPrimeNat 5 :=
  ⟨by decide, fun d h1 h2 hd => by
    rcases hd with ⟨k, hk⟩
    have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl | rfl <;> omega⟩

/-- For prime `p` and `1 ≤ a < p`, `Nat.gcd a p = 1`. -/
theorem gcd_eq_one_of_prime {p a : Nat} (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  let g := Nat.gcd a p
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left p (by omega)
  have hg_le_a : g ≤ a := Nat.gcd_le_left p (by omega)
  have hg_dvd_p : g ∣ p := Nat.gcd_dvd_right a p
  by_cases hg1 : g = 1
  · exact hg1
  · exact absurd hg_dvd_p (hp.2 g (by omega) (by omega))

/-- Constructive search for modular inverse of `a` mod `p` (`1 ≤ a < p`, `p` prime). -/
def fpInv (p a : Nat) : Nat :=
  match (List.range p).find? (fun b => (a * b) % p == 1) with
  | some b => b
  | none => 0

private theorem nodup_map_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t iht =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, iht hnd.2 (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem; rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have hay := hinj a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy) hfy.symm
    exact hnd.1 (hay ▸ hy)

private theorem nodup_filter_list {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t iht =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a
    · exact iht hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨fun h => hnd.1 (List.mem_filter.mp h).1, iht hnd.2⟩

private theorem nodup_length_le_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1; induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t iht =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have ht_sub : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrec := iht hnd.2 ht_sub
    rw [List.length_erase_of_mem ha2] at hrec
    have hl2_pos : 1 ≤ l2.length := by
      cases l2 with | nil => cases ha2 | cons _ _ => simp
    simp only [List.length_cons]; omega

private theorem eq_sub_mod_of_add_mod_zero {p a b : Nat} (hp : 1 ≤ p) (ha : a < p) (hb : b < p)
    (h0 : (a + b) % p = 0) : b = (p - a) % p := by
  by_cases ha0 : a = 0
  · rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt hb] at h0
    rw [ha0, Nat.sub_zero, Nat.mod_self, h0]
  · have hdiv := Nat.div_add_mod (a + b) p
    rw [h0, Nat.add_zero] at hdiv
    have hq_ne0 : (a + b) / p ≠ 0 := by intro hq; rw [hq, Nat.mul_zero] at hdiv; omega
    have hq_lt2 : (a + b) / p < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]; omega
    have hq1 : (a + b) / p = 1 := by
      have hge1 : 1 ≤ (a + b) / p := Nat.pos_of_ne_zero hq_ne0
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hq_lt2) hge1
    rw [hq1, Nat.mul_one] at hdiv
    rw [show b = p - a by omega, Nat.mod_eq_of_lt (by omega)]

/-- Pigeonhole proof of existence of modular inverse for coprime `a, p` (`p ≥ 2`):
    `j ↦ (a * j) % p` is injective on `0..p-1`, hence surjective, hence hits `1`! -/
theorem exists_mod_inv {p a : Nat} (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hcop : Nat.gcd a p = 1 := gcd_eq_one_of_prime hp ha1 hap
  have hinj : ∀ i j, i < p → j < p → (a * i) % p = (a * j) % p → i = j := by
    intro i j hi hj heq
    have hdvd_diff : ∀ u v, u ≤ v → v < p → (a * u) % p = (a * v) % p → u = v := by
      intro u v huv hv hmod
      have h1 : p ∣ a * (v - u) := by
        have hsub : a * (v - u) = a * v - a * u := Nat.mul_sub a v u
        have hle : a * u ≤ a * v := Nat.mul_le_mul_left a huv
        have hdiv_u := Nat.div_add_mod (a * u) p
        have hdiv_v := Nat.div_add_mod (a * v) p
        have hqle : a * u / p ≤ a * v / p := Nat.div_le_div_right hle
        refine ⟨a * v / p - a * u / p, ?_⟩
        rw [Nat.mul_sub, Nat.mul_sub]; omega
      have hcop' : Nat.Coprime p a := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hcop
      have h2 : p ∣ (v - u) := hcop'.dvd_of_dvd_mul_left h1
      rcases h2 with ⟨t, ht⟩
      by_cases ht0 : t = 0
      · rw [ht0, Nat.mul_zero] at ht; omega
      · have : p ≤ p * t := Nat.le_mul_of_pos_right p (by omega); omega
    by_cases hij : i ≤ j
    · exact hdvd_diff i j hij hj heq
    · exact (hdvd_diff j i (by omega) hi heq.symm).symm
  let imgs := (List.range p).map (fun j => (a * j) % p)
  have hnd : imgs.Nodup :=
    nodup_map_inj_on List.nodup_range (fun x hx y hy hxy =>
      hinj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy)
  have hsub : ∀ y ∈ imgs, y ∈ List.range p := by
    intro y hy; simp only [imgs, List.mem_map, List.mem_range] at hy ⊢
    rcases hy with ⟨j, _, rfl⟩; exact Nat.mod_lt _ (by omega)
  have h1_mem : 1 ∈ imgs := by
    apply Classical.byContradiction; intro hnot
    have hsub' : ∀ y ∈ imgs, y ∈ (List.range p).erase 1 := by
      intro y hy
      have hne : y ≠ 1 := fun h => hnot (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y hy)
    have hle := nodup_length_le_subset hnd hsub'
    have her : ((List.range p).erase 1).length = p - 1 := by
      rw [List.length_erase_of_mem (List.mem_range.mpr (by omega)), List.length_range]
    have hlen : imgs.length = p := by dsimp only [imgs]; rw [List.length_map, List.length_range]
    omega
  simp only [imgs, List.mem_map, List.mem_range] at h1_mem
  exact h1_mem

theorem fpInv_spec {p a : Nat} (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) :
    fpInv p a < p ∧ (a * fpInv p a) % p = 1 := by
  unfold fpInv
  rcases exists_mod_inv hp ha1 hap with ⟨b, hbp, hbmod⟩
  cases hf : (List.range p).find? (fun x => (a * x) % p == 1) with
  | none =>
    have hnone := List.find?_eq_none.mp hf b (List.mem_range.mpr hbp)
    simp [hbmod] at hnone
  | some c =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    exact ⟨List.mem_range.mp hmem, hpred⟩

theorem fpInv_mul_mod {p a : Nat} (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) :
    (a * fpInv p a) % p = 1 := (fpInv_spec hp ha1 hap).2

/-! ### Section 2: Base-`p` Encoding of `𝔽_p^n` & Full Abelian Group / Vector-Space Laws -/

/-- `i`-th coordinate of base-`p` vector `x ∈ 𝔽_p^n`. -/
def fpCoord (p x i : Nat) : Nat := (x / p ^ i) % p

theorem fpCoord_lt {p : Nat} (hp : 1 ≤ p) (x i : Nat) : fpCoord p x i < p :=
  Nat.mod_lt _ (by omega)

/-- Reconstruct base-`p` vector `< p ^ n` from a coordinate function `f : Nat → Nat`. -/
def fpFromCoords (p : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => (f 0 % p) + p * fpFromCoords p n (fun i => f (i + 1))

theorem fpFromCoords_lt {p : Nat} (hp : 1 ≤ p) :
    ∀ (n : Nat) (f : Nat → Nat), fpFromCoords p n f < p ^ n := by
  intro n; induction n with
  | zero => intro _; simp [fpFromCoords]
  | succ m ihm =>
    intro f; simp only [fpFromCoords, Nat.pow_succ]
    have h0 : f 0 % p < p := Nat.mod_lt _ (by omega)
    have h1 := ihm (fun i => f (i + 1))
    have h2 : p * (fpFromCoords p m (fun i => f (i + 1)) + 1) ≤ p * p ^ m :=
      Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p (p ^ m)] at h2
    omega

theorem fpCoord_fpFromCoords {p : Nat} (hp : 1 ≤ p) :
    ∀ (n : Nat) (f : Nat → Nat) (i : Nat), i < n →
      fpCoord p (fpFromCoords p n f) i = f i % p := by
  intro n; induction n with
  | zero => intro _ _ hi; omega
  | succ m ihm =>
    intro f i hi
    simp only [fpFromCoords]
    cases i with
    | zero =>
      unfold fpCoord; simp only [Nat.pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    | succ j =>
      unfold fpCoord
      rw [Nat.pow_succ, Nat.mul_comm (p ^ j) p, ← Nat.div_div_eq_div_mul]
      have hdiv : (f 0 % p + p * fpFromCoords p m (fun k => f (k + 1))) / p =
          fpFromCoords p m (fun k => f (k + 1)) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
      rw [hdiv]
      exact ihm (fun k => f (k + 1)) j (by omega)

/-- Extensionality on `𝔽_p^n`: two elements `< p ^ n` with equal coordinates are equal! -/
theorem fpVec_ext {p : Nat} (hp : 1 ≤ p) :
    ∀ (n : Nat) {x y : Nat}, x < p ^ n → y < p ^ n →
      (∀ i, i < n → fpCoord p x i = fpCoord p y i) → x = y := by
  intro n; induction n with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ m ihm =>
    intro x y hx hy hcoord
    have h0 : x % p = y % p := by
      have := hcoord 0 (by omega); unfold fpCoord at this; simpa using this
    have hx_div : x / p < p ^ m := by
      rw [Nat.pow_succ] at hx; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
    have hy_div : y / p < p ^ m := by
      rw [Nat.pow_succ] at hy; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hy
    have hdiv_eq : x / p = y / p := by
      apply ihm hx_div hy_div
      intro j hj
      have hc := hcoord (j + 1) (by omega)
      unfold fpCoord at hc ⊢
      rw [Nat.pow_succ, Nat.mul_comm (p ^ j) p, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hc
      exact hc
    have hx_eq := Nat.div_add_mod x p
    have hy_eq := Nat.div_add_mod y p
    rw [← hx_eq, ← hy_eq, h0, hdiv_eq]

theorem fpFromCoords_fpCoord {p : Nat} (hp : 1 ≤ p) {n x : Nat} (hx : x < p ^ n) :
    fpFromCoords p n (fun i => fpCoord p x i) = x := by
  apply fpVec_ext hp n (fpFromCoords_lt hp n _) hx
  intro i hi
  rw [fpCoord_fpFromCoords hp n _ i hi]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))

/-- Coordinate-wise vector addition on `𝔽_p^n`. -/
def fpAdd (p n x y : Nat) : Nat :=
  fpFromCoords p n (fun i => fpCoord p x i + fpCoord p y i)

/-- Coordinate-wise vector negation on `𝔽_p^n`. -/
def fpNeg (p n x : Nat) : Nat :=
  fpFromCoords p n (fun i => p - fpCoord p x i)

/-- Coordinate-wise vector subtraction on `𝔽_p^n`. -/
def fpSub (p n x y : Nat) : Nat :=
  fpAdd p n x (fpNeg p n y)

/-- Coordinate-wise scalar multiplication `c · x` on `𝔽_p^n`. -/
def fpScale (p n c x : Nat) : Nat :=
  fpFromCoords p n (fun i => c * fpCoord p x i)

/-- Standard `i`-th basis vector `e_i = p^i` in `𝔽_p^n`. -/
def fpBasis (p i : Nat) : Nat := p ^ i

/-- Inner product `⟨x, y⟩ mod p` on `𝔽_p^n`. -/
def fpDot (p n x y : Nat) : Nat :=
  ((List.range n).foldl (fun acc i => acc + fpCoord p x i * fpCoord p y i) 0) % p

theorem fpAdd_lt {p : Nat} (hp : 1 ≤ p) (n x y : Nat) : fpAdd p n x y < p ^ n :=
  fpFromCoords_lt hp n _

theorem fpNeg_lt {p : Nat} (hp : 1 ≤ p) (n x : Nat) : fpNeg p n x < p ^ n :=
  fpFromCoords_lt hp n _

theorem fpSub_lt {p : Nat} (hp : 1 ≤ p) (n x y : Nat) : fpSub p n x y < p ^ n :=
  fpAdd_lt hp n _ _

theorem fpScale_lt {p : Nat} (hp : 1 ≤ p) (n c x : Nat) : fpScale p n c x < p ^ n :=
  fpFromCoords_lt hp n _

theorem fpDot_lt {p : Nat} (hp : 1 ≤ p) (n x y : Nat) : fpDot p n x y < p :=
  Nat.mod_lt _ (by omega)

theorem fpBasis_lt {p n i : Nat} (hp : 2 ≤ p) (hi : i < n) : fpBasis p i < p ^ n := by
  unfold fpBasis
  have h1 : p ^ (i + 1) ≤ p ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : p ^ i < p ^ (i + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < p ^ i := Nat.one_le_pow i p (by omega)
    have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) hpos
    rw [Nat.mul_one] at hlt; exact hlt
  omega

theorem fpCoord_add {p : Nat} (hp : 1 ≤ p) {n x y i : Nat} (hi : i < n) :
    fpCoord p (fpAdd p n x y) i = (fpCoord p x i + fpCoord p y i) % p :=
  fpCoord_fpFromCoords hp n _ i hi

theorem fpCoord_neg {p : Nat} (hp : 1 ≤ p) {n x i : Nat} (hi : i < n) :
    fpCoord p (fpNeg p n x) i = (p - fpCoord p x i) % p :=
  fpCoord_fpFromCoords hp n _ i hi

theorem fpCoord_scale {p : Nat} (hp : 1 ≤ p) {n c x i : Nat} (hi : i < n) :
    fpCoord p (fpScale p n c x) i = (c * fpCoord p x i) % p :=
  fpCoord_fpFromCoords hp n _ i hi

theorem fpCoord_zero (p i : Nat) : fpCoord p 0 i = 0 := by
  unfold fpCoord; simp

theorem fpCoord_basis {p i j : Nat} (hp : 2 ≤ p) :
    fpCoord p (fpBasis p i) j = if j = i then 1 else 0 := by
  unfold fpCoord fpBasis
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, Nat.div_self (Nat.one_le_pow j p (by omega)), Nat.mod_eq_of_lt (by omega : 1 < p)]
  · simp only [hji, ↓reduceIte]
    by_cases hlt : i < j
    · have h1 : p ^ i < p ^ j := by
        have h2 : p ^ (i + 1) ≤ p ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : p ^ i < p ^ (i + 1) := by
          rw [Nat.pow_succ]
          have hpos : 0 < p ^ i := Nat.one_le_pow i p (by omega)
          have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) hpos
          rw [Nat.mul_one] at hlt; exact hlt
        omega
      rw [Nat.div_eq_of_lt h1]; simp
    · have hge : j + 1 ≤ i := by omega
      have hdiv : p ^ i = p ^ j * p ^ (i - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hdiv, Nat.mul_div_cancel_left _ (Nat.one_le_pow j p (by omega))]
      have hsub : i - j = (i - j - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_mod_left]

theorem fpAdd_comm {p : Nat} (hp : 1 ≤ p) (n x y : Nat) : fpAdd p n x y = fpAdd p n y x := by
  apply fpVec_ext hp n (fpAdd_lt hp n x y) (fpAdd_lt hp n y x)
  intro i hi; rw [fpCoord_add hp hi, fpCoord_add hp hi, Nat.add_comm]

theorem fpAdd_assoc {p : Nat} (hp : 1 ≤ p) (n x y z : Nat) :
    fpAdd p n (fpAdd p n x y) z = fpAdd p n x (fpAdd p n y z) := by
  apply fpVec_ext hp n (fpAdd_lt hp n _ _) (fpAdd_lt hp n _ _)
  intro i hi
  rw [fpCoord_add hp hi, fpCoord_add hp hi, fpCoord_add hp hi, fpCoord_add hp hi]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem fpAdd_zero {p : Nat} (hp : 1 ≤ p) {n x : Nat} (hx : x < p ^ n) :
    fpAdd p n x 0 = x := by
  apply fpVec_ext hp n (fpAdd_lt hp n x 0) hx
  intro i hi; rw [fpCoord_add hp hi, fpCoord_zero, Nat.add_zero]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))

theorem fpZero_add {p : Nat} (hp : 1 ≤ p) {n x : Nat} (hx : x < p ^ n) :
    fpAdd p n 0 x = x := by rw [fpAdd_comm hp, fpAdd_zero hp hx]

theorem fpAdd_neg {p : Nat} (hp : 1 ≤ p) (n x : Nat) :
    fpAdd p n x (fpNeg p n x) = 0 := by
  apply fpVec_ext hp n (fpAdd_lt hp n _ _) (Nat.one_le_pow n p hp)
  intro i hi
  rw [fpCoord_add hp hi, fpCoord_neg hp hi, fpCoord_zero]
  have hc : fpCoord p x i < p := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show fpCoord p x i + (p - fpCoord p x i) = p by omega, Nat.mod_self]

theorem fpSub_self {p : Nat} (hp : 1 ≤ p) (n x : Nat) : fpSub p n x x = 0 := fpAdd_neg hp n x

theorem fpSub_add_cancel {p : Nat} (hp : 1 ≤ p) {n x y : Nat} (hx : x < p ^ n) :
    fpAdd p n (fpSub p n x y) y = x := by
  unfold fpSub
  rw [fpAdd_assoc hp, fpAdd_comm hp n (fpNeg p n y) y, fpAdd_neg hp, fpAdd_zero hp hx]

theorem fpAdd_sub_cancel {p : Nat} (hp : 1 ≤ p) {n x y : Nat} (hx : x < p ^ n) :
    fpSub p n (fpAdd p n x y) y = x := by
  unfold fpSub
  rw [fpAdd_assoc hp, fpAdd_neg hp, fpAdd_zero hp hx]

theorem fpNeg_neg {p : Nat} (hp : 1 ≤ p) {n x : Nat} (hx : x < p ^ n) :
    fpNeg p n (fpNeg p n x) = x := by
  apply fpVec_ext hp n (fpNeg_lt hp n _) hx
  intro i hi
  rw [fpCoord_neg hp hi, fpCoord_neg hp hi]
  have hc : fpCoord p x i < p := Nat.mod_lt _ (by omega)
  by_cases h0 : fpCoord p x i = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : p - fpCoord p x i < p),
        show p - (p - fpCoord p x i) = fpCoord p x i by omega, Nat.mod_eq_of_lt hc]

theorem fpNeg_add {p : Nat} (hp : 1 ≤ p) (n x y : Nat) :
    fpNeg p n (fpAdd p n x y) = fpAdd p n (fpNeg p n x) (fpNeg p n y) := by
  apply fpVec_ext hp n (fpNeg_lt hp n _) (fpAdd_lt hp n _ _)
  intro i hi
  rw [fpCoord_neg hp hi, fpCoord_add hp hi, fpCoord_add hp hi, fpCoord_neg hp hi, fpCoord_neg hp hi]
  have hx : fpCoord p x i < p := Nat.mod_lt _ (by omega)
  have hy : fpCoord p y i < p := Nat.mod_lt _ (by omega)
  have h1 : ((p - fpCoord p x i) % p + (p - fpCoord p y i) % p) % p = (2 * p - (fpCoord p x i + fpCoord p y i)) % p := by
    rw [← Nat.add_mod]; congr 1; omega
  rw [h1]
  by_cases hsum : fpCoord p x i + fpCoord p y i < p
  · rw [Nat.mod_eq_of_lt hsum, show 2 * p - (fpCoord p x i + fpCoord p y i) = (p - (fpCoord p x i + fpCoord p y i)) + p by omega,
        Nat.add_mod_right]
  · have hmod : (fpCoord p x i + fpCoord p y i) % p = fpCoord p x i + fpCoord p y i - p := by
      have hlt : fpCoord p x i + fpCoord p y i - p < p := by omega
      calc (fpCoord p x i + fpCoord p y i) % p
          = ((fpCoord p x i + fpCoord p y i - p) + p) % p := by congr 1; omega
        _ = (fpCoord p x i + fpCoord p y i - p) % p := Nat.add_mod_right _ p
        _ = fpCoord p x i + fpCoord p y i - p := Nat.mod_eq_of_lt hlt
    rw [hmod]; congr 1; omega

theorem fpScale_add {p : Nat} (hp : 1 ≤ p) (n c x y : Nat) :
    fpScale p n c (fpAdd p n x y) = fpAdd p n (fpScale p n c x) (fpScale p n c y) := by
  apply fpVec_ext hp n (fpScale_lt hp n _ _) (fpAdd_lt hp n _ _)
  intro i hi
  rw [fpCoord_scale hp hi, fpCoord_add hp hi, fpCoord_add hp hi, fpCoord_scale hp hi, fpCoord_scale hp hi]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

theorem fpScale_mul {p : Nat} (hp : 1 ≤ p) (n a b x : Nat) :
    fpScale p n a (fpScale p n b x) = fpScale p n (a * b) x := by
  apply fpVec_ext hp n (fpScale_lt hp n _ _) (fpScale_lt hp n _ _)
  intro i hi
  rw [fpCoord_scale hp hi, fpCoord_scale hp hi, fpCoord_scale hp hi,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

theorem fpScale_one {p : Nat} (hp : 1 ≤ p) {n x : Nat} (hx : x < p ^ n) :
    fpScale p n 1 x = x := by
  apply fpVec_ext hp n (fpScale_lt hp n _ _) hx
  intro i hi; rw [fpCoord_scale hp hi, Nat.one_mul, Nat.mod_eq_of_lt (fpCoord_lt hp x i)]

theorem fpScale_zero {p : Nat} (hp : 1 ≤ p) (n x : Nat) : fpScale p n 0 x = 0 := by
  apply fpVec_ext hp n (fpScale_lt hp n _ _) (Nat.one_le_pow n p hp)
  intro i hi; rw [fpCoord_scale hp hi, Nat.zero_mul, Nat.zero_mod, fpCoord_zero]

theorem fpScale_zero_right {p : Nat} (hp : 1 ≤ p) (n c : Nat) : fpScale p n c 0 = 0 := by
  apply fpVec_ext hp n (fpScale_lt hp n _ _) (Nat.one_le_pow n p hp)
  intro i hi; rw [fpCoord_scale hp hi, fpCoord_zero, Nat.mul_zero, Nat.zero_mod]

/-! ### Section 3: Inner Product Bilinearity, Subspaces, & Gram–Schmidt Dual Basis -/

private theorem foldl_add_mod {p : Nat} (l : List Nat) (f g : Nat → Nat) :
    (l.foldl (fun acc i => acc + (f i + g i)) 0) % p =
    (l.foldl (fun acc i => acc + f i) 0 + l.foldl (fun acc i => acc + g i) 0) % p := by
  have hgen : ∀ (xs : List Nat) (a b : Nat),
      xs.foldl (fun acc i => acc + (f i + g i)) (a + b) =
      xs.foldl (fun acc i => acc + f i) a + xs.foldl (fun acc i => acc + g i) b := by
    intro xs; induction xs with
    | nil => intro a b; rfl
    | cons x ts ih =>
      intro a b; simp only [List.foldl_cons]
      rw [show a + b + (f x + g x) = (a + f x) + (b + g x) by omega]; exact ih _ _
  rw [show (0 : Nat) = 0 + 0 from rfl, hgen l 0 0]

private theorem foldl_mod_congr {p : Nat} (l : List Nat) {f g : Nat → Nat}
    (h : ∀ i ∈ l, f i % p = g i % p) :
    (l.foldl (fun acc i => acc + f i) 0) % p = (l.foldl (fun acc i => acc + g i) 0) % p := by
  have hgen : ∀ (xs : List Nat) (a b : Nat),
      (∀ i ∈ xs, f i % p = g i % p) → a % p = b % p →
      (xs.foldl (fun acc i => acc + f i) a) % p = (xs.foldl (fun acc i => acc + g i) b) % p := by
    intro xs; induction xs with
    | nil => intro a b _ hab; exact hab
    | cons x ts ih =>
      intro a b hfg hab; simp only [List.foldl_cons]
      apply ih _ _ (fun y hy => hfg y (List.mem_cons_of_mem x hy))
      rw [Nat.add_mod, hab, hfg x (List.mem_cons_self ..), ← Nat.add_mod]
  exact hgen l 0 0 h rfl

private theorem foldl_mul_left_mod {p : Nat} (l : List Nat) (c : Nat) (f : Nat → Nat) :
    (l.foldl (fun acc i => acc + c * f i) 0) % p = (c * l.foldl (fun acc i => acc + f i) 0) % p := by
  have hgen : ∀ (xs : List Nat) (a : Nat),
      xs.foldl (fun acc i => acc + c * f i) (c * a) = c * xs.foldl (fun acc i => acc + f i) a := by
    intro xs; induction xs with
    | nil => intro a; rfl
    | cons x ts ih => intro a; simp only [List.foldl_cons, ← Nat.mul_add]; exact ih (a + f x)
  have h0 := hgen l 0
  rw [Nat.mul_zero] at h0
  rw [h0]

theorem fpDot_comm (p n x y : Nat) : fpDot p n x y = fpDot p n y x := by
  unfold fpDot; congr 1
  have hgen : ∀ (xs : List Nat) (a : Nat),
      xs.foldl (fun acc i => acc + fpCoord p x i * fpCoord p y i) a =
      xs.foldl (fun acc i => acc + fpCoord p y i * fpCoord p x i) a := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons u ts ih => intro a; simp only [List.foldl_cons, Nat.mul_comm (fpCoord p x u)]; exact ih _
  exact hgen (List.range n) 0

theorem fpDot_zero_right (p n x : Nat) : fpDot p n x 0 = 0 := by
  unfold fpDot
  have h0 : ∀ (xs : List Nat), xs.foldl (fun acc i => acc + fpCoord p x i * fpCoord p 0 i) 0 = 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons u ts ih =>
      rw [List.foldl_cons, fpCoord_zero, Nat.mul_zero, Nat.add_zero]; exact ih
  rw [h0, Nat.zero_mod]

theorem fpDot_add_right {p : Nat} (hp : 1 ≤ p) (n x y z : Nat) :
    fpDot p n x (fpAdd p n y z) = (fpDot p n x y + fpDot p n x z) % p := by
  unfold fpDot
  have hcongr : ((List.range n).foldl (fun acc i => acc + fpCoord p x i * fpCoord p (fpAdd p n y z) i) 0) % p =
      ((List.range n).foldl (fun acc i => acc + (fpCoord p x i * fpCoord p y i + fpCoord p x i * fpCoord p z i)) 0) % p := by
    apply foldl_mod_congr; intro i hi; rw [List.mem_range] at hi
    rw [fpCoord_add hp hi, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
  rw [hcongr, foldl_add_mod, Nat.add_mod]

theorem fpDot_add_left {p : Nat} (hp : 1 ≤ p) (n x y z : Nat) :
    fpDot p n (fpAdd p n x y) z = (fpDot p n x z + fpDot p n y z) % p := by
  rw [fpDot_comm, fpDot_add_right hp, fpDot_comm p n z x, fpDot_comm p n z y]

theorem fpDot_scale_right {p : Nat} (hp : 1 ≤ p) (n c x y : Nat) :
    fpDot p n x (fpScale p n c y) = (c * fpDot p n x y) % p := by
  unfold fpDot
  have hcongr : ((List.range n).foldl (fun acc i => acc + fpCoord p x i * fpCoord p (fpScale p n c y) i) 0) % p =
      ((List.range n).foldl (fun acc i => acc + c * (fpCoord p x i * fpCoord p y i)) 0) % p := by
    apply foldl_mod_congr; intro i hi; rw [List.mem_range] at hi
    rw [fpCoord_scale hp hi, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_left_comm]
  rw [hcongr, foldl_mul_left_mod]
  rw [Nat.mul_mod c ((List.range n).foldl _ 0 % p), Nat.mod_mod, ← Nat.mul_mod]

theorem fpDot_scale_left {p : Nat} (hp : 1 ≤ p) (n c x y : Nat) :
    fpDot p n (fpScale p n c x) y = (c * fpDot p n x y) % p := by
  rw [fpDot_comm, fpDot_scale_right hp, fpDot_comm]

theorem fpDot_neg_right {p : Nat} (hp : 1 ≤ p) (n x y : Nat) :
    fpDot p n x (fpNeg p n y) = (p - fpDot p n x y) % p := by
  have h0 : (fpDot p n x y + fpDot p n x (fpNeg p n y)) % p = 0 := by
    rw [← fpDot_add_right hp, fpAdd_neg hp, fpDot_zero_right]
  exact eq_sub_mod_of_add_mod_zero hp (fpDot_lt hp n x y) (fpDot_lt hp n x (fpNeg p n y)) h0

theorem fpDot_basis_right {p n x r : Nat} (hp : 2 ≤ p) (hr : r < n) :
    fpDot p n x (fpBasis p r) = fpCoord p x r := by
  unfold fpDot
  have hsum : ∀ m, (List.range m).foldl (fun acc i => acc + fpCoord p x i * fpCoord p (fpBasis p r) i) 0 =
      if r < m then fpCoord p x r else 0 := by
    intro m; induction m with
    | zero => simp
    | succ s ihs =>
      rw [List.range_succ, List.foldl_append, ihs]
      simp only [List.foldl_cons, List.foldl_nil, fpCoord_basis hp]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hsr : s ≠ r := Ne.symm hrs
        have hlt_iff : (r < s + 1) ↔ (r < s) := by omega
        simp only [hsr, ↓reduceIte, Nat.mul_zero, Nat.add_zero, hlt_iff]
  rw [hsum n]; simp only [hr, ↓reduceIte]
  exact Nat.mod_eq_of_lt (fpCoord_lt (by omega) x r)

/-- Linear combination `∑_j cs[j] · Λ[j]` in `𝔽_p^n`. -/
def fpLinComb (p n : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => fpAdd p n (fpScale p n c v) (fpLinComb p n cs vs)

theorem fpLinComb_lt {p : Nat} (hp : 1 ≤ p) (n : Nat) :
    ∀ (cs vs : List Nat), fpLinComb p n cs vs < p ^ n
  | [], _ => Nat.one_le_pow n p hp
  | _ :: _, [] => Nat.one_le_pow n p hp
  | _ :: _, _ :: _ => fpAdd_lt hp n _ _

theorem fpDot_linComb_right {p : Nat} (hp : 1 ≤ p) (n x : Nat) :
    ∀ (cs vs : List Nat),
      fpDot p n x (fpLinComb p n cs vs) =
      ((List.zipWith (fun c v => c * fpDot p n x v) cs vs).foldl (· + ·) 0) % p := by
  intro cs; induction cs with
  | nil => intro vs; simp [fpLinComb, fpDot_zero_right]
  | cons c ct ih =>
    intro vs; cases vs with
    | nil => simp [fpLinComb, fpDot_zero_right]
    | cons v vt =>
      simp only [fpLinComb, List.zipWith_cons_cons, List.foldl_cons, Nat.zero_add]
      rw [fpDot_add_right hp, fpDot_scale_right hp, ih vt]
      have hsh : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
        intro l; induction l with | nil => intro _; simp | cons u ts ihu => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ihu, ihu u, Nat.add_assoc]
      rw [hsh _ (c * fpDot p n x v), ← Nat.add_mod]

private theorem zipWith_congr_list {α β γ : Type} {f g : α → β → γ} (h : ∀ a b, f a b = g a b) :
    ∀ (l1 : List α) (l2 : List β), List.zipWith f l1 l2 = List.zipWith g l1 l2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [List.zipWith, h a b, zipWith_congr_list h as bs]

theorem fpDot_linComb_left {p : Nat} (hp : 1 ≤ p) (n : Nat) (cs vs : List Nat) (x : Nat) :
    fpDot p n (fpLinComb p n cs vs) x =
    ((List.zipWith (fun c v => c * fpDot p n v x) cs vs).foldl (· + ·) 0) % p := by
  rw [fpDot_comm, fpDot_linComb_right hp]
  congr 2
  exact zipWith_congr_list (fun c v => by rw [fpDot_comm]) cs vs

/-- `x` lies in the `𝔽_p`-linear span of `Λ ⊆ 𝔽_p^n`. -/
def InFpSpan (p n : Nat) (Λ : List Nat) (x : Nat) : Prop :=
  ∃ cs : List Nat, cs.length = Λ.length ∧ fpLinComb p n cs Λ = x

/-- `Λ ⊆ 𝔽_p^n` is `𝔽_p`-linearly independent: every element `< p ^ n` and no nontrivial
    `𝔽_p`-linear combination equals `0`. -/
def IsFpIndep (p n : Nat) (Λ : List Nat) : Prop :=
  (∀ γ ∈ Λ, γ < p ^ n) ∧
  ∀ cs : List Nat, cs.length = Λ.length → (∀ c ∈ cs, c < p) →
    fpLinComb p n cs Λ = 0 → ∀ c ∈ cs, c = 0

/-- Orthogonal complement predicate `Λ^⊥ = { v ∈ 𝔽_p^n : ∀ γ ∈ Λ, ⟨γ, v⟩ = 0 (mod p) }`. -/
def fpPerp (p n : Nat) (Λ : List Nat) (v : Nat) : Bool :=
  Λ.all (fun γ => fpDot p n γ v == 0)

/-- `V ⊆ 𝔽_p^n` is an `𝔽_p`-linear subspace (contains `0`, closed under addition and scalar mult). -/
def IsFpSubspace (p n : Nat) (V : Nat → Bool) : Prop :=
  V 0 = true ∧
  (∀ x y, x < p ^ n → y < p ^ n → V x = true → V y = true → V (fpAdd p n x y) = true) ∧
  (∀ c x, x < p ^ n → V x = true → V (fpScale p n c x) = true)

theorem fpPerp_is_subspace {p : Nat} (hp : 1 ≤ p) (n : Nat) (Λ : List Nat) :
    IsFpSubspace p n (fpPerp p n Λ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold fpPerp; rw [List.all_eq_true]; intro γ _; simp [fpDot_zero_right]
  · intro x y _ _ hx hy
    unfold fpPerp at hx hy ⊢
    rw [List.all_eq_true] at hx hy ⊢
    intro γ hγ
    have h1 := beq_iff_eq.mp (hx γ hγ); have h2 := beq_iff_eq.mp (hy γ hγ)
    simp [fpDot_add_right hp, h1, h2]
  · intro c x _ hx
    unfold fpPerp at hx ⊢
    rw [List.all_eq_true] at hx ⊢
    intro γ hγ
    have h1 := beq_iff_eq.mp (hx γ hγ)
    simp [fpDot_scale_right hp, h1]

theorem fpDot_eq_zero_of_inSpan_perp {p : Nat} (hp : 1 ≤ p) {n : Nat} {Λ : List Nat} {γ v : Nat}
    (hspan : InFpSpan p n Λ γ) (hv : fpPerp p n Λ v = true) :
    fpDot p n γ v = 0 := by
  rcases hspan with ⟨cs, hlen, rfl⟩
  rw [fpDot_linComb_left hp]
  unfold fpPerp at hv; rw [List.all_eq_true] at hv
  have h0 : ∀ (l1 l2 : List Nat), (∀ u ∈ l2, fpDot p n u v = 0) →
      (List.zipWith (fun c u => c * fpDot p n u v) l1 l2).foldl (· + ·) 0 = 0 := by
    intro l1; induction l1 with
    | nil => intro _ _; rfl
    | cons c ct ih =>
      intro l2 hl2; cases l2 with
      | nil => rfl
      | cons u ut =>
        simp only [List.zipWith_cons_cons, List.foldl_cons, Nat.zero_add]
        rw [hl2 u (List.mem_cons_self ..), Nat.mul_zero]
        exact ih ut (fun y hy => hl2 y (List.mem_cons_of_mem u hy))
  rw [h0 cs Λ (fun u hu => beq_iff_eq.mp (hv u hu)), Nat.zero_mod]

/-- **Constructive Gram–Schmidt Dual Basis Theorem (`exists_dual_basis_fp`)**:
    For EVERY prime `p ≥ 2`, EVERY `n`, and EVERY `𝔽_p`-linearly independent list `Λ ⊆ 𝔽_p^n`,
    there exists a dual basis `us : List Nat` (`us.length = Λ.length`, every `u < p ^ n`)
    satisfying the Kronecker delta relation `fpDot p n Λ[i] us[j] = if i = j then 1 else 0`! -/
theorem exists_dual_basis_fp {p n : Nat} (hp : IsPrimeNat p) :
    ∀ Λ : List Nat, IsFpIndep p n Λ →
      ∃ us : List Nat, us.length = Λ.length ∧ (∀ u ∈ us, u < p ^ n) ∧
        ∀ (i j : Nat) (hi : i < Λ.length) (hj : j < us.length),
          fpDot p n Λ[i] us[j] = if i = j then 1 else 0 := by
  have hp2 : 2 ≤ p := hp.1
  have hp1 : 1 ≤ p := by omega
  intro Λ; induction Λ with
  | nil => intro _; exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ _ hi _ => nomatch hi)⟩
  | cons γ Λ' ih =>
    intro ⟨hmem, hindep⟩
    have hγ_lt : γ < p ^ n := hmem γ (List.mem_cons_self ..)
    have hindep' : IsFpIndep p n Λ' := by
      refine ⟨fun x hx => hmem x (List.mem_cons_of_mem γ hx), ?_⟩
      intro cs hlen hlt h0
      have h := hindep (0 :: cs) (by simp [hlen]) (by intro c hc; rcases List.mem_cons.mp hc with rfl | h'; omega; exact hlt c h')
        (by simp [fpLinComb, fpScale_zero hp1, h0, fpAdd_zero hp1 (Nat.one_le_pow n p hp1)])
      intro c hc; exact h c (List.mem_cons_of_mem 0 hc)
    rcases ih hindep' with ⟨us, hus_len, hus_lt, hdelta⟩
    -- Project γ off span(Λ'): γ_rem = γ - ∑_j ⟨γ, us[j]⟩ · Λ'[j] ≠ 0!
    let αs : List Nat := us.map (fun u => fpDot p n γ u)
    have hαs_len : αs.length = Λ'.length := by simp [αs, hus_len]
    let γ_proj := fpLinComb p n αs Λ'
    let γ_rem := fpSub p n γ γ_proj
    have hγ_rem_ne : γ_rem ≠ 0 := by
      intro h0
      -- If γ - γ_proj = 0, then 1·γ + ∑_j ((p - α_j) % p) · Λ'[j] = 0, contradicting hindep!
      let neg_αs : List Nat := αs.map (fun a => (p - a) % p)
      have hneg_comb : fpLinComb p n neg_αs Λ' = fpNeg p n γ_proj := by
        dsimp only [neg_αs, γ_proj]
        have hgen : ∀ (l1 l2 : List Nat), (∀ a ∈ l1, a < p) →
            fpLinComb p n (l1.map (fun a => (p - a) % p)) l2 = fpNeg p n (fpLinComb p n l1 l2) := by
          intro l1; induction l1 with
          | nil =>
            intro l2 _; simp only [List.map_nil, fpLinComb]
            apply fpVec_ext hp1 n (Nat.one_le_pow n p hp1) (fpNeg_lt hp1 n 0)
            intro i hi; rw [fpCoord_neg hp1 hi, fpCoord_zero, Nat.sub_zero, Nat.mod_self]
          | cons a at' iha =>
            intro l2 hl1; cases l2 with
            | nil =>
              simp only [List.map_cons, fpLinComb]
              apply fpVec_ext hp1 n (Nat.one_le_pow n p hp1) (fpNeg_lt hp1 n 0)
              intro i hi; rw [fpCoord_neg hp1 hi, fpCoord_zero, Nat.sub_zero, Nat.mod_self]
            | cons v vt =>
              simp only [List.map_cons, fpLinComb]
              rw [fpNeg_add hp1, iha vt (fun x hx => hl1 x (List.mem_cons_of_mem a hx))]
              congr 1
              apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) (fpNeg_lt hp1 n _)
              intro i hi
              rw [fpCoord_scale hp1 hi, fpCoord_neg hp1 hi, fpCoord_scale hp1 hi]
              have ha : a < p := hl1 a (List.mem_cons_self ..)
              have hcv : fpCoord p v i < p := Nat.mod_lt _ (by omega)
              have hsum0 : ((a * fpCoord p v i) % p + ((p - a) % p * fpCoord p v i) % p) % p = 0 := by
                rw [← Nat.add_mod, ← Nat.add_mul, Nat.mul_mod (a + (p - a) % p), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show a + (p - a) = p by omega, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
              exact eq_sub_mod_of_add_mod_zero hp1 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hsum0
        exact hgen αs Λ' (fun a ha => by
          simp only [αs, List.mem_map] at ha; rcases ha with ⟨u, _, rfl⟩; exact fpDot_lt hp1 n γ u)
      have hcomb0 : fpLinComb p n (1 :: neg_αs) (γ :: Λ') = 0 := by
        simp only [fpLinComb, fpScale_one hp1 hγ_lt, hneg_comb]; exact h0
      have h1eq0 := hindep (1 :: neg_αs) (by simp [neg_αs, hαs_len]) (by
        intro c hc; rcases List.mem_cons.mp hc with rfl | h'
        · omega
        · simp only [neg_αs, List.mem_map] at h'; rcases h' with ⟨_, _, rfl⟩; exact Nat.mod_lt _ (by omega))
        hcomb0 1 (List.mem_cons_self ..)
      omega
    have hex_r : ∃ r : Nat, r < n ∧ fpCoord p γ_rem r ≠ 0 := by
      apply Classical.byContradiction; intro hnone
      have hall : ∀ i, i < n → fpCoord p γ_rem i = fpCoord p 0 i := by
        intro i hi; rw [fpCoord_zero]
        by_cases h0 : fpCoord p γ_rem i = 0
        · exact h0
        · exact absurd ⟨i, hi, h0⟩ hnone
      exact hγ_rem_ne (fpVec_ext hp1 n (fpSub_lt hp1 n _ _) (Nat.one_le_pow n p hp1) hall)
    rcases hex_r with ⟨r, hrn, hr_ne⟩
    -- Build w = e_r - ∑_j ⟨Λ'[j], e_r⟩ · us[j] ∈ (Λ')^⊥ with ⟨γ, w⟩ = fpCoord p γ_rem r ≠ 0!
    let βs : List Nat := Λ'.map (fun g => fpDot p n g (fpBasis p r))
    let w := fpSub p n (fpBasis p r) (fpLinComb p n βs us)
    have hdot_zip : ∀ (x : Nat) (cs vs : List Nat),
        (List.zipWith (fun c v => c * fpDot p n x v) cs vs).foldl (· + ·) 0 =
        ((List.range (min cs.length vs.length)).map (fun j => cs.getD j 0 * fpDot p n x (vs.getD j 0))).foldl (· + ·) 0 := by
      intro x cs; induction cs with
      | nil => intro vs; simp
      | cons c ct ihc =>
        intro vs; cases vs with
        | nil => simp
        | cons v vt =>
          simp only [List.zipWith_cons_cons, List.length_cons]
          have hmin_s : min (ct.length + 1) (vt.length + 1) = min ct.length vt.length + 1 := by omega
          rw [hmin_s]
          have hrg : ∀ t, List.range (t + 1) = 0 :: (List.range t).map (· + 1) := by
            intro t; induction t with
            | zero => rfl
            | succ u ihu =>
              calc List.range (u + 2) = List.range (u + 1) ++ [u + 1] := List.range_succ
                _ = (0 :: (List.range u).map (· + 1)) ++ [u + 1] := by rw [ihu]
                _ = 0 :: ((List.range u).map (· + 1) ++ [u + 1]) := rfl
                _ = 0 :: (List.range u ++ [u]).map (· + 1) := by rw [List.map_append]; rfl
                _ = 0 :: (List.range (u + 1)).map (· + 1) := by rw [← List.range_succ]
          rw [hrg, List.map_cons, List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add]
          have hsh : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
            intro l; induction l with | nil => intro _; simp | cons u ts ihu => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ihu, ihu u, Nat.add_assoc]
          rw [hsh _ (c * fpDot p n x v), hsh _ ((c :: ct).getD 0 0 * fpDot p n x ((v :: vt).getD 0 0)), List.map_map]
          simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
          congr 1; exact ihc vt
    have hfold_one : ∀ (m idx val : Nat) (F : Nat → Nat), idx < m → (∀ j < m, F j = if j = idx then val else 0) →
        ((List.range m).map F).foldl (· + ·) 0 = val := by
      intro m idx val F; induction m with
      | zero => intro hi; omega
      | succ s ihs =>
        intro hidx hF
        rw [List.range_succ, List.map_append, List.foldl_append]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
        by_cases he : s = idx
        · subst he
          have h0 : ((List.range s).map F).foldl (· + ·) 0 = 0 := by
            have hgen : ∀ k, k ≤ s → ((List.range k).map F).foldl (· + ·) 0 = 0 := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ u ihu =>
                intro hu; rw [List.range_succ, List.map_append, List.foldl_append, ihu (by omega)]
                simp [hF u (by omega), show u ≠ s by omega]
            exact hgen s (Nat.le_refl s)
          rw [h0, hF s (by omega)]; simp
        · rw [ihs (by omega) (fun j hj => hF j (by omega)), hF s (by omega)]; simp only [he, ↓reduceIte, Nat.add_zero]
    -- Show ⟨Λ'[i], w⟩ = 0 for all i < Λ'.length!
    have hw_orth : ∀ (i : Nat) (hi : i < Λ'.length), fpDot p n Λ'[i] w = 0 := by
      intro i hi
      dsimp only [w]; unfold fpSub
      rw [fpDot_add_right hp1, fpDot_neg_right hp1, fpDot_linComb_right hp1, hdot_zip]
      have hmin : min βs.length us.length = Λ'.length := by simp [βs, hus_len]
      rw [hmin]
      have hsum_eq : ((List.range Λ'.length).map (fun j => βs.getD j 0 * fpDot p n Λ'[i] (us.getD j 0))).foldl (· + ·) 0 =
          fpDot p n Λ'[i] (fpBasis p r) := by
        apply hfold_one Λ'.length i (fpDot p n Λ'[i] (fpBasis p r)) _ hi
        intro j hj
        have hβj : βs.getD j 0 = fpDot p n Λ'[j] (fpBasis p r) := by
          simp [βs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < Λ'.length)]
        have huj : us.getD j 0 = us[j]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < us.length)]
        rw [hβj, huj, hdelta i j hi (by omega)]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, show i ≠ j by omega]
      rw [hsum_eq, Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ'[i] (fpBasis p r))]
      have hlt : fpDot p n Λ'[i] (fpBasis p r) < p := fpDot_lt hp1 n Λ'[i] (fpBasis p r)
      by_cases h0 : fpDot p n Λ'[i] (fpBasis p r) = 0
      · rw [h0]; simp
      · rw [Nat.mod_eq_of_lt (by omega : p - fpDot p n Λ'[i] (fpBasis p r) < p),
            show fpDot p n Λ'[i] (fpBasis p r) + (p - fpDot p n Λ'[i] (fpBasis p r)) = p by omega, Nat.mod_self]
    -- Show ⟨γ, w⟩ = fpCoord p γ_rem r ≠ 0!
    have hw_γ : fpDot p n γ w = fpCoord p γ_rem r := by
      have hrem_dot : fpCoord p γ_rem r = fpDot p n γ_rem (fpBasis p r) := (fpDot_basis_right hp2 hrn).symm
      rw [hrem_dot]
      dsimp only [w, γ_rem, γ_proj]; unfold fpSub
      rw [fpDot_add_right hp1, fpDot_neg_right hp1, fpDot_linComb_right hp1,
          fpDot_add_left hp1, fpDot_comm p n (fpNeg p n _), fpDot_neg_right hp1, fpDot_comm p n (fpBasis p r),
          fpDot_linComb_left hp1]
      -- Both foldl sums equal ∑_{j < Λ'.length} ⟨γ, us[j]⟩ * ⟨Λ'[j], e_r⟩!
      have hzip_eq : (List.zipWith (fun c v => c * fpDot p n γ v) βs us).foldl (· + ·) 0 =
          (List.zipWith (fun c v => c * fpDot p n v (fpBasis p r)) αs Λ').foldl (· + ·) 0 := by
        rw [hdot_zip]
        have hdot_zip2 : (List.zipWith (fun c v => c * fpDot p n v (fpBasis p r)) αs Λ').foldl (· + ·) 0 =
            ((List.range (min αs.length Λ'.length)).map (fun j => αs.getD j 0 * fpDot p n (Λ'.getD j 0) (fpBasis p r))).foldl (· + ·) 0 := by
          have hgen : ∀ (l1 l2 : List Nat),
              (List.zipWith (fun c v => c * fpDot p n v (fpBasis p r)) l1 l2).foldl (· + ·) 0 =
              ((List.range (min l1.length l2.length)).map (fun j => l1.getD j 0 * fpDot p n (l2.getD j 0) (fpBasis p r))).foldl (· + ·) 0 := by
            intro l1; induction l1 with
            | nil => intro _; simp
            | cons c ct ihc =>
              intro l2; cases l2 with
              | nil => simp
              | cons v vt =>
                simp only [List.zipWith_cons_cons, List.length_cons]
                have hmin_s : min (ct.length + 1) (vt.length + 1) = min ct.length vt.length + 1 := by omega
                rw [hmin_s]
                have hrg : ∀ t, List.range (t + 1) = 0 :: (List.range t).map (· + 1) := by
                  intro t; induction t with
                  | zero => rfl
                  | succ u ihu =>
                    calc List.range (u + 2) = List.range (u + 1) ++ [u + 1] := List.range_succ
                      _ = (0 :: (List.range u).map (· + 1)) ++ [u + 1] := by rw [ihu]
                      _ = 0 :: ((List.range u).map (· + 1) ++ [u + 1]) := rfl
                      _ = 0 :: (List.range u ++ [u]).map (· + 1) := by rw [List.map_append]; rfl
                      _ = 0 :: (List.range (u + 1)).map (· + 1) := by rw [← List.range_succ]
                rw [hrg, List.map_cons, List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add]
                have hsh : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
                  intro l; induction l with | nil => intro _; simp | cons u ts ihu => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ihu, ihu u, Nat.add_assoc]
                rw [hsh _ (c * fpDot p n v (fpBasis p r)), hsh _ ((c :: ct).getD 0 0 * fpDot p n ((v :: vt).getD 0 0) (fpBasis p r)), List.map_map]
                simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
                congr 1; exact ihc vt
          exact hgen αs Λ'
        rw [hdot_zip2, show min βs.length us.length = Λ'.length by simp [βs, hus_len],
            show min αs.length Λ'.length = Λ'.length by simp [αs, hus_len]]
        congr 1; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
        simp only [βs, αs, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j < Λ'.length),
          List.getElem?_eq_getElem (by omega : j < us.length),
          List.getElem?_map, Option.map_some, Option.getD_some, Nat.mul_comm]
      rw [hzip_eq]
    -- Scale v := (fpInv p ⟨γ, w⟩) · w, and orthogonalize us' := us.map (fun u => u - ⟨γ, u⟩ · v)!
    have hγw_lt : fpDot p n γ w < p := Nat.mod_lt _ (by omega)
    have hγw_pos : 1 ≤ fpDot p n γ w := by rw [hw_γ]; omega
    let v := fpScale p n (fpInv p (fpDot p n γ w)) w
    let us' := us.map (fun u => fpSub p n u (fpScale p n (fpDot p n γ u) v))
    refine ⟨v :: us', by simp [us', hus_len], ?_, ?_⟩
    · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
      · exact fpScale_lt hp1 n _ _
      · simp only [us', List.mem_map] at hu'; rcases hu' with ⟨_, _, rfl⟩; exact fpSub_lt hp1 n _ _
    · have hv_γ : fpDot p n γ v = 1 := by
        dsimp only [v]; rw [fpDot_scale_right hp1, Nat.mul_comm]
        exact fpInv_mul_mod hp hγw_pos hγw_lt
      have hv_orth : ∀ (i : Nat) (hi : i < Λ'.length), fpDot p n Λ'[i] v = 0 := by
        intro i hi; dsimp only [v]; rw [fpDot_scale_right hp1, hw_orth i hi, Nat.mul_zero, Nat.zero_mod]
      intro i j hi hj
      cases i with
      | zero =>
        cases j with
        | zero => simpa using hv_γ
        | succ j' =>
          have hj' : j' < us.length := by simp [us'] at hj; omega
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, us', List.getElem_map]
          unfold fpSub
          rw [fpDot_add_right hp1, fpDot_neg_right hp1, fpDot_scale_right hp1, hv_γ, Nat.mul_one]
          have hlt : fpDot p n γ us[j'] < p := fpDot_lt hp1 n γ us[j']
          rw [Nat.mod_eq_of_lt hlt]
          simp only [show (0 : Nat) ≠ j' + 1 by omega, ↓reduceIte]
          by_cases h0 : fpDot p n γ us[j'] = 0
          · rw [h0]; simp
          · rw [Nat.mod_eq_of_lt (by omega : p - fpDot p n γ us[j'] < p),
                show fpDot p n γ us[j'] + (p - fpDot p n γ us[j']) = p by omega, Nat.mod_self]
      | succ i' =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, show i' + 1 ≠ 0 by omega, ↓reduceIte]
          exact hv_orth i' (by simp at hi; omega)
        | succ j' =>
          have hi' : i' < Λ'.length := by simp at hi; omega
          have hj' : j' < us.length := by simp [us'] at hj; omega
          simp only [List.getElem_cons_succ, us', List.getElem_map]
          unfold fpSub
          rw [fpDot_add_right hp1, fpDot_neg_right hp1, fpDot_scale_right hp1, hv_orth i' hi',
              Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, Nat.add_zero,
              Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ'[i'] us[j']), hdelta i' j' hi' hj']
          by_cases he : i' = j'
          · subst he; simp
          · simp [he]

/-- Evaluation tuple `φ_Λ(x) = [⟨γ_0, x⟩, ..., ⟨γ_{d-1}, x⟩]` encoded as a base-`p` `Nat < p ^ |Λ|`. -/
def fpEvalTuple (p n : Nat) (Λ : List Nat) (x : Nat) : Nat :=
  fpFromCoords p Λ.length (fun i => fpDot p n (Λ.getD i 0) x)

theorem fpEvalTuple_lt {p : Nat} (hp : 1 ≤ p) (n : Nat) (Λ : List Nat) (x : Nat) :
    fpEvalTuple p n Λ x < p ^ Λ.length := fpFromCoords_lt hp _ _

theorem fpEvalTuple_zero_iff_perp {p : Nat} (hp : 1 ≤ p) (n : Nat) (Λ : List Nat) (x : Nat) :
    fpEvalTuple p n Λ x = 0 ↔ fpPerp p n Λ x = true := by
  constructor
  · intro h0; unfold fpPerp; rw [List.all_eq_true]; intro γ hγ
    rcases List.mem_iff_getElem.mp hγ with ⟨i, hi, rfl⟩
    have hc : fpCoord p (fpEvalTuple p n Λ x) i = 0 := by rw [h0, fpCoord_zero]
    unfold fpEvalTuple at hc; rw [fpCoord_fpFromCoords hp Λ.length _ i hi] at hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        Nat.mod_eq_of_lt (fpDot_lt hp n Λ[i] x)] at hc
    exact beq_iff_eq.mpr hc
  · intro hpv; unfold fpPerp at hpv; rw [List.all_eq_true] at hpv
    apply fpVec_ext hp Λ.length (fpEvalTuple_lt hp n Λ x) (Nat.one_le_pow _ p hp)
    intro i hi; unfold fpEvalTuple; rw [fpCoord_fpFromCoords hp Λ.length _ i hi, fpCoord_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have h1 := beq_iff_eq.mp (hpv Λ[i] (List.getElem_mem hi))
    rw [h1, Nat.zero_mod]

/-- **Exact Fiber Bijection & Moment-Transfer Theorem (`fpIndep_sum_transfer`)**:
    For EVERY prime `p ≥ 2`, EVERY `𝔽_p`-linearly independent `Λ ⊆ 𝔽_p^n` (`|Λ| = d`),
    and ANY rational-valued function `Ψ : Nat → QRat`:
    1. `p ^ Λ.length * ((List.range (p ^ n)).filter (fpPerp p n Λ)).length = p ^ n`
    2. `QRat.ofNat (p ^ Λ.length) * rSum (List.range (p ^ n)) (fun x => Ψ (fpEvalTuple p n Λ x)) ≈q
        QRat.ofNat (p ^ n) * rSum (List.range (p ^ Λ.length)) Ψ`!! -/
theorem fpIndep_fiber_and_transfer {p n : Nat} (hp : IsPrimeNat p) {Λ : List Nat}
    (hind : IsFpIndep p n Λ) :
    let perpCard := ((List.range (p ^ n)).filter (fpPerp p n Λ)).length
    p ^ Λ.length * perpCard = p ^ n ∧
    ∀ Ψ : Nat → QRat,
      QRat.ofNat (p ^ Λ.length) * rSum (List.range (p ^ n)) (fun x => Ψ (fpEvalTuple p n Λ x)) ≈q
      QRat.ofNat (p ^ n) * rSum (List.range (p ^ Λ.length)) Ψ := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  rcases exists_dual_basis_fp hp Λ hind with ⟨us, hus_len, hus_lt, hdelta⟩
  -- For any u < p^d, define section s(u) = ∑_{j<d} fpCoord p u j · us[j]!
  let sec : Nat → Nat := fun u => fpLinComb p n ((List.range Λ.length).map (fun j => fpCoord p u j)) us
  have hsec_lt : ∀ u, sec u < p ^ n := fun _ => fpLinComb_lt hp1 n _ _
  have hsec_eval : ∀ u, u < p ^ Λ.length → fpEvalTuple p n Λ (sec u) = u := by
    intro u hu
    apply fpVec_ext hp1 Λ.length (fpEvalTuple_lt hp1 n Λ (sec u)) hu
    intro i hi; unfold fpEvalTuple
    rw [fpCoord_fpFromCoords hp1 Λ.length _ i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ[i] (sec u))]
    dsimp only [sec]; rw [fpDot_linComb_right hp1]
    have hzip : ∀ (m : Nat), m ≤ Λ.length →
        (List.zipWith (fun c v => c * fpDot p n Λ[i] v) ((List.range m).map (fun j => fpCoord p u j)) (us.take m)).foldl (· + ·) 0 =
        if i < m then fpCoord p u i else 0 := by
      intro m; induction m with
      | zero => intro _; simp
      | succ s ihs =>
        intro hs
        have htake : us.take (s + 1) = us.take s ++ [us[s]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega : s < us.length)]; simp
        rw [List.range_succ, List.map_append, htake]
        have hzip_app : ∀ {α β γ : Type} (f : α → β → γ) (a1 a2 : List α) (b1 b2 : List β),
            a1.length = b1.length → List.zipWith f (a1 ++ a2) (b1 ++ b2) = List.zipWith f a1 b1 ++ List.zipWith f a2 b2 := by
          intro _ _ _ f a1; induction a1 with
          | nil => intro a2 b1 b2 hlen; cases b1 with | nil => rfl | cons _ _ => simp at hlen
          | cons a as iha => intro a2 b1 b2 hlen; cases b1 with | nil => simp at hlen | cons b bs => simp [List.zipWith, iha a2 bs b2 (by simp at hlen; omega)]
        rw [hzip_app _ _ _ _ _ (by simp [List.length_take]; omega), List.foldl_append, ihs (by omega)]
        simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil]
        rw [hdelta i s hi (by omega)]
        by_cases his : i = s
        · subst his; simp
        · have hlt_iff : (i < s + 1) ↔ (i < s) := by omega
          simp [his, hlt_iff]
    have hfull := hzip Λ.length (Nat.le_refl _)
    rw [List.take_of_length_le (by omega : us.length ≤ Λ.length)] at hfull
    rw [hfull]; simp only [hi, ↓reduceIte]
    exact Nat.mod_eq_of_lt (fpCoord_lt hp1 u i)
  let perpList := (List.range (p ^ n)).filter (fpPerp p n Λ)
  let pairs := (List.range (p ^ Λ.length)).flatMap (fun u => perpList.map (fun v => (u, v)))
  let Φ : Nat × Nat → Nat := fun uv => fpAdd p n (sec uv.1) uv.2
  have hΦ_eval : ∀ u v, u < p ^ Λ.length → fpPerp p n Λ v = true → fpEvalTuple p n Λ (fpAdd p n (sec u) v) = u := by
    intro u v hu hv
    apply fpVec_ext hp1 Λ.length (fpEvalTuple_lt hp1 n Λ _) hu
    intro i hi; unfold fpEvalTuple
    rw [fpCoord_fpFromCoords hp1 Λ.length _ i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ[i] (fpAdd p n (sec u) v)), fpDot_add_right hp1]
    unfold fpPerp at hv; rw [List.all_eq_true] at hv
    rw [beq_iff_eq.mp (hv Λ[i] (List.getElem_mem hi)), Nat.add_zero, Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ[i] (sec u))]
    have h1 := congrArg (fun z => fpCoord p z i) (hsec_eval u hu)
    unfold fpEvalTuple at h1
    rw [fpCoord_fpFromCoords hp1 Λ.length _ i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ[i] (sec u))] at h1
    exact h1
  have hperm : (pairs.map Φ).Perm (List.range (p ^ n)) := by
    have hnd_perp : perpList.Nodup := nodup_filter_list _ List.nodup_range
    have hnd_map : (pairs.map Φ).Nodup := by
      have hnd_pairs : pairs.Nodup := by
        dsimp only [pairs]
        have hgen : ∀ l : List Nat, l.Nodup → (l.flatMap (fun u => perpList.map (fun v => (u, v)))).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons u us' ihu =>
            intro hnd; rw [List.nodup_cons] at hnd
            simp only [List.flatMap_cons]
            rw [List.nodup_append]
            refine ⟨nodup_map_inj_on hnd_perp (fun _ _ _ _ h => (Prod.mk.inj h).2), ihu hnd.2, ?_⟩
            intro p1 hp1' p2 hp2' heq
            subst heq
            simp only [List.mem_map] at hp1'
            simp only [List.mem_flatMap, List.mem_map] at hp2'
            rcases hp1' with ⟨v1, _, rfl⟩; rcases hp2' with ⟨u2, hu2, v2, _, he⟩
            exact hnd.1 ((Prod.mk.inj he).1 ▸ hu2)
        exact hgen _ List.nodup_range
      refine nodup_map_inj_on hnd_pairs ?_
      intro uv1 huv1 uv2 huv2 heq
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range, perpList, List.mem_filter] at huv1 huv2
      rcases huv1 with ⟨u1, hu1, v1, ⟨hv1_lt, hv1_p⟩, rfl⟩
      rcases huv2 with ⟨u2, hu2, v2, ⟨hv2_lt, hv2_p⟩, rfl⟩
      have hu_eq : u1 = u2 := by
        have := congrArg (fpEvalTuple p n Λ) heq
        dsimp only [Φ] at this; rw [hΦ_eval u1 v1 hu1 hv1_p, hΦ_eval u2 v2 hu2 hv2_p] at this; exact this
      subst hu_eq
      have hv_eq : v1 = v2 := by
        dsimp only [Φ] at heq
        have := congrArg (fun z => fpSub p n z (sec u1)) heq
        rw [fpAdd_comm hp1, fpAdd_sub_cancel hp1 hv1_lt, fpAdd_comm hp1, fpAdd_sub_cancel hp1 hv2_lt] at this
        exact this
      rw [hv_eq]
    refine (List.perm_ext_iff_of_nodup hnd_map List.nodup_range).mpr ?_
    intro x; constructor
    · intro hx; simp only [List.mem_map] at hx; rcases hx with ⟨uv, _, rfl⟩
      exact List.mem_range.mpr (fpAdd_lt hp1 n _ _)
    · intro hx; rw [List.mem_range] at hx
      let u := fpEvalTuple p n Λ x
      let v := fpSub p n x (sec u)
      have hu : u < p ^ Λ.length := fpEvalTuple_lt hp1 n Λ x
      have hv_lt : v < p ^ n := fpSub_lt hp1 n _ _
      have hv_p : fpPerp p n Λ v = true := by
        rw [← fpEvalTuple_zero_iff_perp hp1]
        apply fpVec_ext hp1 Λ.length (fpEvalTuple_lt hp1 n Λ v) (Nat.one_le_pow _ p hp1)
        intro i hi; unfold fpEvalTuple
        rw [fpCoord_fpFromCoords hp1 Λ.length _ i hi, fpCoord_zero, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, Option.getD_some, Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ[i] v)]
        dsimp only [v]; unfold fpSub
        rw [fpDot_add_right hp1, fpDot_neg_right hp1]
        have heq_dot : fpDot p n Λ[i] (sec u) = fpDot p n Λ[i] x := by
          have h1 := congrArg (fun z => fpCoord p z i) (hsec_eval u hu)
          have hL : fpCoord p (fpEvalTuple p n Λ (sec u)) i = fpDot p n Λ[i] (sec u) := by
            unfold fpEvalTuple
            rw [fpCoord_fpFromCoords hp1 Λ.length _ i hi, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hi, Option.getD_some, Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ[i] (sec u))]
          have hR : fpCoord p u i = fpDot p n Λ[i] x := by
            dsimp only [u]; unfold fpEvalTuple
            rw [fpCoord_fpFromCoords hp1 Λ.length _ i hi, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hi, Option.getD_some, Nat.mod_eq_of_lt (fpDot_lt hp1 n Λ[i] x)]
          rw [hL, hR] at h1; exact h1
        rw [heq_dot]
        have hlt : fpDot p n Λ[i] x < p := fpDot_lt hp1 n Λ[i] x
        by_cases h0 : fpDot p n Λ[i] x = 0
        · rw [h0]; simp
        · rw [Nat.mod_eq_of_lt (by omega : p - fpDot p n Λ[i] x < p),
              show fpDot p n Λ[i] x + (p - fpDot p n Λ[i] x) = p by omega, Nat.mod_self]
      rw [List.mem_map]
      refine ⟨(u, v), ?_, ?_⟩
      · simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range, perpList, List.mem_filter]
        exact ⟨u, hu, v, ⟨hv_lt, hv_p⟩, rfl⟩
      · dsimp only [Φ, v]; rw [fpAdd_comm hp1, fpSub_add_cancel hp1 hx]
  -- Card identity from `hperm.length_eq`!
  have hcard : p ^ Λ.length * perpList.length = p ^ n := by
    have hlen := hperm.length_eq
    rw [List.length_map, List.length_range] at hlen
    have hpairs_len : pairs.length = p ^ Λ.length * perpList.length := by
      dsimp only [pairs]
      have hgen : ∀ l : List Nat, (l.flatMap (fun u => perpList.map (fun v => (u, v)))).length = l.length * perpList.length := by
        intro l; induction l with
        | nil => simp
        | cons _ ts iht => simp [List.flatMap_cons, List.length_append, List.length_map, iht, Nat.succ_mul, Nat.add_comm]
      rw [hgen, List.length_range]
    omega
  refine ⟨hcard, ?_⟩
  -- Moment-transfer identity!
  intro Ψ
  have hr1 : rSum (List.range (p ^ n)) (fun x => Ψ (fpEvalTuple p n Λ x)) ≈q
      rSum (pairs.map Φ) (fun x => Ψ (fpEvalTuple p n Λ x)) :=
    rSum_perm_eqv hperm.symm _
  rw [rSum_map] at hr1
  have hr2 : rSum pairs (fun uv => Ψ (fpEvalTuple p n Λ (Φ uv))) ≈q
      QRat.ofNat perpList.length * rSum (List.range (p ^ Λ.length)) Ψ := by
    have hflat : ∀ l : List Nat, (∀ u ∈ l, u < p ^ Λ.length) →
        rSum (l.flatMap (fun u => perpList.map (fun v => (u, v)))) (fun uv => Ψ (fpEvalTuple p n Λ (Φ uv))) ≈q
        rSum l (fun u => QRat.ofNat perpList.length * Ψ u) := by
      intro l; induction l with
      | nil => intro _; exact QRat.eqv_refl _
      | cons u ts iht =>
        intro hl
        simp only [List.flatMap_cons, rSum]
        have ha := rSum_append (perpList.map (fun v => (u, v)))
          (ts.flatMap (fun u => perpList.map (fun v => (u, v))))
          (fun uv => Ψ (fpEvalTuple p n Λ (Φ uv)))
        have hhead : rSum (perpList.map (fun v => (u, v))) (fun uv => Ψ (fpEvalTuple p n Λ (Φ uv))) ≈q
            QRat.ofNat perpList.length * Ψ u := by
          rw [rSum_map]
          have hcongr : rSum perpList (fun v => Ψ (fpEvalTuple p n Λ (Φ (u, v)))) ≈q
              rSum perpList (fun _ => Ψ u) :=
            rSum_eqv_congr perpList (fun v hv => by
              dsimp only [perpList] at hv; rw [List.mem_filter] at hv
              dsimp only [Φ]; rw [hΦ_eval u v (hl u (List.mem_cons_self ..)) hv.2]; exact QRat.eqv_refl _)
          exact QRat.eqv_trans hcongr (rSum_const perpList (Ψ u))
        exact QRat.eqv_trans ha (QRat.eqv_add_congr hhead (iht (fun x hx => hl x (List.mem_cons_of_mem u hx))))
    exact QRat.eqv_trans (hflat (List.range (p ^ Λ.length)) (fun u hu => List.mem_range.mp hu))
      (rSum_mul_left (List.range (p ^ Λ.length)) (QRat.ofNat perpList.length) Ψ)
  have htot := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (p ^ Λ.length))) (QRat.eqv_trans hr1 hr2)
  have hre : QRat.ofNat (p ^ Λ.length) * (QRat.ofNat perpList.length * rSum (List.range (p ^ Λ.length)) Ψ) ≈q
      QRat.ofNat (p ^ n) * rSum (List.range (p ^ Λ.length)) Ψ := by
    let S := rSum (List.range (p ^ Λ.length)) Ψ
    unfold QRat.eqv QRat.ofNat
    change (((p ^ Λ.length : Nat) : Int) * ((perpList.length : Int) * S.num)) * ((1 * S.den : Nat) : Int) =
      (((p ^ n : Nat) : Int) * S.num) * ((1 * (1 * S.den) : Nat) : Int)
    have hc_i := congrArg (fun x : Nat => (x : Int)) hcard
    simp only [Int.natCast_mul, Int.natCast_one] at hc_i ⊢; grind
  exact QRat.eqv_trans htot hre

/-- Every finite subset `S ⊆ 𝔽_p^n` contains a maximal `𝔽_p`-linearly independent sublist `Λ ⊆ S`
    whose `𝔽_p`-span covers every `γ ∈ S`! -/
theorem exists_maximal_fpIndep_span {p n : Nat} (hp : IsPrimeNat p) (S : List Nat)
    (hS : ∀ γ ∈ S, γ < p ^ n) :
    ∃ Λ : List Nat, (∀ γ ∈ Λ, γ ∈ S) ∧ IsFpIndep p n Λ ∧ ∀ γ ∈ S, InFpSpan p n Λ γ := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  induction S with
  | nil =>
    exact ⟨[], (fun _ h => nomatch h),
      ⟨(fun _ h => nomatch h), (fun cs hlen _ _ c hc => by cases cs <;> simp at hlen hc)⟩,
      (fun _ h => nomatch h)⟩
  | cons a t iht =>
    rcases iht (fun γ hγ => hS γ (List.mem_cons_of_mem a hγ)) with ⟨Λ, hΛ_sub, hΛ_ind, hΛ_span⟩
    by_cases ha_in : InFpSpan p n Λ a
    · refine ⟨Λ, fun γ hγ => List.mem_cons_of_mem a (hΛ_sub γ hγ), hΛ_ind, ?_⟩
      intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact ha_in
      · exact hΛ_span γ hγ'
    · refine ⟨a :: Λ, ?_, ?_, ?_⟩
      · intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hγ'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hΛ_sub γ hγ')
      · refine ⟨fun γ hγ => by rcases List.mem_cons.mp hγ with rfl | hγ'; exact hS γ (List.mem_cons_self ..); exact hΛ_ind.1 γ hγ', ?_⟩
        intro cs hlen hlt h0
        cases cs with
        | nil => simp at hlen
        | cons c0 ct =>
          have hlen_t : ct.length = Λ.length := by simp at hlen; exact hlen
          by_cases hc0 : c0 = 0
          · subst hc0
            simp only [fpLinComb, fpScale_zero hp1, fpZero_add hp1 (fpLinComb_lt hp1 n ct Λ)] at h0
            have ht0 := hΛ_ind.2 ct hlen_t (fun c hc => hlt c (List.mem_cons_of_mem 0 hc)) h0
            intro c hc; rcases List.mem_cons.mp hc with rfl | h'; rfl; exact ht0 c h'
          · exfalso
            have hc0_lt : c0 < p := hlt c0 (List.mem_cons_self ..)
            let inv := fpInv p c0
            let ds := ct.map (fun c => (inv * ((p - c) % p)) % p)
            have ha_eq : fpLinComb p n ds Λ = a := by
              have ha_lt : a < p ^ n := hS a (List.mem_cons_self ..)
              apply fpVec_ext hp1 n (fpLinComb_lt hp1 n ds Λ) ha_lt
              have hsc0 : fpScale p n inv (fpLinComb p n (c0 :: ct) (a :: Λ)) = 0 := by rw [h0, fpScale_zero_right hp1]
              have hsc_split : fpAdd p n a (fpScale p n inv (fpLinComb p n ct Λ)) = 0 := by
                have h1 := hsc0; simp only [fpLinComb] at h1
                rw [fpScale_add hp1, fpScale_mul hp1] at h1
                have ha1 : fpScale p n (inv * c0) a = a := by
                  apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) ha_lt
                  intro i hi; rw [fpCoord_scale hp1 hi, Nat.mul_mod, Nat.mul_comm inv c0,
                    fpInv_mul_mod hp (by omega) hc0_lt, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (fpCoord_lt hp1 a i)]
                rwa [ha1] at h1
              have hds_eq : fpLinComb p n ds Λ = fpNeg p n (fpScale p n inv (fpLinComb p n ct Λ)) := by
                dsimp only [ds]
                have hgen : ∀ (l1 l2 : List Nat), (∀ c ∈ l1, c < p) →
                    fpLinComb p n (l1.map (fun c => (inv * ((p - c) % p)) % p)) l2 =
                    fpNeg p n (fpScale p n inv (fpLinComb p n l1 l2)) := by
                  intro l1; induction l1 with
                  | nil =>
                    intro l2 _; simp only [List.map_nil, fpLinComb]
                    apply fpVec_ext hp1 n (Nat.one_le_pow n p hp1) (fpNeg_lt hp1 n _)
                    intro i hi; rw [fpCoord_neg hp1 hi, fpCoord_scale hp1 hi, fpCoord_zero, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
                  | cons c rest ihc =>
                    intro l2 hl1; cases l2 with
                    | nil =>
                      simp only [List.map_cons, fpLinComb]
                      apply fpVec_ext hp1 n (Nat.one_le_pow n p hp1) (fpNeg_lt hp1 n _)
                      intro i hi; rw [fpCoord_neg hp1 hi, fpCoord_scale hp1 hi, fpCoord_zero, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
                    | cons v vt =>
                      simp only [List.map_cons, fpLinComb]
                      rw [fpScale_add hp1, fpNeg_add hp1, ihc vt (fun x hx => hl1 x (List.mem_cons_of_mem c hx))]
                      congr 1
                      apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) (fpNeg_lt hp1 n _)
                      intro i hi
                      rw [fpCoord_scale hp1 hi, fpCoord_neg hp1 hi, fpCoord_scale hp1 hi, fpCoord_scale hp1 hi]
                      have hc_lt : c < p := hl1 c (List.mem_cons_self ..)
                      have hsum0 : ((inv * ((c * fpCoord p v i) % p)) % p +
                          ((inv * ((p - c) % p)) % p * fpCoord p v i) % p) % p = 0 := by
                        have hL : (inv * ((c * fpCoord p v i) % p)) % p = (inv * (c * fpCoord p v i)) % p := by
                          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                        have hR : ((inv * ((p - c) % p)) % p * fpCoord p v i) % p = (inv * ((p - c) % p * fpCoord p v i)) % p := by
                          rw [Nat.mul_mod ((inv * ((p - c) % p)) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
                        rw [hL, hR, ← Nat.add_mod, ← Nat.mul_add, ← Nat.add_mul,
                            Nat.mul_mod inv, Nat.mul_mod (c + (p - c) % p), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                            show c + (p - c) = p by omega, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod]
                      exact eq_sub_mod_of_add_mod_zero hp1 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hsum0
                exact hgen ct Λ (fun c hc => hlt c (List.mem_cons_of_mem c0 hc))
              have hneg_a : fpNeg p n (fpScale p n inv (fpLinComb p n ct Λ)) = a := by
                have := congrArg (fun z => fpAdd p n z (fpNeg p n (fpScale p n inv (fpLinComb p n ct Λ)))) hsc_split
                rw [fpAdd_assoc hp1, fpAdd_neg hp1, fpAdd_zero hp1 ha_lt, fpZero_add hp1 (fpNeg_lt hp1 n _)] at this
                exact this.symm
              rw [hds_eq, hneg_a]
              intro _ _; rfl
            exact ha_in ⟨ds, by simp [ds, hlen_t], ha_eq⟩
      · intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hγ'
        · refine ⟨1 :: Λ.map (fun _ => 0), by simp, ?_⟩
          have h0 : ∀ l : List Nat, fpLinComb p n (l.map (fun _ => 0)) l = 0 := by
            intro l; induction l with | nil => rfl | cons u ts ih => simp [fpLinComb, fpScale_zero hp1, ih, fpZero_add hp1 (Nat.one_le_pow n p hp1)]
          simp only [fpLinComb, h0, fpScale_one hp1 (hS γ (List.mem_cons_self ..)), fpAdd_zero hp1 (hS γ (List.mem_cons_self ..))]
        · rcases hΛ_span γ hγ' with ⟨cs, hlen, hcomb⟩
          refine ⟨0 :: cs, by simp [hlen], ?_⟩
          have hlt_g : γ < p ^ n := hS γ (List.mem_cons_of_mem a hγ')
          simp only [fpLinComb, fpScale_zero hp1, hcomb, fpZero_add hp1 hlt_g]

/-! ### Section 4: Affine Hyperplane Isomorphism `𝔽_p^{n-1} ≃ H_t` (for All-Odd-Prime Meshulam 1995) -/

/-- `A ⊆ 𝔽_p^n` is 3-AP-free (`x + z = 2 y` in `𝔽_p^n` forces `x = y`). -/
def Is3APFreeFp (p n : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < p ^ n → y < p ^ n → z < p ^ n →
    A x = true → A y = true → A z = true →
    fpAdd p n x z = fpAdd p n y y → x = y

/-- **Affine Hyperplane 3-AP-Preserving Reduction (`hyperplane_3ap_reduction`)**:
    For any prime `p`, `n ≥ 1`, nonzero `γ_0 < p ^ n`, `t < p`, and 3-AP-free `A ⊆ 𝔽_p^n`,
    there exists a 3-AP-free subset `A' ⊆ 𝔽_p^(n-1)` whose cardinality equals
    `|(List.range (p^n)).filter (fun x => A x && (fpDot p n γ_0 x == t))|`! -/
theorem hyperplane_3ap_reduction {p n γ0 t : Nat} (hp : IsPrimeNat p) (hn : 1 ≤ n)
    (hγ0_lt : γ0 < p ^ n) (hγ0_ne : γ0 ≠ 0) (ht : t < p)
    (A : Nat → Bool) (hfree : Is3APFreeFp p n A) :
    ∃ A' : Nat → Bool, Is3APFreeFp p (n - 1) A' ∧
      ((List.range (p ^ (n - 1))).filter A').length =
      ((List.range (p ^ n)).filter (fun x => A x && (fpDot p n γ0 x == t))).length := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hp2 : 2 ≤ p := hp.1
  have hex_r : ∃ r : Nat, r < n ∧ fpCoord p γ0 r ≠ 0 := by
    apply Classical.byContradiction; intro hnone
    have hall : ∀ i, i < n → fpCoord p γ0 i = fpCoord p 0 i := by
      intro i hi; rw [fpCoord_zero]
      by_cases h0 : fpCoord p γ0 i = 0; exact h0; exact absurd ⟨i, hi, h0⟩ hnone
    exact hγ0_ne (fpVec_ext hp1 n hγ0_lt (Nat.one_le_pow n p hp1) hall)
  rcases hex_r with ⟨r, hrn, hr_ne⟩
  let c := fpCoord p γ0 r
  have hc_lt : c < p := Nat.mod_lt _ (by omega)
  have hc_pos : 1 ≤ c := by dsimp only [c]; omega
  let cinv := fpInv p c
  -- Bijection ψ : 𝔽_p^(n-1) → H_t inserts coordinate r solved uniquely from ⟨γ0, ψ(y)⟩ = t!
  let idxOf (i : Nat) : Nat := if i < r then i else i - 1
  let sumOther (y : Nat) : Nat :=
    ((List.range n).foldl (fun acc i => acc + if i = r then 0 else fpCoord p γ0 i * fpCoord p y (idxOf i)) 0) % p
  let solveCoord (y : Nat) : Nat := (cinv * (t + p - sumOther y)) % p
  let ψ (y : Nat) : Nat :=
    fpFromCoords p n (fun i => if i = r then solveCoord y else fpCoord p y (idxOf i))
  let π (x : Nat) : Nat :=
    fpFromCoords p (n - 1) (fun j => fpCoord p x (if j < r then j else j + 1))
  have hψ_lt : ∀ y, ψ y < p ^ n := fun _ => fpFromCoords_lt hp1 n _
  have hπ_lt : ∀ x, π x < p ^ (n - 1) := fun _ => fpFromCoords_lt hp1 (n - 1) _
  have hπψ : ∀ y, y < p ^ (n - 1) → π (ψ y) = y := by
    intro y hy
    apply fpVec_ext hp1 (n - 1) (hπ_lt _) hy
    intro j hj; dsimp only [π, ψ]
    rw [fpCoord_fpFromCoords hp1 (n - 1) _ j hj,
        fpCoord_fpFromCoords hp1 n _ (if j < r then j else j + 1) (by split <;> omega)]
    by_cases hjr : j < r
    · simp only [hjr, ↓reduceIte, show j ≠ r by omega, idxOf, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    · simp only [hjr, ↓reduceIte, show j + 1 ≠ r by omega, idxOf, show ¬(j + 1 < r) by omega, Nat.add_sub_cancel, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hψ_dot : ∀ y, fpDot p n γ0 (ψ y) = t := by
    intro y; unfold fpDot
    have hsplit : ((List.range n).foldl (fun acc i => acc + fpCoord p γ0 i * fpCoord p (ψ y) i) 0) % p =
        ((List.range n).foldl (fun acc i => acc + if i = r then 0 else fpCoord p γ0 i * fpCoord p y (idxOf i)) 0 +
         c * solveCoord y) % p := by
      have hgen : ∀ m, m ≤ n →
          ((List.range m).foldl (fun acc i => acc + fpCoord p γ0 i * fpCoord p (ψ y) i) 0) % p =
          ((List.range m).foldl (fun acc i => acc + if i = r then 0 else fpCoord p γ0 i * fpCoord p y (idxOf i)) 0 +
           if r < m then c * solveCoord y else 0) % p := by
        intro m; induction m with
        | zero => intro _; simp
        | succ s ihs =>
          intro hs
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [Nat.add_mod, ihs (by omega), ← Nat.add_mod]
          rw [fpCoord_fpFromCoords hp1 n _ s (by omega)]
          by_cases hsr : s = r
          · subst hsr
            simp only [↓reduceIte, Nat.add_zero, show ¬(s < s) by omega, show s < s + 1 by omega]
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          · have hlt_iff : (r < s + 1) ↔ (r < s) := by omega
            simp only [hsr, ↓reduceIte, hlt_iff]
            rw [Nat.add_mod _ (fpCoord p γ0 s * _), Nat.mul_mod (fpCoord p γ0 s), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            congr 1; omega
      have hfin := hgen n (Nat.le_refl n)
      simp only [hrn, ↓reduceIte] at hfin
      exact hfin
    have h1 : (c * solveCoord y) % p = (t + p - sumOther y) % p := by
      dsimp only [solveCoord, cinv]
      rw [Nat.mul_mod c, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (c * fpInv p c),
          fpInv_mul_mod hp hc_pos hc_lt, Nat.one_mul, Nat.mod_mod]
    rw [hsplit, Nat.add_mod, h1]
    change (sumOther y + (t + p - sumOther y) % p) % p = t
    have hso_lt : sumOther y < p := Nat.mod_lt _ (by omega)
    calc (sumOther y + (t + p - sumOther y) % p) % p
        = (sumOther y % p + (t + p - sumOther y) % p % p) % p := Nat.add_mod _ _ p
      _ = (sumOther y % p + (t + p - sumOther y) % p) % p := by rw [Nat.mod_mod (t + p - sumOther y) p]
      _ = (sumOther y + (t + p - sumOther y)) % p := (Nat.add_mod _ _ p).symm
      _ = (t + p) % p := by congr 1; omega
      _ = t % p := Nat.add_mod_right t p
      _ = t := Nat.mod_eq_of_lt ht
  have hψπ : ∀ x, x < p ^ n → fpDot p n γ0 x = t → ψ (π x) = x := by
    intro x hx hdot
    apply fpVec_ext hp1 n (hψ_lt _) hx
    intro i hi
    have hother : ∀ j, j < n → j ≠ r → fpCoord p (ψ (π x)) j = fpCoord p x j := by
      intro j hj hjr; dsimp only [ψ, π]
      rw [fpCoord_fpFromCoords hp1 n _ j hj]
      simp only [hjr, ↓reduceIte]
      rw [fpCoord_fpFromCoords hp1 (n - 1) _ (idxOf j) (by dsimp only [idxOf]; split <;> omega)]
      dsimp only [idxOf]
      by_cases hlt : j < r
      · simp only [hlt, ↓reduceIte, Nat.mod_mod]; exact Nat.mod_eq_of_lt (fpCoord_lt hp1 x j)
      · simp only [hlt, ↓reduceIte, show ¬(j - 1 < r) by omega, show j - 1 + 1 = j by omega, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (fpCoord_lt hp1 x j)
    by_cases hir : i = r
    · rw [hir]
      have hdot1 := hψ_dot (π x)
      have hdiff0 : fpDot p n γ0 (fpSub p n (ψ (π x)) x) = 0 := by
        unfold fpSub; rw [fpDot_add_right hp1, fpDot_neg_right hp1, hdot1, hdot]
        by_cases ht0 : t = 0
        · rw [ht0]; simp
        · rw [Nat.mod_eq_of_lt (by omega : p - t < p), show t + (p - t) = p by omega, Nat.mod_self]
      have honly_r : fpDot p n γ0 (fpSub p n (ψ (π x)) x) = (c * fpCoord p (fpSub p n (ψ (π x)) x) r) % p := by
        unfold fpDot
        have hgen : ∀ m, m ≤ n →
            ((List.range m).foldl (fun acc j => acc + fpCoord p γ0 j * fpCoord p (fpSub p n (ψ (π x)) x) j) 0) % p =
            (if r < m then c * fpCoord p (fpSub p n (ψ (π x)) x) r else 0) % p := by
          intro m; induction m with
          | zero => intro _; simp
          | succ s ihs =>
            intro hs; rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
            rw [Nat.add_mod, ihs (by omega), ← Nat.add_mod]
            by_cases hsr : s = r
            · rw [hsr]; simp [show ¬(r < r) by omega, show r < r + 1 by omega, c]
            · have h0 : fpCoord p (fpSub p n (ψ (π x)) x) s = 0 := by
                unfold fpSub; rw [fpCoord_add hp1 (by omega), fpCoord_neg hp1 (by omega), hother s (by omega) hsr]
                have hcs : fpCoord p x s < p := fpCoord_lt hp1 x s
                by_cases h0' : fpCoord p x s = 0
                · rw [h0']; simp
                · rw [Nat.mod_eq_of_lt (by omega : p - fpCoord p x s < p),
                      show fpCoord p x s + (p - fpCoord p x s) = p by omega, Nat.mod_self]
              have hlt_iff : (r < s + 1) ↔ (r < s) := by omega
              simp only [h0, Nat.mul_zero, Nat.add_zero, hlt_iff]
        have hfin := hgen n (Nat.le_refl n)
        simp only [hrn, ↓reduceIte] at hfin
        exact hfin
      rw [honly_r] at hdiff0
      have hcoord0 : fpCoord p (fpSub p n (ψ (π x)) x) r = 0 := by
        have h1 : (cinv * (c * fpCoord p (fpSub p n (ψ (π x)) x) r)) % p = 0 := by
          rw [Nat.mul_mod, hdiff0, Nat.mul_zero, Nat.zero_mod]
        rw [← Nat.mul_assoc, Nat.mul_mod (cinv * c), Nat.mul_comm cinv c, fpInv_mul_mod hp hc_pos hc_lt,
            Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (fpCoord_lt hp1 _ r)] at h1
        exact h1
      unfold fpSub at hcoord0; rw [fpCoord_add hp1 hrn, fpCoord_neg hp1 hrn] at hcoord0
      have h1 : fpCoord p (ψ (π x)) r < p := fpCoord_lt hp1 _ r
      have h2 : fpCoord p x r < p := fpCoord_lt hp1 x r
      have heq := eq_sub_mod_of_add_mod_zero hp1 (Nat.mod_lt _ (by omega)) h1 (by rw [Nat.add_comm]; exact hcoord0)
      by_cases h20 : fpCoord p x r = 0
      · rw [h20, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega : p - fpCoord p x r < p),
            show p - (p - fpCoord p x r) = fpCoord p x r by omega, Nat.mod_eq_of_lt h2] at heq
        exact heq
    · exact hother i hi hir
  have hψ_3ap : ∀ y1 y2 y3, y1 < p ^ (n - 1) → y2 < p ^ (n - 1) → y3 < p ^ (n - 1) →
      fpAdd p (n - 1) y1 y3 = fpAdd p (n - 1) y2 y2 →
      fpAdd p n (ψ y1) (ψ y3) = fpAdd p n (ψ y2) (ψ y2) := by
    intro y1 y2 y3 hy1 hy2 hy3 hap
    have hdot_eq : fpDot p n γ0 (fpAdd p n (ψ y1) (ψ y3)) = fpDot p n γ0 (fpAdd p n (ψ y2) (ψ y2)) := by
      rw [fpDot_add_right hp1, fpDot_add_right hp1, hψ_dot, hψ_dot, hψ_dot]
    have hother : ∀ i, i < n → i ≠ r →
        fpCoord p (fpAdd p n (ψ y1) (ψ y3)) i = fpCoord p (fpAdd p n (ψ y2) (ψ y2)) i := by
      intro i hi hir
      rw [fpCoord_add hp1 hi, fpCoord_add hp1 hi]
      dsimp only [ψ]
      rw [fpCoord_fpFromCoords hp1 n _ i hi, fpCoord_fpFromCoords hp1 n _ i hi, fpCoord_fpFromCoords hp1 n _ i hi]
      simp only [hir, ↓reduceIte]
      have hidx : idxOf i < n - 1 := by dsimp only [idxOf]; split <;> omega
      have h := congrArg (fun z => fpCoord p z (idxOf i)) hap
      rw [fpCoord_add hp1 hidx, fpCoord_add hp1 hidx] at h
      rw [Nat.mod_eq_of_lt (fpCoord_lt hp1 y1 (idxOf i)), Nat.mod_eq_of_lt (fpCoord_lt hp1 y3 (idxOf i)),
          Nat.mod_eq_of_lt (fpCoord_lt hp1 y2 (idxOf i))]; exact h
    apply fpVec_ext hp1 n (fpAdd_lt hp1 n _ _) (fpAdd_lt hp1 n _ _)
    intro i hi
    by_cases hir : i = r
    · rw [hir]
      have hdiff0 : fpDot p n γ0 (fpSub p n (fpAdd p n (ψ y1) (ψ y3)) (fpAdd p n (ψ y2) (ψ y2))) = 0 := by
        unfold fpSub; rw [fpDot_add_right hp1, fpDot_neg_right hp1, hdot_eq]
        have hlt : fpDot p n γ0 (fpAdd p n (ψ y2) (ψ y2)) < p := fpDot_lt hp1 n γ0 _
        by_cases h0 : fpDot p n γ0 (fpAdd p n (ψ y2) (ψ y2)) = 0
        · rw [h0]; simp
        · rw [Nat.mod_eq_of_lt (by omega : p - fpDot p n γ0 (fpAdd p n (ψ y2) (ψ y2)) < p),
              show fpDot p n γ0 (fpAdd p n (ψ y2) (ψ y2)) + (p - fpDot p n γ0 (fpAdd p n (ψ y2) (ψ y2))) = p by omega, Nat.mod_self]
      let U := fpAdd p n (ψ y1) (ψ y3); let V := fpAdd p n (ψ y2) (ψ y2)
      have honly_r : fpDot p n γ0 (fpSub p n U V) = (c * fpCoord p (fpSub p n U V) r) % p := by
        unfold fpDot
        have hgen : ∀ m, m ≤ n →
            ((List.range m).foldl (fun acc j => acc + fpCoord p γ0 j * fpCoord p (fpSub p n U V) j) 0) % p =
            (if r < m then c * fpCoord p (fpSub p n U V) r else 0) % p := by
          intro m; induction m with
          | zero => intro _; simp
          | succ s ihs =>
            intro hs; rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
            rw [Nat.add_mod, ihs (by omega), ← Nat.add_mod]
            by_cases hsr : s = r
            · rw [hsr]; simp [show ¬(r < r) by omega, show r < r + 1 by omega, c]
            · have h0 : fpCoord p (fpSub p n U V) s = 0 := by
                unfold fpSub; rw [fpCoord_add hp1 (by omega), fpCoord_neg hp1 (by omega), hother s (by omega) hsr]
                have hcs : fpCoord p V s < p := fpCoord_lt hp1 V s
                by_cases h0' : fpCoord p V s = 0
                · rw [h0']; simp
                · rw [Nat.mod_eq_of_lt (by omega : p - fpCoord p V s < p),
                      show fpCoord p V s + (p - fpCoord p V s) = p by omega, Nat.mod_self]
              have hlt_iff : (r < s + 1) ↔ (r < s) := by omega
              simp only [h0, Nat.mul_zero, Nat.add_zero, hlt_iff]
        have hfin := hgen n (Nat.le_refl n)
        simp only [hrn, ↓reduceIte] at hfin
        exact hfin
      rw [honly_r] at hdiff0
      have hcoord0 : fpCoord p (fpSub p n U V) r = 0 := by
        have h1 : (cinv * (c * fpCoord p (fpSub p n U V) r)) % p = 0 := by
          rw [Nat.mul_mod, hdiff0, Nat.mul_zero, Nat.zero_mod]
        rw [← Nat.mul_assoc, Nat.mul_mod (cinv * c), Nat.mul_comm cinv c, fpInv_mul_mod hp hc_pos hc_lt,
            Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (fpCoord_lt hp1 _ r)] at h1
        exact h1
      unfold fpSub at hcoord0; rw [fpCoord_add hp1 hrn, fpCoord_neg hp1 hrn] at hcoord0
      have h1 : fpCoord p U r < p := fpCoord_lt hp1 U r
      have h2 : fpCoord p V r < p := fpCoord_lt hp1 V r
      have heq := eq_sub_mod_of_add_mod_zero hp1 (Nat.mod_lt _ (by omega)) h1 (by rw [Nat.add_comm]; exact hcoord0)
      by_cases h20 : fpCoord p V r = 0
      · rw [h20, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self] at heq
        exact Eq.trans heq h20.symm
      · rw [Nat.mod_eq_of_lt (by omega : p - fpCoord p V r < p),
            show p - (p - fpCoord p V r) = fpCoord p V r by omega, Nat.mod_eq_of_lt h2] at heq
        exact heq
    · exact hother i hi hir
  let A' : Nat → Bool := fun y => A (ψ y)
  refine ⟨A', ?_, ?_⟩
  · intro y1 y2 y3 hy1 hy2 hy3 hA1 hA2 hA3 hap
    have heq := hfree (ψ y1) (ψ y2) (ψ y3) (hψ_lt y1) (hψ_lt y2) (hψ_lt y3) hA1 hA2 hA3 (hψ_3ap y1 y2 y3 hy1 hy2 hy3 hap)
    have := congrArg π heq; rwa [hπψ y1 hy1, hπψ y2 hy2] at this
  · let l1 := ((List.range (p ^ (n - 1))).filter A').map ψ
    let l2 := (List.range (p ^ n)).filter (fun x => A x && (fpDot p n γ0 x == t))
    have hnd1 : l1.Nodup := by
      dsimp only [l1]
      refine nodup_map_inj_on (nodup_filter_list _ List.nodup_range) ?_
      intro y1 hy1 y2 hy2 heq
      rw [List.mem_filter, List.mem_range] at hy1 hy2
      have := congrArg π heq; rwa [hπψ y1 hy1.1, hπψ y2 hy2.1] at this
    have hnd2 : l2.Nodup := nodup_filter_list _ List.nodup_range
    have hperm : l1.Perm l2 := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
      constructor
      · intro hx; simp only [l1, List.mem_map, List.mem_filter, List.mem_range] at hx
        rcases hx with ⟨y, ⟨_, hAy⟩, rfl⟩
        simp only [l2, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
        exact ⟨hψ_lt y, hAy, hψ_dot y⟩
      · intro hx; simp only [l2, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hx
        rcases hx with ⟨hx_lt, hAx, hdot⟩
        simp only [l1, List.mem_map, List.mem_filter, List.mem_range]
        refine ⟨π x, ⟨hπ_lt x, ?_⟩, hψπ x hx_lt hdot⟩
        dsimp only [A']; rwa [hψπ x hx_lt hdot]
    have hlen := hperm.length_eq
    dsimp only [l1] at hlen; rw [List.length_map] at hlen; exact hlen

/-! ### Section 5: Unified All-Prime `p ≥ 2` Rational Roots of Unity & `𝔽_p^n` Fourier Engine -/

/-- Unified `p`-th rational root of unity for EVERY prime `p ≥ 2` and precision `E ≥ 1`! -/
structure FpRoot (p E : Nat) where
  ω : GaussRat
  unit : ω.normSq ≈q QRat.one
  pow_p_close : QRat.ofNat (E * E) * (ω.pow p - GaussRat.one).normSq ≤ QRat.one
  orth_sum_close : ∀ a : Nat, 1 ≤ a → a < p →
    QRat.ofNat (E * E) * (gSum (List.range p) (fun j => χ ω p (a * j))).normSq ≤ QRat.one

/-- Existence of `FpRoot p E` for EVERY prime `p ≥ 2` and EVERY `E ≥ 1` (`ω = -1` at `p = 2`,
    `exists_ratRootOfUnity` + `orthog_sum_offdiag_bound` at all odd primes `p ≥ 3`)! -/
theorem exists_fpRoot (p : Nat) (hp : IsPrimeNat p) (E : Nat) (hE : 1 ≤ E) : Nonempty (FpRoot p E) := by
  by_cases hp2 : p = 2
  · subst hp2
    let ω2 : GaussRat := ⟨QRat.ofInt (-1), QRat.zero⟩
    refine ⟨⟨ω2, by decide, ?_, ?_⟩⟩
    · have h0 : (ω2.pow 2 - GaussRat.one).normSq ≈q QRat.zero := by decide
      have h1 : QRat.ofNat (E * E) * (ω2.pow 2 - GaussRat.one).normSq ≈q QRat.zero := by
        have hm := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) h0
        exact QRat.eqv_trans hm (by unfold QRat.eqv QRat.ofNat QRat.zero; change (((E * E : Nat) : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
      exact QRat.le_of_eqv_left h1 (by decide)
    · intro a ha1 ha2
      have ha : a = 1 := by omega
      subst ha
      have h0 : (gSum (List.range 2) (fun j => χ ω2 2 (1 * j))).normSq ≈q QRat.zero := by decide
      have h1 : QRat.ofNat (E * E) * (gSum (List.range 2) (fun j => χ ω2 2 (1 * j))).normSq ≈q QRat.zero := by
        have hm := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) h0
        exact QRat.eqv_trans hm (by unfold QRat.eqv QRat.ofNat QRat.zero; change (((E * E : Nat) : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
      exact QRat.le_of_eqv_left h1 (by decide)
  · have hp3 : 3 ≤ p := by have := hp.1; omega
    let C := 256 * p * p * p * p * p * p * 5 ^ p
    have hC1 : 1 ≤ C := by
      have h5p : 1 ≤ 5 ^ p := Nat.one_le_pow p 5 (by omega)
      have hp6 : 1 ≤ p * p * p * p * p * p := by
        have := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < p)
        have := Nat.mul_pos this this; have := Nat.mul_pos this (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < p)); grind
      dsimp only [C]; have := Nat.mul_pos hp6 h5p; grind
    let E' := C * E
    have hE'1 : 1 ≤ E' := Nat.mul_pos hC1 hE
    rcases exists_ratRootOfUnity p hp3 E' hE'1 with ⟨R⟩
    refine ⟨⟨R.ω, R.unit, ?_, ?_⟩⟩
    · have hEE' : QRat.ofNat (E * E) ≤ QRat.ofNat (E' * E') := by
        change ((E * E : Nat) : Int) * 1 ≤ ((E' * E' : Nat) : Int) * 1
        have hle : E ≤ E' := Nat.le_mul_of_pos_left E hC1
        have := Nat.mul_le_mul hle hle; omega
      exact QRat.le_trans
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hEE') (QRat.mul_comm_eqv _ _)))
        R.pow_P_close
    · intro a ha1 hap
      have horth := orthog_sum_offdiag_bound hp3 hE'1 R (x := a) (y := 0) hap (by omega) (by omega)
      have hrew : gSum (List.range p) (fun j => χ R.ω p (j * a) * (χ R.ω p (j * 0)).conj) ≈g
          gSum (List.range p) (fun j => χ R.ω p (a * j)) := by
        apply gSum_eqv_congr; intro j _
        have h0 : χ R.ω p (j * 0) = GaussRat.one := by rw [Nat.mul_zero]; unfold χ; simp [GaussRat.pow]
        have hc1 : GaussRat.one.conj = GaussRat.one := rfl
        rw [h0, hc1, Nat.mul_comm j a]; exact GaussRat.mul_one_eqv _
      have horth' := QRat.le_of_eqv_left
        (QRat.eqv_symm (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E' * E'))) (GaussRat.normSq_eqv_congr hrew))) horth
      let W := (gSum (List.range p) (fun j => χ R.ω p (a * j))).normSq
      change (((E' * E' : Nat) : Int) * W.num) * 1 ≤ (C : Int) * ((1 * W.den : Nat) : Int) at horth'
      change (((E * E : Nat) : Int) * W.num) * 1 ≤ 1 * ((1 * W.den : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one] at horth' ⊢
      have hC_pos : (0 : Int) < (C : Int) := by omega
      have hC_le_C2 : (C : Int) ≤ (C : Int) * (C : Int) := by
        have := Nat.le_mul_of_pos_right C hC1; exact_mod_cast this
      have hW_nn : (0 : Int) ≤ W.num := by
        have := GaussRat.normSq_nonneg (gSum (List.range p) (fun j => χ R.ω p (a * j)))
        unfold QRat.zero QRat.ofInt at this; change (0 : Int) * (W.den : Int) ≤ W.num * 1 at this; omega
      have hC2E2 : (E' : Int) * (E' : Int) = ((C : Int) * (C : Int)) * ((E : Int) * (E : Int)) := by
        dsimp only [E']; simp only [Int.natCast_mul]; grind
      rw [hC2E2] at horth'
      have h1 : (C : Int) * (((E : Int) * (E : Int)) * W.num * 1) ≤ (C : Int) * (1 * (1 * (W.den : Int))) := by
        have hstep : (C : Int) * (((E : Int) * (E : Int)) * W.num) ≤ ((C : Int) * (C : Int)) * (((E : Int) * (E : Int)) * W.num) :=
          Int.mul_le_mul_of_nonneg_right hC_le_C2 (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hW_nn)
        grind
      exact Int.le_of_mul_le_mul_left h1 hC_pos

/-- Character `χ_γ(x) = ω^{⟨γ, x⟩ mod p}` on `𝔽_p^n`. -/
def fpChi (ω : GaussRat) (p n γ x : Nat) : GaussRat :=
  χ ω p (fpDot p n γ x)

/-- Discrete Fourier Transform on `𝔽_p^n`: `f̂(γ) = ∑_{x < p^n} f(x) χ_γ(x)`. -/
def fpDft (ω : GaussRat) (p n : Nat) (f : Nat → GaussRat) (γ : Nat) : GaussRat :=
  gSum (List.range (p ^ n)) (fun x => f x * fpChi ω p n γ x)

/-- Additive convolution on `𝔽_p^n`: `(f * g)(x) = ∑_{y < p^n} f(y) g(x - y)`. -/
def fpConv (p n : Nat) (f g : Nat → GaussRat) (x : Nat) : GaussRat :=
  gSum (List.range (p ^ n)) (fun y => f y * g (fpSub p n x y))

/-- Exact `fpChi` unit norm. -/
theorem fpChi_normSq {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) (p n γ x : Nat) :
    (fpChi ω p n γ x).normSq ≈q QRat.one := χ_normSq hunit p (fpDot p n γ x)

/-- Approximate homomorphism of `fpChi` in the second argument:
    `|χ_γ(x + y) - χ_γ(x) χ_γ(y)|² ≤ |ω^p - 1|²`. -/
theorem fpChi_add_approx {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) {p : Nat} (hp : 1 ≤ p) (n γ x y : Nat) :
    (fpChi ω p n γ (fpAdd p n x y) - fpChi ω p n γ x * fpChi ω p n γ y).normSq ≤
      (ω.pow p - GaussRat.one).normSq := by
  unfold fpChi
  rw [fpDot_add_right hp]
  have hmod : χ ω p ((fpDot p n γ x + fpDot p n γ y) % p) = χ ω p (fpDot p n γ x + fpDot p n γ y) := by
    unfold χ; rw [Nat.mod_mod]
  rw [hmod]
  exact χ_add_approx hunit p hp (fpDot p n γ x) (fpDot p n γ y)

/-- Approximate homomorphism of `fpChi` in the first argument:
    `|χ_{γ1 + γ2}(x) - χ_{γ1}(x) χ_{γ2}(x)|² ≤ |ω^p - 1|²`. -/
theorem fpChi_add_left_approx {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) {p : Nat} (hp : 1 ≤ p) (n γ1 γ2 x : Nat) :
    (fpChi ω p n (fpAdd p n γ1 γ2) x - fpChi ω p n γ1 x * fpChi ω p n γ2 x).normSq ≤
      (ω.pow p - GaussRat.one).normSq := by
  unfold fpChi; rw [fpDot_comm p n (fpAdd p n γ1 γ2), fpDot_comm p n γ1, fpDot_comm p n γ2]
  exact fpChi_add_approx hunit hp n x γ1 γ2

/-- Approximate conjugation of `fpChi`:
    `|(χ_γ(x)).conj - χ_γ(-x)|² ≤ |ω^p - 1|²`. -/
theorem fpChi_conj_approx {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) {p : Nat} (hp : 1 ≤ p) (n γ x : Nat) :
    ((fpChi ω p n γ x).conj - fpChi ω p n γ (fpNeg p n x)).normSq ≤
      (ω.pow p - GaussRat.one).normSq := by
  unfold fpChi; rw [fpDot_neg_right hp]
  have h1 := χ_conj_approx hunit p hp (fpDot p n γ x)
  have hlt : fpDot p n γ x < p := fpDot_lt hp n γ x
  rw [Nat.mod_eq_of_lt hlt] at h1
  have hsymm : ∀ a b : GaussRat, (a - b).normSq ≈q (b - a).normSq := by
    intro a b
    have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := by
      intro u v; unfold QRat.eqv
      change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) * (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
        ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) * (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_add_congr (hsq a.re b.re) (hsq a.im b.im)
  exact QRat.le_of_eqv_left (hsymm _ _) h1

/-- Singleton `[x]` is `𝔽_p`-linearly independent whenever `x ≠ 0` and `x < p ^ n`! -/
theorem isFpIndep_singleton {p n x : Nat} (hp : IsPrimeNat p) (hx : x < p ^ n) (hne : x ≠ 0) :
    IsFpIndep p n [x] := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  refine ⟨fun γ hγ => by simp at hγ; rwa [hγ], ?_⟩
  intro cs hlen hlt h0 c hc
  cases cs with
  | nil => simp at hlen
  | cons c0 ct =>
    cases ct with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      have hc_lt : c < p := hlt c (List.mem_cons_self ..)
      simp only [fpLinComb, fpAdd_zero hp1 (fpScale_lt hp1 n c x)] at h0
      by_cases hc0 : c = 0
      · exact hc0
      · exfalso
        have h1 : fpScale p n (fpInv p c) (fpScale p n c x) = 0 := by rw [h0, fpScale_zero_right hp1]
        rw [fpScale_mul hp1] at h1
        have hx0 : x = 0 := by
          apply fpVec_ext hp1 n hx (Nat.one_le_pow n p hp1)
          intro i hi; have := congrArg (fun z => fpCoord p z i) h1
          rw [fpCoord_scale hp1 hi, fpCoord_zero, Nat.mul_mod, Nat.mul_comm (fpInv p c) c,
              fpInv_mul_mod hp (by omega) hc_lt, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (fpCoord_lt hp1 x i)] at this
          rw [fpCoord_zero]; exact this
        exact hne hx0

/-- **Exact Character Orthogonality on `𝔽_p^n` (`fpChi_orthog_ne`)**:
    For EVERY prime `p ≥ 2`, `E ≥ 1`, `R : FpRoot p E`, and nonzero `x < p ^ n`:
    `E^2 * |∑_{γ < p^n} fpChi R.ω p n γ x|² ≤ p ^ (2 * n)`! -/
theorem fpChi_orthog_ne {p n E x : Nat} (hp : IsPrimeNat p) (R : FpRoot p E)
    (hx : x < p ^ n) (hne : x ≠ 0) :
    QRat.ofNat (E * E) * (gSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x)).normSq ≤
      QRat.ofNat (p ^ (2 * n)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hind := isFpIndep_singleton hp hx hne
  have htrans := (fpIndep_fiber_and_transfer hp hind).2
  have heval : ∀ γ, fpEvalTuple p n [x] γ = fpDot p n γ x := by
    intro γ; unfold fpEvalTuple
    simp only [List.length_cons, List.length_nil, fpFromCoords, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, Nat.mul_zero, Nat.add_zero]
    rw [fpDot_comm, Nat.mod_eq_of_lt (fpDot_lt hp1 n γ x)]
  have hlen1 : [x].length = 1 := rfl
  have hre := htrans (fun t => (χ R.ω p t).re)
  have him := htrans (fun t => (χ R.ω p t).im)
  rw [hlen1, Nat.pow_one] at hre him
  have hre_g : QRat.ofNat p * (gSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x)).re ≈q
      QRat.ofNat (p ^ n) * (gSum (List.range p) (fun t => χ R.ω p t)).re := by
    have s1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat p))
      (QRat.eqv_trans (gSum_re_eqv (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x))
        (rSum_eqv_congr (List.range (p ^ n)) fun γ _ => by
          change (fpChi R.ω p n γ x).re ≈q (χ R.ω p (fpEvalTuple p n [x] γ)).re
          unfold fpChi; rw [heval γ]; exact QRat.eqv_refl _))
    exact QRat.eqv_trans s1 (QRat.eqv_trans hre
      (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (p ^ n))) (QRat.eqv_symm (gSum_re_eqv (List.range p) _))))
  have him_g : QRat.ofNat p * (gSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x)).im ≈q
      QRat.ofNat (p ^ n) * (gSum (List.range p) (fun t => χ R.ω p t)).im := by
    have hgen : ∀ l (f : Nat → GaussRat), (gSum l f).im ≈q rSum l (fun z => (f z).im) := by
      intro l f; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
    have s1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat p))
      (QRat.eqv_trans (hgen (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x))
        (rSum_eqv_congr (List.range (p ^ n)) fun γ _ => by
          change (fpChi R.ω p n γ x).im ≈q (χ R.ω p (fpEvalTuple p n [x] γ)).im
          unfold fpChi; rw [heval γ]; exact QRat.eqv_refl _))
    exact QRat.eqv_trans s1 (QRat.eqv_trans him
      (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (p ^ n))) (QRat.eqv_symm (hgen (List.range p) _))))
  -- Therefore p^2 * |S_n|^2 = (p^n)^2 * |S_p|^2!
  let Sn := gSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x)
  let Sp := gSum (List.range p) (fun t => χ R.ω p t)
  have hns_eq : QRat.ofNat (p * p) * Sn.normSq ≈q QRat.ofNat (p ^ (2 * n)) * Sp.normSq := by
    have hmul : (⟨QRat.ofNat p, QRat.zero⟩ * Sn : GaussRat) ≈g (⟨QRat.ofNat (p ^ n), QRat.zero⟩ * Sp : GaussRat) := by
      have hq : ∀ (m : Nat) (z : GaussRat), (⟨QRat.ofNat m, QRat.zero⟩ * z : GaussRat) ≈g ⟨QRat.ofNat m * z.re, QRat.ofNat m * z.im⟩ := by
        intro m z; constructor
        · unfold QRat.eqv QRat.ofNat QRat.zero
          change (((m : Int) * z.re.num) * ((1 * z.im.den : Nat) : Int) - (0 * z.im.num) * ((1 * z.re.den : Nat) : Int)) * ((1 * z.re.den : Nat) : Int) =
            ((m : Int) * z.re.num) * (((1 * z.re.den) * (1 * z.im.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · unfold QRat.eqv QRat.ofNat QRat.zero
          change (((m : Int) * z.im.num) * ((1 * z.re.den : Nat) : Int) + (0 * z.re.num) * ((1 * z.im.den : Nat) : Int)) * ((1 * z.im.den : Nat) : Int) =
            ((m : Int) * z.im.num) * (((1 * z.im.den) * (1 * z.re.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact GaussRat.eqv_trans (hq p Sn) (GaussRat.eqv_trans ⟨hre_g, him_g⟩ (GaussRat.eqv_symm (hq (p ^ n) Sp)))
    have hns := GaussRat.normSq_eqv_congr hmul
    have hL : (⟨QRat.ofNat p, QRat.zero⟩ * Sn : GaussRat).normSq ≈q QRat.ofNat (p * p) * Sn.normSq := by
      have h1 := normSq_mul ⟨QRat.ofNat p, QRat.zero⟩ Sn
      have h2 : (⟨QRat.ofNat p, QRat.zero⟩ : GaussRat).normSq ≈q QRat.ofNat (p * p) := by
        unfold GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
        change (((p : Int) * (p : Int)) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
          ((p * p : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans h1 (QRat.eqv_mul_congr h2 (QRat.eqv_refl _))
    have hR : (⟨QRat.ofNat (p ^ n), QRat.zero⟩ * Sp : GaussRat).normSq ≈q QRat.ofNat (p ^ (2 * n)) * Sp.normSq := by
      have h1 := normSq_mul ⟨QRat.ofNat (p ^ n), QRat.zero⟩ Sp
      have h2 : (⟨QRat.ofNat (p ^ n), QRat.zero⟩ : GaussRat).normSq ≈q QRat.ofNat (p ^ (2 * n)) := by
        unfold GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
        have hp2n : p ^ n * p ^ n = p ^ (2 * n) := by rw [← Nat.pow_add, show n + n = 2 * n by omega]
        change (((p ^ n : Nat) : Int) * ((p ^ n : Nat) : Int) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
          ((p ^ (2 * n) : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
        rw [← hp2n]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans h1 (QRat.eqv_mul_congr h2 (QRat.eqv_refl _))
    exact QRat.eqv_trans (QRat.eqv_symm hL) (QRat.eqv_trans hns hR)
  have horth1 := R.orth_sum_close 1 (by omega) (by have := hp.1; omega)
  have h1m : gSum (List.range p) (fun j => χ R.ω p (1 * j)) = Sp := by
    dsimp only [Sp]; congr 1; funext j; rw [Nat.one_mul]
  rw [h1m] at horth1
  -- Since p^2 ≥ 1, E^2 * |Sn|^2 ≤ p^2 * E^2 * |Sn|^2 = p^(2n) * (E^2 * |Sp|^2) ≤ p^(2n)!
  have h1 : QRat.ofNat (E * E) * Sn.normSq ≤ QRat.ofNat (p * p) * (QRat.ofNat (E * E) * Sn.normSq) := by
    have hnn : QRat.zero ≤ QRat.ofNat (E * E) * Sn.normSq := by
      have h0 : QRat.zero ≈q QRat.ofNat (E * E) * QRat.zero := by
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((E * E : Nat) : Int) * 0) * 1; grind
      exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (GaussRat.normSq_nonneg _))
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.one_mul_eqv _))
      (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hnn
          (by change (1 : Int) * 1 ≤ ((p * p : Nat) : Int) * 1; have := Nat.mul_pos hp1 hp1; omega)) (QRat.mul_comm_eqv _ _)))
  have hcomm : QRat.ofNat (p * p) * (QRat.ofNat (E * E) * Sn.normSq) ≈q
      QRat.ofNat (E * E) * (QRat.ofNat (p * p) * Sn.normSq) := by
    unfold QRat.eqv QRat.ofNat; let W := Sn.normSq
    change (((p * p : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
      (((E * E : Nat) : Int) * (((p * p : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hcomm2 : QRat.ofNat (E * E) * (QRat.ofNat (p ^ (2 * n)) * Sp.normSq) ≈q
      QRat.ofNat (p ^ (2 * n)) * (QRat.ofNat (E * E) * Sp.normSq) := by
    unfold QRat.eqv QRat.ofNat; let W := Sp.normSq
    change (((E * E : Nat) : Int) * (((p ^ (2 * n) : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
      (((p ^ (2 * n) : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have heq := QRat.eqv_trans hcomm (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hns_eq) hcomm2)
  exact QRat.le_trans h1 (QRat.le_of_eqv_left heq
    (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) horth1) (QRat.mul_one_eqv _)))

/-- Exact diagonal orthogonality at `x = 0`: `∑_{γ < p^n} fpChi ω p n γ 0 = p^n`. -/
theorem fpChi_orthog_zero (ω : GaussRat) (p n : Nat) :
    gSum (List.range (p ^ n)) (fun γ => fpChi ω p n γ 0) ≈g ⟨QRat.ofNat (p ^ n), QRat.zero⟩ := by
  have hpt : ∀ γ ∈ List.range (p ^ n), fpChi ω p n γ 0 ≈g GaussRat.one := by
    intro γ _; unfold fpChi; rw [fpDot_zero_right]; unfold χ; simp [GaussRat.pow]; exact GaussRat.eqv_refl _
  have h1 := gSum_eqv_congr (List.range (p ^ n)) hpt
  have hre : (gSum (List.range (p ^ n)) (fun _ => GaussRat.one)).re ≈q QRat.ofNat (p ^ n) := by
    have s1 := gSum_re_eqv (List.range (p ^ n)) (fun _ => GaussRat.one)
    have s2 := rSum_const (List.range (p ^ n)) QRat.one; rw [List.length_range] at s2
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.mul_one_eqv _))
  have him : (gSum (List.range (p ^ n)) (fun _ => GaussRat.one)).im ≈q QRat.zero := by
    have hgen : ∀ l : List Nat, (gSum l (fun _ => GaussRat.one)).im ≈q QRat.zero := by
      intro l; induction l with
      | nil => exact QRat.eqv_refl _
      | cons _ ts ih => simp only [gSum]; exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) (QRat.zero_add_eqv _)
    exact hgen (List.range (p ^ n))
  exact GaussRat.eqv_trans h1 ⟨hre, him⟩

/-- Off-diagonal character pair orthogonality on `𝔽_p^n`:
    For `x ≠ y` in `[0, p^n)`, `E^2 * |∑_{γ < p^n} fpChi γ x * (fpChi γ y).conj|² ≤ 10 * p^(2n)`! -/
theorem fpChi_pair_orthog_ne {p n E x y : Nat} (hp : IsPrimeNat p) (R : FpRoot p E)
    (hx : x < p ^ n) (hy : y < p ^ n) (hne : x ≠ y) :
    QRat.ofNat (E * E) * (gSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)).normSq ≤
      QRat.ofNat (10 * p ^ (2 * n)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let d := fpSub p n x y
  have hd_lt : d < p ^ n := fpSub_lt hp1 n x y
  have hd_ne : d ≠ 0 := by
    intro h0; have := congrArg (fun z => fpAdd p n z y) h0
    dsimp only [d] at this; rw [fpSub_add_cancel hp1 hx, fpZero_add hp1 hy] at this; exact hne this
  let S_orig := gSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)
  let S_main := gSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ d)
  let S_diff := gSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj - fpChi R.ω p n γ d)
  have hsp : S_orig ≈g S_main + S_diff := by
    have h1 : S_orig - S_main ≈g S_diff := GaussRat.eqv_symm (gSum_sub (List.range (p ^ n)) _ _)
    have h2 : S_orig ≈g S_main + (S_orig - S_main) := by
      have qid : ∀ a b : QRat, a ≈q b + (a - b) := by
        intro a b; unfold QRat.eqv
        change a.num * ((b.den * (a.den * b.den) : Nat) : Int) =
          (b.num * ((a.den * b.den : Nat) : Int) + (a.num * (b.den : Int) - b.num * (a.den : Int)) * (b.den : Int)) * (a.den : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨qid _ _, qid _ _⟩
    exact GaussRat.eqv_trans h2 (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) h1)
  have hterm : ∀ γ ∈ List.range (p ^ n),
      (fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj - fpChi R.ω p n γ d).normSq ≤
      QRat.ofNat 4 * (R.ω.pow p - GaussRat.one).normSq := by
    intro γ _
    -- Multiply by fpChi γ y (unit norm): |(χ(x)*conj(χ(y)) - χ(d))*χ(y)|² = |χ(x) - χ(d)*χ(y)|² = |χ(d+y) - χ(d)*χ(y)|² ≤ |ω^p - 1|²!
    let a1 := fpChi R.ω p n γ x; let b1 := fpChi R.ω p n γ y; let c1 := fpChi R.ω p n γ d
    have hb1 : b1.normSq ≈q QRat.one := fpChi_normSq R.unit p n γ y
    have hmul_eq : (a1 * b1.conj - c1) * b1 ≈g a1 - c1 * b1 := by
      have h1 := GaussRat.sub_mul_eqv (a1 * b1.conj) c1 b1
      have h2 : (a1 * b1.conj) * b1 ≈g a1 := by
        have hb_bc : b1.conj * b1 ≈g GaussRat.one :=
          GaussRat.eqv_trans (GaussRat.mul_comm_eqv b1.conj b1)
            (GaussRat.eqv_trans (GaussRat.mul_conj_eqv b1) ⟨hb1, QRat.eqv_refl _⟩)
        exact GaussRat.eqv_trans (GaussRat.mul_assoc_eqv a1 b1.conj b1)
          (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl a1) hb_bc) (GaussRat.mul_one_eqv a1))
      exact GaussRat.eqv_trans h1 (GaussRat.eqv_sub_congr h2 (GaussRat.eqv_refl _))
    have hns_eq : (a1 * b1.conj - c1).normSq ≈q (a1 - c1 * b1).normSq :=
      QRat.eqv_trans (QRat.eqv_symm (QRat.mul_one_eqv _))
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hb1))
          (QRat.eqv_trans (QRat.eqv_symm (normSq_mul (a1 * b1.conj - c1) b1))
            (GaussRat.normSq_eqv_congr hmul_eq)))
    have ha1_eq : a1 = fpChi R.ω p n γ (fpAdd p n d y) := by dsimp only [a1, d]; rw [fpSub_add_cancel hp1 hx]
    have hadd := fpChi_add_approx R.unit hp1 n γ d y
    rw [← ha1_eq] at hadd
    refine QRat.le_of_eqv_left hns_eq (QRat.le_trans hadd ?_)
    have hW_nn := GaussRat.normSq_nonneg (R.ω.pow p - GaussRat.one)
    exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.one_mul_eqv _))
      (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hW_nn (by decide : QRat.one ≤ QRat.ofNat 4)) (QRat.mul_comm_eqv _ _)))
  have hdiff_bd : QRat.ofNat (E * E) * S_diff.normSq ≤ QRat.ofNat (4 * p ^ (2 * n)) := by
    have hcs := normSq_gSum_le_rSum (List.range (p ^ n)) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj - fpChi R.ω p n γ d)
    rw [List.length_range] at hcs
    have hsum := rSum_le_of_le_const (List.range (p ^ n)) hterm; rw [List.length_range] at hsum
    have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E))
      (QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (p ^ n)) hsum))
    have hre : QRat.ofNat (E * E) * (QRat.ofNat (p ^ n) * (QRat.ofNat (p ^ n) * (QRat.ofNat 4 * (R.ω.pow p - GaussRat.one).normSq))) ≈q
        QRat.ofNat (4 * p ^ (2 * n)) * (QRat.ofNat (E * E) * (R.ω.pow p - GaussRat.one).normSq) := by
      unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow p - GaussRat.one).normSq
      have hp2n : p ^ n * p ^ n = p ^ (2 * n) := by rw [← Nat.pow_add, show n + n = 2 * n by omega]
      change (((E * E : Nat) : Int) * (((p ^ n : Nat) : Int) * (((p ^ n : Nat) : Int) * (4 * W.num)))) * ((1 * (1 * W.den) : Nat) : Int) =
        (((4 * p ^ (2 * n) : Nat) : Int) * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * (1 * (1 * W.den))) : Nat) : Int)
      rw [← hp2n]; simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_trans (QRat.le_of_eqv_right h1 hre)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) R.pow_p_close) (QRat.mul_one_eqv _))
  have hmain_bd := fpChi_orthog_ne hp R hd_lt hd_ne
  have htri := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E))
    (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) (normSq_add_le_two S_main S_diff))
  have hdist : QRat.ofNat (E * E) * (QRat.ofInt 2 * S_main.normSq + QRat.ofInt 2 * S_diff.normSq) ≈q
      QRat.ofNat 2 * (QRat.ofNat (E * E) * S_main.normSq) + QRat.ofNat 2 * (QRat.ofNat (E * E) * S_diff.normSq) := by
    unfold QRat.eqv QRat.ofNat QRat.ofInt; let A := S_main.normSq; let B := S_diff.normSq
    change (((E * E : Nat) : Int) * ((2 * A.num) * ((1 * B.den : Nat) : Int) + (2 * B.num) * ((1 * A.den : Nat) : Int))) *
        (((1 * (1 * A.den)) * (1 * (1 * B.den)) : Nat) : Int) =
      ((2 * (((E * E : Nat) : Int) * A.num)) * ((1 * (1 * B.den) : Nat) : Int) +
        (2 * (((E * E : Nat) : Int) * B.num)) * ((1 * (1 * A.den) : Nat) : Int)) *
        ((1 * ((1 * A.den) * (1 * B.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hcomb := QRat.le_trans (QRat.le_of_eqv_right htri hdist)
    (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hmain_bd)
                     (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hdiff_bd))
  refine QRat.le_trans hcomb ?_
  change ((2 * ((p ^ (2 * n) : Nat) : Int)) * ((1 * 1 : Nat) : Int) + (2 * ((4 * p ^ (2 * n) : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 ≤
    ((10 * p ^ (2 * n) : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one]; grind

/-- **Approximate-to-Arbitrary-Precision Parseval on `𝔽_p^n` (`fpDft_parseval_approx`)**:
    For EVERY prime `p ≥ 2`, `n`, `E ≥ 1`, `R : FpRoot p E`, and `f : Nat → GaussRat` with
    `∀ x < p^n, (f x).normSq ≤ B` (`0 ≤ B`):
    `E * |∑_{γ < p^n} |fpDft f γ|² - p^n * ∑_{x < p^n} |f x|²| ≤ 4 * (p^n)^3 * B`! -/
theorem fpDft_parseval_approx {p n E : Nat} (hp : IsPrimeNat p) (R : FpRoot p E)
    (f : Nat → GaussRat) {B : QRat} (hB : QRat.zero ≤ B)
    (hf : ∀ x, x < p ^ n → (f x).normSq ≤ B) :
    let lhs := rSum (List.range (p ^ n)) (fun γ => (fpDft R.ω p n f γ).normSq)
    let rhs := QRat.ofNat (p ^ n) * rSum (List.range (p ^ n)) (fun x => (f x).normSq)
    QRat.ofNat E * (lhs - rhs) ≤ QRat.ofNat (4 * p ^ (3 * n)) * B ∧
    QRat.ofNat E * (rhs - lhs) ≤ QRat.ofNat (4 * p ^ (3 * n)) * B := by
  dsimp only
  let N := p ^ n
  let P_re (x y : Nat) : QRat :=
    (f x * (f y).conj * gSum (List.range N) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)).re
  -- Expand ∑_γ |fpDft f γ|² = ∑_x ∑_y P_re x y!
  have hexp : rSum (List.range N) (fun γ => (fpDft R.ω p n f γ).normSq) ≈q
      rSum (List.range N) (fun x => rSum (List.range N) (fun y => P_re x y)) := by
    have h1 := rSum_eqv_congr (List.range N) fun γ _ => normSq_gSum_expand (List.range N) (fun x => f x * fpChi R.ω p n γ x)
    have h2 := rSum_swap (List.range N) (List.range N) (fun γ x => rSum (List.range N) (fun y => (f x * fpChi R.ω p n γ x * (f y * fpChi R.ω p n γ y).conj).re))
    have h3 := rSum_eqv_congr (List.range N) fun x _ =>
      QRat.eqv_trans (rSum_swap (List.range N) (List.range N) (fun γ y => (f x * fpChi R.ω p n γ x * (f y * fpChi R.ω p n γ y).conj).re))
        (rSum_eqv_congr (List.range N) fun y _ => by
          have hterm : ∀ γ ∈ List.range N,
              (f x * fpChi R.ω p n γ x * (f y * fpChi R.ω p n γ y).conj).re ≈q
              (f x * (f y).conj * (fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)).re := by
            intro γ _
            have hconj := GaussRat.conj_mul_eqv (f y) (fpChi R.ω p n γ y)
            have hre := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (f x * fpChi R.ω p n γ x)) hconj
            have hassoc : f x * fpChi R.ω p n γ x * ((f y).conj * (fpChi R.ω p n γ y).conj) ≈g
                f x * (f y).conj * (fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj) := by
              let a := f x; let b := fpChi R.ω p n γ x; let c := (f y).conj; let d := (fpChi R.ω p n γ y).conj
              exact GaussRat.eqv_trans (GaussRat.mul_assoc_eqv a b (c * d))
                (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl a)
                  (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv b c d))
                    (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv b c) (GaussRat.eqv_refl d))
                      (GaussRat.mul_assoc_eqv c b d))))
                  (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv a c (b * d))))
            exact (GaussRat.eqv_trans hre hassoc).1
          have hs1 := rSum_eqv_congr (List.range N) hterm
          have hs2 := QRat.eqv_symm (gSum_re_eqv (List.range N) (fun γ => f x * (f y).conj * (fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)))
          have hs3 := (gSum_mul_left (List.range N) (f x * (f y).conj) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)).1
          exact QRat.eqv_trans hs1 (QRat.eqv_trans hs2 hs3))
    exact QRat.eqv_trans h1 (QRat.eqv_trans h2 h3)
  -- Diagonal terms: P_re x x ≈q N * (f x).normSq!
  have hdiag : ∀ x ∈ List.range N, P_re x x ≈q QRat.ofNat N * (f x).normSq := by
    intro x _; dsimp only [P_re]
    have hsum1 : gSum (List.range N) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ x).conj) ≈g ⟨QRat.ofNat N, QRat.zero⟩ := by
      have hpt : ∀ γ ∈ List.range N, fpChi R.ω p n γ x * (fpChi R.ω p n γ x).conj ≈g GaussRat.one := by
        intro γ _
        exact GaussRat.eqv_trans (GaussRat.mul_conj_eqv _) ⟨fpChi_normSq R.unit p n γ x, QRat.eqv_refl _⟩
      have h1 := gSum_eqv_congr (List.range N) hpt
      have h2 := fpChi_orthog_zero R.ω p n
      have hpt0 : ∀ γ ∈ List.range N, fpChi R.ω p n γ 0 ≈g GaussRat.one := by
        intro γ _; unfold fpChi; rw [fpDot_zero_right]; unfold χ; simp [GaussRat.pow]; exact GaussRat.eqv_refl _
      exact GaussRat.eqv_trans h1 (GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_eqv_congr (List.range N) hpt0)) h2)
    have hmul := GaussRat.eqv_mul_congr (GaussRat.mul_conj_eqv (f x)) hsum1
    have hre : (⟨(f x).normSq, QRat.zero⟩ * ⟨QRat.ofNat N, QRat.zero⟩ : GaussRat).re ≈q QRat.ofNat N * (f x).normSq := by
      let W := (f x).normSq; unfold QRat.eqv QRat.ofNat QRat.zero
      change ((W.num * (N : Int)) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((W.den * 1 : Nat) : Int)) * ((1 * W.den : Nat) : Int) =
        ((N : Int) * W.num) * (((W.den * 1) * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans hmul.1 hre
  -- Off-diagonal bound: for x ≠ y < N, E * |P_re x y| ≤ 4 * N * B!
  have hoff : ∀ x ∈ List.range N, ∀ y ∈ List.range N, x ≠ y →
      QRat.ofNat E * P_re x y ≤ QRat.ofNat (4 * N) * B ∧
      QRat.ofNat E * (-(P_re x y)) ≤ QRat.ofNat (4 * N) * B := by
    intro x hx y hy hne
    rw [List.mem_range] at hx hy
    let Z := f x * (f y).conj * gSum (List.range N) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)
    have hfy_c : (f y).conj.normSq ≈q (f y).normSq := by
      unfold GaussRat.conj GaussRat.normSq
      have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
        intro q; unfold QRat.eqv; change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)
    have hff : (f x * (f y).conj).normSq ≤ B * B := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (f x)) (QRat.le_of_eqv_left hfy_c (hf y hy))
      have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hB (hf x hx)) (QRat.mul_comm_eqv _ _))
      exact QRat.le_of_eqv_left (normSq_mul _ _) (QRat.le_trans h1 h2)
    have horth := fpChi_pair_orthog_ne hp R hx hy hne
    have hZ_ns : QRat.ofNat (E * E) * Z.normSq ≤ (QRat.ofNat (4 * N) * B) * (QRat.ofNat (4 * N) * B) := by
      have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E)))
        (normSq_mul (f x * (f y).conj) (gSum (List.range N) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)))
      have h2 : QRat.ofNat (E * E) * ((f x * (f y).conj).normSq * (gSum (List.range N) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)).normSq) ≈q
          (f x * (f y).conj).normSq * (QRat.ofNat (E * E) * (gSum (List.range N) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)).normSq) := by
        let A := (f x * (f y).conj).normSq; let G := (gSum (List.range N) (fun γ => fpChi R.ω p n γ x * (fpChi R.ω p n γ y).conj)).normSq
        unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * (A.num * G.num)) * ((A.den * (1 * G.den) : Nat) : Int) =
          (A.num * (((E * E : Nat) : Int) * G.num)) * ((1 * (A.den * G.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h3 := QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) horth)
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hff) (QRat.mul_comm_eqv _ _)))
      refine QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_trans h1 h2) h3) ?_
      change ((B.num * B.num) * ((10 * p ^ (2 * n) : Nat) : Int)) * (((1 * B.den) * (1 * B.den) : Nat) : Int) ≤
        ((((4 * N : Nat) : Int) * B.num) * (((4 * N : Nat) : Int) * B.num)) * (((B.den * B.den) * 1 : Nat) : Int)
      have hp2n : N * N = p ^ (2 * n) := by dsimp only [N]; rw [← Nat.pow_add, show n + n = 2 * n by omega]
      rw [← hp2n]; simp only [Int.natCast_mul, Int.natCast_one]
      have hB2 := int_sq_nonneg B.num; have hN2 := int_sq_nonneg (N : Int); have hBd2 := int_sq_nonneg (B.den : Int)
      have := Int.mul_nonneg (Int.mul_nonneg hB2 hN2) hBd2; grind
    -- Since (E * Z.re)^2 ≤ E^2 * Z.normSq ≤ (4 N B)^2, |E * Z.re| ≤ 4 N B!
    have hEZ_sq : (QRat.ofNat E * Z.re) * (QRat.ofNat E * Z.re) ≤ (QRat.ofNat (4 * N) * B) * (QRat.ofNat (4 * N) * B) := by
      have hre_ns : Z.re * Z.re ≤ Z.normSq := by
        unfold GaussRat.normSq
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
      have heq : (QRat.ofNat E * Z.re) * (QRat.ofNat E * Z.re) ≈q QRat.ofNat (E * E) * (Z.re * Z.re) := by
        unfold QRat.eqv QRat.ofNat
        change (((E : Int) * Z.re.num) * ((E : Int) * Z.re.num)) * ((1 * (Z.re.den * Z.re.den) : Nat) : Int) =
          (((E * E : Nat) : Int) * (Z.re.num * Z.re.num)) * (((1 * Z.re.den) * (1 * Z.re.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left heq (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hre_ns) hZ_ns)
    have h4NB_nn : QRat.zero ≤ QRat.ofNat (4 * N) * B := by
      have h0 : QRat.zero ≈q QRat.ofNat (4 * N) * QRat.zero := by
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((4 * N : Nat) : Int) * 0) * 1; grind
      exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hB)
    have habs := qrat_abs_le_of_sq_le h4NB_nn hEZ_sq
    refine ⟨habs.2, ?_⟩
    have hneg_eq : QRat.ofNat E * (-Z.re) ≈q -(QRat.ofNat E * Z.re) := by
      unfold QRat.eqv QRat.ofNat; change ((E : Int) * (-Z.re.num)) * ((1 * Z.re.den : Nat) : Int) = (-((E : Int) * Z.re.num)) * ((1 * Z.re.den : Nat) : Int); grind
    have h1 := habs.1; let U := QRat.ofNat (4 * N) * B; let V := QRat.ofNat E * Z.re
    change (-U.num) * (V.den : Int) ≤ V.num * (U.den : Int) at h1
    exact QRat.le_of_eqv_left hneg_eq (by change (-V.num) * (U.den : Int) ≤ U.num * (V.den : Int); grind)
  -- Express lhs - rhs as ∑_x ∑_y (if x = y then 0 else P_re x y), bounded by N^2 * (4 N B / E) = 4 N^3 B / E!
  have hsub_eq : rSum (List.range N) (fun γ => (fpDft R.ω p n f γ).normSq) -
      QRat.ofNat N * rSum (List.range N) (fun x => (f x).normSq) ≈q
      rSum (List.range N) (fun x => rSum (List.range N) (fun y => if x = y then QRat.zero else P_re x y)) := by
    have hrhs_eq : QRat.ofNat N * rSum (List.range N) (fun x => (f x).normSq) ≈q
        rSum (List.range N) (fun x => rSum (List.range N) (fun y => if x = y then P_re x y else QRat.zero)) := by
      have s1 := QRat.eqv_symm (rSum_mul_left (List.range N) (QRat.ofNat N) (fun x => (f x).normSq))
      have s2 : ∀ x ∈ List.range N, QRat.ofNat N * (f x).normSq ≈q
          rSum (List.range N) (fun y => if x = y then P_re x y else QRat.zero) := by
        intro x hx; rw [List.mem_range] at hx
        have hpick : ∀ m, x < m → rSum (List.range m) (fun y => if x = y then P_re x y else QRat.zero) ≈q P_re x x := by
          intro m; induction m with
          | zero => intro h; omega
          | succ s ihs =>
            intro hxm; rw [List.range_succ]
            have ha := rSum_append (List.range s) [s] (fun y => if x = y then P_re x y else QRat.zero)
            simp only [rSum] at ha
            by_cases hxs : x = s
            · subst hxs; simp only [↓reduceIte] at ha
              have hz : rSum (List.range x) (fun y => if x = y then P_re x y else QRat.zero) ≈q QRat.zero := by
                have hpt : ∀ y ∈ List.range x, (if x = y then P_re x y else QRat.zero) ≈q QRat.zero := by
                  intro y hy; rw [List.mem_range] at hy; simp [show x ≠ y by omega]; exact QRat.eqv_refl _
                have hc := rSum_const (List.range x) QRat.zero
                have hz0 : QRat.ofNat (List.range x).length * QRat.zero ≈q QRat.zero := by
                  unfold QRat.eqv QRat.ofNat QRat.zero; change (((List.range x).length : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
                exact QRat.eqv_trans (rSum_eqv_congr _ hpt) (QRat.eqv_trans hc hz0)
              exact QRat.eqv_trans ha (QRat.eqv_trans (QRat.eqv_add_congr hz (QRat.add_zero_eqv _)) (QRat.zero_add_eqv _))
            · simp only [hxs, ↓reduceIte] at ha
              exact QRat.eqv_trans ha (QRat.eqv_trans (QRat.eqv_add_congr (ihs (by omega)) (QRat.add_zero_eqv _)) (QRat.add_zero_eqv _))
        exact QRat.eqv_trans (QRat.eqv_symm (hdiag x (List.mem_range.mpr hx))) (QRat.eqv_symm (hpick N hx))
      exact QRat.eqv_trans s1 (rSum_eqv_congr (List.range N) s2)
    have hdiff := QRat.eqv_trans (QRat.eqv_sub_congr hexp hrhs_eq)
      (QRat.eqv_symm (rSum_sub (List.range N) _ _))
    refine QRat.eqv_trans hdiff (rSum_eqv_congr (List.range N) fun x _ => ?_)
    refine QRat.eqv_trans (QRat.eqv_symm (rSum_sub (List.range N) _ _)) (rSum_eqv_congr (List.range N) fun y _ => ?_)
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]; exact QRat.sub_self_eqv _
    · simp only [hxy, ↓reduceIte]; exact QRat.sub_zero_eqv _
  have h4N3 : QRat.ofNat N * (QRat.ofNat N * (QRat.ofNat (4 * N) * B)) ≈q QRat.ofNat (4 * p ^ (3 * n)) * B := by
    unfold QRat.eqv QRat.ofNat
    have hp3n : N * (N * (4 * N)) = 4 * p ^ (3 * n) := by
      dsimp only [N]
      have : p ^ n * (p ^ n * p ^ n) = p ^ (3 * n) := by rw [← Nat.pow_add, ← Nat.pow_add, show n + (n + n) = 3 * n by omega]
      grind
    change ((N : Int) * ((N : Int) * (((4 * N : Nat) : Int) * B.num))) * ((1 * B.den : Nat) : Int) =
      (((4 * p ^ (3 * n) : Nat) : Int) * B.num) * ((1 * (1 * (1 * B.den)) : Nat) : Int)
    rw [← hp3n]; simp only [Int.natCast_mul, Int.natCast_one]; grind
  have h0_le : QRat.zero ≤ QRat.ofNat (4 * N) * B := by
    have h0 : QRat.zero ≈q QRat.ofNat (4 * N) * QRat.zero := by
      unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((4 * N : Nat) : Int) * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hB)
  constructor
  · have hpull := QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hsub_eq)
      (QRat.eqv_trans (QRat.eqv_symm (rSum_mul_left (List.range N) (QRat.ofNat E) _))
        (rSum_eqv_congr (List.range N) fun x _ => QRat.eqv_symm (rSum_mul_left (List.range N) (QRat.ofNat E) _)))
    have hbd := rSum_le_of_le_const (List.range N) fun x hx =>
      rSum_le_of_le_const (List.range N) (f := fun y => QRat.ofNat E * (if x = y then QRat.zero else P_re x y)) fun y hy => by
        by_cases hxy : x = y
        · simp only [hxy, ↓reduceIte]
          have hz : QRat.ofNat E * QRat.zero ≈q QRat.zero := by
            unfold QRat.eqv QRat.ofNat QRat.zero; change ((E : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
          exact QRat.le_of_eqv_left hz h0_le
        · simp only [hxy, ↓reduceIte]; exact (hoff x hx y hy hxy).1
    rw [List.length_range] at hbd
    have hbd' := rSum_le_of_le_const (List.range N) (f := fun x => rSum (List.range N) (fun y => QRat.ofNat E * (if x = y then QRat.zero else P_re x y)))
      (fun x hx => by
        have hinner := rSum_le_of_le_const (List.range N) (f := fun y => QRat.ofNat E * (if x = y then QRat.zero else P_re x y)) fun y hy => by
          by_cases hxy : x = y
          · simp only [hxy, ↓reduceIte]
            have hz : QRat.ofNat E * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.ofNat QRat.zero; change ((E : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
            exact QRat.le_of_eqv_left hz h0_le
          · simp only [hxy, ↓reduceIte]; exact (hoff x hx y hy hxy).1
        rwa [List.length_range] at hinner)
    rw [List.length_range] at hbd'
    exact QRat.le_of_eqv_left hpull (QRat.le_of_eqv_right hbd' h4N3)
  · have hflip : QRat.ofNat N * rSum (List.range N) (fun x => (f x).normSq) -
        rSum (List.range N) (fun γ => (fpDft R.ω p n f γ).normSq) ≈q
        rSum (List.range N) (fun x => rSum (List.range N) (fun y => if x = y then QRat.zero else -(P_re x y))) := by
      have hneg : ∀ a b : QRat, b - a ≈q -(a - b) := by
        intro a b; unfold QRat.eqv
        change (b.num * (a.den : Int) - a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int) =
          (-(a.num * (b.den : Int) - b.num * (a.den : Int))) * ((b.den * a.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have h1 := QRat.eqv_trans (hneg _ _) (QRat.eqv_neg_congr hsub_eq)
      have hneg_r : ∀ (l : List Nat) (g : Nat → QRat), -(rSum l g) ≈q rSum l (fun z => -(g z)) := by
        intro l g; induction l with
        | nil => exact QRat.eqv_refl _
        | cons u ts ih =>
          simp only [rSum]
          have hna : ∀ a b : QRat, -(a + b) ≈q -a + -b := by
            intro a b; unfold QRat.eqv
            change (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
              ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_trans (hna _ _) (QRat.eqv_add_congr (QRat.eqv_refl _) ih)
      refine QRat.eqv_trans h1 (QRat.eqv_trans (hneg_r _ _) (rSum_eqv_congr _ fun x _ => QRat.eqv_trans (hneg_r _ _) (rSum_eqv_congr _ fun y _ => ?_)))
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]; decide
      · simp only [hxy, ↓reduceIte]; exact QRat.eqv_refl _
    have hpull := QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hflip)
      (QRat.eqv_trans (QRat.eqv_symm (rSum_mul_left (List.range N) (QRat.ofNat E) _))
        (rSum_eqv_congr (List.range N) fun x _ => QRat.eqv_symm (rSum_mul_left (List.range N) (QRat.ofNat E) _)))
    have hbd' := rSum_le_of_le_const (List.range N) (f := fun x => rSum (List.range N) (fun y => QRat.ofNat E * (if x = y then QRat.zero else -(P_re x y))))
      (fun x hx => by
        have hinner := rSum_le_of_le_const (List.range N) (f := fun y => QRat.ofNat E * (if x = y then QRat.zero else -(P_re x y))) fun y hy => by
          by_cases hxy : x = y
          · simp only [hxy, ↓reduceIte]
            have hz : QRat.ofNat E * QRat.zero ≈q QRat.zero := by
              unfold QRat.eqv QRat.ofNat QRat.zero; change ((E : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
            exact QRat.le_of_eqv_left hz h0_le
          · simp only [hxy, ↓reduceIte]; exact (hoff x hx y hy hxy).2
        rwa [List.length_range] at hinner)
    rw [List.length_range] at hbd'
    exact QRat.le_of_eqv_left hpull (QRat.le_of_eqv_right hbd' h4N3)

/-- **Approximate Fourier Inversion on `𝔽_p^n` (`fpDft_inversion_approx`)**:
    For EVERY prime `p ≥ 2`, `n`, `E ≥ 1`, `R : FpRoot p E`, `f : Nat → GaussRat` with
    `∀ y < p^n, (f y).normSq ≤ B` (`0 ≤ B`), and `x < p^n`:
    `E^2 * |∑_{γ < p^n} fpDft f γ * (fpChi γ x).conj - p^n * f x|² ≤ 10 * (p^n)^4 * B`! -/
theorem fpDft_inversion_approx {p n E : Nat} (hp : IsPrimeNat p) (R : FpRoot p E)
    (f : Nat → GaussRat) {B : QRat} (hB : QRat.zero ≤ B)
    (hf : ∀ y, y < p ^ n → (f y).normSq ≤ B) {x : Nat} (hx : x < p ^ n) :
    QRat.ofNat (E * E) *
      (gSum (List.range (p ^ n)) (fun γ => fpDft R.ω p n f γ * (fpChi R.ω p n γ x).conj) -
       ⟨QRat.ofNat (p ^ n), QRat.zero⟩ * f x).normSq ≤
      QRat.ofNat (10 * p ^ (4 * n)) * B := by
  let N := p ^ n
  let G (y : Nat) : GaussRat := gSum (List.range N) (fun γ => fpChi R.ω p n γ y * (fpChi R.ω p n γ x).conj)
  have hswap : gSum (List.range N) (fun γ => fpDft R.ω p n f γ * (fpChi R.ω p n γ x).conj) ≈g
      gSum (List.range N) (fun y => f y * G y) := by
    unfold fpDft
    have s1 := gSum_eqv_congr (List.range N) fun γ _ =>
      GaussRat.eqv_symm (gSum_mul_right (List.range N) (fun y => f y * fpChi R.ω p n γ y) (fpChi R.ω p n γ x).conj)
    have hsw : ∀ (l1 l2 : List Nat) (F : Nat → Nat → GaussRat),
        gSum l1 (fun a => gSum l2 (fun b => F a b)) ≈g gSum l2 (fun b => gSum l1 (fun a => F a b)) := by
      intro l1 l2 F
      have him : ∀ l (g : Nat → GaussRat), (gSum l g).im ≈q rSum l (fun z => (g z).im) := by
        intro l g; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
      refine ⟨QRat.eqv_trans (gSum_re_eqv _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => gSum_re_eqv _ _)
        (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (gSum_re_eqv _ _)) (QRat.eqv_symm (gSum_re_eqv _ _))))),
        QRat.eqv_trans (him _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => him _ _)
        (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (him _ _)) (QRat.eqv_symm (him _ _)))))⟩
    have s2 := hsw (List.range N) (List.range N) (fun γ y => f y * fpChi R.ω p n γ y * (fpChi R.ω p n γ x).conj)
    have s3 := gSum_eqv_congr (List.range N) fun y _ =>
      GaussRat.eqv_trans (gSum_eqv_congr (List.range N) fun γ _ => GaussRat.mul_assoc_eqv (f y) (fpChi R.ω p n γ y) (fpChi R.ω p n γ x).conj)
        (gSum_mul_left (List.range N) (f y) (fun γ => fpChi R.ω p n γ y * (fpChi R.ω p n γ x).conj))
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
  have hGx : G x ≈g ⟨QRat.ofNat N, QRat.zero⟩ := by
    have hpt : ∀ γ ∈ List.range N, fpChi R.ω p n γ x * (fpChi R.ω p n γ x).conj ≈g GaussRat.one := fun γ _ =>
      GaussRat.eqv_trans (GaussRat.mul_conj_eqv _) ⟨fpChi_normSq R.unit p n γ x, QRat.eqv_refl _⟩
    have hpt0 : ∀ γ ∈ List.range N, fpChi R.ω p n γ 0 ≈g GaussRat.one := fun γ _ => by
      unfold fpChi; rw [fpDot_zero_right]; unfold χ; simp [GaussRat.pow]; exact GaussRat.eqv_refl _
    exact GaussRat.eqv_trans (gSum_eqv_congr _ hpt) (GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_eqv_congr _ hpt0)) (fpChi_orthog_zero R.ω p n))
  -- Isolate y = x term: difference equals ∑_{y < N} (if y = x then 0 else f y * G y)!
  have hdiff : gSum (List.range N) (fun γ => fpDft R.ω p n f γ * (fpChi R.ω p n γ x).conj) -
      ⟨QRat.ofNat N, QRat.zero⟩ * f x ≈g
      gSum (List.range N) (fun y => if y = x then GaussRat.zero else f y * G y) := by
    have hpick : gSum (List.range N) (fun y => if y = x then f y * G y else GaussRat.zero) ≈g ⟨QRat.ofNat N, QRat.zero⟩ * f x := by
      have hgen : ∀ m, x < m → gSum (List.range m) (fun y => if y = x then f y * G y else GaussRat.zero) ≈g f x * G x := by
        intro m; induction m with
        | zero => intro h; omega
        | succ s ihs =>
          intro hxm; rw [List.range_succ]
          have ha := gSum_append (List.range s) [s] (fun y => if y = x then f y * G y else GaussRat.zero)
          simp only [gSum] at ha
          by_cases hxs : s = x
          · subst hxs; simp only [↓reduceIte] at ha
            have hz : gSum (List.range s) (fun y => if y = s then f y * G y else GaussRat.zero) ≈g GaussRat.zero := by
              have h0 : ∀ l : List Nat, (∀ y ∈ l, y ≠ s) → gSum l (fun y => if y = s then f y * G y else GaussRat.zero) ≈g GaussRat.zero := by
                intro l; induction l with
                | nil => intro _; exact GaussRat.eqv_refl _
                | cons u ts ih =>
                  intro hne; simp only [gSum, hne u (List.mem_cons_self ..), ↓reduceIte]
                  exact GaussRat.eqv_trans (GaussRat.zero_add_eqv _) (ih (fun v hv => hne v (List.mem_cons_of_mem u hv)))
              exact h0 (List.range s) (fun y hy => by rw [List.mem_range] at hy; omega)
            exact GaussRat.eqv_trans ha (GaussRat.eqv_trans (GaussRat.eqv_add_congr hz (GaussRat.add_zero_eqv _)) (GaussRat.zero_add_eqv _))
          · simp only [hxs, ↓reduceIte] at ha
            exact GaussRat.eqv_trans ha (GaussRat.eqv_trans (GaussRat.eqv_add_congr (ihs (by omega)) (GaussRat.add_zero_eqv _)) (GaussRat.add_zero_eqv _))
      exact GaussRat.eqv_trans (hgen N hx)
        (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl (f x)) hGx) (GaussRat.mul_comm_eqv _ _))
    have hs := GaussRat.eqv_trans (GaussRat.eqv_sub_congr hswap (GaussRat.eqv_symm hpick))
      (GaussRat.eqv_symm (gSum_sub (List.range N) _ _))
    refine GaussRat.eqv_trans hs (gSum_eqv_congr (List.range N) fun y _ => ?_)
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]; exact ⟨QRat.sub_self_eqv _, QRat.sub_self_eqv _⟩
    · simp only [hyx, ↓reduceIte]; exact ⟨QRat.sub_zero_eqv _, QRat.sub_zero_eqv _⟩
  have hcs := normSq_gSum_le_rSum (List.range N) (fun y => if y = x then GaussRat.zero else f y * G y)
  rw [List.length_range] at hcs
  have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E))
    (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hdiff) hcs)
  have hpull : QRat.ofNat (E * E) * (QRat.ofNat N * rSum (List.range N) (fun y => (if y = x then GaussRat.zero else f y * G y).normSq)) ≈q
      QRat.ofNat N * rSum (List.range N) (fun y => QRat.ofNat (E * E) * (if y = x then GaussRat.zero else f y * G y).normSq) := by
    have h1 : QRat.ofNat (E * E) * (QRat.ofNat N * rSum (List.range N) (fun y => (if y = x then GaussRat.zero else f y * G y).normSq)) ≈q
        QRat.ofNat N * (QRat.ofNat (E * E) * rSum (List.range N) (fun y => (if y = x then GaussRat.zero else f y * G y).normSq)) := by
      let S := rSum (List.range N) (fun y => (if y = x then GaussRat.zero else f y * G y).normSq)
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * ((N : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int) =
        ((N : Int) * (((E * E : Nat) : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_mul_left _ _ _)))
  have hpt : ∀ y ∈ List.range N, QRat.ofNat (E * E) * (if y = x then GaussRat.zero else f y * G y).normSq ≤
      QRat.ofNat (10 * p ^ (2 * n)) * B := by
    intro y hy; rw [List.mem_range] at hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]
      have hz : QRat.ofNat (E * E) * GaussRat.zero.normSq ≈q QRat.zero := by
        unfold GaussRat.normSq GaussRat.zero QRat.eqv QRat.ofNat QRat.zero
        change (((E * E : Nat) : Int) * (0 * 0 * 1 + 0 * 0 * 1)) * 1 = 0 * ((1 * ((1 * 1) * (1 * 1)) : Nat) : Int); grind
      have hnn : QRat.zero ≤ QRat.ofNat (10 * p ^ (2 * n)) * B := by
        have h0 : QRat.zero ≈q QRat.ofNat (10 * p ^ (2 * n)) * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((10 * p ^ (2 * n) : Nat) : Int) * 0) * 1; grind
        exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hB)
      exact QRat.le_of_eqv_left hz hnn
    · simp only [hyx, ↓reduceIte]
      have horth := fpChi_pair_orthog_ne hp R hy hx hyx
      have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) (normSq_mul (f y) (G y))
      have hcomm : QRat.ofNat (E * E) * ((f y).normSq * (G y).normSq) ≈q (f y).normSq * (QRat.ofNat (E * E) * (G y).normSq) := by
        let A := (f y).normSq; let C := (G y).normSq; unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * (A.num * C.num)) * ((A.den * (1 * C.den) : Nat) : Int) =
          (A.num * (((E * E : Nat) : Int) * C.num)) * ((1 * (A.den * C.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (f y)) horth
      have h3 : (f y).normSq * QRat.ofNat (10 * p ^ (2 * n)) ≤ QRat.ofNat (10 * p ^ (2 * n)) * B :=
        QRat.le_of_eqv_left (QRat.mul_comm_eqv (f y).normSq (QRat.ofNat (10 * p ^ (2 * n))))
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (10 * p ^ (2 * n))) (hf y hy))
      exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm) (QRat.le_trans h2 h3)
  have hsum := rSum_le_of_le_const (List.range N) hpt; rw [List.length_range] at hsum
  have hfin := QRat.le_trans (QRat.le_of_eqv_right hmulE hpull)
    (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum)
  refine QRat.le_of_eqv_right hfin ?_
  unfold QRat.eqv QRat.ofNat
  have hp4n : N * (N * (10 * p ^ (2 * n))) = 10 * p ^ (4 * n) := by
    dsimp only [N]
    have : p ^ n * (p ^ n * p ^ (2 * n)) = p ^ (4 * n) := by rw [← Nat.pow_add, ← Nat.pow_add, show n + (n + 2 * n) = 4 * n by omega]
    grind
  change ((N : Int) * ((N : Int) * (((10 * p ^ (2 * n) : Nat) : Int) * B.num))) * ((1 * B.den : Nat) : Int) =
    (((10 * p ^ (4 * n) : Nat) : Int) * B.num) * ((1 * (1 * (1 * B.den)) : Nat) : Int)
  rw [← hp4n]; simp only [Int.natCast_mul, Int.natCast_one]; grind

/-- **Approximate Convolution Theorem on `𝔽_p^n` (`fpDft_conv_approx`)**:
    For EVERY prime `p ≥ 2`, `n`, `E ≥ 1`, `R : FpRoot p E`, and `f, g : Nat → GaussRat` with
    `∀ x < p^n, |f x|² ≤ B1` and `|g x|² ≤ B2` (`0 ≤ B1, B2`):
    `E^2 * |fpDft (fpConv f g) γ - fpDft f γ * fpDft g γ|² ≤ p^(4n) * B1 * B2`! -/
theorem fpDft_conv_approx {p n E : Nat} (hp : IsPrimeNat p) (R : FpRoot p E)
    (f g : Nat → GaussRat) {B1 B2 : QRat} (hB2 : QRat.zero ≤ B2)
    (hf : ∀ x, x < p ^ n → (f x).normSq ≤ B1) (hg : ∀ x, x < p ^ n → (g x).normSq ≤ B2) (γ : Nat) :
    QRat.ofNat (E * E) * (fpDft R.ω p n (fpConv p n f g) γ - fpDft R.ω p n f γ * fpDft R.ω p n g γ).normSq ≤
      QRat.ofNat (p ^ (4 * n)) * (B1 * B2) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let N := p ^ n
  -- Rewrite fpDft (fpConv f g) γ = ∑_{y < N} ∑_{z < N} f y * g z * fpChi γ (fpAdd y z) via shift bijection x = fpAdd y z!
  have hL : fpDft R.ω p n (fpConv p n f g) γ ≈g
      gSum (List.range N) (fun y => gSum (List.range N) (fun z => f y * g z * fpChi R.ω p n γ (fpAdd p n y z))) := by
    unfold fpDft fpConv
    have s1 := gSum_eqv_congr (List.range N) fun x _ =>
      GaussRat.eqv_symm (gSum_mul_right (List.range N) (fun y => f y * g (fpSub p n x y)) (fpChi R.ω p n γ x))
    have hsw : ∀ (l1 l2 : List Nat) (F : Nat → Nat → GaussRat),
        gSum l1 (fun a => gSum l2 (fun b => F a b)) ≈g gSum l2 (fun b => gSum l1 (fun a => F a b)) := by
      intro l1 l2 F
      have him : ∀ l (h : Nat → GaussRat), (gSum l h).im ≈q rSum l (fun z => (h z).im) := by
        intro l h; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
      refine ⟨QRat.eqv_trans (gSum_re_eqv _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => gSum_re_eqv _ _)
        (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (gSum_re_eqv _ _)) (QRat.eqv_symm (gSum_re_eqv _ _))))),
        QRat.eqv_trans (him _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => him _ _)
        (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (him _ _)) (QRat.eqv_symm (him _ _)))))⟩
    have s2 := hsw (List.range N) (List.range N) (fun x y => f y * g (fpSub p n x y) * fpChi R.ω p n γ x)
    have s3 := gSum_eqv_congr (List.range N) fun y hy => by
      rw [List.mem_range] at hy
      have him : ∀ l (h : Nat → GaussRat), (gSum l h).im ≈q rSum l (fun z => (h z).im) := by
        intro l h; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
      have hbij : gSum (List.range N) (fun z => f y * g (fpSub p n (fpAdd p n y z) y) * fpChi R.ω p n γ (fpAdd p n y z)) ≈g
          gSum (List.range N) (fun x => f y * g (fpSub p n x y) * fpChi R.ω p n γ x) :=
        ⟨QRat.eqv_trans (gSum_re_eqv _ _) (QRat.eqv_trans (rSum_reindex_range N (fun z => fpAdd p n y z) (fun x => fpSub p n x y)
            (fun z _ => fpAdd_lt hp1 n y z) (fun x _ => fpSub_lt hp1 n x y)
            (fun z hz => by rw [fpAdd_comm hp1, fpAdd_sub_cancel hp1 hz])
            (fun x hx => by rw [fpAdd_comm hp1, fpSub_add_cancel hp1 hx])
            (fun x => (f y * g (fpSub p n x y) * fpChi R.ω p n γ x).re)) (QRat.eqv_symm (gSum_re_eqv _ _))),
         QRat.eqv_trans (him _ _) (QRat.eqv_trans (rSum_reindex_range N (fun z => fpAdd p n y z) (fun x => fpSub p n x y)
            (fun z _ => fpAdd_lt hp1 n y z) (fun x _ => fpSub_lt hp1 n x y)
            (fun z hz => by rw [fpAdd_comm hp1, fpAdd_sub_cancel hp1 hz])
            (fun x hx => by rw [fpAdd_comm hp1, fpSub_add_cancel hp1 hx])
            (fun x => (f y * g (fpSub p n x y) * fpChi R.ω p n γ x).im)) (QRat.eqv_symm (him _ _)))⟩
      have harg : gSum (List.range N) (fun z => f y * g (fpSub p n (fpAdd p n y z) y) * fpChi R.ω p n γ (fpAdd p n y z)) ≈g
          gSum (List.range N) (fun z => f y * g z * fpChi R.ω p n γ (fpAdd p n y z)) :=
        gSum_eqv_congr (List.range N) fun z hz => by
          rw [List.mem_range] at hz
          have hsub_z : fpSub p n (fpAdd p n y z) y = z := by rw [fpAdd_comm hp1 n y z, fpAdd_sub_cancel hp1 hz]
          rw [hsub_z]; exact GaussRat.eqv_refl _
      exact GaussRat.eqv_trans (GaussRat.eqv_symm hbij) harg
    exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
  have hR : fpDft R.ω p n f γ * fpDft R.ω p n g γ ≈g
      gSum (List.range N) (fun y => gSum (List.range N) (fun z => f y * g z * (fpChi R.ω p n γ y * fpChi R.ω p n γ z))) := by
    unfold fpDft
    have s1 := GaussRat.eqv_symm (gSum_mul_right (List.range N) (fun y => f y * fpChi R.ω p n γ y) (gSum (List.range N) (fun z => g z * fpChi R.ω p n γ z)))
    have s2 := gSum_eqv_congr (List.range N) fun y _ =>
      GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_mul_left (List.range N) (f y * fpChi R.ω p n γ y) (fun z => g z * fpChi R.ω p n γ z)))
        (gSum_eqv_congr (List.range N) fun z _ => by
          let a := f y; let b := fpChi R.ω p n γ y; let c := g z; let d := fpChi R.ω p n γ z
          exact GaussRat.eqv_trans (GaussRat.mul_assoc_eqv a b (c * d))
            (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl a)
              (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv b c d))
                (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv b c) (GaussRat.eqv_refl d))
                  (GaussRat.mul_assoc_eqv c b d))))
              (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv a c (b * d)))))
    exact GaussRat.eqv_trans s1 s2
  let D (y z : Nat) : GaussRat := f y * g z * (fpChi R.ω p n γ (fpAdd p n y z) - fpChi R.ω p n γ y * fpChi R.ω p n γ z)
  have hdiff : fpDft R.ω p n (fpConv p n f g) γ - fpDft R.ω p n f γ * fpDft R.ω p n g γ ≈g
      gSum (List.range N) (fun y => gSum (List.range N) (fun z => D y z)) := by
    have s1 := GaussRat.eqv_trans (GaussRat.eqv_sub_congr hL hR) (GaussRat.eqv_symm (gSum_sub (List.range N) _ _))
    exact GaussRat.eqv_trans s1 (gSum_eqv_congr (List.range N) fun y _ =>
      GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_sub (List.range N) _ _))
        (gSum_eqv_congr (List.range N) fun z _ => GaussRat.eqv_symm (GaussRat.mul_sub_eqv (f y * g z) _ _)))
  have hterm : ∀ y ∈ List.range N, ∀ z ∈ List.range N,
      QRat.ofNat (E * E) * (D y z).normSq ≤ B1 * B2 := by
    intro y hy z hz; rw [List.mem_range] at hy hz
    have hfg : (f y * g z).normSq ≤ B1 * B2 := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (f y)) (hg z hz)
      have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hB2 (hf y hy)) (QRat.mul_comm_eqv _ _))
      exact QRat.le_of_eqv_left (normSq_mul _ _) (QRat.le_trans h1 h2)
    have hadd := QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) (fpChi_add_approx R.unit hp1 n γ y z)) R.pow_p_close
    have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E)))
      (normSq_mul (f y * g z) (fpChi R.ω p n γ (fpAdd p n y z) - fpChi R.ω p n γ y * fpChi R.ω p n γ z))
    have hcomm : QRat.ofNat (E * E) * ((f y * g z).normSq * (fpChi R.ω p n γ (fpAdd p n y z) - fpChi R.ω p n γ y * fpChi R.ω p n γ z).normSq) ≈q
        (f y * g z).normSq * (QRat.ofNat (E * E) * (fpChi R.ω p n γ (fpAdd p n y z) - fpChi R.ω p n γ y * fpChi R.ω p n γ z).normSq) := by
      let A := (f y * g z).normSq; let C := (fpChi R.ω p n γ (fpAdd p n y z) - fpChi R.ω p n γ y * fpChi R.ω p n γ z).normSq
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * (A.num * C.num)) * ((A.den * (1 * C.den) : Nat) : Int) =
        (A.num * (((E * E : Nat) : Int) * C.num)) * ((1 * (A.den * C.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm)
      (QRat.le_trans (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hadd) (QRat.mul_one_eqv _)) hfg)
  -- Apply Cauchy–Schwarz twice!
  have houter := normSq_gSum_le_rSum (List.range N) (fun y => gSum (List.range N) (fun z => D y z))
  rw [List.length_range] at houter
  have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E))
    (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hdiff) houter)
  have hpull1 : QRat.ofNat (E * E) * (QRat.ofNat N * rSum (List.range N) (fun y => (gSum (List.range N) (fun z => D y z)).normSq)) ≈q
      QRat.ofNat N * rSum (List.range N) (fun y => QRat.ofNat (E * E) * (gSum (List.range N) (fun z => D y z)).normSq) := by
    have h1 : QRat.ofNat (E * E) * (QRat.ofNat N * rSum (List.range N) (fun y => (gSum (List.range N) (fun z => D y z)).normSq)) ≈q
        QRat.ofNat N * (QRat.ofNat (E * E) * rSum (List.range N) (fun y => (gSum (List.range N) (fun z => D y z)).normSq)) := by
      let S := rSum (List.range N) (fun y => (gSum (List.range N) (fun z => D y z)).normSq); unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * ((N : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int) =
        ((N : Int) * (((E * E : Nat) : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_mul_left _ _ _)))
  have hinner : ∀ y ∈ List.range N,
      QRat.ofNat (E * E) * (gSum (List.range N) (fun z => D y z)).normSq ≤ QRat.ofNat N * (QRat.ofNat N * (B1 * B2)) := by
    intro y hy
    have hcs := normSq_gSum_le_rSum (List.range N) (fun z => D y z); rw [List.length_range] at hcs
    have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hcs
    have hp2 : QRat.ofNat (E * E) * (QRat.ofNat N * rSum (List.range N) (fun z => (D y z).normSq)) ≈q
        QRat.ofNat N * rSum (List.range N) (fun z => QRat.ofNat (E * E) * (D y z).normSq) := by
      let S := rSum (List.range N) (fun z => (D y z).normSq); unfold QRat.eqv QRat.ofNat
      have ha : QRat.ofNat (E * E) * (QRat.ofNat N * S) ≈q QRat.ofNat N * (QRat.ofNat (E * E) * S) := by
        change (((E * E : Nat) : Int) * ((N : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int) =
          ((N : Int) * (((E * E : Nat) : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans ha (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_mul_left _ _ _)))
    have hsum := rSum_le_of_le_const (List.range N) (hterm y hy); rw [List.length_range] at hsum
    exact QRat.le_trans (QRat.le_of_eqv_right h1 hp2) (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum)
  have hsum_out := rSum_le_of_le_const (List.range N) hinner; rw [List.length_range] at hsum_out
  have htot := QRat.le_trans (QRat.le_of_eqv_right hmulE hpull1)
    (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum_out)
  refine QRat.le_of_eqv_right htot ?_
  unfold QRat.eqv QRat.ofNat; let BB := B1 * B2
  have hp4n : N * (N * (N * N)) = p ^ (4 * n) := by
    dsimp only [N]; rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, show n + (n + (n + n)) = 4 * n by omega]
  change ((N : Int) * ((N : Int) * ((N : Int) * ((N : Int) * BB.num)))) * ((1 * BB.den : Nat) : Int) =
    (((p ^ (4 * n) : Nat) : Int) * BB.num) * ((1 * (1 * (1 * (1 * BB.den))) : Nat) : Int)
  rw [← hp4n]; simp only [Int.natCast_mul, Int.natCast_one]; grind

end Wave8Apex.FpVectorSpace
