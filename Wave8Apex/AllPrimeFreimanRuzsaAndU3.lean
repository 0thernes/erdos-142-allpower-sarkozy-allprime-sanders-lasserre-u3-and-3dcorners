/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/
import Wave8Apex.AllPrimeSandersBogolyubov

/-!
# Pillar 3 (`R367`): All-Prime `p ≥ 2` Sanders Quasipolynomial Freiman–Ruzsa & Stage-2 `OP-13` `U³(𝔽_p^n)` Linearization

Builds directly on Pillar 2 (`FpVectorSpace`, `AllPrimeKhintchineChang`, `AllPrimeSandersBogolyubov`)
to prove two major all-prime additive-combinatorics crowns with zero Mathlib, zero `sorry`, zero
`native_decide`, and zero `maxHeartbeats` overrides:

1. **Petridis (2012) Plünnecke–Ruzsa, Ruzsa Triangle Inequality, Ruzsa Covering, & 6-Fold Linear Modeling**
   on `𝔽_p^n` for every prime `p ≥ 2`:
   - `ruzsa_triangle_inequality_fp`: `|X| * |U - V| ≤ |U + X| * |V + X|`.
   - `petridis_lemma_fp`: existence of minimizing `X ⊆ A` with `|X + B + C| * |X| ≤ |X + B| * |X + C|`.
   - `plunnecke_ruzsa_fp`: `|A + A| ≤ K * |A| → |kA - lA| ≤ K^(k + l) * |A|` for all `k, l : Nat`.
   - `ruzsa_covering_lemma_fp`: greedy `W`-separated coset covering `|X| * |W| ≤ |A + W|`.
   - `fp_linear_modeling_6fold`: iterative coordinate-quotient projection `π : 𝔽_p^n → 𝔽_p^m` with
     `p^m ≤ p * |6A - 6A|` and `ker(π) ∩ (6A - 6A) = {0}`!

2. **CROWN A (`sanders_quasipolynomial_freiman_ruzsa_fp`)**:
   All-prime `p ≥ 2` Tom Sanders (2012) Quasipolynomial Freiman–Ruzsa Theorem over `𝔽_p^n`:
   for every prime `p ≥ 2`, every `n : Nat`, every nonempty `A ⊆ 𝔽_p^n` with `|A + A| ≤ K * |A|` (`K ≥ 1`),
   there exists an `𝔽_p`-linear subspace `W ⊆ 2A - 2A` (`|W| ≤ K^4 * |A|`) and a list `X` of coset
   representatives covering `A` (`A ⊆ X + W`) with quasipolynomial coset count
   `|X| ≤ K^5 * p^(sandersCodimBoundFp (ceilLog2 (p * K^12) + 1))`!

3. **CROWN B (`op13_quasipolynomial_u3_linearization_fp` & `op13_odd_prime_quadratic_phase_integration`)**:
   Stage-2 `OP-13` all-odd-prime `p ≥ 3` `U³(𝔽_p^n)` approximate-homomorphism linearization & quadratic
   phase integration, explicitly instantiated on `𝔽_5^n` (`op13_f5_u3_linearization_and_quadratic_phase`):
   - Any graph `Γ = {(h, φ h) : h ∈ H} ⊆ 𝔽_p^{2n}` with doubling `|Γ + Γ| ≤ K * |Γ|` agrees with a
     single global affine map `h ↦ M h + c_0` (`M` `𝔽_p`-linear) on a subset `H' ⊆ H` of quasipolynomial
     relative density `|H'| * (K^4 * (sandersFRCosetBound p K)^2) ≥ |H|`.
   - For every odd prime `p ≥ 3` (`inv2 = (p + 1) / 2`), every `𝔽_p`-linear map `M` symmetric on a
     subspace `V` integrates via `Q(x) = (inv2 * ⟨M x, x⟩ + ⟨c_0, x⟩) % p` to the exact quadratic
     derivative identity `Q(x + h) - Q(x) ≡ ⟨M h, x⟩ + Q(h) (mod p)` on `V`!
-/

namespace Wave8Apex.AllPrimeFreimanRuzsaAndU3

open Wave8Apex
open Wave8Apex.FpVectorSpace
open Wave8Apex.AllPrimeKhintchineChang
open Wave8Apex.AllPrimeSandersBogolyubov

/-! ### Section 1: Sumsets, Difference Sets, Cardinality Bounds, & Injection Helpers -/

/-- Sumset `A + B ⊆ 𝔽_p^n`. -/
def fpSumset (p n : Nat) (A B : Nat → Bool) : Nat → Bool :=
  fun z => (List.range (p ^ n)).any (fun x => A x && B (fpSub p n z x))

/-- Difference set `A - B ⊆ 𝔽_p^n`. -/
def fpDiffset (p n : Nat) (A B : Nat → Bool) : Nat → Bool :=
  fun z => (List.range (p ^ n)).any (fun x => A x && B (fpSub p n x z))

/-- Negated set `-B ⊆ 𝔽_p^n`. -/
def fpNegSet (p n : Nat) (B : Nat → Bool) : Nat → Bool :=
  fun z => B (fpNeg p n z)

/-- Singleton set `{a}` in `𝔽_p^n`. -/
def fpSingleton (a : Nat) : Nat → Bool := fun x => x == a

/-- Iterated `k`-fold sumset `kA = A + ... + A` in `𝔽_p^n` (`0A = {0}`). -/
def fpIterSum (p n : Nat) (A : Nat → Bool) : Nat → (Nat → Bool)
  | 0 => fpSingleton 0
  | k + 1 => fpSumset p n A (fpIterSum p n A k)

/-- `fpSub p n x (fpSub p n x y) = y` for `y < p^n`. -/
theorem fpSub_sub_self_left {p n : Nat} (hp : 1 ≤ p) {x y : Nat} (hy : y < p ^ n) :
    fpSub p n x (fpSub p n x y) = y := by
  unfold fpSub
  rw [fpNeg_add hp, fpNeg_neg hp hy, fpAdd_comm hp n (fpNeg p n x) y,
      ← fpAdd_assoc hp, fpAdd_comm hp n x y, fpAdd_assoc hp,
      fpAdd_neg hp, fpAdd_zero hp hy]

theorem fpSub_add_left_cancel {p n : Nat} (hp : 1 ≤ p) {x y : Nat} (hy : y < p ^ n) :
    fpSub p n (fpAdd p n x y) x = y := by
  rw [fpAdd_comm hp, fpAdd_sub_cancel hp hy]

theorem fpSub_zero_right {p n : Nat} (hp : 1 ≤ p) {x : Nat} (hx : x < p ^ n) :
    fpSub p n x 0 = x := by
  unfold fpSub
  have h0 : fpNeg p n 0 = 0 := by
    apply fpVec_ext hp n (fpNeg_lt hp n 0) (Nat.one_le_pow n p hp)
    intro i hi; rw [fpCoord_neg hp hi, fpCoord_zero, Nat.sub_zero, Nat.mod_self]
  rw [h0, fpAdd_zero hp hx]

theorem fpSumset_mem_iff {p n : Nat} (hp : 1 ≤ p) (A B : Nat → Bool) {z : Nat} (hz : z < p ^ n) :
    fpSumset p n A B z = true ↔
      ∃ x < p ^ n, ∃ y < p ^ n, A x = true ∧ B y = true ∧ fpAdd p n x y = z := by
  unfold fpSumset; rw [List.any_eq_true]; constructor
  · rintro ⟨x, hx, hAB⟩
    rw [List.mem_range] at hx
    have hA := ((Bool.and_eq_true ..).mp hAB).1
    have hB := ((Bool.and_eq_true ..).mp hAB).2
    refine ⟨x, hx, fpSub p n z x, fpSub_lt hp n z x, hA, hB, ?_⟩
    rw [fpAdd_comm hp, fpSub_add_cancel hp hz]
  · rintro ⟨x, hx, y, hy, hA, hB, hxy⟩
    refine ⟨x, List.mem_range.mpr hx, ?_⟩
    have hsub : fpSub p n z x = y := by rw [← hxy, fpSub_add_left_cancel hp hy]
    rw [hsub, hA, hB]; rfl

theorem fpDiffset_mem_iff {p n : Nat} (hp : 1 ≤ p) (A B : Nat → Bool) {z : Nat} (hz : z < p ^ n) :
    fpDiffset p n A B z = true ↔
      ∃ x < p ^ n, ∃ y < p ^ n, A x = true ∧ B y = true ∧ fpSub p n x y = z := by
  unfold fpDiffset; rw [List.any_eq_true]; constructor
  · rintro ⟨x, hx, hAB⟩
    rw [List.mem_range] at hx
    have hA := ((Bool.and_eq_true ..).mp hAB).1
    have hB := ((Bool.and_eq_true ..).mp hAB).2
    refine ⟨x, hx, fpSub p n x z, fpSub_lt hp n x z, hA, hB, fpSub_sub_self_left hp hz⟩
  · rintro ⟨x, hx, y, hy, hA, hB, hxy⟩
    refine ⟨x, List.mem_range.mpr hx, ?_⟩
    have hsub : fpSub p n x z = y := by rw [← hxy, fpSub_sub_self_left hp hy]
    rw [hsub, hA, hB]; rfl

theorem fpSumset_comm_iff {p n : Nat} (hp : 1 ≤ p) (A B : Nat → Bool) {z : Nat} (hz : z < p ^ n) :
    fpSumset p n A B z = true ↔ fpSumset p n B A z = true := by
  rw [fpSumset_mem_iff hp A B hz, fpSumset_mem_iff hp B A hz]
  constructor <;> (rintro ⟨x, hx, y, hy, h1, h2, h3⟩; exact ⟨y, hy, x, hx, h2, h1, by rw [fpAdd_comm hp]; exact h3⟩)

theorem fpSumset_assoc_iff {p n : Nat} (hp : 1 ≤ p) (A B C : Nat → Bool) {z : Nat} (hz : z < p ^ n) :
    fpSumset p n (fpSumset p n A B) C z = true ↔ fpSumset p n A (fpSumset p n B C) z = true := by
  rw [fpSumset_mem_iff hp _ C hz, fpSumset_mem_iff hp A _ hz]
  constructor
  · rintro ⟨u, hu, c, hc, huAB, hC, huc⟩
    rw [fpSumset_mem_iff hp A B hu] at huAB
    rcases huAB with ⟨a, ha, b, hb, hA, hB, hab⟩
    refine ⟨a, ha, fpAdd p n b c, fpAdd_lt hp n b c, hA, ?_, ?_⟩
    · exact (fpSumset_mem_iff hp B C (fpAdd_lt hp n b c)).mpr ⟨b, hb, c, hc, hB, hC, rfl⟩
    · rw [← fpAdd_assoc hp, hab, huc]
  · rintro ⟨a, ha, v, hv, hA, hvBC, hav⟩
    rw [fpSumset_mem_iff hp B C hv] at hvBC
    rcases hvBC with ⟨b, hb, c, hc, hB, hC, hbc⟩
    refine ⟨fpAdd p n a b, fpAdd_lt hp n a b, c, hc, ?_, hC, ?_⟩
    · exact (fpSumset_mem_iff hp A B (fpAdd_lt hp n a b)).mpr ⟨a, ha, b, hb, hA, hB, rfl⟩
    · rw [fpAdd_assoc hp, hbc, hav]

theorem fpIterSum_zero_sumset_iff {p n : Nat} (hp : 1 ≤ p) (A B : Nat → Bool) {z : Nat} (hz : z < p ^ n) :
    fpSumset p n (fpIterSum p n A 0) B z = true ↔ B z = true := by
  rw [fpSumset_mem_iff hp _ B hz]; constructor
  · rintro ⟨x, _, y, hy, hx0, hBy, hxy⟩
    have h0 : x = 0 := beq_iff_eq.mp hx0
    subst h0; rw [fpZero_add hp hy] at hxy; rwa [← hxy]
  · intro hBz
    exact ⟨0, Nat.one_le_pow n p hp, z, hz, rfl, hBz, fpZero_add hp hz⟩

theorem fpDiffset_eq_sumset_neg {p n : Nat} (hp : 1 ≤ p) (A B : Nat → Bool) {z : Nat} (hz : z < p ^ n) :
    fpDiffset p n A B z = true ↔ fpSumset p n A (fpNegSet p n B) z = true := by
  rw [fpDiffset_mem_iff hp A B hz, fpSumset_mem_iff hp A (fpNegSet p n B) hz]; constructor
  · rintro ⟨x, hx, y, hy, hA, hB, hxy⟩
    refine ⟨x, hx, fpNeg p n y, fpNeg_lt hp n y, hA, ?_, hxy⟩
    unfold fpNegSet; rwa [fpNeg_neg hp hy]
  · rintro ⟨x, hx, w, hw, hA, hBw, hxw⟩
    exact ⟨x, hx, fpNeg p n w, fpNeg_lt hp n w, hA, hBw, by unfold fpSub; rw [fpNeg_neg hp hw]; exact hxw⟩

private theorem fpScale_succ_eq_add {p n : Nat} (hp : 1 ≤ p) (k x : Nat) :
    fpScale p n (k + 1) x = fpAdd p n (fpScale p n k x) x := by
  apply fpVec_ext hp n (fpScale_lt hp n _ _) (fpAdd_lt hp n _ _)
  intro i hi
  rw [fpCoord_scale hp hi, fpCoord_add hp hi, fpCoord_scale hp hi,
      Nat.add_mul, Nat.one_mul, Nat.add_mod, Nat.mod_eq_of_lt (fpCoord_lt hp x i)]

private theorem fpNeg_eq_scale_pred {p n : Nat} (hp : 1 ≤ p) (x : Nat) :
    fpNeg p n x = fpScale p n (p - 1) x := by
  apply fpVec_ext hp n (fpNeg_lt hp n x) (fpScale_lt hp n _ _)
  intro i hi; rw [fpCoord_neg hp hi, fpCoord_scale hp hi]
  have hlt := fpCoord_lt hp x i
  by_cases hc0 : fpCoord p x i = 0
  · rw [hc0]; simp
  · have hmul : ((p - 1) * fpCoord p x i + fpCoord p x i) % p = 0 := by
      rw [show (p - 1) * fpCoord p x i + fpCoord p x i = p * fpCoord p x i by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hp], Nat.mul_mod_right]
    have h0' : (((p - 1) * fpCoord p x i) % p + fpCoord p x i) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmul]
    have h1 := Nat.div_add_mod (((p - 1) * fpCoord p x i) % p + fpCoord p x i) p
    rw [h0', Nat.add_zero] at h1
    have hlt2 : (((p - 1) * fpCoord p x i) % p + fpCoord p x i) / p < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
      have := Nat.mod_lt ((p - 1) * fpCoord p x i) (by omega : 0 < p); omega
    have hne0 : (((p - 1) * fpCoord p x i) % p + fpCoord p x i) / p ≠ 0 := by
      intro hq; rw [hq, Nat.mul_zero] at h1; omega
    have hq1 : (((p - 1) * fpCoord p x i) % p + fpCoord p x i) / p = 1 := by
      have hpos := Nat.pos_of_ne_zero hne0
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hpos
    rw [hq1, Nat.mul_one] at h1
    rw [Nat.mod_eq_of_lt (by omega : p - fpCoord p x i < p)]; omega

theorem in2Asub2A_iff_diffset {p n : Nat} (hp : 1 ≤ p) (A : Nat → Bool) {v : Nat} (hv : v < p ^ n) :
    In2Asub2AFp p n A v ↔ fpDiffset p n (fpSumset p n A A) (fpSumset p n A A) v = true := by
  rw [fpDiffset_mem_iff hp _ _ hv]; unfold In2Asub2AFp; constructor
  · rintro ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, h1, h2, h3, h4, heq⟩
    refine ⟨fpAdd p n a1 a2, fpAdd_lt hp n a1 a2, fpAdd p n a3 a4, fpAdd_lt hp n a3 a4,
      (fpSumset_mem_iff hp A A (fpAdd_lt hp n a1 a2)).mpr ⟨a1, ha1, a2, ha2, h1, h2, rfl⟩,
      (fpSumset_mem_iff hp A A (fpAdd_lt hp n a3 a4)).mpr ⟨a3, ha3, a4, ha4, h3, h4, rfl⟩, heq⟩
  · rintro ⟨u, hu, w, hw, huA, hwA, heq⟩
    rcases (fpSumset_mem_iff hp A A hu).mp huA with ⟨a1, ha1, a2, ha2, h1, h2, hu_eq⟩
    rcases (fpSumset_mem_iff hp A A hw).mp hwA with ⟨a3, ha3, a4, ha4, h3, h4, hw_eq⟩
    exact ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, h1, h2, h3, h4, by rw [hu_eq, hw_eq, heq]⟩

/-- List nodup & subset cardinality helpers (zero Mathlib). -/
private theorem nodup_filter_fr {α : Type} (pred : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter pred).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd; simp only [List.filter_cons]
    cases pred a
    · exact nodup_filter_fr pred hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_fr pred hnd.2⟩

private theorem nodup_map_inj_fr {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj_fr hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy) hfy.symm ▸ hy)

private theorem nodup_length_le_fr {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hrec := nodup_length_le_fr hnd.2 (l2 := l2.erase a) fun x hx =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← h]; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    rw [List.length_erase_of_mem ha2] at hrec
    have hl2 : 1 ≤ l2.length := by cases l2 with | nil => cases ha2 | cons _ _ => simp
    simp only [List.length_cons]; omega

theorem setCardFp_le_of_subset {p n : Nat} {A B : Nat → Bool}
    (hsub : ∀ x < p ^ n, A x = true → B x = true) :
    setCardFp p n A ≤ setCardFp p n B := by
  unfold setCardFp
  apply nodup_length_le_fr (nodup_filter_fr A List.nodup_range)
  intro x hx; rw [List.mem_filter, List.mem_range] at hx ⊢
  exact ⟨hx.1, hsub x hx.1 hx.2⟩

theorem setCardFp_eq_of_iff {p n : Nat} {A B : Nat → Bool}
    (hiff : ∀ x < p ^ n, A x = true ↔ B x = true) :
    setCardFp p n A = setCardFp p n B :=
  Nat.le_antisymm
    (setCardFp_le_of_subset (fun x hx h => (hiff x hx).mp h))
    (setCardFp_le_of_subset (fun x hx h => (hiff x hx).mpr h))

theorem setCardFp_le_of_inj {p1 n1 p2 n2 : Nat} {A B : Nat → Bool} (f : Nat → Nat)
    (hmap : ∀ x < p1 ^ n1, A x = true → f x < p2 ^ n2 ∧ B (f x) = true)
    (hinj : ∀ x < p1 ^ n1, ∀ y < p1 ^ n1, A x = true → A y = true → f x = f y → x = y) :
    setCardFp p1 n1 A ≤ setCardFp p2 n2 B := by
  unfold setCardFp
  have hnd : (((List.range (p1 ^ n1)).filter A).map f).Nodup :=
    nodup_map_inj_fr (nodup_filter_fr A List.nodup_range) fun x hx y hy hxy => by
      rw [List.mem_filter, List.mem_range] at hx hy
      exact hinj x hx.1 y hy.1 hx.2 hy.2 hxy
  have hsub : ∀ z ∈ ((List.range (p1 ^ n1)).filter A).map f, z ∈ (List.range (p2 ^ n2)).filter B := by
    intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩
    rw [List.mem_filter, List.mem_range] at hx ⊢
    exact hmap x hx.1 hx.2
  have hle := nodup_length_le_fr hnd hsub
  rwa [List.length_map] at hle

/-- Cartesian product list length & nodup helper for `|L1| * |L2| ≤ |R1| * |R2|` via an injection. -/
private def prodList {α β : Type} (l1 : List α) (l2 : List β) : List (α × β) :=
  l1.flatMap (fun a => l2.map (fun b => (a, b)))

private theorem prodList_length {α β : Type} (l1 : List α) (l2 : List β) :
    (prodList l1 l2).length = l1.length * l2.length := by
  unfold prodList; induction l1 with
  | nil => simp
  | cons _ t ih => simp [List.flatMap_cons, List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

private theorem prodList_nodup {α β : Type} {l1 : List α} {l2 : List β}
    (h1 : l1.Nodup) (h2 : l2.Nodup) : (prodList l1 l2).Nodup := by
  unfold prodList; induction l1 with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h1; simp only [List.flatMap_cons]; rw [List.nodup_append]
    refine ⟨nodup_map_inj_fr h2 (fun _ _ _ _ h => (Prod.mk.inj h).2), ih h1.2, ?_⟩
    intro p1 hp1 p2 hp2 heq; subst heq
    simp only [List.mem_map] at hp1; simp only [List.mem_flatMap, List.mem_map] at hp2
    rcases hp1 with ⟨b1, _, rfl⟩; rcases hp2 with ⟨a2, ha2, b2, _, he⟩
    exact h1.1 ((Prod.mk.inj he).1 ▸ ha2)

private theorem prodList_mem_iff {α β : Type} {l1 : List α} {l2 : List β} {a : α} {b : β} :
    (a, b) ∈ prodList l1 l2 ↔ a ∈ l1 ∧ b ∈ l2 := by
  unfold prodList; simp only [List.mem_flatMap, List.mem_map]; constructor
  · rintro ⟨a', ha', b', hb', h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl⟩

private theorem prod_card_le_of_inj {l1 l2 r1 r2 : List Nat} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (Φ : Nat × Nat → Nat × Nat)
    (hmap : ∀ a ∈ l1, ∀ b ∈ l2, (Φ (a, b)).1 ∈ r1 ∧ (Φ (a, b)).2 ∈ r2)
    (hinj : ∀ a1 ∈ l1, ∀ b1 ∈ l2, ∀ a2 ∈ l1, ∀ b2 ∈ l2, Φ (a1, b1) = Φ (a2, b2) → a1 = a2 ∧ b1 = b2) :
    l1.length * l2.length ≤ r1.length * r2.length := by
  have hnd : ((prodList l1 l2).map Φ).Nodup :=
    nodup_map_inj_fr (prodList_nodup h1 h2) fun p1 hp1 p2 hp2 heq => by
      rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
      rw [prodList_mem_iff] at hp1 hp2
      rcases hinj a1 hp1.1 b1 hp1.2 a2 hp2.1 b2 hp2.2 heq with ⟨rfl, rfl⟩; rfl
  have hsub : ∀ q ∈ (prodList l1 l2).map Φ, q ∈ prodList r1 r2 := by
    intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨⟨a, b⟩, hab, rfl⟩
    rw [prodList_mem_iff] at hab
    have hm := hmap a hab.1 b hab.2
    exact prodList_mem_iff.mpr hm
  have hle := nodup_length_le_fr hnd hsub
  rwa [List.length_map, prodList_length, prodList_length] at hle

theorem setCardFp_translate_eq {p n : Nat} (hp : 1 ≤ p) (A : Nat → Bool) (c : Nat) :
    setCardFp p n (fun x => A (fpSub p n x c)) = setCardFp p n A := by
  rw [setCardFp_eq_sumNat, setCardFp_eq_sumNat]
  exact sumNat_fp_translate hp n (fpNeg p n c) (fun z => if A z then 1 else 0)

theorem setCardFp_pos_iff {p n : Nat} (A : Nat → Bool) :
    0 < setCardFp p n A ↔ ∃ x < p ^ n, A x = true := by
  unfold setCardFp; constructor
  · intro h
    cases hl : (List.range (p ^ n)).filter A with
    | nil => rw [hl] at h; simp at h
    | cons x _ =>
      have hm : x ∈ (List.range (p ^ n)).filter A := by rw [hl]; exact List.mem_cons_self ..
      rw [List.mem_filter, List.mem_range] at hm; exact ⟨x, hm.1, hm.2⟩
  · rintro ⟨x, hx, hAx⟩
    have hm : x ∈ (List.range (p ^ n)).filter A := List.mem_filter.mpr ⟨List.mem_range.mpr hx, hAx⟩
    cases hl : (List.range (p ^ n)).filter A with
    | nil => rw [hl] at hm; cases hm
    | cons _ _ => simp

/-! ### Section 2: Ruzsa Triangle Inequality, Petridis Plünnecke–Ruzsa, & Ruzsa Covering on `𝔽_p^n` -/

/-- **Ruzsa Triangle Inequality on `𝔽_p^n`**:
    `|X| * |U - V| ≤ |U + X| * |V + X|` for EVERY `p ≥ 1`, `n`, and `X, U, V ⊆ 𝔽_p^n`. -/
theorem ruzsa_triangle_inequality_fp {p n : Nat} (hp : 1 ≤ p) (X U V : Nat → Bool) :
    setCardFp p n X * setCardFp p n (fpDiffset p n U V) ≤
    setCardFp p n (fpSumset p n U X) * setCardFp p n (fpSumset p n V X) := by
  let N := p ^ n
  let uRep (d : Nat) : Nat :=
    match (List.range N).find? (fun u => U u && V (fpSub p n u d)) with
    | some u => u
    | none => 0
  have huRep : ∀ d < N, fpDiffset p n U V d = true →
      uRep d < N ∧ U (uRep d) = true ∧ V (fpSub p n (uRep d) d) = true := by
    intro d _ hd
    unfold fpDiffset at hd; rw [List.any_eq_true] at hd
    rcases hd with ⟨u0, hu0, hUV⟩
    unfold uRep
    cases hfind : (List.range N).find? (fun u => U u && V (fpSub p n u d)) with
    | none =>
      have hfalse := List.find?_eq_none.mp hfind u0 hu0
      rw [hUV] at hfalse; exact absurd rfl hfalse
    | some u =>
      have hm := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      exact ⟨List.mem_range.mp hm, ((Bool.and_eq_true ..).mp hpred).1, ((Bool.and_eq_true ..).mp hpred).2⟩
  let Φ : Nat × Nat → Nat × Nat := fun xd =>
    (fpAdd p n (uRep xd.2) xd.1, fpAdd p n (fpSub p n (uRep xd.2) xd.2) xd.1)
  unfold setCardFp
  refine prod_card_le_of_inj (nodup_filter_fr X List.nodup_range)
    (nodup_filter_fr (fpDiffset p n U V) List.nodup_range) Φ ?_ ?_
  · intro x hx d hd
    rw [List.mem_filter, List.mem_range] at hx hd
    obtain ⟨hu_lt, hUu, hVv⟩ := huRep d hd.1 hd.2
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (fpAdd_lt hp n _ _), ?_⟩,
            List.mem_filter.mpr ⟨List.mem_range.mpr (fpAdd_lt hp n _ _), ?_⟩⟩
    · exact (fpSumset_mem_iff hp U X (fpAdd_lt hp n _ _)).mpr ⟨uRep d, hu_lt, x, hx.1, hUu, hx.2, rfl⟩
    · exact (fpSumset_mem_iff hp V X (fpAdd_lt hp n _ _)).mpr ⟨fpSub p n (uRep d) d, fpSub_lt hp n _ _, x, hx.1, hVv, hx.2, rfl⟩
  · intro x1 hx1 d1 hd1 x2 hx2 d2 hd2 heq
    rw [List.mem_filter, List.mem_range] at hx1 hd1 hx2 hd2
    rcases Prod.mk.inj heq with ⟨he1, he2⟩
    -- Recover `d1 = d2` from `(u_d + x) - ((u_d - d) + x) = d`!
    have hdiff_id : ∀ d < N, ∀ x : Nat, fpSub p n (fpAdd p n (uRep d) x) (fpAdd p n (fpSub p n (uRep d) d) x) = d := by
      intro d hd x; unfold fpSub
      calc fpAdd p n (fpAdd p n (uRep d) x) (fpNeg p n (fpAdd p n (fpAdd p n (uRep d) (fpNeg p n d)) x))
          = fpAdd p n (fpAdd p n (uRep d) x) (fpAdd p n (fpAdd p n (fpNeg p n (uRep d)) d) (fpNeg p n x)) := by
              rw [fpNeg_add hp, fpNeg_add hp, fpNeg_neg hp hd]
        _ = fpAdd p n (fpAdd p n (uRep d) (fpAdd p n (fpNeg p n (uRep d)) d)) (fpAdd p n x (fpNeg p n x)) := by
              rw [fpAdd_assoc hp, ← fpAdd_assoc hp n x, fpAdd_comm hp n x (fpAdd p n (fpNeg p n (uRep d)) d),
                  fpAdd_assoc hp n (fpAdd p n (fpNeg p n (uRep d)) d) x (fpNeg p n x), ← fpAdd_assoc hp]
        _ = fpAdd p n (fpAdd p n (fpAdd p n (uRep d) (fpNeg p n (uRep d))) d) (fpAdd p n x (fpNeg p n x)) := by
              rw [← fpAdd_assoc hp n (uRep d)]
        _ = d := by rw [fpAdd_neg hp, fpAdd_neg hp, fpZero_add hp hd, fpAdd_zero hp hd]
    have hd_eq : d1 = d2 := by
      rw [← hdiff_id d1 hd1.1 x1, ← hdiff_id d2 hd2.1 x2, he1, he2]
    subst hd_eq
    have hx_eq : x1 = x2 := by
      have := congrArg (fun w => fpSub p n w (uRep d1)) he1
      rwa [fpSub_add_left_cancel hp hx1.1, fpSub_add_left_cancel hp hx2.1] at this
    exact ⟨hx_eq, rfl⟩

/-- Elementary `Nat` well-ordering: every nonempty predicate on `Nat` has a minimum. -/
private theorem nat_exists_min (P : Nat → Prop) (h : ∃ m, P m) :
    ∃ m0, P m0 ∧ ∀ m, P m → m0 ≤ m := by
  have hgen : ∀ k, (∃ m ≤ k, P m) → ∃ m0, P m0 ∧ ∀ m, P m → m0 ≤ m := by
    intro k; induction k with
    | zero =>
      rintro ⟨m, hm, hPm⟩
      have h0 : m = 0 := by omega
      subst h0; exact ⟨0, hPm, fun _ _ => Nat.zero_le _⟩
    | succ s ih =>
      rintro ⟨m, hm, hPm⟩
      by_cases hex : ∃ m' ≤ s, P m'
      · exact ih hex
      · refine ⟨m, hPm, fun y hy => ?_⟩
        by_cases hy_le : y ≤ s
        · exact absurd ⟨y, hy_le, hy⟩ hex
        · omega
  rcases h with ⟨m, hPm⟩
  exact hgen m ⟨m, Nat.le_refl m, hPm⟩

private theorem dvd_fact_of_le {b N : Nat} (hb1 : 1 ≤ b) (hbN : b ≤ N) : b ∣ fact N := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases he : b = m + 1
    · subst he; exact ⟨fact m, rfl⟩
    · rcases ih (by omega) with ⟨q, hq⟩
      exact ⟨(m + 1) * q, by unfold fact; rw [hq]; ac_rfl⟩

/-- **Petridis (2012) Lemma on `𝔽_p^n`**:
    For EVERY `p ≥ 1`, `n`, and nonempty `A, B ⊆ 𝔽_p^n`, there exists a nonempty subset `X ⊆ A`
    satisfying `|X + B| * |A| ≤ |A + B| * |X|` AND, for EVERY `C ⊆ 𝔽_p^n`:
    `|X + B + C| * |X| ≤ |X + B| * |X + C|`. -/
theorem petridis_lemma_fp {p n : Nat} (hp : 1 ≤ p) (A B : Nat → Bool)
    (hA : 0 < setCardFp p n A) :
    ∃ X : Nat → Bool,
      (∀ x < p ^ n, X x = true → A x = true) ∧
      0 < setCardFp p n X ∧
      setCardFp p n (fpSumset p n X B) * setCardFp p n A ≤ setCardFp p n (fpSumset p n A B) * setCardFp p n X ∧
      ∀ C : Nat → Bool,
        setCardFp p n (fpSumset p n (fpSumset p n X B) C) * setCardFp p n X ≤
        setCardFp p n (fpSumset p n X B) * setCardFp p n (fpSumset p n X C) := by
  let N := p ^ n
  let D := fact N
  have hD_pos : 0 < D := fact_pos N
  -- Minimize `|X + B| * (N! / |X|)` over all nonempty subsets `X ⊆ A`!
  let P (val : Nat) : Prop :=
    ∃ X : Nat → Bool,
      (∀ x < N, X x = true → A x = true) ∧
      0 < setCardFp p n X ∧
      setCardFp p n (fpSumset p n X B) * (D / setCardFp p n X) = val
  have hP_ne : ∃ val, P val := ⟨_, A, (fun _ _ h => h), hA, rfl⟩
  obtain ⟨val0, ⟨X, hX_sub, hX_pos, hX_val⟩, hval_min⟩ := nat_exists_min P hP_ne
  -- Cross-multiplied minimality: `∀ nonempty Y ⊆ A, |X + B| * |Y| ≤ |Y + B| * |X|`!
  have hmin : ∀ Y : Nat → Bool, (∀ y < N, Y y = true → A y = true) → 0 < setCardFp p n Y →
      setCardFp p n (fpSumset p n X B) * setCardFp p n Y ≤
      setCardFp p n (fpSumset p n Y B) * setCardFp p n X := by
    intro Y hY_sub hY_pos
    have hle_val : val0 ≤ setCardFp p n (fpSumset p n Y B) * (D / setCardFp p n Y) :=
      hval_min _ ⟨Y, hY_sub, hY_pos, rfl⟩
    rw [← hX_val] at hle_val
    have hdX : setCardFp p n X ∣ D := dvd_fact_of_le hX_pos (setCardFp_le p n X)
    have hdY : setCardFp p n Y ∣ D := dvd_fact_of_le hY_pos (setCardFp_le p n Y)
    have hmulX : setCardFp p n X * (D / setCardFp p n X) = D := Nat.mul_div_cancel' hdX
    have hmulY : setCardFp p n Y * (D / setCardFp p n Y) = D := Nat.mul_div_cancel' hdY
    have hbig : setCardFp p n (fpSumset p n X B) * setCardFp p n Y * D ≤
        setCardFp p n (fpSumset p n Y B) * setCardFp p n X * D := by
      calc setCardFp p n (fpSumset p n X B) * setCardFp p n Y * D
          = setCardFp p n (fpSumset p n X B) * setCardFp p n Y * (setCardFp p n X * (D / setCardFp p n X)) := by rw [hmulX]
        _ = (setCardFp p n (fpSumset p n X B) * (D / setCardFp p n X)) * (setCardFp p n X * setCardFp p n Y) := by ac_rfl
        _ ≤ (setCardFp p n (fpSumset p n Y B) * (D / setCardFp p n Y)) * (setCardFp p n X * setCardFp p n Y) :=
            Nat.mul_le_mul_right _ hle_val
        _ = setCardFp p n (fpSumset p n Y B) * setCardFp p n X * (setCardFp p n Y * (D / setCardFp p n Y)) := by ac_rfl
        _ = setCardFp p n (fpSumset p n Y B) * setCardFp p n X * D := by rw [hmulY]
    exact Nat.le_of_mul_le_mul_right hbig hD_pos
  refine ⟨X, hX_sub, hX_pos, hmin A (fun _ _ h => h) hA, ?_⟩
  -- Induction on `m = setCardFp p n C`!
  have hind : ∀ (m : Nat) (C : Nat → Bool), setCardFp p n C = m →
      setCardFp p n (fpSumset p n (fpSumset p n X B) C) * setCardFp p n X ≤
      setCardFp p n (fpSumset p n X B) * setCardFp p n (fpSumset p n X C) := by
    intro m; induction m with
    | zero =>
      intro C hC0
      have hC_empty : ∀ c < N, C c = false := by
        intro c hc; cases h' : C c
        · rfl
        · have : 0 < setCardFp p n C := (setCardFp_pos_iff C).mpr ⟨c, hc, h'⟩; omega
      have hLHS0 : setCardFp p n (fpSumset p n (fpSumset p n X B) C) = 0 := by
        by_cases hp0 : 0 < setCardFp p n (fpSumset p n (fpSumset p n X B) C)
        · rcases (setCardFp_pos_iff _).mp hp0 with ⟨z, hz, hzm⟩
          rcases (fpSumset_mem_iff hp _ C hz).mp hzm with ⟨_, _, c, hc, _, hCc, _⟩
          rw [hC_empty c hc] at hCc; cases hCc
        · omega
      rw [hLHS0, Nat.zero_mul]; exact Nat.zero_le _
    | succ m' ih =>
      intro C hCm
      obtain ⟨c0, hc0, hCc0⟩ := (setCardFp_pos_iff C).mp (by omega : 0 < setCardFp p n C)
      let C' : Nat → Bool := fun z => C z && (z != c0)
      have hC'_card : setCardFp p n C' = m' := by
        have hpart : setCardFp p n C = setCardFp p n C' + 1 := by
          rw [setCardFp_eq_sumNat, setCardFp_eq_sumNat]
          have hgen : ∀ (l : List Nat), l.Nodup → c0 ∈ l →
              sumNat l (fun z => if C z then 1 else 0) = sumNat l (fun z => if C' z then 1 else 0) + 1 := by
            intro l; induction l with
            | nil => intro _ hm; cases hm
            | cons a t iht =>
              intro hnd hm; rw [List.nodup_cons] at hnd
              simp only [sumNat_cons]
              rcases List.mem_cons.mp hm with rfl | ht
              · have hrest : sumNat t (fun z => if C z then 1 else 0) = sumNat t (fun z => if C' z then 1 else 0) :=
                  sumNat_congr t _ _ fun z hz => by
                    have hne : z ≠ c0 := fun h => hnd.1 (h ▸ hz)
                    dsimp only [C']; simp [hne]
                simp only [C', hCc0, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hrest]
                omega
              · have hne : a ≠ c0 := fun h => hnd.1 (h ▸ ht)
                have hrec := iht hnd.2 ht
                have hpt : (if C' a = true then 1 else 0) = (if C a = true then 1 else 0) := by
                  dsimp only [C']; simp [hne]
                rw [hpt]; omega
          exact hgen (List.range N) List.nodup_range (List.mem_range.mpr hc0)
        omega
      have hih := ih C' hC'_card
      -- Partition `X + C` into `(X + C') ⊔ ((X \ Z) + c0)` where `Z = {x ∈ X : x + c0 ∈ X + C'}`!
      let Z : Nat → Bool := fun x => X x && fpSumset p n X C' (fpAdd p n x c0)
      have hZ_sub_X : ∀ x < N, Z x = true → X x = true := fun x _ h => ((Bool.and_eq_true ..).mp h).1
      have hZ_le_X : setCardFp p n Z ≤ setCardFp p n X := setCardFp_le_of_subset hZ_sub_X
      -- Exact size of `X + C`: `|X + C| = |X + C'| + (|X| - |Z|)`!
      have hXC_card : setCardFp p n (fpSumset p n X C) = setCardFp p n (fpSumset p n X C') + (setCardFp p n X - setCardFp p n Z) := by
        let NewXC : Nat → Bool := fun w => fpSumset p n X C w && !fpSumset p n X C' w
        have hsplit : setCardFp p n (fpSumset p n X C) = setCardFp p n (fpSumset p n X C') + setCardFp p n NewXC := by
          rw [setCardFp_eq_sumNat, setCardFp_eq_sumNat, setCardFp_eq_sumNat, ← sumNat_add]
          apply sumNat_congr; intro w hw
          have hw_lt : w < N := List.mem_range.mp hw
          dsimp only [NewXC]
          by_cases h1 : fpSumset p n X C' w = true
          · have h2 : fpSumset p n X C w = true := by
              rcases (fpSumset_mem_iff hp X C' hw_lt).mp h1 with ⟨x, hx, c, hc, hXx, hC'c, heq⟩
              exact (fpSumset_mem_iff hp X C hw_lt).mpr ⟨x, hx, c, hc, hXx, ((Bool.and_eq_true ..).mp hC'c).1, heq⟩
            simp [h1, h2]
          · have h1f : fpSumset p n X C' w = false := by cases hb : fpSumset p n X C' w; rfl; exact absurd hb h1
            by_cases h2 : fpSumset p n X C w = true <;> simp [h1f, h2]
        -- Bijection `x ↦ x + c0` between `X \ Z` and `NewXC`!
        let XmZ : Nat → Bool := fun x => X x && !Z x
        have hXmZ_card : setCardFp p n XmZ + setCardFp p n Z = setCardFp p n X := by
          rw [setCardFp_eq_sumNat, setCardFp_eq_sumNat, setCardFp_eq_sumNat, ← sumNat_add]
          apply sumNat_congr; intro x _
          dsimp only [XmZ, Z]
          by_cases h1 : X x = true <;> by_cases h2 : fpSumset p n X C' (fpAdd p n x c0) = true <;> simp [h1, h2]
        have hNew_eq : setCardFp p n NewXC = setCardFp p n XmZ := by
          apply Nat.le_antisymm
          · refine setCardFp_le_of_inj (fun w => fpSub p n w c0) ?_ ?_
            · intro w hw hNw
              have hC_w := ((Bool.and_eq_true ..).mp hNw).1
              have hnotC'_w : fpSumset p n X C' w = false := Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true ..).mp hNw).2
              rcases (fpSumset_mem_iff hp X C hw).mp hC_w with ⟨x, hx, c, hc, hXx, hCc, hxc⟩
              have hc_eq : c = c0 := by
                by_cases he : c = c0
                · exact he
                · have hC'c : C' c = true := by dsimp only [C']; rw [hCc]; simp [he]
                  have hmem := (fpSumset_mem_iff hp X C' hw).mpr ⟨x, hx, c, hc, hXx, hC'c, hxc⟩
                  rw [hnotC'_w] at hmem; cases hmem
              rw [hc_eq] at hxc
              have hsub_eq : fpSub p n w c0 = x := by rw [← hxc, fpAdd_sub_cancel hp hx]
              refine ⟨fpSub_lt hp n w c0, ?_⟩
              rw [hsub_eq]; dsimp only [XmZ, Z]; rw [hXx, hxc, hnotC'_w]; rfl
            · intro w1 hw1 w2 hw2 _ _ heq
              have := congrArg (fun u => fpAdd p n u c0) heq
              rwa [fpSub_add_cancel hp hw1, fpSub_add_cancel hp hw2] at this
          · refine setCardFp_le_of_inj (fun x => fpAdd p n x c0) ?_ ?_
            · intro x hx hXm
              have hXx := ((Bool.and_eq_true ..).mp hXm).1
              have hnotZ : Z x = false := Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true ..).mp hXm).2
              have hnotXC' : fpSumset p n X C' (fpAdd p n x c0) = false := by
                dsimp only [Z] at hnotZ; rw [hXx] at hnotZ; simpa using hnotZ
              refine ⟨fpAdd_lt hp n x c0, ?_⟩
              dsimp only [NewXC]
              have hmem := (fpSumset_mem_iff hp X C (fpAdd_lt hp n x c0)).mpr ⟨x, hx, c0, hc0, hXx, hCc0, rfl⟩
              rw [hmem, hnotXC']; rfl
            · intro x1 hx1 x2 hx2 _ _ heq
              have := congrArg (fun u => fpSub p n u c0) heq
              rwa [fpAdd_sub_cancel hp hx1, fpAdd_sub_cancel hp hx2] at this
        omega
      -- Upper bound on `|(X + B + C) \ (X + B + C')| ≤ |X + B| - |Z + B|`!
      have hZB_le_XB : setCardFp p n (fpSumset p n Z B) ≤ setCardFp p n (fpSumset p n X B) :=
        setCardFp_le_of_subset fun w hw h => by
          rcases (fpSumset_mem_iff hp Z B hw).mp h with ⟨z, hz, b, hb, hZz, hBb, heq⟩
          exact (fpSumset_mem_iff hp X B hw).mpr ⟨z, hz, b, hb, hZ_sub_X z hz hZz, hBb, heq⟩
      have hXBC_le : setCardFp p n (fpSumset p n (fpSumset p n X B) C) ≤
          setCardFp p n (fpSumset p n (fpSumset p n X B) C') +
          (setCardFp p n (fpSumset p n X B) - setCardFp p n (fpSumset p n Z B)) := by
        let NewXBC : Nat → Bool := fun w =>
          fpSumset p n (fpSumset p n X B) C w && !fpSumset p n (fpSumset p n X B) C' w
        have hsplit : setCardFp p n (fpSumset p n (fpSumset p n X B) C) =
            setCardFp p n (fpSumset p n (fpSumset p n X B) C') + setCardFp p n NewXBC := by
          rw [setCardFp_eq_sumNat, setCardFp_eq_sumNat, setCardFp_eq_sumNat, ← sumNat_add]
          apply sumNat_congr; intro w hw
          have hw_lt : w < N := List.mem_range.mp hw
          dsimp only [NewXBC]
          by_cases h1 : fpSumset p n (fpSumset p n X B) C' w = true
          · have h2 : fpSumset p n (fpSumset p n X B) C w = true := by
              rcases (fpSumset_mem_iff hp _ C' hw_lt).mp h1 with ⟨u, hu, c, hc, hXB, hC'c, heq⟩
              exact (fpSumset_mem_iff hp _ C hw_lt).mpr ⟨u, hu, c, hc, hXB, ((Bool.and_eq_true ..).mp hC'c).1, heq⟩
            simp [h1, h2]
          · have h1f : fpSumset p n (fpSumset p n X B) C' w = false := by cases hb : fpSumset p n (fpSumset p n X B) C' w; rfl; exact absurd hb h1
            by_cases h2 : fpSumset p n (fpSumset p n X B) C w = true <;> simp [h1f, h2]
        let XBmZB : Nat → Bool := fun u => fpSumset p n X B u && !fpSumset p n Z B u
        have hXBmZB_card : setCardFp p n XBmZB + setCardFp p n (fpSumset p n Z B) = setCardFp p n (fpSumset p n X B) := by
          rw [setCardFp_eq_sumNat, setCardFp_eq_sumNat, setCardFp_eq_sumNat, ← sumNat_add]
          apply sumNat_congr; intro u hu
          have hu_lt : u < N := List.mem_range.mp hu
          dsimp only [XBmZB]
          by_cases h1 : fpSumset p n Z B u = true
          · have h2 : fpSumset p n X B u = true := by
              rcases (fpSumset_mem_iff hp Z B hu_lt).mp h1 with ⟨z, hz, b, hb, hZz, hBb, heq⟩
              exact (fpSumset_mem_iff hp X B hu_lt).mpr ⟨z, hz, b, hb, hZ_sub_X z hz hZz, hBb, heq⟩
            simp [h1, h2]
          · have h1f : fpSumset p n Z B u = false := by cases hb : fpSumset p n Z B u; rfl; exact absurd hb h1
            by_cases h2 : fpSumset p n X B u = true <;> simp [h1f, h2]
        have hNew_le : setCardFp p n NewXBC ≤ setCardFp p n XBmZB := by
          refine setCardFp_le_of_inj (fun w => fpSub p n w c0) ?_ ?_
          · intro w hw hNw
            have hC_w := ((Bool.and_eq_true ..).mp hNw).1
            have hnotC'_w : fpSumset p n (fpSumset p n X B) C' w = false :=
              Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true ..).mp hNw).2
            rcases (fpSumset_mem_iff hp _ C hw).mp hC_w with ⟨u, hu, c, hc, hXBu, hCc, huc⟩
            have hc_eq : c = c0 := by
              by_cases he : c = c0
              · exact he
              · have hC'c : C' c = true := by dsimp only [C']; rw [hCc]; simp [he]
                have hmem := (fpSumset_mem_iff hp _ C' hw).mpr ⟨u, hu, c, hc, hXBu, hC'c, huc⟩
                rw [hnotC'_w] at hmem; cases hmem
            rw [hc_eq] at huc
            have hsub_eq : fpSub p n w c0 = u := by rw [← huc, fpAdd_sub_cancel hp hu]
            refine ⟨fpSub_lt hp n w c0, ?_⟩
            rw [hsub_eq]; dsimp only [XBmZB]; rw [hXBu]
            -- Prove `u ∉ Z + B`: if `u = z + b` with `z ∈ Z`, then `z + c0 = x' + c'` so `w = (x' + b) + c' ∈ X + B + C'`!
            have hnotZB : fpSumset p n Z B u = false := by
              cases hzb : fpSumset p n Z B u
              · rfl
              · exfalso
                rcases (fpSumset_mem_iff hp Z B hu).mp hzb with ⟨z, hz, b, hb, hZz, hBb, hzb_eq⟩
                have hzc0 : fpSumset p n X C' (fpAdd p n z c0) = true := ((Bool.and_eq_true ..).mp hZz).2
                rcases (fpSumset_mem_iff hp X C' (fpAdd_lt hp n z c0)).mp hzc0 with ⟨x', hx', c', hc', hXx', hC'c', hzc_eq⟩
                have hw_eq : fpAdd p n (fpAdd p n x' b) c' = w := by
                  calc fpAdd p n (fpAdd p n x' b) c'
                      = fpAdd p n (fpAdd p n x' c') b := by rw [fpAdd_assoc hp, fpAdd_comm hp n b c', ← fpAdd_assoc hp]
                    _ = fpAdd p n (fpAdd p n z c0) b := by rw [hzc_eq]
                    _ = fpAdd p n (fpAdd p n z b) c0 := by rw [fpAdd_assoc hp, fpAdd_comm hp n c0 b, ← fpAdd_assoc hp]
                    _ = fpAdd p n u c0 := by rw [hzb_eq]
                    _ = w := huc
                have hxb : fpSumset p n X B (fpAdd p n x' b) = true :=
                  (fpSumset_mem_iff hp X B (fpAdd_lt hp n x' b)).mpr ⟨x', hx', b, hb, hXx', hBb, rfl⟩
                have hmem := (fpSumset_mem_iff hp _ C' hw).mpr ⟨fpAdd p n x' b, fpAdd_lt hp n x' b, c', hc', hxb, hC'c', hw_eq⟩
                rw [hnotC'_w] at hmem; cases hmem
            rw [hnotZB]; rfl
          · intro w1 hw1 w2 hw2 _ _ heq
            have := congrArg (fun u => fpAdd p n u c0) heq
            rwa [fpSub_add_cancel hp hw1, fpSub_add_cancel hp hw2] at this
        omega
      -- Minimality of `X` on `Z ⊆ X ⊆ A`: `|X + B| * |Z| ≤ |Z + B| * |X|` (holds trivially if `|Z| = 0` too)!
      have hminZ : setCardFp p n (fpSumset p n X B) * setCardFp p n Z ≤
          setCardFp p n (fpSumset p n Z B) * setCardFp p n X := by
        by_cases hZ0 : setCardFp p n Z = 0
        · rw [hZ0, Nat.mul_zero]; exact Nat.zero_le _
        · exact hmin Z (fun y hy hZy => hX_sub y hy (hZ_sub_X y hy hZy)) (by omega)
      -- Combine!
      have hdiff_ineq : (setCardFp p n (fpSumset p n X B) - setCardFp p n (fpSumset p n Z B)) * setCardFp p n X ≤
          setCardFp p n (fpSumset p n X B) * (setCardFp p n X - setCardFp p n Z) := by
        have h1 : (setCardFp p n (fpSumset p n X B) - setCardFp p n (fpSumset p n Z B)) * setCardFp p n X +
            setCardFp p n (fpSumset p n Z B) * setCardFp p n X =
            setCardFp p n (fpSumset p n X B) * setCardFp p n X := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hZB_le_XB]
        have h2 : setCardFp p n (fpSumset p n X B) * (setCardFp p n X - setCardFp p n Z) +
            setCardFp p n (fpSumset p n X B) * setCardFp p n Z =
            setCardFp p n (fpSumset p n X B) * setCardFp p n X := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hZ_le_X]
        omega
      calc setCardFp p n (fpSumset p n (fpSumset p n X B) C) * setCardFp p n X
          ≤ (setCardFp p n (fpSumset p n (fpSumset p n X B) C') +
             (setCardFp p n (fpSumset p n X B) - setCardFp p n (fpSumset p n Z B))) * setCardFp p n X :=
            Nat.mul_le_mul_right _ hXBC_le
        _ = setCardFp p n (fpSumset p n (fpSumset p n X B) C') * setCardFp p n X +
            (setCardFp p n (fpSumset p n X B) - setCardFp p n (fpSumset p n Z B)) * setCardFp p n X :=
            Nat.add_mul ..
        _ ≤ setCardFp p n (fpSumset p n X B) * setCardFp p n (fpSumset p n X C') +
            setCardFp p n (fpSumset p n X B) * (setCardFp p n X - setCardFp p n Z) :=
            Nat.add_le_add hih hdiff_ineq
        _ = setCardFp p n (fpSumset p n X B) *
            (setCardFp p n (fpSumset p n X C') + (setCardFp p n X - setCardFp p n Z)) :=
            (Nat.mul_add ..).symm
        _ = setCardFp p n (fpSumset p n X B) * setCardFp p n (fpSumset p n X C) := by rw [← hXC_card]
  intro C; exact hind (setCardFp p n C) C rfl

/-- **Plünnecke–Ruzsa Inequality on `𝔽_p^n` (All Primes `p ≥ 2`, All `k, l : Nat`)**:
    If `|A + A| ≤ K * |A|` (`0 < |A|`), then `|kA - lA| ≤ K^(k + l) * |A|`! -/
theorem plunnecke_ruzsa_fp {p n K : Nat} (hp : 1 ≤ p) (A : Nat → Bool)
    (hA : 0 < setCardFp p n A) (hK : setCardFp p n (fpSumset p n A A) ≤ K * setCardFp p n A) :
    ∀ k l : Nat,
      setCardFp p n (fpDiffset p n (fpIterSum p n A k) (fpIterSum p n A l)) ≤
      K ^ (k + l) * setCardFp p n A := by
  obtain ⟨X, hX_sub, hX_pos, hXA_le, hpet⟩ := petridis_lemma_fp hp A A hA
  have hX_le_A : setCardFp p n X ≤ setCardFp p n A := setCardFp_le_of_subset hX_sub
  have hXA_K : setCardFp p n (fpSumset p n X A) ≤ K * setCardFp p n X := by
    have h1 : setCardFp p n (fpSumset p n X A) * setCardFp p n A ≤ (K * setCardFp p n X) * setCardFp p n A := by
      calc setCardFp p n (fpSumset p n X A) * setCardFp p n A
          ≤ setCardFp p n (fpSumset p n A A) * setCardFp p n X := hXA_le
        _ ≤ (K * setCardFp p n A) * setCardFp p n X := Nat.mul_le_mul_right _ hK
        _ = (K * setCardFp p n X) * setCardFp p n A := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h1 hA
  -- Induction: `|X + mA| ≤ K^m * |X|` for every `m : Nat`!
  have hXm : ∀ m : Nat, setCardFp p n (fpSumset p n X (fpIterSum p n A m)) ≤ K ^ m * setCardFp p n X := by
    intro m; induction m with
    | zero =>
      have heq : setCardFp p n (fpSumset p n X (fpIterSum p n A 0)) = setCardFp p n X :=
        setCardFp_eq_of_iff fun z hz => by
          rw [fpSumset_comm_iff hp X _ hz, fpIterSum_zero_sumset_iff hp A X hz]
      rw [heq, Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
    | succ s ih =>
      have hassoc : setCardFp p n (fpSumset p n X (fpIterSum p n A (s + 1))) =
          setCardFp p n (fpSumset p n (fpSumset p n X A) (fpIterSum p n A s)) :=
        setCardFp_eq_of_iff fun z hz => (fpSumset_assoc_iff hp X A (fpIterSum p n A s) hz).symm
      rw [hassoc]
      have hmul : setCardFp p n (fpSumset p n (fpSumset p n X A) (fpIterSum p n A s)) * setCardFp p n X ≤
          (K ^ (s + 1) * setCardFp p n X) * setCardFp p n X := by
        calc setCardFp p n (fpSumset p n (fpSumset p n X A) (fpIterSum p n A s)) * setCardFp p n X
            ≤ setCardFp p n (fpSumset p n X A) * setCardFp p n (fpSumset p n X (fpIterSum p n A s)) := hpet (fpIterSum p n A s)
          _ ≤ (K * setCardFp p n X) * (K ^ s * setCardFp p n X) := Nat.mul_le_mul hXA_K ih
          _ = (K ^ (s + 1) * setCardFp p n X) * setCardFp p n X := by rw [Nat.pow_succ]; ac_rfl
      exact Nat.le_of_mul_le_mul_right hmul hX_pos
  intro k l
  have htri := ruzsa_triangle_inequality_fp (n := n) hp X (fpIterSum p n A k) (fpIterSum p n A l)
  have hc1 : setCardFp p n (fpSumset p n (fpIterSum p n A k) X) = setCardFp p n (fpSumset p n X (fpIterSum p n A k)) :=
    setCardFp_eq_of_iff fun z hz => fpSumset_comm_iff hp _ X hz
  have hc2 : setCardFp p n (fpSumset p n (fpIterSum p n A l) X) = setCardFp p n (fpSumset p n X (fpIterSum p n A l)) :=
    setCardFp_eq_of_iff fun z hz => fpSumset_comm_iff hp _ X hz
  rw [hc1, hc2] at htri
  have hmul : setCardFp p n X * setCardFp p n (fpDiffset p n (fpIterSum p n A k) (fpIterSum p n A l)) ≤
      setCardFp p n X * (K ^ (k + l) * setCardFp p n A) := by
    calc setCardFp p n X * setCardFp p n (fpDiffset p n (fpIterSum p n A k) (fpIterSum p n A l))
        ≤ setCardFp p n (fpSumset p n X (fpIterSum p n A k)) * setCardFp p n (fpSumset p n X (fpIterSum p n A l)) := htri
      _ ≤ (K ^ k * setCardFp p n X) * (K ^ l * setCardFp p n X) := Nat.mul_le_mul (hXm k) (hXm l)
      _ = setCardFp p n X * (K ^ (k + l) * setCardFp p n X) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ setCardFp p n X * (K ^ (k + l) * setCardFp p n A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX_le_A)
  exact Nat.le_of_mul_le_mul_left hmul hX_pos

/-- **Ruzsa Covering Lemma on `𝔽_p^n`**:
    For any `A` and nonempty `W`, there exists a `Nodup` list `X ⊆ A` with
    `|X| * |W| ≤ |A + W|` and `∀ a ∈ A, ∃ x ∈ X, a - x ∈ W - W`. -/
theorem ruzsa_covering_lemma_fp {p n : Nat} (hp : 1 ≤ p) (A W : Nat → Bool)
    (hW : 0 < setCardFp p n W) :
    ∃ X : List Nat,
      X.Nodup ∧
      (∀ x ∈ X, x < p ^ n ∧ A x = true) ∧
      X.length * setCardFp p n W ≤ setCardFp p n (fpSumset p n A W) ∧
      ∀ a < p ^ n, A a = true → ∃ x ∈ X, fpDiffset p n W W (fpSub p n a x) = true := by
  let N := p ^ n
  have h0_WW : fpDiffset p n W W 0 = true := by
    rcases (setCardFp_pos_iff W).mp hW with ⟨w, hw, hWw⟩
    exact (fpDiffset_mem_iff hp W W (Nat.one_le_pow n p hp)).mpr ⟨w, hw, w, hw, hWw, hWw, fpSub_self hp n w⟩
  have hsymm_WW : ∀ u < N, ∀ v < N, fpDiffset p n W W (fpSub p n u v) = fpDiffset p n W W (fpSub p n v u) := by
    intro u hu v hv
    have hiff : fpDiffset p n W W (fpSub p n u v) = true ↔ fpDiffset p n W W (fpSub p n v u) = true := by
      rw [fpDiffset_mem_iff hp W W (fpSub_lt hp n u v), fpDiffset_mem_iff hp W W (fpSub_lt hp n v u)]
      have hneg_uv : fpNeg p n (fpSub p n u v) = fpSub p n v u := by
        unfold fpSub; rw [fpNeg_add hp, fpNeg_neg hp hv, fpAdd_comm hp]
      have hneg_vu : fpNeg p n (fpSub p n v u) = fpSub p n u v := by
        unfold fpSub; rw [fpNeg_add hp, fpNeg_neg hp hu, fpAdd_comm hp]
      constructor
      · rintro ⟨w1, hw1, w2, hw2, h1, h2, heq⟩
        refine ⟨w2, hw2, w1, hw1, h2, h1, ?_⟩
        have hnw : fpNeg p n (fpSub p n w1 w2) = fpSub p n w2 w1 := by
          unfold fpSub; rw [fpNeg_add hp, fpNeg_neg hp hw2, fpAdd_comm hp]
        rw [← hnw, heq, hneg_uv]
      · rintro ⟨w1, hw1, w2, hw2, h1, h2, heq⟩
        refine ⟨w2, hw2, w1, hw1, h2, h1, ?_⟩
        have hnw : fpNeg p n (fpSub p n w1 w2) = fpSub p n w2 w1 := by
          unfold fpSub; rw [fpNeg_add hp, fpNeg_neg hp hw2, fpAdd_comm hp]
        rw [← hnw, heq, hneg_vu]
    cases h1 : fpDiffset p n W W (fpSub p n u v) <;> cases h2 : fpDiffset p n W W (fpSub p n v u)
    · rfl
    · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
    · exact absurd (hiff.mp h1) (by rw [h2]; decide)
    · rfl
  let step (X : List Nat) (a : Nat) : List Nat :=
    if A a && X.all (fun x => !fpDiffset p n W W (fpSub p n a x)) then a :: X else X
  have hgen : ∀ (xs acc : List Nat),
      acc.Nodup →
      (∀ x ∈ acc, x < N ∧ A x = true) →
      (∀ x1 ∈ acc, ∀ x2 ∈ acc, x1 ≠ x2 → fpDiffset p n W W (fpSub p n x1 x2) = false) →
      (∀ a ∈ xs, a < N) →
      let X := xs.foldl step acc
      X.Nodup ∧
      (∀ x ∈ X, x < N ∧ A x = true) ∧
      (∀ x1 ∈ X, ∀ x2 ∈ X, x1 ≠ x2 → fpDiffset p n W W (fpSub p n x1 x2) = false) ∧
      (∀ x ∈ acc, x ∈ X) ∧
      (∀ a ∈ xs, A a = true → ∃ x ∈ X, fpDiffset p n W W (fpSub p n a x) = true) := by
    intro xs; induction xs with
    | nil =>
      intro acc hndA hmemA hsepA _
      exact ⟨hndA, hmemA, hsepA, (fun _ h => h), (fun _ hm => nomatch hm)⟩
    | cons a ts iht =>
      intro acc hndA hmemA hsepA hlt_xs
      have ha_lt : a < N := hlt_xs a (List.mem_cons_self ..)
      have hlt_ts : ∀ b ∈ ts, b < N := fun b hb => hlt_xs b (List.mem_cons_of_mem a hb)
      simp only [List.foldl_cons]
      by_cases hcond : (A a && acc.all (fun x => !fpDiffset p n W W (fpSub p n a x))) = true
      · have hstep_eq : step acc a = a :: acc := by dsimp only [step]; rw [hcond]; rfl
        rw [hstep_eq]
        have hAa : A a = true := ((Bool.and_eq_true ..).mp hcond).1
        have hall : ∀ x ∈ acc, fpDiffset p n W W (fpSub p n a x) = false := fun x hx =>
          Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp ((Bool.and_eq_true ..).mp hcond).2 x hx)
        have ha_notin : a ∉ acc := fun hm => by
          have h1 := hall a hm; rw [fpSub_self hp n a, h0_WW] at h1; cases h1
        have hnd' : (a :: acc).Nodup := List.nodup_cons.mpr ⟨ha_notin, hndA⟩
        have hmem' : ∀ x ∈ a :: acc, x < N ∧ A x = true := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | ht; exact ⟨ha_lt, hAa⟩; exact hmemA x ht
        have hsep' : ∀ x1 ∈ a :: acc, ∀ x2 ∈ a :: acc, x1 ≠ x2 → fpDiffset p n W W (fpSub p n x1 x2) = false := by
          intro x1 hx1 x2 hx2 hne
          rcases List.mem_cons.mp hx1 with h1 | ht1 <;> rcases List.mem_cons.mp hx2 with h2 | ht2
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1]; exact hall x2 ht2
          · rw [h2, hsymm_WW x1 (hmemA x1 ht1).1 a ha_lt]; exact hall x1 ht1
          · exact hsepA x1 ht1 x2 ht2 hne
        obtain ⟨hndX, hmemX, hsepX, hsubX, hcovX⟩ := iht (a :: acc) hnd' hmem' hsep' hlt_ts
        refine ⟨hndX, hmemX, hsepX, (fun x hx => hsubX x (List.mem_cons_of_mem a hx)), ?_⟩
        intro b hb hAb
        rcases List.mem_cons.mp hb with hb_eq | hbt
        · rw [hb_eq]; exact ⟨a, hsubX a (List.mem_cons_self ..), by rw [fpSub_self hp n a]; exact h0_WW⟩
        · exact hcovX b hbt hAb
      · have hcond_f : (A a && acc.all (fun x => !fpDiffset p n W W (fpSub p n a x))) = false := by
          cases h' : (A a && acc.all (fun x => !fpDiffset p n W W (fpSub p n a x))); rfl; exact absurd h' hcond
        have hstep_eq : step acc a = acc := by dsimp only [step]; rw [hcond_f]; rfl
        rw [hstep_eq]
        obtain ⟨hndX, hmemX, hsepX, hsubX, hcovX⟩ := iht acc hndA hmemA hsepA hlt_ts
        refine ⟨hndX, hmemX, hsepX, hsubX, ?_⟩
        intro b hb hAb
        rcases List.mem_cons.mp hb with hb_eq | hbt
        · rw [hb_eq] at hAb ⊢
          rw [hAb, Bool.true_and] at hcond_f
          have hex : ∃ x ∈ acc, fpDiffset p n W W (fpSub p n a x) = true := by
            apply Classical.byContradiction; intro hno
            have hall : acc.all (fun x => !fpDiffset p n W W (fpSub p n a x)) = true := by
              rw [List.all_eq_true]; intro x hx
              cases hd : fpDiffset p n W W (fpSub p n a x)
              · rfl
              · exact absurd ⟨x, hx, hd⟩ hno
            rw [hall] at hcond_f; cases hcond_f
          rcases hex with ⟨x, hx, hdx⟩
          exact ⟨x, hsubX x hx, hdx⟩
        · exact hcovX b hbt hAb
  let X := (List.range N).foldl step []
  obtain ⟨hndX, hmemX, hsepX, _, hcovX⟩ := hgen (List.range N) [] List.nodup_nil
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => List.mem_range.mp h)
  -- Injection `(x, w) ↦ fpAdd p n x w` from `X × W` into `A + W`!
  have hcard : X.length * setCardFp p n W ≤ setCardFp p n (fpSumset p n A W) := by
    unfold setCardFp
    let Wlist := (List.range N).filter W
    have hnd_p : (prodList X Wlist).Nodup := prodList_nodup hndX (nodup_filter_fr W List.nodup_range)
    have hnd_map : ((prodList X Wlist).map (fun xw => fpAdd p n xw.1 xw.2)).Nodup := by
      refine nodup_map_inj_fr hnd_p ?_
      intro p1 hp1 p2 hp2 heq
      rcases p1 with ⟨x1, w1⟩; rcases p2 with ⟨x2, w2⟩
      rw [prodList_mem_iff] at hp1 hp2
      have hw1 := List.mem_filter.mp hp1.2; have hw2 := List.mem_filter.mp hp2.2
      have hx_eq : x1 = x2 := by
        by_cases hne : x1 = x2
        · exact hne
        · exfalso
          have hdiff : fpSub p n x1 x2 = fpSub p n w2 w1 := by
            have h1 := congrArg (fun u => fpSub p n u (fpAdd p n x2 w1)) heq
            have hL : fpSub p n (fpAdd p n x1 w1) (fpAdd p n x2 w1) = fpSub p n x1 x2 := by
              unfold fpSub
              rw [fpNeg_add hp, fpAdd_assoc hp, ← fpAdd_assoc hp n w1, fpAdd_comm hp n w1 (fpNeg p n x2),
                  fpAdd_assoc hp n (fpNeg p n x2) w1, fpAdd_neg hp, fpAdd_zero hp (fpNeg_lt hp n x2)]
            have hR : fpSub p n (fpAdd p n x2 w2) (fpAdd p n x2 w1) = fpSub p n w2 w1 := by
              unfold fpSub
              rw [fpNeg_add hp, fpAdd_comm hp n x2 w2, fpAdd_assoc hp, ← fpAdd_assoc hp n x2,
                  fpAdd_neg hp, fpZero_add hp (fpNeg_lt hp n w1)]
            rw [hL, hR] at h1; exact h1
          have hmem_WW : fpDiffset p n W W (fpSub p n x1 x2) = true := by
            rw [hdiff]
            exact (fpDiffset_mem_iff hp W W (fpSub_lt hp n w2 w1)).mpr
              ⟨w2, List.mem_range.mp hw2.1, w1, List.mem_range.mp hw1.1, hw2.2, hw1.2, rfl⟩
          rw [hsepX x1 hp1.1 x2 hp2.1 hne] at hmem_WW; cases hmem_WW
      subst hx_eq
      have hw_eq : w1 = w2 := by
        have := congrArg (fun u => fpSub p n u x1) heq
        rwa [fpSub_add_left_cancel hp (List.mem_range.mp hw1.1), fpSub_add_left_cancel hp (List.mem_range.mp hw2.1)] at this
      rw [hw_eq]
    have hsub : ∀ z ∈ (prodList X Wlist).map (fun xw => fpAdd p n xw.1 xw.2), z ∈ (List.range N).filter (fpSumset p n A W) := by
      intro z hz; rw [List.mem_map] at hz; rcases hz with ⟨⟨x, w⟩, hxw, rfl⟩
      rw [prodList_mem_iff] at hxw
      have hw := List.mem_filter.mp hxw.2
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (fpAdd_lt hp n x w),
        (fpSumset_mem_iff hp A W (fpAdd_lt hp n x w)).mpr ⟨x, (hmemX x hxw.1).1, w, List.mem_range.mp hw.1, (hmemX x hxw.1).2, hw.2, rfl⟩⟩
    have hle := nodup_length_le_fr hnd_map hsub
    rwa [List.length_map, prodList_length] at hle
  exact ⟨X, hndX, hmemX, hcard, fun a ha hAa => hcovX a (List.mem_range.mpr ha) hAa⟩

/-! ### Section 3: 1-Step Linear Quotient Projection, 6-Fold Linear Modeling, & CROWN A (All-Prime Sanders FR) -/

/-- Coordinate-deletion map `𝔽_p^n → 𝔽_p^{n-1}` deleting coordinate `idx` from `x - (x_idx * v_idx^{-1}) * v`. -/
def fpProj (p n v idx x : Nat) : Nat :=
  let inv_v := fpInv p (fpCoord p v idx)
  let c := (fpCoord p x idx * inv_v) % p
  let x' := fpSub p n x (fpScale p n c v)
  fpFromCoords p (n - 1) (fun j => if j < idx then fpCoord p x' j else fpCoord p x' (j + 1))

theorem fpProj_lt {p n v idx x : Nat} (hp : 1 ≤ p) : fpProj p n v idx x < p ^ (n - 1) :=
  fpFromCoords_lt hp (n - 1) _

theorem fpCoord_fpProj {p n v idx x j : Nat} (hp : 1 ≤ p) (hj : j < n - 1) :
    let inv_v := fpInv p (fpCoord p v idx)
    let c := (fpCoord p x idx * inv_v) % p
    let x' := fpSub p n x (fpScale p n c v)
    fpCoord p (fpProj p n v idx x) j =
      if j < idx then fpCoord p x' j else fpCoord p x' (j + 1) := by
  intro inv_v c x'
  unfold fpProj
  rw [fpCoord_fpFromCoords hp (n - 1) _ j hj]
  split <;> exact Nat.mod_eq_of_lt (fpCoord_lt hp x' _)

theorem fpProj_add {p n v idx x y : Nat} (hp : IsPrimeNat p) (hidx : idx < n) :
    fpProj p n v idx (fpAdd p n x y) = fpAdd p (n - 1) (fpProj p n v idx x) (fpProj p n v idx y) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let inv_v := fpInv p (fpCoord p v idx)
  let cx := (fpCoord p x idx * inv_v) % p
  let cy := (fpCoord p y idx * inv_v) % p
  let cxy := (fpCoord p (fpAdd p n x y) idx * inv_v) % p
  have hc_mod : cxy = (cx + cy) % p := by
    dsimp only [cxy, cx, cy]
    rw [fpCoord_add hp1 hidx, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]
  -- Show `x' + y' = (x + y)'`!
  have hx'_eq : fpSub p n (fpAdd p n x y) (fpScale p n cxy v) =
      fpAdd p n (fpSub p n x (fpScale p n cx v)) (fpSub p n y (fpScale p n cy v)) := by
    have hsc : fpScale p n cxy v = fpAdd p n (fpScale p n cx v) (fpScale p n cy v) := by
      apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) (fpAdd_lt hp1 n _ _)
      intro i hi; rw [fpCoord_scale hp1 hi, fpCoord_add hp1 hi, fpCoord_scale hp1 hi, fpCoord_scale hp1 hi,
        hc_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]
    rw [hsc]; unfold fpSub
    rw [fpNeg_add hp1, fpAdd_assoc hp1, ← fpAdd_assoc hp1 n y (fpNeg p n _),
        fpAdd_comm hp1 n y (fpNeg p n _), fpAdd_assoc hp1 n (fpNeg p n _) y, ← fpAdd_assoc hp1]
  apply fpVec_ext hp1 (n - 1) (fpProj_lt hp1) (fpAdd_lt hp1 (n - 1) _ _)
  intro j hj
  rw [fpCoord_add hp1 hj, fpCoord_fpProj hp1 hj, fpCoord_fpProj hp1 hj, fpCoord_fpProj hp1 hj]
  change (if j < idx then fpCoord p (fpSub p n (fpAdd p n x y) (fpScale p n cxy v)) j
          else fpCoord p (fpSub p n (fpAdd p n x y) (fpScale p n cxy v)) (j + 1)) = _
  rw [hx'_eq]
  split
  · rw [fpCoord_add hp1 (by omega : j < n)]
  · rw [fpCoord_add hp1 (by omega : j + 1 < n)]

theorem fpProj_zero {p n v idx : Nat} (hp : 1 ≤ p) : fpProj p n v idx 0 = 0 := by
  apply fpVec_ext hp (n - 1) (fpProj_lt hp) (Nat.one_le_pow (n - 1) p hp)
  intro j hj; rw [fpCoord_fpProj hp hj, fpCoord_zero]
  have hsc0 : fpScale p n 0 v = 0 := by
    apply fpVec_ext hp n (fpScale_lt hp n _ _) (Nat.one_le_pow n p hp)
    intro i hi; rw [fpCoord_scale hp hi, fpCoord_zero]; simp
  have hsub0 : fpSub p n 0 0 = 0 := fpSub_self hp n 0
  have h0mul : 0 * fpInv p (fpCoord p v idx) % p = 0 := by simp
  rw [h0mul, hsc0, hsub0, fpCoord_zero]; split <;> simp [fpCoord_zero]

theorem fpProj_ker_iff {p n v idx x : Nat} (hp : IsPrimeNat p) (hidx : idx < n)
    (hv_nz : fpCoord p v idx ≠ 0) (hx : x < p ^ n) :
    fpProj p n v idx x = 0 ↔ ∃ c < p, x = fpScale p n c v := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hv_lt : fpCoord p v idx < p := fpCoord_lt hp1 v idx
  have hinv_mul : (fpCoord p v idx * fpInv p (fpCoord p v idx)) % p = 1 :=
    fpInv_mul_mod hp (by omega) hv_lt
  let c := (fpCoord p x idx * fpInv p (fpCoord p v idx)) % p
  let x' := fpSub p n x (fpScale p n c v)
  have hx'_idx : fpCoord p x' idx = 0 := by
    dsimp only [x']; unfold fpSub
    rw [fpCoord_add hp1 hidx, fpCoord_neg hp1 hidx, fpCoord_scale hp1 hidx]
    have hmul : (c * fpCoord p v idx) % p = fpCoord p x idx := by
      dsimp only [c]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
          Nat.mul_mod (fpCoord p x idx), Nat.mul_comm (fpInv p (fpCoord p v idx)),
          hinv_mul, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (fpCoord_lt hp1 x idx)]
    rw [hmul]
    have hlt := fpCoord_lt hp1 x idx
    by_cases h0 : fpCoord p x idx = 0
    · rw [h0]; simp
    · rw [Nat.mod_eq_of_lt (by omega : p - fpCoord p x idx < p),
          show fpCoord p x idx + (p - fpCoord p x idx) = p by omega, Nat.mod_self]
  constructor
  · intro h0
    have hx'0 : x' = 0 := by
      apply fpVec_ext hp1 n (fpSub_lt hp1 n _ _) (Nat.one_le_pow n p hp1)
      intro i hi; rw [fpCoord_zero]
      by_cases hlt : i < idx
      · have h1 := congrArg (fun z => fpCoord p z i) h0
        rw [fpCoord_fpProj hp1 (by omega : i < n - 1), fpCoord_zero] at h1
        simpa [hlt] using h1
      · by_cases he : i = idx
        · subst he; exact hx'_idx
        · have h1 := congrArg (fun z => fpCoord p z (i - 1)) h0
          rw [fpCoord_fpProj hp1 (by omega : i - 1 < n - 1), fpCoord_zero] at h1
          have hnot : ¬ (i - 1 < idx) := by omega
          have hsuc : (i - 1) + 1 = i := by omega
          simpa [hnot, hsuc] using h1
    refine ⟨c, Nat.mod_lt _ (by omega), ?_⟩
    have := congrArg (fun z => fpAdd p n z (fpScale p n c v)) hx'0
    dsimp only [x'] at this
    rwa [fpSub_add_cancel hp1 hx, fpZero_add hp1 (fpScale_lt hp1 n c v)] at this
  · rintro ⟨c0, hc0, rfl⟩
    have hceq : c = c0 := by
      dsimp only [c]
      rw [fpCoord_scale hp1 hidx, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_assoc, Nat.mul_mod c0, hinv_mul, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hc0]
    have hx'0 : x' = 0 := by dsimp only [x']; rw [hceq]; exact fpSub_self hp1 n _
    apply fpVec_ext hp1 (n - 1) (fpProj_lt hp1) (Nat.one_le_pow (n - 1) p hp1)
    intro j hj; rw [fpCoord_fpProj hp1 hj, fpCoord_zero]
    change (if j < idx then fpCoord p x' j else fpCoord p x' (j + 1)) = 0
    rw [hx'0]; split <;> exact fpCoord_zero ..

/-- Every nonzero `v < p^n` has some nonzero coordinate `idx < n`. -/
private theorem exists_nonzero_coord {p n v : Nat} (hp : 1 ≤ p) (hv : v < p ^ n) (hne : v ≠ 0) :
    ∃ idx < n, fpCoord p v idx ≠ 0 := by
  apply Classical.byContradiction; intro hno
  apply hne
  apply fpVec_ext hp n hv (Nat.one_le_pow n p hp)
  intro i hi; rw [fpCoord_zero]
  by_cases h0 : fpCoord p v i = 0
  · exact h0
  · exact absurd ⟨i, hi, h0⟩ hno

/-- If `p * |S| < p^n` (`p` prime, `1 ≤ n`), there exists a nonzero vector `v < p^n` whose entire
    punctured line `{c * v : 1 ≤ c < p}` avoids `S`! -/
private theorem exists_avoiding_line {p n : Nat} (hp : IsPrimeNat p) (hn : 1 ≤ n) (S : Nat → Bool)
    (hlt : p * setCardFp p n S < p ^ n) :
    ∃ v < p ^ n, v ≠ 0 ∧ ∀ c, 1 ≤ c → c < p → S (fpScale p n c v) = false := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hp2 : 2 ≤ p := hp.1
  let N := p ^ n
  let Bad (x : Nat) : Bool := (x == 0) || (List.range p).any (fun c => (1 ≤ c) && S (fpScale p n c x))
  -- Upper bound `|Bad| ≤ 1 + (p - 1) * |S|`!
  have hBad_le : setCardFp p n Bad ≤ 1 + (p - 1) * setCardFp p n S := by
    rw [setCardFp_eq_sumNat]
    have hpt : ∀ x ∈ List.range N, (if Bad x then 1 else 0) ≤
        (if x = 0 then 1 else 0) + sumNat (List.range p) (fun c => if 1 ≤ c && S (fpScale p n c x) then 1 else 0) := by
      intro x _
      dsimp only [Bad]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hbf : (x == 0) = false := beq_false_of_ne hx0
        simp only [hbf, Bool.false_or, hx0, ↓reduceIte, Nat.zero_add]
        cases hany : (List.range p).any (fun c => decide (1 ≤ c) && S (fpScale p n c x))
        · simp
        · simp only [↓reduceIte]
          rw [List.any_eq_true] at hany; rcases hany with ⟨c, hcm, hc_ok⟩
          have hgen : ∀ (l : List Nat), c ∈ l → 1 ≤ sumNat l (fun c' => if decide (1 ≤ c') && S (fpScale p n c' x) then 1 else 0) := by
            intro l; induction l with
            | nil => intro hm; cases hm
            | cons u ts ih =>
              intro hm; rw [sumNat_cons]
              rcases List.mem_cons.mp hm with rfl | ht
              · rw [hc_ok]; simp
              · have := ih ht; omega
          exact hgen (List.range p) hcm
    have h1 := sumNat_le_sumNat (List.range N) _ _ hpt
    rw [sumNat_add, sumNat_swap] at h1
    have h0_cnt : sumNat (List.range N) (fun x => if x = 0 then 1 else 0) = 1 := by
      have hN_pos : 0 < N := Nat.one_le_pow n p hp1
      have hpick : ∀ m, 0 < m → sumNat (List.range m) (fun x => if x = 0 then 1 else 0) = 1 := by
        intro m; induction m with
        | zero => intro h; omega
        | succ s ih =>
          intro _; cases s with
          | zero => simp [List.range_succ, sumNat]
          | succ t => rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil, ih (by omega)]; simp
      exact hpick N hN_pos
    have hcsum : sumNat (List.range p) (fun c => sumNat (List.range N) (fun x => if decide (1 ≤ c) && S (fpScale p n c x) then 1 else 0)) ≤
        (p - 1) * setCardFp p n S := by
      have hrg : List.range p = 0 :: (List.range (p - 1)).map (· + 1) := by
        have hgen : ∀ k, List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
          intro k; induction k with
          | zero => rfl
          | succ u ihu =>
            calc List.range (u + 2) = List.range (u + 1) ++ [u + 1] := List.range_succ
              _ = (0 :: (List.range u).map (· + 1)) ++ [u + 1] := by rw [ihu]
              _ = 0 :: ((List.range u).map (· + 1) ++ [u + 1]) := rfl
              _ = 0 :: (List.range u ++ [u]).map (· + 1) := by rw [List.map_append]; rfl
              _ = 0 :: (List.range (u + 1)).map (· + 1) := by rw [← List.range_succ]
        rw [show p = (p - 1) + 1 by omega]; exact hgen (p - 1)
      rw [hrg, sumNat_cons]
      have hzero_c : sumNat (List.range N) (fun x => if decide (1 ≤ 0) && S (fpScale p n 0 x) then 1 else 0) = 0 := by
        have := sumNat_congr (List.range N) (fun x => if decide (1 ≤ 0) && S (fpScale p n 0 x) then 1 else 0) (fun _ => 0) (fun _ _ => rfl)
        rw [this, sumNat_const, Nat.mul_zero]
      rw [hzero_c, Nat.zero_add]
      have hper_c : ∀ c ∈ (List.range (p - 1)).map (· + 1),
          sumNat (List.range N) (fun x => if decide (1 ≤ c) && S (fpScale p n c x) then 1 else 0) ≤ setCardFp p n S := by
        intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨u, hu, rfl⟩
        rw [List.mem_range] at hu
        have hc1 : 1 ≤ u + 1 := by omega
        have hcp : u + 1 < p := by omega
        have hinv := fpInv_mul_mod hp hc1 hcp
        have hle_inj : setCardFp p n (fun x => decide (1 ≤ u + 1) && S (fpScale p n (u + 1) x)) ≤ setCardFp p n S := by
          refine setCardFp_le_of_inj (fpScale p n (u + 1)) ?_ ?_
          · intro x _ hx; exact ⟨fpScale_lt hp1 n _ _, ((Bool.and_eq_true ..).mp hx).2⟩
          · intro x hx y hy _ _ heq
            have hleft : ∀ z < N, fpScale p n (fpInv p (u + 1)) (fpScale p n (u + 1) z) = z := fun z hz => by
              rw [fpScale_mul hp1]; apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) hz
              intro i hi; rw [fpCoord_scale hp1 hi, Nat.mul_mod, Nat.mul_comm (fpInv p (u + 1)) (u + 1), hinv,
                Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (fpCoord_lt hp1 z i)]
            have := congrArg (fpScale p n (fpInv p (u + 1))) heq
            rwa [hleft x hx, hleft y hy] at this
        rwa [← setCardFp_eq_sumNat]
      calc sumNat ((List.range (p - 1)).map (· + 1)) _
          ≤ sumNat ((List.range (p - 1)).map (· + 1)) (fun _ => setCardFp p n S) := sumNat_le_sumNat _ _ _ hper_c
        _ = (p - 1) * setCardFp p n S := by rw [sumNat_const, List.length_map, List.length_range]
    dsimp only [N] at h1 h0_cnt hcsum
    exact Nat.le_trans h1 (by rw [h0_cnt]; exact Nat.add_le_add_left hcsum 1)
  have hBad_lt : setCardFp p n Bad < N := by
    by_cases hS0 : setCardFp p n S = 0
    · have hN2 : 2 ≤ N := by
        have : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right hp1 hn
        rw [Nat.pow_one] at this; dsimp only [N]; omega
      rw [hS0, Nat.mul_zero, Nat.add_zero] at hBad_le; omega
    · have hle : 1 + (p - 1) * setCardFp p n S ≤ p * setCardFp p n S := by
        have h1 : (p - 1) * setCardFp p n S + setCardFp p n S = p * setCardFp p n S := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hp1]
        omega
      omega
  have hex_good : ∃ v < N, Bad v = false := by
    apply Classical.byContradiction; intro hno
    have hall : ∀ v ∈ List.range N, (if Bad v then 1 else 0) = 1 := fun v hv => by
      cases hb : Bad v
      · exact absurd ⟨v, List.mem_range.mp hv, hb⟩ hno
      · rfl
    have hfull : setCardFp p n Bad = N := by
      rw [setCardFp_eq_sumNat, sumNat_congr (List.range N) _ _ hall, sumNat_const, List.length_range, Nat.mul_one]
    omega
  rcases hex_good with ⟨v, hv, hBad_v⟩
  have hv_ne : v ≠ 0 := by
    intro h0; subst h0; dsimp only [Bad] at hBad_v; simp at hBad_v
  have hv_avoid : ∀ c, 1 ≤ c → c < p → S (fpScale p n c v) = false := by
    intro c hc1 hcp
    cases hS : S (fpScale p n c v)
    · rfl
    · exfalso
      have hany : (List.range p).any (fun c' => decide (1 ≤ c') && S (fpScale p n c' v)) = true :=
        List.any_eq_true.mpr ⟨c, List.mem_range.mpr hcp, by simp [hc1, hS]⟩
      dsimp only [Bad] at hBad_v; rw [hany, Bool.or_true] at hBad_v; cases hBad_v
  exact ⟨v, hv, hv_ne, hv_avoid⟩

/-- Helper: image of a set `S ⊆ 𝔽_p^n` under a map `π : Nat → Nat` into `𝔽_p^m`. -/
def fpImage (p n : Nat) (π : Nat → Nat) (S : Nat → Bool) : Nat → Bool :=
  fun y => (List.range (p ^ n)).any (fun x => S x && (π x == y))

theorem fpImage_mem_iff {p n : Nat} (π : Nat → Nat) (S : Nat → Bool) (y : Nat) :
    fpImage p n π S y = true ↔ ∃ x < p ^ n, S x = true ∧ π x = y := by
  unfold fpImage; rw [List.any_eq_true]; constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, List.mem_range.mp hx, ((Bool.and_eq_true ..).mp h).1, beq_iff_eq.mp ((Bool.and_eq_true ..).mp h).2⟩
  · rintro ⟨x, hx, hSx, hπ⟩
    exact ⟨x, List.mem_range.mpr hx, by rw [hSx, hπ]; simp⟩

theorem setCardFp_image_le {p n m : Nat} (π : Nat → Nat) (S : Nat → Bool) :
    setCardFp p m (fpImage p n π S) ≤ setCardFp p n S := by
  -- For each `y ∈ fpImage S`, pick its canonical preimage `x_y ∈ S` via `List.find?`!
  let pre (y : Nat) : Nat :=
    match (List.range (p ^ n)).find? (fun x => S x && (π x == y)) with
    | some x => x
    | none => 0
  have hpre : ∀ y, fpImage p n π S y = true → pre y < p ^ n ∧ S (pre y) = true ∧ π (pre y) = y := by
    intro y hy
    rcases (fpImage_mem_iff π S y).mp hy with ⟨x0, hx0, hSx0, hπ0⟩
    unfold pre
    cases hf : (List.range (p ^ n)).find? (fun x => S x && (π x == y)) with
    | none =>
      have := List.find?_eq_none.mp hf x0 (List.mem_range.mpr hx0)
      rw [hSx0, hπ0] at this; simp at this
    | some x =>
      have hm := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      exact ⟨List.mem_range.mp hm, ((Bool.and_eq_true ..).mp hp').1, beq_iff_eq.mp ((Bool.and_eq_true ..).mp hp').2⟩
  refine setCardFp_le_of_inj pre ?_ ?_
  · intro y _ hy; obtain ⟨h1, h2, _⟩ := hpre y hy; exact ⟨h1, h2⟩
  · intro y1 _ y2 _ hy1 hy2 heq
    have h1 := (hpre y1 hy1).2.2; have h2 := (hpre y2 hy2).2.2
    rw [heq] at h1; exact h1.symm.trans h2

theorem fpImage_iterSum_eq {p n m : Nat} (hp : 1 ≤ p) (π : Nat → Nat)
    (hπ_lt : ∀ x < p ^ n, π x < p ^ m) (hπ_zero : π 0 = 0)
    (hπ_add : ∀ x < p ^ n, ∀ y < p ^ n, π (fpAdd p n x y) = fpAdd p m (π x) (π y))
    (A : Nat → Bool) :
    ∀ k y, y < p ^ m →
      (fpIterSum p m (fpImage p n π A) k y = true ↔ fpImage p n π (fpIterSum p n A k) y = true) := by
  intro k; induction k with
  | zero =>
    intro y _
    rw [fpImage_mem_iff]; unfold fpIterSum fpSingleton; constructor
    · intro h0; have hy0 : y = 0 := beq_iff_eq.mp h0; subst hy0
      exact ⟨0, Nat.one_le_pow n p hp, rfl, hπ_zero⟩
    · rintro ⟨x, _, hx0, rfl⟩; have h0 : x = 0 := beq_iff_eq.mp hx0; subst h0; rw [hπ_zero]; rfl
  | succ s ih =>
    intro y hy
    change fpSumset p m (fpImage p n π A) (fpIterSum p m (fpImage p n π A) s) y = true ↔
      fpImage p n π (fpSumset p n A (fpIterSum p n A s)) y = true
    rw [fpSumset_mem_iff hp _ _ hy, fpImage_mem_iff]; constructor
    · rintro ⟨u, hu, v, hv, huA, hvS, huv⟩
      rcases (fpImage_mem_iff π A u).mp huA with ⟨a, ha, hAa, rfl⟩
      rcases (fpImage_mem_iff π (fpIterSum p n A s) v).mp ((ih v hv).mp hvS) with ⟨b, hb, hSb, rfl⟩
      refine ⟨fpAdd p n a b, fpAdd_lt hp n a b,
        (fpSumset_mem_iff hp A _ (fpAdd_lt hp n a b)).mpr ⟨a, ha, b, hb, hAa, hSb, rfl⟩, ?_⟩
      rw [hπ_add a ha b hb, huv]
    · rintro ⟨z, hz, hzS, rfl⟩
      rcases (fpSumset_mem_iff hp A _ hz).mp hzS with ⟨a, ha, b, hb, hAa, hSb, rfl⟩
      refine ⟨π a, hπ_lt a ha, π b, hπ_lt b hb,
        (fpImage_mem_iff π A (π a)).mpr ⟨a, ha, hAa, rfl⟩,
        (ih (π b) (hπ_lt b hb)).mpr ((fpImage_mem_iff π _ (π b)).mpr ⟨b, hb, hSb, rfl⟩),
        (hπ_add a ha b hb).symm⟩

theorem fpImage_diffset_eq {p n m : Nat} (hp : 1 ≤ p) (π : Nat → Nat)
    (hπ_lt : ∀ x < p ^ n, π x < p ^ m) (_hπ_zero : π 0 = 0)
    (hπ_add : ∀ x < p ^ n, ∀ y < p ^ n, π (fpAdd p n x y) = fpAdd p m (π x) (π y))
    (U V : Nat → Bool) {y : Nat} (hy : y < p ^ m) :
    fpDiffset p m (fpImage p n π U) (fpImage p n π V) y = true ↔
    fpImage p n π (fpDiffset p n U V) y = true := by
  have hπ_sub : ∀ x < p ^ n, ∀ z < p ^ n, π (fpSub p n x z) = fpSub p m (π x) (π z) := by
    intro x hx z hz
    have h1 := hπ_add (fpSub p n x z) (fpSub_lt hp n x z) z hz
    rw [fpSub_add_cancel hp hx] at h1
    have h2 := congrArg (fun u => fpSub p m u (π z)) h1
    rw [fpAdd_sub_cancel hp (hπ_lt _ (fpSub_lt hp n x z))] at h2
    exact h2.symm
  rw [fpDiffset_mem_iff hp _ _ hy, fpImage_mem_iff]; constructor
  · rintro ⟨u, _, v, _, huU, hvV, huv⟩
    rcases (fpImage_mem_iff π U u).mp huU with ⟨a, ha, hUa, rfl⟩
    rcases (fpImage_mem_iff π V v).mp hvV with ⟨b, hb, hVb, rfl⟩
    refine ⟨fpSub p n a b, fpSub_lt hp n a b,
      (fpDiffset_mem_iff hp U V (fpSub_lt hp n a b)).mpr ⟨a, ha, b, hb, hUa, hVb, rfl⟩, ?_⟩
    rw [hπ_sub a ha b hb, huv]
  · rintro ⟨z, hz, hzD, rfl⟩
    rcases (fpDiffset_mem_iff hp U V hz).mp hzD with ⟨a, ha, b, hb, hUa, hVb, rfl⟩
    refine ⟨π a, hπ_lt a ha, π b, hπ_lt b hb,
      (fpImage_mem_iff π U (π a)).mpr ⟨a, ha, hUa, rfl⟩,
      (fpImage_mem_iff π V (π b)).mpr ⟨b, hb, hVb, rfl⟩,
      (hπ_sub a ha b hb).symm⟩

/-- **6-Fold Finite-Field Linear Modeling Lemma (`fp_linear_modeling_6fold`)**:
    For EVERY prime `p ≥ 2`, `n`, and `A ⊆ 𝔽_p^n`, letting `S6 := 6A - 6A`,
    there exist `m ≤ n` and an `𝔽_p`-linear map `π : 𝔽_p^n → 𝔽_p^m` such that:
    1. `p^m ≤ p * |6A - 6A|` (or `m = 0`),
    2. `ker(π) ∩ (6A - 6A) = {0}`! -/
theorem fp_linear_modeling_6fold {p : Nat} (hp : IsPrimeNat p) :
    ∀ (n : Nat) (A : Nat → Bool),
      let S6 := fpDiffset p n (fpIterSum p n A 6) (fpIterSum p n A 6)
      ∃ (m : Nat) (π : Nat → Nat),
        m ≤ n ∧
        p ^ m ≤ p * setCardFp p n S6 + (if setCardFp p n S6 = 0 then 1 else 0) ∧
        (∀ x < p ^ n, π x < p ^ m) ∧
        π 0 = 0 ∧
        (∀ x < p ^ n, ∀ y < p ^ n, π (fpAdd p n x y) = fpAdd p m (π x) (π y)) ∧
        (∀ x < p ^ n, S6 x = true → π x = 0 → x = 0) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  intro n; induction n with
  | zero =>
    intro A S6
    refine ⟨0, id, Nat.le_refl 0, ?_, (fun _ h => h), rfl, (fun _ _ _ _ => rfl), (fun x hx _ _ => by simp at hx; omega)⟩
    by_cases h0 : setCardFp p 0 S6 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Nat.add_zero, Nat.pow_zero]; have := hp.1; have : 1 ≤ p * setCardFp p 0 S6 := Nat.mul_pos (by omega) (by omega); exact this
  | succ k ih =>
    intro A S6
    by_cases hsmall : p ^ (k + 1) ≤ p * setCardFp p (k + 1) S6
    · exact ⟨k + 1, id, Nat.le_refl _, by omega, (fun _ h => h), rfl, (fun _ _ _ _ => rfl), (fun _ _ _ h => h)⟩
    · -- `p * |S6| < p^(k+1)` → extract avoiding line `v ≠ 0` and quotient `𝔽_p^{k+1} → 𝔽_p^k`!
      obtain ⟨v, hv_lt, hv_ne, hv_avoid⟩ := exists_avoiding_line (n := k + 1) hp (by omega) S6 (by omega)
      obtain ⟨idx, hidx_lt, hv_nz⟩ := exists_nonzero_coord hp1 hv_lt hv_ne
      let π1 : Nat → Nat := fpProj p (k + 1) v idx
      have hπ1_lt : ∀ x < p ^ (k + 1), π1 x < p ^ k := fun _ _ => fpProj_lt hp1
      have hπ1_zero : π1 0 = 0 := fpProj_zero hp1
      have hπ1_add : ∀ x < p ^ (k + 1), ∀ y < p ^ (k + 1), π1 (fpAdd p (k + 1) x y) = fpAdd p k (π1 x) (π1 y) :=
        fun _ _ _ _ => fpProj_add hp hidx_lt
      have hπ1_ker : ∀ x < p ^ (k + 1), S6 x = true → π1 x = 0 → x = 0 := by
        intro x hx hS6x h0
        rcases (fpProj_ker_iff hp hidx_lt hv_nz hx).mp h0 with ⟨c, hcp, rfl⟩
        by_cases hc0 : c = 0
        · subst hc0
          apply fpVec_ext hp1 (k + 1) (fpScale_lt hp1 (k + 1) _ _) (Nat.one_le_pow (k + 1) p hp1)
          intro i hi; rw [fpCoord_scale hp1 hi, fpCoord_zero]; simp
        · rw [hv_avoid c (by omega) hcp] at hS6x; cases hS6x
      let A1 := fpImage p (k + 1) π1 A
      obtain ⟨m, π2, hm_le, hpm_le, hπ2_lt, hπ2_zero, hπ2_add, hπ2_ker⟩ := ih A1
      -- Show `S6(A1) = π1(S6(A))`, so `|S6(A1)| ≤ |S6(A)|`!
      let S6_1 := fpDiffset p k (fpIterSum p k A1 6) (fpIterSum p k A1 6)
      have hS6_eq : ∀ y < p ^ k, S6_1 y = true ↔ fpImage p (k + 1) π1 S6 y = true := by
        intro y hy
        have h6_eq : ∀ z < p ^ k, fpIterSum p k A1 6 z = true ↔ fpImage p (k + 1) π1 (fpIterSum p (k + 1) A 6) z = true :=
          fun z hz => fpImage_iterSum_eq hp1 π1 hπ1_lt hπ1_zero hπ1_add A 6 z hz
        have hdiff_congr : S6_1 y = true ↔
            fpDiffset p k (fpImage p (k + 1) π1 (fpIterSum p (k + 1) A 6)) (fpImage p (k + 1) π1 (fpIterSum p (k + 1) A 6)) y = true := by
          dsimp only [S6_1]; rw [fpDiffset_mem_iff hp1 _ _ hy, fpDiffset_mem_iff hp1 _ _ hy]
          constructor
          · rintro ⟨a, ha, b, hb, h1, h2, h3⟩; exact ⟨a, ha, b, hb, (h6_eq a ha).mp h1, (h6_eq b hb).mp h2, h3⟩
          · rintro ⟨a, ha, b, hb, h1, h2, h3⟩; exact ⟨a, ha, b, hb, (h6_eq a ha).mpr h1, (h6_eq b hb).mpr h2, h3⟩
        exact hdiff_congr.trans (fpImage_diffset_eq hp1 π1 hπ1_lt hπ1_zero hπ1_add _ _ hy)
      have hS6_card_le : setCardFp p k S6_1 ≤ setCardFp p (k + 1) S6 :=
        Nat.le_trans (setCardFp_le_of_subset fun y hy h => (hS6_eq y hy).mp h) (setCardFp_image_le π1 S6)
      refine ⟨m, fun x => π2 (π1 x), by omega, ?_,
        (fun x hx => hπ2_lt (π1 x) (hπ1_lt x hx)),
        (by dsimp only; rw [hπ1_zero, hπ2_zero]),
        (fun x hx y hy => by dsimp only; rw [hπ1_add x hx y hy, hπ2_add _ (hπ1_lt x hx) _ (hπ1_lt y hy)]), ?_⟩
      · change p ^ m ≤ p * setCardFp p k S6_1 + (if setCardFp p k S6_1 = 0 then 1 else 0) at hpm_le
        by_cases h0 : setCardFp p (k + 1) S6 = 0
        · have h10 : setCardFp p k S6_1 = 0 := by omega
          simp only [h0, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
          simp only [h10, ↓reduceIte, Nat.mul_zero, Nat.zero_add] at hpm_le
          exact hpm_le
        · by_cases h10 : setCardFp p k S6_1 = 0
          · simp only [h10, ↓reduceIte, Nat.mul_zero, Nat.zero_add] at hpm_le
            simp only [h0, ↓reduceIte, Nat.add_zero]
            have : 1 ≤ p * setCardFp p (k + 1) S6 := Nat.mul_pos (by omega) (by omega)
            omega
          · simp only [h10, ↓reduceIte, Nat.add_zero] at hpm_le
            simp only [h0, ↓reduceIte, Nat.add_zero]
            exact Nat.le_trans hpm_le (Nat.mul_le_mul_left p hS6_card_le)
      · intro x hx hS6x hπ0
        have h1_mem : S6_1 (π1 x) = true := (hS6_eq (π1 x) (hπ1_lt x hx)).mpr ((fpImage_mem_iff π1 S6 (π1 x)).mpr ⟨x, hx, hS6x, rfl⟩)
        have hπ1_0 : π1 x = 0 := hπ2_ker (π1 x) (hπ1_lt x hx) h1_mem hπ0
        exact hπ1_ker x hx hS6x hπ1_0

/-- Explicit quasipolynomial coset bound for ALL-PRIME `p ≥ 2` Sanders (2012) Freiman–Ruzsa! -/
def sandersFRCosetBound (p K : Nat) : Nat :=
  K ^ 5 * p ^ sandersCodimBoundFp (ceilLog2 (p * K ^ 12) + 1)

/-- **CROWN THEOREM 3.1 (`R367a`, All-Prime `p ≥ 2` Tom Sanders 2012 Quasipolynomial Freiman–Ruzsa on `𝔽_p^n`)**:
    For EVERY prime `p ≥ 2`, EVERY `n : Nat`, EVERY nonempty subset `A ⊆ 𝔽_p^n`, and EVERY `K ≥ 1`
    with `|A + A| ≤ K * |A|`:
    there exists an `𝔽_p`-linear subspace `W ⊆ 2A - 2A` (`|W| ≤ K^4 * |A|`) and a `Nodup` list `X`
    of coset representatives covering `A` (`∀ a ∈ A, ∃ x ∈ X, a - x ∈ W`) with
    `X.length ≤ sandersFRCosetBound p K = K^5 * p^(O((log_2(2 p K))^4))`! -/
theorem sanders_quasipolynomial_freiman_ruzsa_fp {p n K : Nat} (hp : IsPrimeNat p)
    (A : Nat → Bool) (hA : 0 < setCardFp p n A) (_hK1 : 1 ≤ K)
    (hK : setCardFp p n (fpSumset p n A A) ≤ K * setCardFp p n A) :
    ∃ (W : Nat → Bool) (X : List Nat),
      IsFpSubspace p n W ∧
      (∀ v < p ^ n, W v = true → In2Asub2AFp p n A v) ∧
      setCardFp p n W ≤ K ^ 4 * setCardFp p n A ∧
      X.Nodup ∧
      (∀ x ∈ X, x < p ^ n ∧ A x = true) ∧
      X.length ≤ sandersFRCosetBound p K ∧
      ∀ a < p ^ n, A a = true → ∃ x ∈ X, W (fpSub p n a x) = true := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let N := p ^ n
  let sizeA := setCardFp p n A
  -- Step 1: Plünnecke–Ruzsa bounds on `|2A - 2A|`, `|3A - 2A|`, `|6A - 6A|`!
  have hPR6 := plunnecke_ruzsa_fp hp1 A hA hK 6 6
  have hPR2 := plunnecke_ruzsa_fp hp1 A hA hK 2 2
  have hPR32 := plunnecke_ruzsa_fp hp1 A hA hK 3 2
  let S6 := fpDiffset p n (fpIterSum p n A 6) (fpIterSum p n A 6)
  have hS6_pos : 0 < setCardFp p n S6 := by
    rcases (setCardFp_pos_iff A).mp hA with ⟨a0, ha0, hAa0⟩
    have h6 : ∃ z < N, fpIterSum p n A 6 z = true := by
      have hiter : ∀ k, ∃ z < N, fpIterSum p n A k z = true := by
        intro k; induction k with
        | zero => exact ⟨0, Nat.one_le_pow n p hp1, rfl⟩
        | succ s ih =>
          rcases ih with ⟨z, hz, hSz⟩
          exact ⟨fpAdd p n a0 z, fpAdd_lt hp1 n a0 z, (fpSumset_mem_iff hp1 A _ (fpAdd_lt hp1 n a0 z)).mpr ⟨a0, ha0, z, hz, hAa0, hSz, rfl⟩⟩
      exact hiter 6
    rcases h6 with ⟨z, hz, h6z⟩
    exact (setCardFp_pos_iff S6).mpr ⟨0, Nat.one_le_pow n p hp1,
      (fpDiffset_mem_iff hp1 _ _ (Nat.one_le_pow n p hp1)).mpr ⟨z, hz, z, hz, h6z, h6z, fpSub_self hp1 n z⟩⟩
  -- Step 2: 6-fold linear modeling `π : 𝔽_p^n → 𝔽_p^m` with `p^m ≤ p * |6A - 6A| ≤ p * K^12 * |A|`!
  obtain ⟨m, π, _, hpm_le, hπ_lt, hπ_zero, hπ_add, hπ_ker⟩ := fp_linear_modeling_6fold hp n A
  have hπ_sub : ∀ x < N, ∀ y < N, π (fpSub p n x y) = fpSub p m (π x) (π y) := by
    intro x hx y hy
    have h1 := hπ_add (fpSub p n x y) (fpSub_lt hp1 n x y) y hy
    rw [fpSub_add_cancel hp1 hx] at h1
    have h2 := congrArg (fun u => fpSub p m u (π y)) h1
    rw [fpAdd_sub_cancel hp1 (hπ_lt _ (fpSub_lt hp1 n x y))] at h2
    exact h2.symm
  have hpm_K : p ^ m ≤ p * K ^ 12 * sizeA := by
    have hne0 : setCardFp p n S6 ≠ 0 := by omega
    dsimp only [S6] at hne0; simp only [hne0, ↓reduceIte, Nat.add_zero] at hpm_le
    calc p ^ m ≤ p * setCardFp p n S6 := hpm_le
      _ ≤ p * (K ^ 12 * sizeA) := Nat.mul_le_mul_left p hPR6
      _ = p * K ^ 12 * sizeA := (Nat.mul_assoc ..).symm
  -- Helper: `a - b ∈ S6` for `a, b ∈ A`, and `(u1 + u2) - u3 ∈ S6` for `u1, u2, u3 ∈ 2A - 2A`!
  have hA_in_iter : ∀ k, ∀ a < N, A a = true → ∀ z < N, fpIterSum p n A k z = true →
      fpIterSum p n A (k + 1) (fpAdd p n a z) = true := fun k a ha hAa z hz hzk =>
    (fpSumset_mem_iff hp1 A _ (fpAdd_lt hp1 n a z)).mpr ⟨a, ha, z, hz, hAa, hzk, rfl⟩
  have h2A_eq_iter2 : ∀ x < N, fpSumset p n A A x = true ↔ fpIterSum p n A 2 x = true := by
    intro x hx; change fpSumset p n A A x = true ↔ fpSumset p n A (fpSumset p n A (fpIterSum p n A 0)) x = true
    rw [fpSumset_mem_iff hp1 A A hx, fpSumset_mem_iff hp1 A _ hx]
    constructor
    · rintro ⟨a, ha, b, hb, hAa, hAb, hab⟩
      exact ⟨a, ha, b, hb, hAa, (fpSumset_mem_iff hp1 A _ hb).mpr ⟨b, hb, 0, Nat.one_le_pow n p hp1, hAb, rfl, fpAdd_zero hp1 hb⟩, hab⟩
    · rintro ⟨a, ha, u, hu, hAa, hu1, hau⟩
      rcases (fpSumset_mem_iff hp1 A _ hu).mp hu1 with ⟨b, hb, z, _, hAb, hz0, hbz⟩
      have h0 : z = 0 := beq_iff_eq.mp hz0; subst h0; rw [fpAdd_zero hp1 hb] at hbz; subst hbz
      exact ⟨a, ha, b, hb, hAa, hAb, hau⟩
  have hiter_add : ∀ k l x y, x < N → y < N → fpIterSum p n A k x = true → fpIterSum p n A l y = true →
      fpIterSum p n A (k + l) (fpAdd p n x y) = true := by
    intro k; induction k with
    | zero =>
      intro l x y _ hy hx0 hly
      have h0 : x = 0 := beq_iff_eq.mp hx0; subst h0; rw [fpZero_add hp1 hy, Nat.zero_add]; exact hly
    | succ s ih =>
      intro l x y hx hy hsx hly
      rcases (fpSumset_mem_iff hp1 A _ hx).mp hsx with ⟨a, ha, u, hu, hAa, hsu, rfl⟩
      rw [Nat.succ_add, fpAdd_assoc hp1]
      exact hA_in_iter (s + l) a ha hAa (fpAdd p n u y) (fpAdd_lt hp1 n u y) (ih l u y hu hy hsu hly)
  have hS6_of_6diff : ∀ u1 u2, u1 < N → u2 < N → fpIterSum p n A 6 u1 = true → fpIterSum p n A 6 u2 = true →
      S6 (fpSub p n u1 u2) = true := fun u1 u2 hu1 hu2 h1 h2 =>
    (fpDiffset_mem_iff hp1 _ _ (fpSub_lt hp1 n u1 u2)).mpr ⟨u1, hu1, u2, hu2, h1, h2, rfl⟩
  have h2A2A_sum_sub_in_S6 : ∀ u v w, u < N → v < N → w < N →
      In2Asub2AFp p n A u → In2Asub2AFp p n A v → In2Asub2AFp p n A w →
      S6 (fpSub p n (fpAdd p n u v) w) = true := by
    intro u v w hu hv hw hIu hIv hIw
    rcases (fpDiffset_mem_iff hp1 _ _ hu).mp ((in2Asub2A_iff_diffset hp1 A hu).mp hIu) with ⟨p1, hp1', q1, hq1', h2p1, h2q1, rfl⟩
    rcases (fpDiffset_mem_iff hp1 _ _ hv).mp ((in2Asub2A_iff_diffset hp1 A hv).mp hIv) with ⟨p2, hp2', q2, hq2', h2p2, h2q2, rfl⟩
    rcases (fpDiffset_mem_iff hp1 _ _ hw).mp ((in2Asub2A_iff_diffset hp1 A hw).mp hIw) with ⟨p3, hp3', q3, hq3', h2p3, h2q3, rfl⟩
    have hP : fpIterSum p n A 6 (fpAdd p n (fpAdd p n p1 p2) q3) = true :=
      hiter_add 4 2 _ _ (fpAdd_lt hp1 n p1 p2) hq3'
        (hiter_add 2 2 _ _ hp1' hp2' ((h2A_eq_iter2 p1 hp1').mp h2p1) ((h2A_eq_iter2 p2 hp2').mp h2p2))
        ((h2A_eq_iter2 q3 hq3').mp h2q3)
    have hQ : fpIterSum p n A 6 (fpAdd p n (fpAdd p n q1 q2) p3) = true :=
      hiter_add 4 2 _ _ (fpAdd_lt hp1 n q1 q2) hp3'
        (hiter_add 2 2 _ _ hq1' hq2' ((h2A_eq_iter2 q1 hq1').mp h2q1) ((h2A_eq_iter2 q2 hq2').mp h2q2))
        ((h2A_eq_iter2 p3 hp3').mp h2p3)
    have halg : fpSub p n (fpAdd p n (fpSub p n p1 q1) (fpSub p n p2 q2)) (fpSub p n p3 q3) =
        fpSub p n (fpAdd p n (fpAdd p n p1 p2) q3) (fpAdd p n (fpAdd p n q1 q2) p3) := by
      unfold fpSub
      rw [fpNeg_add hp1, fpNeg_neg hp1 hq3', fpNeg_add hp1, fpNeg_add hp1]
      -- Both sides equal `((p1 + p2) + q3) + ((-q1 + -q2) + -p3)` by pure associativity & commutativity!
      let a := p1; let b := fpNeg p n q1; let c := p2; let d := fpNeg p n q2; let e := fpNeg p n p3; let f := q3
      have hrearr : ∀ u1 u2 u3 u4 u5 u6,
          fpAdd p n (fpAdd p n (fpAdd p n u1 u2) (fpAdd p n u3 u4)) (fpAdd p n u5 u6) =
          fpAdd p n (fpAdd p n (fpAdd p n u1 u3) u6) (fpAdd p n (fpAdd p n u2 u4) u5) := by
        intro u1 u2 u3 u4 u5 u6
        have h4 : fpAdd p n (fpAdd p n u1 u2) (fpAdd p n u3 u4) = fpAdd p n (fpAdd p n u1 u3) (fpAdd p n u2 u4) := by
          rw [fpAdd_assoc hp1, ← fpAdd_assoc hp1 n u2 u3 u4, fpAdd_comm hp1 n u2 u3,
              fpAdd_assoc hp1 n u3 u2 u4, ← fpAdd_assoc hp1]
        rw [h4, fpAdd_assoc hp1, fpAdd_comm hp1 n u5 u6, ← fpAdd_assoc hp1 n (fpAdd p n u2 u4) u6 u5,
            fpAdd_comm hp1 n (fpAdd p n u2 u4) u6, fpAdd_assoc hp1 n u6 (fpAdd p n u2 u4) u5, ← fpAdd_assoc hp1]
      exact hrearr a b c d e f
    rw [halg]; exact hS6_of_6diff _ _ (fpAdd_lt hp1 n _ _) (fpAdd_lt hp1 n _ _) hP hQ
  -- First prove `A1 := π(A)` has `|A1| = |A|` (`π` injective on `A`)!
  let A1 := fpImage p n π A
  have hπ_inj_2A2A : ∀ u < N, ∀ v < N, In2Asub2AFp p n A u → In2Asub2AFp p n A v → π u = π v → u = v := by
    intro u hu v hv hIu hIv heq
    have h0 : In2Asub2AFp p n A 0 := by
      rcases (setCardFp_pos_iff A).mp hA with ⟨a0, ha0, hAa0⟩
      exact ⟨a0, ha0, a0, ha0, a0, ha0, a0, ha0, hAa0, hAa0, hAa0, hAa0, fpSub_self hp1 n _⟩
    have hS6 : S6 (fpSub p n u v) = true := by
      have h := h2A2A_sum_sub_in_S6 u 0 v hu (Nat.one_le_pow n p hp1) hv hIu h0 hIv
      rwa [fpAdd_zero hp1 hu] at h
    have hsub0 : fpSub p n u v = 0 := hπ_ker (fpSub p n u v) (fpSub_lt hp1 n u v) hS6 (by rw [hπ_sub u hu v hv, heq, fpSub_self hp1 m])
    have := congrArg (fun z => fpAdd p n z v) hsub0
    rwa [fpSub_add_cancel hp1 hu, fpZero_add hp1 hv] at this
  have hπ_inj_A : ∀ a < N, ∀ b < N, A a = true → A b = true → π a = π b → a = b := by
    intro a ha b hb hAa hAb heq
    rcases (setCardFp_pos_iff A).mp hA with ⟨a0, ha0, hAa0⟩
    have hIa : In2Asub2AFp p n A (fpSub p n a a0) :=
      ⟨a, ha, a0, ha0, a0, ha0, a0, ha0, hAa, hAa0, hAa0, hAa0, by
        unfold fpSub; rw [fpNeg_add hp1, fpAdd_assoc hp1, ← fpAdd_assoc hp1 n a0 (fpNeg p n a0),
          fpAdd_neg hp1, fpZero_add hp1 (fpNeg_lt hp1 n a0)]⟩
    have hIb : In2Asub2AFp p n A (fpSub p n b a0) :=
      ⟨b, hb, a0, ha0, a0, ha0, a0, ha0, hAb, hAa0, hAa0, hAa0, by
        unfold fpSub; rw [fpNeg_add hp1, fpAdd_assoc hp1, ← fpAdd_assoc hp1 n a0 (fpNeg p n a0),
          fpAdd_neg hp1, fpZero_add hp1 (fpNeg_lt hp1 n a0)]⟩
    have hsub_eq : fpSub p n a a0 = fpSub p n b a0 :=
      hπ_inj_2A2A _ (fpSub_lt hp1 n a a0) _ (fpSub_lt hp1 n b a0) hIa hIb
        (by rw [hπ_sub a ha a0 ha0, hπ_sub b hb a0 ha0, heq])
    have := congrArg (fun z => fpAdd p n z a0) hsub_eq
    rwa [fpSub_add_cancel hp1 ha, fpSub_add_cancel hp1 hb] at this
  have hA1_card : setCardFp p m A1 = sizeA := by
    apply Nat.le_antisymm (setCardFp_image_le π A)
    exact setCardFp_le_of_inj π (fun x hx hAx => ⟨hπ_lt x hx, (fpImage_mem_iff π A (π x)).mpr ⟨x, hx, hAx, rfl⟩⟩) hπ_inj_A
  have hA1_pos : 0 < setCardFp p m A1 := by rw [hA1_card]; exact hA
  -- Step 3: Apply Pillar 2 ALL-PRIME Sanders Bogolyubov–Ruzsa to `A1 ⊆ 𝔽_p^m`!
  obtain ⟨Λ, _, hΛ_codim, hW'_sub, hW'_size, hW'_in⟩ :=
    sanders_quasipolynomial_bogolyubov_ruzsa_fp hp m A1 hA1_pos
  -- Bound `logInvDensityFp p m |A1| ≤ ceilLog2 (p * K^12) + 1`!
  have hR_le : logInvDensityFp p m (setCardFp p m A1) ≤ ceilLog2 (p * K ^ 12) + 1 := by
    unfold logInvDensityFp; rw [hA1_card]
    have hdiv_le : (p ^ m + sizeA - 1) / sizeA ≤ p * K ^ 12 := by
      have hlt : p ^ m + sizeA - 1 < (p * K ^ 12 + 1) * sizeA := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hq := (Nat.div_lt_iff_lt_mul hA).mpr hlt; dsimp only [sizeA] at hq ⊢; omega
    have hmono : ∀ a b, a ≤ b → ceilLog2 a ≤ ceilLog2 b := by
      intro a b hab
      have hpow := Nat.le_trans hab (le_two_pow_ceilLog2 b)
      exact ceilLog2_le_of_le_pow hpow
    have := hmono _ _ hdiv_le; omega
  have hcodim_mono : sandersCodimBoundFp (logInvDensityFp p m (setCardFp p m A1)) ≤
      sandersCodimBoundFp (ceilLog2 (p * K ^ 12) + 1) := by
    unfold sandersCodimBoundFp
    let R1 := logInvDensityFp p m (setCardFp p m A1)
    let R2 := ceilLog2 (p * K ^ 12) + 1
    have hR : R1 ≤ R2 := hR_le
    have hsq : (R1 + 3) ^ 2 ≤ (R2 + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 512 * R1 * (R1 + 3) ^ 2 + 1 ≤ 512 * R2 * (R2 + 3) ^ 2 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 512 hR) hsq) 1
    exact Nat.mul_le_mul_left 1536 (Nat.add_le_add_right (Nat.mul_le_mul hR h1) 2)
  have hΛ_bd : Λ.length ≤ sandersCodimBoundFp (ceilLog2 (p * K ^ 12) + 1) :=
    Nat.le_trans hΛ_codim hcodim_mono
  -- Step 4: Pull `W' := fpPerp p m Λ ⊆ 2A1 - 2A1` back to `W := {x ∈ 2A - 2A : W' (π x)}` in `𝔽_p^n`!
  let in2A2ABool : Nat → Bool := fpDiffset p n (fpSumset p n A A) (fpSumset p n A A)
  let W : Nat → Bool := fun x => in2A2ABool x && fpPerp p m Λ (π x)
  have hW_in2A2A : ∀ v < N, W v = true → In2Asub2AFp p n A v := fun v hv hWv =>
    (in2Asub2A_iff_diffset hp1 A hv).mpr ((Bool.and_eq_true ..).mp hWv).1
  have h0_in2A2A : In2Asub2AFp p n A 0 := by
    rcases (setCardFp_pos_iff A).mp hA with ⟨a0, ha0, hAa0⟩
    exact ⟨a0, ha0, a0, ha0, a0, ha0, a0, ha0, hAa0, hAa0, hAa0, hAa0, fpSub_self hp1 n _⟩
  -- Every `w' ∈ W'` has a preimage `z ∈ 2A - 2A` with `π z = w'`!
  have hW'_pre : ∀ w' < p ^ m, fpPerp p m Λ w' = true → ∃ z < N, W z = true ∧ π z = w' := by
    intro w' hw' hWw'
    have hIn1 := hW'_in w' hw' hWw'
    rcases hIn1 with ⟨b1, hb1, b2, hb2, b3, hb3, b4, hb4, h1, h2, h3, h4, heq⟩
    rcases (fpImage_mem_iff π A b1).mp h1 with ⟨a1, ha1, hA1', rfl⟩
    rcases (fpImage_mem_iff π A b2).mp h2 with ⟨a2, ha2, hA2', rfl⟩
    rcases (fpImage_mem_iff π A b3).mp h3 with ⟨a3, ha3, hA3', rfl⟩
    rcases (fpImage_mem_iff π A b4).mp h4 with ⟨a4, ha4, hA4', rfl⟩
    let z := fpSub p n (fpAdd p n a1 a2) (fpAdd p n a3 a4)
    have hz_lt : z < N := fpSub_lt hp1 n _ _
    have hπz : π z = w' := by
      dsimp only [z]
      rw [hπ_sub _ (fpAdd_lt hp1 n a1 a2) _ (fpAdd_lt hp1 n a3 a4), hπ_add a1 ha1 a2 ha2, hπ_add a3 ha3 a4 ha4, ← heq]
    have hIz : In2Asub2AFp p n A z := ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, hA1', hA2', hA3', hA4', rfl⟩
    refine ⟨z, hz_lt, ?_, hπz⟩
    dsimp only [W, in2A2ABool]; rw [(in2Asub2A_iff_diffset hp1 A hz_lt).mp hIz, hπz, hWw']; rfl
  -- Prove `W` is an `𝔽_p`-linear subspace of `𝔽_p^n`!
  have hW_sub : IsFpSubspace p n W := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [W, in2A2ABool]
      rw [(in2Asub2A_iff_diffset hp1 A (Nat.one_le_pow n p hp1)).mp h0_in2A2A, hπ_zero, hW'_sub.1]; rfl
    · intro x y hx hy hWx hWy
      have hπxy : fpPerp p m Λ (π (fpAdd p n x y)) = true := by
        rw [hπ_add x hx y hy]
        exact hW'_sub.2.1 (π x) (π y) (hπ_lt x hx) (hπ_lt y hy)
          ((Bool.and_eq_true ..).mp hWx).2 ((Bool.and_eq_true ..).mp hWy).2
      obtain ⟨z, hz_lt, hWz, hπz⟩ := hW'_pre (π (fpAdd p n x y)) (hπ_lt _ (fpAdd_lt hp1 n x y)) hπxy
      have hS6 : S6 (fpSub p n (fpAdd p n x y) z) = true :=
        h2A2A_sum_sub_in_S6 x y z hx hy hz_lt (hW_in2A2A x hx hWx) (hW_in2A2A y hy hWy) (hW_in2A2A z hz_lt hWz)
      have hsub0 : fpSub p n (fpAdd p n x y) z = 0 :=
        hπ_ker _ (fpSub_lt hp1 n _ _) hS6 (by rw [hπ_sub _ (fpAdd_lt hp1 n x y) z hz_lt, hπz, fpSub_self hp1 m])
      have heq_z : fpAdd p n x y = z := by
        have := congrArg (fun u => fpAdd p n u z) hsub0
        rwa [fpSub_add_cancel hp1 (fpAdd_lt hp1 n x y), fpZero_add hp1 hz_lt] at this
      rwa [heq_z]
    · -- Scalar multiplication `c * x` follows from repeated addition since `W` is an additive subgroup!
      intro c x hx hWx
      have hrec : ∀ t : Nat, W (fpScale p n t x) = true := by
        intro t; induction t with
        | zero =>
          have h0 : fpScale p n 0 x = 0 := by
            apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) (Nat.one_le_pow n p hp1)
            intro i hi; rw [fpCoord_scale hp1 hi, fpCoord_zero]; simp
          rw [h0]; dsimp only [W, in2A2ABool]
          rw [(in2Asub2A_iff_diffset hp1 A (Nat.one_le_pow n p hp1)).mp h0_in2A2A, hπ_zero, hW'_sub.1]; rfl
        | succ u ihu =>
          rw [fpScale_succ_eq_add hp1 u x]
          -- Reuse additive closure proven above!
          have hπxy : fpPerp p m Λ (π (fpAdd p n (fpScale p n u x) x)) = true := by
            rw [hπ_add _ (fpScale_lt hp1 n u x) x hx]
            exact hW'_sub.2.1 _ _ (hπ_lt _ (fpScale_lt hp1 n u x)) (hπ_lt x hx)
              ((Bool.and_eq_true ..).mp ihu).2 ((Bool.and_eq_true ..).mp hWx).2
          obtain ⟨z, hz_lt, hWz, hπz⟩ := hW'_pre _ (hπ_lt _ (fpAdd_lt hp1 n _ _)) hπxy
          have hS6 : S6 (fpSub p n (fpAdd p n (fpScale p n u x) x) z) = true :=
            h2A2A_sum_sub_in_S6 _ x z (fpScale_lt hp1 n u x) hx hz_lt
              (hW_in2A2A _ (fpScale_lt hp1 n u x) ihu) (hW_in2A2A x hx hWx) (hW_in2A2A z hz_lt hWz)
          have hsub0 : fpSub p n (fpAdd p n (fpScale p n u x) x) z = 0 :=
            hπ_ker _ (fpSub_lt hp1 n _ _) hS6 (by rw [hπ_sub _ (fpAdd_lt hp1 n _ _) z hz_lt, hπz, fpSub_self hp1 m])
          have heq_z : fpAdd p n (fpScale p n u x) x = z := by
            have := congrArg (fun q => fpAdd p n q z) hsub0
            rwa [fpSub_add_cancel hp1 (fpAdd_lt hp1 n _ _), fpZero_add hp1 hz_lt] at this
          rwa [heq_z]
      exact hrec c
  -- Bijection `π : W → W'`, so `|W| = |W'|`!
  have hW_card_eq : setCardFp p n W = setCardFp p m (fpPerp p m Λ) := by
    apply Nat.le_antisymm
    · exact setCardFp_le_of_inj π (fun x hx hWx => ⟨hπ_lt x hx, ((Bool.and_eq_true ..).mp hWx).2⟩)
        (fun x hx y hy hWx hWy heq => hπ_inj_2A2A x hx y hy (hW_in2A2A x hx hWx) (hW_in2A2A y hy hWy) heq)
    · let invW (w' : Nat) : Nat :=
        match (List.range N).find? (fun z => W z && (π z == w')) with
        | some z => z
        | none => 0
      have hinvW : ∀ w' < p ^ m, fpPerp p m Λ w' = true → invW w' < N ∧ W (invW w') = true ∧ π (invW w') = w' := by
        intro w' hw' hWw'
        obtain ⟨z0, hz0, hWz0, hπz0⟩ := hW'_pre w' hw' hWw'
        unfold invW
        cases hf : (List.range N).find? (fun z => W z && (π z == w')) with
        | none =>
          have := List.find?_eq_none.mp hf z0 (List.mem_range.mpr hz0)
          rw [hWz0, hπz0] at this; simp at this
        | some z =>
          have hm := List.mem_of_find?_eq_some hf; have hp' := List.find?_some hf
          exact ⟨List.mem_range.mp hm, ((Bool.and_eq_true ..).mp hp').1, beq_iff_eq.mp ((Bool.and_eq_true ..).mp hp').2⟩
      refine setCardFp_le_of_inj invW ?_ ?_
      · intro w' hw' hWw'; obtain ⟨h1, h2, _⟩ := hinvW w' hw' hWw'; exact ⟨h1, h2⟩
      · intro w1 hw1 w2 hw2 h1 h2 heq
        have a1 := (hinvW w1 hw1 h1).2.2; have a2 := (hinvW w2 hw2 h2).2.2
        rw [heq] at a1; exact a1.symm.trans a2
  have hW_pos : 0 < setCardFp p n W := (setCardFp_pos_iff W).mpr ⟨0, Nat.one_le_pow n p hp1, hW_sub.1⟩
  have hW_le_K4 : setCardFp p n W ≤ K ^ 4 * sizeA := by
    have hsub2 : setCardFp p n W ≤ setCardFp p n (fpDiffset p n (fpIterSum p n A 2) (fpIterSum p n A 2)) :=
      setCardFp_le_of_subset fun v hv hWv => by
        rcases (fpDiffset_mem_iff hp1 _ _ hv).mp ((Bool.and_eq_true ..).mp hWv).1 with ⟨u, hu, w, hw, h2u, h2w, heq⟩
        exact (fpDiffset_mem_iff hp1 _ _ hv).mpr ⟨u, hu, w, hw, (h2A_eq_iter2 u hu).mp h2u, (h2A_eq_iter2 w hw).mp h2w, heq⟩
    exact Nat.le_trans hsub2 hPR2
  -- Step 5: Apply Ruzsa Covering Lemma to `(A, W)`!
  obtain ⟨X, hX_nd, hX_mem, hX_card, hX_cov⟩ := ruzsa_covering_lemma_fp hp1 A W hW_pos
  have hAW_le : setCardFp p n (fpSumset p n A W) ≤ K ^ 5 * sizeA := by
    have hsub32 : setCardFp p n (fpSumset p n A W) ≤ setCardFp p n (fpDiffset p n (fpIterSum p n A 3) (fpIterSum p n A 2)) := by
      apply setCardFp_le_of_subset; intro z hz hAW
      rcases (fpSumset_mem_iff hp1 A W hz).mp hAW with ⟨a, ha, w, hw, hAa, hWw, rfl⟩
      rcases (fpDiffset_mem_iff hp1 _ _ hw).mp ((Bool.and_eq_true ..).mp hWw).1 with ⟨u, hu, v, hv, h2u, h2v, rfl⟩
      have h3 : fpIterSum p n A 3 (fpAdd p n a u) = true :=
        hA_in_iter 2 a ha hAa u hu ((h2A_eq_iter2 u hu).mp h2u)
      have h2 : fpIterSum p n A 2 v = true := (h2A_eq_iter2 v hv).mp h2v
      have hrew : fpAdd p n a (fpSub p n u v) = fpSub p n (fpAdd p n a u) v := by
        unfold fpSub; rw [fpAdd_assoc hp1]
      rw [hrew]
      exact (fpDiffset_mem_iff hp1 _ _ (fpSub_lt hp1 n _ _)).mpr ⟨fpAdd p n a u, fpAdd_lt hp1 n a u, v, hv, h3, h2, rfl⟩
    exact Nat.le_trans hsub32 hPR32
  have hX_bd : X.length ≤ sandersFRCosetBound p K := by
    unfold sandersFRCosetBound
    have hA_le_W : sizeA ≤ p ^ Λ.length * setCardFp p n W := by
      rw [hW_card_eq]
      calc sizeA = setCardFp p m A1 := hA1_card.symm
        _ ≤ p ^ m := setCardFp_le p m A1
        _ ≤ p ^ Λ.length * setCardFp p m (fpPerp p m Λ) := hW'_size
    have hmul : X.length * setCardFp p n W ≤ (K ^ 5 * p ^ Λ.length) * setCardFp p n W := by
      calc X.length * setCardFp p n W ≤ setCardFp p n (fpSumset p n A W) := hX_card
        _ ≤ K ^ 5 * sizeA := hAW_le
        _ ≤ K ^ 5 * (p ^ Λ.length * setCardFp p n W) := Nat.mul_le_mul_left _ hA_le_W
        _ = (K ^ 5 * p ^ Λ.length) * setCardFp p n W := (Nat.mul_assoc ..).symm
    have hX1 : X.length ≤ K ^ 5 * p ^ Λ.length := Nat.le_of_mul_le_mul_right hmul hW_pos
    exact Nat.le_trans hX1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1 hΛ_bd))
  -- Since `W` is a subspace, `W - W = W`!
  have hX_cov_W : ∀ a < N, A a = true → ∃ x ∈ X, W (fpSub p n a x) = true := by
    intro a ha hAa
    obtain ⟨x, hx, hWW⟩ := hX_cov a ha hAa
    rcases (fpDiffset_mem_iff hp1 W W (fpSub_lt hp1 n a x)).mp hWW with ⟨w1, hw1, w2, hw2, hW1, hW2, heq⟩
    refine ⟨x, hx, ?_⟩
    rw [← heq]; unfold fpSub
    rw [fpNeg_eq_scale_pred hp1 w2]
    exact hW_sub.2.1 w1 (fpScale p n (p - 1) w2) hw1 (fpScale_lt hp1 n _ _) hW1 (hW_sub.2.2 (p - 1) w2 hw2 hW2)
  exact ⟨W, X, hW_sub, hW_in2A2A, hW_le_K4, hX_nd, hX_mem, hX_bd, hX_cov_W⟩

/-! ### Section 4: Stage-2 `OP-13` — All-Odd-Prime `U³(𝔽_p^n)` Linearization, Quadratic Phase Integration, & `𝔽_5^n` Instantiation -/

/-- Product-space encoding `𝔽_p^n × 𝔽_p^n ≃ 𝔽_p^{2n}` via `z = h + p^n * y`. -/
def fpPairEncode (p n h y : Nat) : Nat := h + p ^ n * y
def fpPairFst (p n z : Nat) : Nat := z % p ^ n
def fpPairSnd (p n z : Nat) : Nat := z / p ^ n

theorem fpPairEncode_lt {p n h y : Nat} (_hp : 1 ≤ p) (hh : h < p ^ n) (hy : y < p ^ n) :
    fpPairEncode p n h y < p ^ (2 * n) := by
  unfold fpPairEncode
  have h2n : p ^ (2 * n) = p ^ n * p ^ n := by rw [← Nat.pow_add, show n + n = 2 * n by omega]
  rw [h2n]
  have h1 : p ^ n * (y + 1) ≤ p ^ n * p ^ n := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h1; omega

theorem fpPairFst_encode {p n h y : Nat} (hh : h < p ^ n) : fpPairFst p n (fpPairEncode p n h y) = h := by
  unfold fpPairFst fpPairEncode; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]

theorem fpPairSnd_encode {p n h y : Nat} (hp : 1 ≤ p) (hh : h < p ^ n) :
    fpPairSnd p n (fpPairEncode p n h y) = y := by
  unfold fpPairSnd fpPairEncode
  have hpos : 0 < p ^ n := Nat.one_le_pow n p hp
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hh, Nat.zero_add]

theorem fpPairEncode_fst_snd {p n z : Nat} : fpPairEncode p n (fpPairFst p n z) (fpPairSnd p n z) = z := by
  unfold fpPairEncode fpPairFst fpPairSnd; rw [Nat.add_comm]; exact Nat.div_add_mod z (p ^ n)

theorem fpPairEncode_add {p n h1 y1 h2 y2 : Nat} (hp : 1 ≤ p)
    (hh1 : h1 < p ^ n) (hy1 : y1 < p ^ n) (hh2 : h2 < p ^ n) (hy2 : y2 < p ^ n) :
    fpAdd p (2 * n) (fpPairEncode p n h1 y1) (fpPairEncode p n h2 y2) =
    fpPairEncode p n (fpAdd p n h1 h2) (fpAdd p n y1 y2) := by
  have hcoord : ∀ a b i, a < p ^ n → b < p ^ n → i < 2 * n →
      fpCoord p (fpPairEncode p n a b) i = if i < n then fpCoord p a i else fpCoord p b (i - n) := by
    intro a b i ha _ _
    unfold fpCoord fpPairEncode
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hpow : p ^ n = p ^ i * p ^ (n - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : (a + p ^ n * b) / p ^ i = a / p ^ i + p ^ (n - i) * b := by
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.one_le_pow i p hp)]
      have hmod : (p ^ (n - i) * b) % p = 0 := by
        have : n - i = (n - i - 1) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_mod_right]
      rw [hdiv, Nat.add_mod, hmod, Nat.add_zero, Nat.mod_mod]
    · simp only [hlt, ↓reduceIte]
      have hpow : p ^ i = p ^ n * p ^ (i - n) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.one_le_pow n p hp),
          Nat.div_eq_of_lt ha, Nat.zero_add]
  apply fpVec_ext hp (2 * n) (fpAdd_lt hp (2 * n) _ _) (fpPairEncode_lt hp (fpAdd_lt hp n _ _) (fpAdd_lt hp n _ _))
  intro i hi
  rw [fpCoord_add hp hi, hcoord _ _ i hh1 hy1 hi, hcoord _ _ i hh2 hy2 hi,
      hcoord _ _ i (fpAdd_lt hp n _ _) (fpAdd_lt hp n _ _) hi]
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, fpCoord_add hp hlt]
  · simp only [hlt, ↓reduceIte, fpCoord_add hp (by omega : i - n < n)]

theorem fpPairEncode_sub {p n h1 y1 h2 y2 : Nat} (hp : 1 ≤ p)
    (hh1 : h1 < p ^ n) (hy1 : y1 < p ^ n) (hh2 : h2 < p ^ n) (hy2 : y2 < p ^ n) :
    fpSub p (2 * n) (fpPairEncode p n h1 y1) (fpPairEncode p n h2 y2) =
    fpPairEncode p n (fpSub p n h1 h2) (fpSub p n y1 y2) := by
  have hadd1 := fpPairEncode_add hp (fpSub_lt hp n h1 h2) (fpSub_lt hp n y1 y2) hh2 hy2
  rw [fpSub_add_cancel hp hh1, fpSub_add_cancel hp hy1] at hadd1
  have hsub2 := congrArg (fun z => fpSub p (2 * n) z (fpPairEncode p n h2 y2)) hadd1
  rw [fpAdd_sub_cancel hp (fpPairEncode_lt hp (fpSub_lt hp n h1 h2) (fpSub_lt hp n y1 y2))] at hsub2
  exact hsub2.symm

theorem fpPairEncode_scale {p n c h y : Nat} (hp : 1 ≤ p) (hh : h < p ^ n) (hy : y < p ^ n) :
    fpScale p (2 * n) c (fpPairEncode p n h y) = fpPairEncode p n (fpScale p n c h) (fpScale p n c y) := by
  induction c with
  | zero =>
    have hz : ∀ m x, fpScale p m 0 x = 0 := fun m x => by
      apply fpVec_ext hp m (fpScale_lt hp m _ _) (Nat.one_le_pow m p hp)
      intro i hi; rw [fpCoord_scale hp hi, fpCoord_zero]; simp
    rw [hz, hz, hz]; unfold fpPairEncode; simp
  | succ k ih =>
    rw [fpScale_succ_eq_add hp k, ih, fpScale_succ_eq_add hp k, fpScale_succ_eq_add hp k,
        fpPairEncode_add hp (fpScale_lt hp n k h) (fpScale_lt hp n k y) hh hy]

/-- Constructive linear section extraction for ANY linear subspace `W ⊆ 𝔽_p^{2n}`!
    Produces `V1 = π_1(W)`, `V0 = {y : (0, y) ∈ W}`, `|V1| * |V0| = |W|`, and a global
    `𝔽_p`-linear map `M : 𝔽_p^n → 𝔽_p^n` whose graph over `V1` lies inside `W`! -/
theorem subspace_linear_section_fp {p n : Nat} (hp : IsPrimeNat p)
    (W : Nat → Bool) (hW : IsFpSubspace p (2 * n) W) :
    let V1 : Nat → Bool := fun h => (List.range (p ^ n)).any (fun y => W (fpPairEncode p n h y))
    let V0 : Nat → Bool := fun y => W (fpPairEncode p n 0 y)
    IsFpSubspace p n V1 ∧
    IsFpSubspace p n V0 ∧
    setCardFp p n V1 * setCardFp p n V0 = setCardFp p (2 * n) W ∧
    ∃ M : Nat → Nat,
      (∀ x < p ^ n, M x < p ^ n) ∧
      (∀ x < p ^ n, ∀ y < p ^ n, M (fpAdd p n x y) = fpAdd p n (M x) (M y)) ∧
      (∀ c x, x < p ^ n → M (fpScale p n c x) = fpScale p n c (M x)) ∧
      ∀ h < p ^ n, V1 h = true → W (fpPairEncode p n h (M h)) = true := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  intro V1 V0
  have hV1_iff : ∀ h, V1 h = true ↔ ∃ y < p ^ n, W (fpPairEncode p n h y) = true := fun h => by
    dsimp only [V1]; rw [List.any_eq_true]; constructor
    · rintro ⟨y, hy, hw⟩; exact ⟨y, List.mem_range.mp hy, hw⟩
    · rintro ⟨y, hy, hw⟩; exact ⟨y, List.mem_range.mpr hy, hw⟩
  have hV1_sub : IsFpSubspace p n V1 := by
    refine ⟨?_, ?_, ?_⟩
    · exact (hV1_iff 0).mpr ⟨0, Nat.one_le_pow n p hp1, by simpa [fpPairEncode] using hW.1⟩
    · intro h1 h2 hh1 hh2 hV1' hV2'
      rcases (hV1_iff h1).mp hV1' with ⟨y1, hy1, hw1⟩
      rcases (hV1_iff h2).mp hV2' with ⟨y2, hy2, hw2⟩
      exact (hV1_iff _).mpr ⟨fpAdd p n y1 y2, fpAdd_lt hp1 n y1 y2, by
        rw [← fpPairEncode_add hp1 hh1 hy1 hh2 hy2]
        exact hW.2.1 _ _ (fpPairEncode_lt hp1 hh1 hy1) (fpPairEncode_lt hp1 hh2 hy2) hw1 hw2⟩
    · intro c h hh hVh
      rcases (hV1_iff h).mp hVh with ⟨y, hy, hw⟩
      exact (hV1_iff _).mpr ⟨fpScale p n c y, fpScale_lt hp1 n c y, by
        rw [← fpPairEncode_scale hp1 hh hy]
        exact hW.2.2 c _ (fpPairEncode_lt hp1 hh hy) hw⟩
  have hV0_sub : IsFpSubspace p n V0 := by
    refine ⟨by simpa [V0, fpPairEncode] using hW.1, ?_, ?_⟩
    · intro y1 y2 hy1 hy2 h1 h2
      dsimp only [V0] at h1 h2 ⊢
      have h00 : fpAdd p n 0 0 = 0 := fpAdd_zero hp1 (Nat.one_le_pow n p hp1)
      rw [← h00, ← fpPairEncode_add hp1 (Nat.one_le_pow n p hp1) hy1 (Nat.one_le_pow n p hp1) hy2]
      exact hW.2.1 _ _ (fpPairEncode_lt hp1 (Nat.one_le_pow n p hp1) hy1) (fpPairEncode_lt hp1 (Nat.one_le_pow n p hp1) hy2) h1 h2
    · intro c y hy h1
      dsimp only [V0] at h1 ⊢
      have h0c : fpScale p n c 0 = 0 := fpScale_zero_right hp1 n c
      rw [← h0c, ← fpPairEncode_scale hp1 (Nat.one_le_pow n p hp1) hy]
      exact hW.2.2 c _ (fpPairEncode_lt hp1 (Nat.one_le_pow n p hp1) hy) h1
  -- Extract a maximal `𝔽_p`-independent basis `B` of `V1` and its dual basis `us`!
  let V1List := (List.range (p ^ n)).filter V1
  obtain ⟨B, hB_sub, hB_ind, hB_span⟩ := exists_maximal_fpIndep_span hp V1List (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
  obtain ⟨us, hus_len, hus_lt, hdelta⟩ := exists_dual_basis_fp hp B hB_ind
  -- For each basis vector `b ∈ B`, pick canonical `y_b < p^n` with `(b, y_b) ∈ W`!
  let yPick (h : Nat) : Nat :=
    match (List.range (p ^ n)).find? (fun y => W (fpPairEncode p n h y)) with
    | some y => y
    | none => 0
  have hyPick : ∀ h < p ^ n, V1 h = true → yPick h < p ^ n ∧ W (fpPairEncode p n h (yPick h)) = true := by
    intro h _ hVh
    rcases (hV1_iff h).mp hVh with ⟨y0, hy0, hw0⟩
    unfold yPick
    cases hf : (List.range (p ^ n)).find? (fun y => W (fpPairEncode p n h y)) with
    | none =>
      have hne := List.find?_eq_none.mp hf y0 (List.mem_range.mpr hy0)
      exact absurd hw0 hne
    | some y =>
      dsimp only
      have hfound := List.find?_some (p := fun z => W (fpPairEncode p n h z)) hf
      exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf), hfound⟩
  let ys : List Nat := B.map yPick
  -- Define global `𝔽_p`-linear map `M(x) := ∑_{j < |B|} ⟨x, us[j]⟩ * ys[j]`!
  let M (x : Nat) : Nat := fpLinComb p n (us.map (fun u => fpDot p n x u)) ys
  have hM_lt : ∀ x < p ^ n, M x < p ^ n := fun _ _ => fpLinComb_lt hp1 n _ _
  have hM_add : ∀ x < p ^ n, ∀ y < p ^ n, M (fpAdd p n x y) = fpAdd p n (M x) (M y) := by
    intro x _ y _
    dsimp only [M]
    -- Linearity of `fpLinComb` in the coefficient list!
    have hgen : ∀ (l1 l2 : List Nat),
        fpLinComb p n (l1.map (fun u => fpDot p n (fpAdd p n x y) u)) l2 =
        fpAdd p n (fpLinComb p n (l1.map (fun u => fpDot p n x u)) l2) (fpLinComb p n (l1.map (fun u => fpDot p n y u)) l2) := by
      intro l1; induction l1 with
      | nil => intro l2; simp [fpLinComb, fpAdd_zero hp1 (Nat.one_le_pow n p hp1)]
      | cons u ts ih =>
        intro l2; cases l2 with
        | nil => simp [fpLinComb, fpAdd_zero hp1 (Nat.one_le_pow n p hp1)]
        | cons w ws =>
          simp only [List.map_cons, fpLinComb]
          rw [ih ws, fpDot_add_left hp1]
          have hsc : fpScale p n ((fpDot p n x u + fpDot p n y u) % p) w =
              fpAdd p n (fpScale p n (fpDot p n x u) w) (fpScale p n (fpDot p n y u) w) := by
            apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) (fpAdd_lt hp1 n _ _)
            intro i hi; rw [fpCoord_scale hp1 hi, fpCoord_add hp1 hi, fpCoord_scale hp1 hi, fpCoord_scale hp1 hi,
              Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]
          rw [hsc]
          calc fpAdd p n (fpAdd p n (fpScale p n (fpDot p n x u) w) (fpScale p n (fpDot p n y u) w))
                (fpAdd p n (fpLinComb p n (ts.map (fun u => fpDot p n x u)) ws) (fpLinComb p n (ts.map (fun u => fpDot p n y u)) ws))
              = fpAdd p n (fpScale p n (fpDot p n x u) w)
                (fpAdd p n (fpLinComb p n (ts.map (fun u => fpDot p n x u)) ws)
                  (fpAdd p n (fpScale p n (fpDot p n y u) w) (fpLinComb p n (ts.map (fun u => fpDot p n y u)) ws))) := by
                rw [fpAdd_assoc hp1, ← fpAdd_assoc hp1 n (fpScale p n (fpDot p n y u) w),
                    fpAdd_comm hp1 n (fpScale p n (fpDot p n y u) w) (fpLinComb p n (ts.map (fun u => fpDot p n x u)) ws),
                    fpAdd_assoc hp1 n (fpLinComb p n (ts.map (fun u => fpDot p n x u)) ws)]
            _ = fpAdd p n (fpAdd p n (fpScale p n (fpDot p n x u) w) (fpLinComb p n (ts.map (fun u => fpDot p n x u)) ws))
                (fpAdd p n (fpScale p n (fpDot p n y u) w) (fpLinComb p n (ts.map (fun u => fpDot p n y u)) ws)) := by
                rw [← fpAdd_assoc hp1]
    exact hgen us ys
  have hM_scale : ∀ c x, x < p ^ n → M (fpScale p n c x) = fpScale p n c (M x) := by
    intro c x hx; induction c with
    | zero =>
      have hz : ∀ z, fpScale p n 0 z = 0 := fun z => by
        apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) (Nat.one_le_pow n p hp1)
        intro i hi; rw [fpCoord_scale hp1 hi, fpCoord_zero]; simp
      rw [hz x, hz (M x)]
      dsimp only [M]
      have hgen : ∀ (l1 l2 : List Nat), fpLinComb p n (l1.map (fun u => fpDot p n 0 u)) l2 = 0 := by
        intro l1; induction l1 with
        | nil => intro _; rfl
        | cons u ts ih =>
          intro l2; cases l2 with
          | nil => rfl
          | cons w ws =>
            simp only [List.map_cons, fpLinComb, fpDot_comm p n 0 u, fpDot_zero_right, hz w, ih ws]
            exact fpAdd_zero hp1 (Nat.one_le_pow n p hp1)
      exact hgen us ys
    | succ k ih =>
      rw [fpScale_succ_eq_add hp1 k x, fpScale_succ_eq_add hp1 k (M x), hM_add _ (fpScale_lt hp1 n k x) x hx, ih]
  -- Prove `(h, M h) ∈ W` for every `h ∈ V1`!
  have hM_in_W : ∀ h < p ^ n, V1 h = true → W (fpPairEncode p n h (M h)) = true := by
    intro h hh hVh
    have hspan : InFpSpan p n B h := hB_span h (List.mem_filter.mpr ⟨List.mem_range.mpr hh, hVh⟩)
    rcases hspan with ⟨cs0, hcs0_len, hh_eq0⟩
    let cs := cs0.map (· % p)
    have hcs_len : cs.length = B.length := by simp [cs, hcs0_len]
    have hcs_lt : ∀ c ∈ cs, c < p := fun c hc => by
      rw [List.mem_map] at hc; rcases hc with ⟨c0, _, rfl⟩; exact Nat.mod_lt c0 (by omega)
    have hh_eq : h = fpLinComb p n cs B := by
      have hmod_lc : ∀ (l1 l2 : List Nat), fpLinComb p n (l1.map (· % p)) l2 = fpLinComb p n l1 l2 := by
        intro l1; induction l1 with
        | nil => intro _; rfl
        | cons a ts ih =>
          intro l2; cases l2 with
          | nil => rfl
          | cons v vs =>
            simp only [List.map_cons, fpLinComb, ih vs]
            congr 1; apply fpVec_ext hp1 n (fpScale_lt hp1 n _ _) (fpScale_lt hp1 n _ _)
            intro i hi; rw [fpCoord_scale hp1 hi, fpCoord_scale hp1 hi, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [← hh_eq0]; exact (hmod_lc cs0 B).symm
    -- Because `⟨B[i], us[j]⟩ = δ_{ij}`, `⟨h, us[j]⟩ = cs[j]` for every `j < B.length`!
    have hcoeff : us.map (fun u => fpDot p n h u) = cs := by
      apply List.ext_getElem (by simp [hus_len, hcs_len])
      intro j hj1 hj2
      simp only [List.getElem_map]
      have hj_us : j < us.length := by simpa using hj1
      suffices fpDot p n h (us[j]'hj_us) = cs[j] by exact this
      clear hj1
      rw [hh_eq, fpDot_linComb_left hp1]
      have hzip : ∀ (m : Nat), m ≤ B.length →
          (List.zipWith (fun c v => c * fpDot p n v us[j]) (cs.take m) (B.take m)).foldl (· + ·) 0 =
          if j < m then cs[j]'(by omega) else 0 := by
        intro m; induction m with
        | zero => intro _; simp
        | succ s ihs =>
          intro hs
          have h1 : cs.take (s + 1) = cs.take s ++ [cs[s]'(by omega)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega : s < cs.length)]; simp
          have h2 : B.take (s + 1) = B.take s ++ [B[s]'(by omega)] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega : s < B.length)]; simp
          rw [h1, h2]
          have hza : ∀ {α β γ : Type} (F : α → β → γ) (a1 a2 : List α) (b1 b2 : List β),
              a1.length = b1.length → List.zipWith F (a1 ++ a2) (b1 ++ b2) = List.zipWith F a1 b1 ++ List.zipWith F a2 b2 := by
            intro _ _ _ F a1; induction a1 with
            | nil => intro _ b1 _ hl; cases b1 with | nil => rfl | cons _ _ => simp at hl
            | cons a as iha => intro a2 b1 b2 hl; cases b1 with | nil => simp at hl | cons b bs => simp [List.zipWith, iha a2 bs b2 (by simp at hl; omega)]
          rw [hza _ _ _ _ _ (by simp [List.length_take]; omega), List.foldl_append, ihs (by omega)]
          simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.foldl_cons, List.foldl_nil]
          rw [hdelta s j (by omega) (by omega)]
          by_cases hsj : s = j
          · subst hsj; simp
          · have hlt_iff : (j < s + 1) ↔ (j < s) := by omega
            simp [hsj, hlt_iff]
      have hfull := hzip B.length (Nat.le_refl _)
      rw [List.take_of_length_le (by omega : cs.length ≤ B.length), List.take_of_length_le (Nat.le_refl _)] at hfull
      rw [hfull]; simp only [show j < B.length by omega, ↓reduceIte]
      exact Nat.mod_eq_of_lt (hcs_lt cs[j] (List.getElem_mem hj2))
    -- Now `(fpLinComb cs B, fpLinComb cs (B.map yPick)) ∈ W` by induction on `(cs, B)`!
    have hcomb_W : ∀ (lC lB : List Nat), lC.length = lB.length →
        (∀ b ∈ lB, b < p ^ n ∧ V1 b = true) →
        W (fpPairEncode p n (fpLinComb p n lC lB) (fpLinComb p n lC (lB.map yPick))) = true := by
      intro lC; induction lC with
      | nil => intro lB hl _; cases lB with | nil => simpa [fpLinComb, fpPairEncode] using hW.1 | cons _ _ => simp at hl
      | cons c ct ihc =>
        intro lB hl hBmem; cases lB with
        | nil => simp at hl
        | cons b bt =>
          simp only [List.map_cons, fpLinComb]
          have hb := hBmem b (List.mem_cons_self ..)
          obtain ⟨hy_lt, hWb⟩ := hyPick b hb.1 hb.2
          have hrec := ihc bt (by simp at hl; omega) (fun x hx => hBmem x (List.mem_cons_of_mem b hx))
          rw [← fpPairEncode_add hp1 (fpScale_lt hp1 n c b) (fpScale_lt hp1 n c (yPick b)) (fpLinComb_lt hp1 n ct bt) (fpLinComb_lt hp1 n ct (bt.map yPick)),
              ← fpPairEncode_scale hp1 hb.1 hy_lt]
          exact hW.2.1 _ _ (fpScale_lt hp1 (2 * n) c _) (fpPairEncode_lt hp1 (fpLinComb_lt hp1 n ct bt) (fpLinComb_lt hp1 n ct (bt.map yPick)))
            (hW.2.2 c _ (fpPairEncode_lt hp1 hb.1 hy_lt) hWb) hrec
    have hB_mem_V1 : ∀ b ∈ B, b < p ^ n ∧ V1 b = true := fun b hb => by
      have hm := List.mem_filter.mp (hB_sub b hb); exact ⟨List.mem_range.mp hm.1, hm.2⟩
    dsimp only [M]; rw [hcoeff, hh_eq]
    exact hcomb_W cs B hcs_len hB_mem_V1
  -- Exact fiber count `|V1| * |V0| = |W|` via bijection `(h, y0) ↦ (h, M h + y0)`!
  have hcard_eq : setCardFp p n V1 * setCardFp p n V0 = setCardFp p (2 * n) W := by
    let L1 := (List.range (p ^ n)).filter V1
    let L0 := (List.range (p ^ n)).filter V0
    let LW := (List.range (p ^ (2 * n))).filter W
    let Ψ : Nat × Nat → Nat := fun hy => fpPairEncode p n hy.1 (fpAdd p n (M hy.1) hy.2)
    have hnd_p : (prodList L1 L0).Nodup := prodList_nodup (nodup_filter_fr V1 List.nodup_range) (nodup_filter_fr V0 List.nodup_range)
    have hnd_map : ((prodList L1 L0).map Ψ).Nodup := by
      refine nodup_map_inj_fr hnd_p ?_
      intro p1 hp1' p2 hp2' heq
      rcases p1 with ⟨h1, y1⟩; rcases p2 with ⟨h2, y2⟩
      rw [prodList_mem_iff] at hp1' hp2'
      have hh1 := List.mem_range.mp (List.mem_filter.mp hp1'.1).1
      have hh2 := List.mem_range.mp (List.mem_filter.mp hp2'.1).1
      have hy1 := List.mem_range.mp (List.mem_filter.mp hp1'.2).1
      have hy2 := List.mem_range.mp (List.mem_filter.mp hp2'.2).1
      have hf := congrArg (fpPairFst p n) heq
      dsimp only [Ψ] at hf; rw [fpPairFst_encode hh1, fpPairFst_encode hh2] at hf; subst hf
      have hs := congrArg (fpPairSnd p n) heq
      dsimp only [Ψ] at hs; rw [fpPairSnd_encode hp1 hh1, fpPairSnd_encode hp1 hh1] at hs
      have := congrArg (fun u => fpSub p n u (M h1)) hs
      rw [fpSub_add_left_cancel hp1 hy1, fpSub_add_left_cancel hp1 hy2] at this; rw [this]
    have hperm : ((prodList L1 L0).map Ψ).Perm LW := by
      refine (List.perm_ext_iff_of_nodup hnd_map (nodup_filter_fr W List.nodup_range)).mpr fun z => ?_
      constructor
      · intro hz; rw [List.mem_map] at hz; rcases hz with ⟨⟨h, y0⟩, hhy, rfl⟩
        rw [prodList_mem_iff] at hhy
        have hh := List.mem_filter.mp hhy.1; have hy0 := List.mem_filter.mp hhy.2
        have hh_lt := List.mem_range.mp hh.1; have hy0_lt := List.mem_range.mp hy0.1
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (fpPairEncode_lt hp1 hh_lt (fpAdd_lt hp1 n _ _)), ?_⟩
        dsimp only [Ψ]
        have hadd_p : fpPairEncode p n h (fpAdd p n (M h) y0) =
            fpAdd p (2 * n) (fpPairEncode p n h (M h)) (fpPairEncode p n 0 y0) := by
          rw [fpPairEncode_add hp1 hh_lt (hM_lt h hh_lt) (Nat.one_le_pow n p hp1) hy0_lt, fpAdd_zero hp1 hh_lt]
        rw [hadd_p]
        exact hW.2.1 _ _ (fpPairEncode_lt hp1 hh_lt (hM_lt h hh_lt)) (fpPairEncode_lt hp1 (Nat.one_le_pow n p hp1) hy0_lt)
          (hM_in_W h hh_lt hh.2) hy0.2
      · intro hz; rw [List.mem_filter, List.mem_range] at hz
        let h := fpPairFst p n z; let y := fpPairSnd p n z
        have hh_lt : h < p ^ n := Nat.mod_lt z (Nat.one_le_pow n p hp1)
        have hy_lt : y < p ^ n := by
          dsimp only [y, fpPairSnd]
          rw [Nat.div_lt_iff_lt_mul (Nat.one_le_pow n p hp1)]
          have h2n : p ^ (2 * n) = p ^ n * p ^ n := by rw [← Nat.pow_add, show n + n = 2 * n by omega]
          rw [← h2n]; exact hz.1
        have hz_eq : fpPairEncode p n h y = z := fpPairEncode_fst_snd
        have hVh : V1 h = true := (hV1_iff h).mpr ⟨y, hy_lt, by rw [hz_eq]; exact hz.2⟩
        let y0 := fpSub p n y (M h)
        have hy0_lt : y0 < p ^ n := fpSub_lt hp1 n y (M h)
        have hVy0 : V0 y0 = true := by
          dsimp only [V0, y0]
          have hsub_p : fpPairEncode p n 0 (fpSub p n y (M h)) =
              fpSub p (2 * n) (fpPairEncode p n h y) (fpPairEncode p n h (M h)) := by
            rw [fpPairEncode_sub hp1 hh_lt hy_lt hh_lt (hM_lt h hh_lt), fpSub_self hp1 n h]
          rw [hsub_p, hz_eq]
          unfold fpSub; rw [fpNeg_eq_scale_pred hp1]
          exact hW.2.1 z _ hz.1 (fpScale_lt hp1 (2 * n) _ _) hz.2
            (hW.2.2 (p - 1) _ (fpPairEncode_lt hp1 hh_lt (hM_lt h hh_lt)) (hM_in_W h hh_lt hVh))
        rw [List.mem_map]; refine ⟨(h, y0), prodList_mem_iff.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hh_lt, hVh⟩,
          List.mem_filter.mpr ⟨List.mem_range.mpr hy0_lt, hVy0⟩⟩, ?_⟩
        dsimp only [Ψ, y0]; rw [fpAdd_comm hp1, fpSub_add_cancel hp1 hy_lt, hz_eq]
    have hlen := hperm.length_eq
    rw [List.length_map, prodList_length] at hlen
    exact hlen
  exact ⟨hV1_sub, hV0_sub, hcard_eq, M, hM_lt, hM_add, hM_scale, hM_in_W⟩

/-- **CROWN THEOREM 3.2 (`R367b`, Stage-2 `OP-13` All-Prime `U³(𝔽_p^n)` Quasipolynomial Linearization)**:
    For EVERY prime `p ≥ 2`, `n`, map `φ : 𝔽_p^n → 𝔽_p^n`, and nonempty domain `H ⊆ 𝔽_p^n`
    whose graph `Γ = {(h, φ h) : h ∈ H} ⊆ 𝔽_p^{2n}` has doubling `|Γ + Γ| ≤ K * |Γ|` (`K ≥ 1`):
    there exist a global `𝔽_p`-linear map `M : 𝔽_p^n → 𝔽_p^n`, a constant shift `c_0 < p^n`,
    and a subset `H' ⊆ H` such that:
    1. **Exact Affine Linearization on `H'`**: `∀ h ∈ H', φ h = M h + c_0`,
    2. **Explicit Quasipolynomial Density Retention**:
       `|H'| * (K^4 * (sandersFRCosetBound p K)^2) ≥ |H|`! -/
theorem op13_quasipolynomial_u3_linearization_fp {p n K : Nat} (hp : IsPrimeNat p)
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
      setCardFp p n H ≤ setCardFp p n H' * (K ^ 4 * sandersFRCosetBound p K * sandersFRCosetBound p K) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let Γ : Nat → Bool := fun z => H (fpPairFst p n z) && (fpPairSnd p n z == φ (fpPairFst p n z))
  -- Exact graph cardinality `|Γ| = |H|`!
  have hΓ_card : setCardFp p (2 * n) Γ = setCardFp p n H := by
    apply Nat.le_antisymm
    · refine setCardFp_le_of_inj (fpPairFst p n) ?_ ?_
      · intro z _ hΓz; exact ⟨Nat.mod_lt z (Nat.one_le_pow n p hp1), ((Bool.and_eq_true ..).mp hΓz).1⟩
      · intro z1 _ z2 _ h1 h2 heq
        have hs1 : fpPairSnd p n z1 = φ (fpPairFst p n z1) := beq_iff_eq.mp ((Bool.and_eq_true ..).mp h1).2
        have hs2 : fpPairSnd p n z2 = φ (fpPairFst p n z2) := beq_iff_eq.mp ((Bool.and_eq_true ..).mp h2).2
        rw [← fpPairEncode_fst_snd (p := p) (n := n) (z := z1), ← fpPairEncode_fst_snd (p := p) (n := n) (z := z2),
            hs1, hs2, heq]
    · refine setCardFp_le_of_inj (fun h => fpPairEncode p n h (φ h)) ?_ ?_
      · intro h hh hHh
        refine ⟨fpPairEncode_lt hp1 hh (hφ_lt h hh), ?_⟩
        dsimp only [Γ]; rw [fpPairFst_encode hh, fpPairSnd_encode hp1 hh, hHh]; simp
      · intro h1 hh1 h2 hh2 _ _ heq
        have := congrArg (fpPairFst p n) heq
        rwa [fpPairFst_encode hh1, fpPairFst_encode hh2] at this
  have hΓ_pos : 0 < setCardFp p (2 * n) Γ := by rw [hΓ_card]; exact hH
  -- Step 1: Apply All-Prime Sanders Quasipolynomial Freiman–Ruzsa to `Γ ⊆ 𝔽_p^{2n}`!
  obtain ⟨W, X, hW_sub, _, hW_le, _, hX_mem, hX_len, hX_cov⟩ :=
    sanders_quasipolynomial_freiman_ruzsa_fp hp Γ hΓ_pos hK1 hΓ_double
  -- Pigeonhole over `X`: pick `x0 ∈ X` maximizing `H1 := {h ∈ H : (h, φ h) - x0 ∈ W}`!
  have hX_ne : X ≠ [] := by
    intro hnil
    rcases (setCardFp_pos_iff Γ).mp hΓ_pos with ⟨z, hz, hΓz⟩
    rcases hX_cov z hz hΓz with ⟨x, hx, _⟩; rw [hnil] at hx; cases hx
  let Hcoset (x0 : Nat) : Nat → Bool := fun h => H h && W (fpSub p (2 * n) (fpPairEncode p n h (φ h)) x0)
  have hsum_coset : setCardFp p n H ≤ sumNat X (fun x0 => setCardFp p n (Hcoset x0)) := by
    rw [setCardFp_eq_sumNat]
    have hrew : sumNat X (fun x0 => setCardFp p n (Hcoset x0)) =
        sumNat (List.range (p ^ n)) (fun h => sumNat X (fun x0 => if Hcoset x0 h then 1 else 0)) := by
      rw [sumNat_congr X _ _ (fun x0 _ => setCardFp_eq_sumNat p n (Hcoset x0)), sumNat_swap]
    rw [hrew]; apply sumNat_le_sumNat; intro h hh
    cases hHh : H h
    · simp
    · simp only [↓reduceIte]
      have hh_lt : h < p ^ n := List.mem_range.mp hh
      have hΓm : Γ (fpPairEncode p n h (φ h)) = true := by
        dsimp only [Γ]; rw [fpPairFst_encode hh_lt, fpPairSnd_encode hp1 hh_lt, hHh]; simp
      obtain ⟨x0, hx0, hWx0⟩ := hX_cov _ (fpPairEncode_lt hp1 hh_lt (hφ_lt h hh_lt)) hΓm
      have hgen : ∀ (l : List Nat), x0 ∈ l → 1 ≤ sumNat l (fun x => if Hcoset x h then 1 else 0) := by
        intro l; induction l with
        | nil => intro hm; cases hm
        | cons u ts ih =>
          intro hm; rw [sumNat_cons]
          rcases List.mem_cons.mp hm with rfl | ht
          · simp only [Hcoset, hHh, hWx0, Bool.and_self, ↓reduceIte]; omega
          · have := ih ht; omega
      exact hgen X hx0
  have hex_max : ∀ {α : Type} (l : List α) (F : α → Nat), l ≠ [] → ∃ a ∈ l, sumNat l F ≤ l.length * F a := by
    intro α l F; induction l with
    | nil => intro h; exact absurd rfl h
    | cons a ts ih =>
      intro _; cases ts with
      | nil => exact ⟨a, List.mem_cons_self .., by simp [sumNat]⟩
      | cons b ts' =>
        obtain ⟨m, hm, hbd⟩ := ih (by simp)
        by_cases ham : F a ≤ F m
        · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
          have h1 : F a + sumNat (b :: ts') F ≤ F m + (b :: ts').length * F m := Nat.add_le_add ham hbd
          have h2 : F m + (b :: ts').length * F m = (a :: b :: ts').length * F m := by
            rw [List.length_cons (a := a), Nat.add_one_mul]; omega
          rw [sumNat_cons]; omega
        · refine ⟨a, List.mem_cons_self .., ?_⟩
          have h1 : (b :: ts').length * F m ≤ (b :: ts').length * F a := Nat.mul_le_mul_left _ (by omega)
          have h2 : F a + (b :: ts').length * F a = (a :: b :: ts').length * F a := by
            rw [List.length_cons (a := a), Nat.add_one_mul]; omega
          rw [sumNat_cons]; omega
  obtain ⟨x0, hx0_mem, hx0_max⟩ := hex_max X (fun x => setCardFp p n (Hcoset x)) hX_ne
  let H1 := Hcoset x0
  have hH1_bd : setCardFp p n H ≤ sandersFRCosetBound p K * setCardFp p n H1 :=
    Nat.le_trans hsum_coset (Nat.le_trans hx0_max (Nat.mul_le_mul_right _ hX_len))
  -- Step 2: Extract global linear section `M` of `W` (`V1 = π_1(W)`, `V0 = {y : (0,y) ∈ W}`, `|V1|*|V0| = |W|`)!
  obtain ⟨hV1_sub, hV0_sub, hW_prod, M, hM_lt, hM_add, hM_scale, hM_in_W⟩ :=
    subspace_linear_section_fp hp W hW_sub
  let V1 : Nat → Bool := fun h => (List.range (p ^ n)).any (fun y => W (fpPairEncode p n h y))
  let V0 : Nat → Bool := fun y => W (fpPairEncode p n 0 y)
  let h0 := fpPairFst p n x0
  let y0 := fpPairSnd p n x0
  have hh0_lt : h0 < p ^ n := Nat.mod_lt x0 (Nat.one_le_pow n p hp1)
  have hy0_lt : y0 < p ^ n := by
    have hx0_lt := (hX_mem x0 hx0_mem).1
    dsimp only [y0, fpPairSnd]; rw [Nat.div_lt_iff_lt_mul (Nat.one_le_pow n p hp1)]
    have h2n : p ^ (2 * n) = p ^ n * p ^ n := by rw [← Nat.pow_add, show n + n = 2 * n by omega]
    rw [← h2n]; exact hx0_lt
  have hx0_eq : fpPairEncode p n h0 y0 = x0 := fpPairEncode_fst_snd
  -- Injection `h ↦ h - h0` from `H1` into `V1`, so `|H1| ≤ |V1|`!
  have hH1_le_V1 : setCardFp p n H1 ≤ setCardFp p n V1 := by
    refine setCardFp_le_of_inj (fun h => fpSub p n h h0) ?_ ?_
    · intro h hh hH1h
      have hWm := ((Bool.and_eq_true ..).mp hH1h).2
      rw [← hx0_eq, fpPairEncode_sub hp1 hh (hφ_lt h hh) hh0_lt hy0_lt] at hWm
      refine ⟨fpSub_lt hp1 n h h0, ?_⟩
      dsimp only [V1]; rw [List.any_eq_true]
      exact ⟨fpSub p n (φ h) y0, List.mem_range.mpr (fpSub_lt hp1 n _ _), hWm⟩
    · intro a ha b hb _ _ heq
      have := congrArg (fun u => fpAdd p n u h0) heq
      rwa [fpSub_add_cancel hp1 ha, fpSub_add_cancel hp1 hb] at this
  -- Bound `|V0| ≤ K^4 * sandersFRCosetBound p K`!
  have hH1_pos : 0 < setCardFp p n H1 := by
    by_cases h0' : setCardFp p n H1 = 0
    · rw [h0', Nat.mul_zero] at hH1_bd; omega
    · omega
  have hV0_bd : setCardFp p n V0 ≤ K ^ 4 * sandersFRCosetBound p K := by
    have hmul : setCardFp p n H1 * setCardFp p n V0 ≤ setCardFp p n H1 * (K ^ 4 * sandersFRCosetBound p K) := by
      calc setCardFp p n H1 * setCardFp p n V0
          ≤ setCardFp p n V1 * setCardFp p n V0 := Nat.mul_le_mul_right _ hH1_le_V1
        _ = setCardFp p (2 * n) W := hW_prod
        _ ≤ K ^ 4 * setCardFp p (2 * n) Γ := hW_le
        _ = K ^ 4 * setCardFp p n H := by rw [hΓ_card]
        _ ≤ K ^ 4 * (sandersFRCosetBound p K * setCardFp p n H1) := Nat.mul_le_mul_left _ hH1_bd
        _ = setCardFp p n H1 * (K ^ 4 * sandersFRCosetBound p K) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul hH1_pos
  -- Step 3: For every `h ∈ H1`, `φ h - M h - (y0 - M h0) ∈ V0`! Pigeonhole over `V0`!
  let baseC := fpSub p n y0 (M h0)
  have hbase_lt : baseC < p ^ n := fpSub_lt hp1 n _ _
  have hM_sub : ∀ a < p ^ n, ∀ b < p ^ n, M (fpSub p n a b) = fpSub p n (M a) (M b) := by
    intro a ha b hb
    have h1 := hM_add (fpSub p n a b) (fpSub_lt hp1 n a b) b hb
    rw [fpSub_add_cancel hp1 ha] at h1
    have h2 := congrArg (fun u => fpSub p n u (M b)) h1
    rw [fpAdd_sub_cancel hp1 (hM_lt _ (fpSub_lt hp1 n a b))] at h2
    exact h2.symm
  have hH1_in_V0 : ∀ h < p ^ n, H1 h = true → V0 (fpSub p n (fpSub p n (φ h) (M h)) baseC) = true := by
    intro h hh hH1h
    have hWm := ((Bool.and_eq_true ..).mp hH1h).2
    rw [← hx0_eq, fpPairEncode_sub hp1 hh (hφ_lt h hh) hh0_lt hy0_lt] at hWm
    have hV1h : V1 (fpSub p n h h0) = true := by
      dsimp only [V1]; rw [List.any_eq_true]
      exact ⟨fpSub p n (φ h) y0, List.mem_range.mpr (fpSub_lt hp1 n _ _), hWm⟩
    have hWM := hM_in_W (fpSub p n h h0) (fpSub_lt hp1 n h h0) hV1h
    -- Subtract `(h - h0, M(h - h0)) ∈ W` from `(h - h0, φ h - y0) ∈ W`!
    have hdiff_eq : fpSub p n (fpSub p n (φ h) y0) (M (fpSub p n h h0)) = fpSub p n (fpSub p n (φ h) (M h)) baseC := by
      rw [hM_sub h hh h0 hh0_lt]; dsimp only [baseC]; unfold fpSub
      rw [fpNeg_add hp1, fpNeg_neg hp1 (hM_lt h0 hh0_lt), fpNeg_add hp1, fpNeg_neg hp1 (hM_lt h0 hh0_lt)]
      rw [fpAdd_assoc hp1, ← fpAdd_assoc hp1 n (fpNeg p n y0) (fpNeg p n (M h)),
          fpAdd_comm hp1 n (fpNeg p n y0) (fpNeg p n (M h)), fpAdd_assoc hp1 n (fpNeg p n (M h)),
          ← fpAdd_assoc hp1]
    dsimp only [V0]; rw [← hdiff_eq]
    have hsub_p : fpPairEncode p n 0 (fpSub p n (fpSub p n (φ h) y0) (M (fpSub p n h h0))) =
        fpSub p (2 * n) (fpPairEncode p n (fpSub p n h h0) (fpSub p n (φ h) y0))
                        (fpPairEncode p n (fpSub p n h h0) (M (fpSub p n h h0))) := by
      rw [fpPairEncode_sub hp1 (fpSub_lt hp1 n h h0) (fpSub_lt hp1 n _ _) (fpSub_lt hp1 n h h0) (hM_lt _ (fpSub_lt hp1 n h h0)),
          fpSub_self hp1 n _]
    rw [hsub_p]
    -- `W` closed under subtraction (`u - v = u + (p - 1) * v`)!
    have hneg_w : ∀ z < p ^ (2 * n), W z = true → W (fpNeg p (2 * n) z) = true := fun z hz hWz => by
      rw [fpNeg_eq_scale_pred hp1 z]; exact hW_sub.2.2 (p - 1) z hz hWz
    unfold fpSub
    exact hW_sub.2.1 _ _ (fpPairEncode_lt hp1 (fpSub_lt hp1 n h h0) (fpSub_lt hp1 n _ _)) (fpNeg_lt hp1 (2 * n) _)
      hWm (hneg_w _ (fpPairEncode_lt hp1 (fpSub_lt hp1 n h h0) (hM_lt _ (fpSub_lt hp1 n h h0))) hWM)
  let V0List := (List.range (p ^ n)).filter V0
  have hV0_ne : V0List ≠ [] := by
    intro hnil
    have hm : 0 ∈ V0List := List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.one_le_pow n p hp1), hV0_sub.1⟩
    rw [hnil] at hm; cases hm
  let Hslice (v : Nat) : Nat → Bool := fun h => H1 h && (fpSub p n (fpSub p n (φ h) (M h)) baseC == v)
  have hsum_V0 : setCardFp p n H1 ≤ sumNat V0List (fun v => setCardFp p n (Hslice v)) := by
    rw [setCardFp_eq_sumNat]
    have hrew : sumNat V0List (fun v => setCardFp p n (Hslice v)) =
        sumNat (List.range (p ^ n)) (fun h => sumNat V0List (fun v => if Hslice v h then 1 else 0)) := by
      rw [sumNat_congr V0List _ _ (fun v _ => setCardFp_eq_sumNat p n (Hslice v)), sumNat_swap]
    rw [hrew]; apply sumNat_le_sumNat; intro h hh
    cases h1 : H1 h
    · simp
    · simp only [↓reduceIte]
      have hh_lt := List.mem_range.mp hh
      let v := fpSub p n (fpSub p n (φ h) (M h)) baseC
      have hv_mem : v ∈ V0List := List.mem_filter.mpr ⟨List.mem_range.mpr (fpSub_lt hp1 n _ _), hH1_in_V0 h hh_lt h1⟩
      have hgen : ∀ (l : List Nat), v ∈ l → 1 ≤ sumNat l (fun u => if Hslice u h then 1 else 0) := by
        intro l; induction l with
        | nil => intro hm; cases hm
        | cons u ts ih =>
          intro hm; rw [sumNat_cons]
          rcases List.mem_cons.mp hm with rfl | ht
          · simp only [Hslice, h1, v, beq_self_eq_true, Bool.and_self, ↓reduceIte]; omega
          · have := ih ht; omega
      exact hgen V0List hv_mem
  obtain ⟨vstar, hvstar_mem, hvstar_max⟩ := hex_max V0List (fun v => setCardFp p n (Hslice v)) hV0_ne
  let c0 := fpAdd p n baseC vstar
  let H' := Hslice vstar
  refine ⟨M, c0, H', fpAdd_lt hp1 n baseC vstar, hM_lt, hM_add, hM_scale, ?_, ?_⟩
  · intro h hh hH'
    have h1 := ((Bool.and_eq_true ..).mp hH').1
    have h2 : fpSub p n (fpSub p n (φ h) (M h)) baseC = vstar := beq_iff_eq.mp ((Bool.and_eq_true ..).mp hH').2
    refine ⟨((Bool.and_eq_true ..).mp h1).1, ?_⟩
    have s1 := congrArg (fun u => fpAdd p n u baseC) h2
    rw [fpSub_add_cancel hp1 (fpSub_lt hp1 n (φ h) (M h))] at s1
    have s2 := congrArg (fun u => fpAdd p n u (M h)) s1
    rw [fpSub_add_cancel hp1 (hφ_lt h hh)] at s2
    rw [s2]; dsimp only [c0]; rw [fpAdd_comm hp1 n vstar baseC, fpAdd_comm hp1 n (fpAdd p n baseC vstar)]
  · have hV0_len : V0List.length = setCardFp p n V0 := rfl
    have hH1_s : setCardFp p n H1 ≤ setCardFp p n V0 * setCardFp p n H' := by
      rw [← hV0_len]; exact Nat.le_trans hsum_V0 hvstar_max
    calc setCardFp p n H ≤ sandersFRCosetBound p K * setCardFp p n H1 := hH1_bd
      _ ≤ sandersFRCosetBound p K * (setCardFp p n V0 * setCardFp p n H') := Nat.mul_le_mul_left _ hH1_s
      _ ≤ sandersFRCosetBound p K * ((K ^ 4 * sandersFRCosetBound p K) * setCardFp p n H') :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hV0_bd)
      _ = setCardFp p n H' * (K ^ 4 * sandersFRCosetBound p K * sandersFRCosetBound p K) := by ac_rfl

/-- **All-Odd-Prime `p ≥ 3` Quadratic Phase Integration & Exact Derivative Identity (`op13_odd_prime_quadratic_phase_integration`)**:
    For EVERY odd prime `p ≥ 3` (`inv2 = (p + 1) / 2`), EVERY `𝔽_p`-linear map `M : 𝔽_p^n → 𝔽_p^n`
    symmetric on a subspace `V` (`∀ u v ∈ V, ⟨M u, v⟩ = ⟨u, M v⟩`), and EVERY shift `c_0`:
    the quadratic phase `Q(x) := ((p + 1) / 2 * ⟨M x, x⟩ + ⟨c_0, x⟩) % p` satisfies the **EXACT**
    `U³` quadratic derivative identity
    `Q(x + h) ≡ Q(x) + ⟨M h, x⟩ + Q(h) (mod p)`
    for ALL `x, h ∈ V`! -/
theorem op13_odd_prime_quadratic_phase_integration {p n : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p)
    (V : Nat → Bool) (_hV : IsFpSubspace p n V)
    (M : Nat → Nat) (c0 : Nat)
    (hM_add : ∀ x < p ^ n, ∀ y < p ^ n, M (fpAdd p n x y) = fpAdd p n (M x) (M y))
    (hM_sym : ∀ u < p ^ n, ∀ v < p ^ n, V u = true → V v = true → fpDot p n (M u) v = fpDot p n u (M v)) :
    let inv2 := (p + 1) / 2
    let Q (x : Nat) : Nat := (inv2 * fpDot p n (M x) x + fpDot p n c0 x) % p
    (2 * inv2) % p = 1 ∧
    ∀ x < p ^ n, ∀ h < p ^ n, V x = true → V h = true →
      Q (fpAdd p n x h) = (Q x + fpDot p n (M h) x + Q h) % p := by
  have hp1 : 1 ≤ p := by omega
  -- Odd prime `p ≥ 3` is odd!
  have hp_odd : p % 2 = 1 := by
    by_cases he : p % 2 = 0
    · exfalso; exact hp.2 2 (by decide) (by omega) ⟨p / 2, by omega⟩
    · omega
  intro inv2 Q
  have h2inv : (2 * inv2) % p = 1 := by
    have heq : 2 * inv2 = p + 1 := by dsimp only [inv2]; omega
    rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h2inv, ?_⟩
  intro x hx h hh hVx hVh
  dsimp only [Q]
  rw [hM_add x hx h hh, fpDot_add_left hp1, fpDot_add_right hp1, fpDot_add_right hp1, fpDot_add_right hp1]
  -- Symmetry: `⟨M x, h⟩ = ⟨x, M h⟩ = ⟨M h, x⟩`!
  have hsym : fpDot p n (M x) h = fpDot p n (M h) x := by
    rw [hM_sym x hx h hh hVx hVh, fpDot_comm]
  rw [hsym]
  -- Collapse modular arithmetic: `inv2 * (⟨Mx,x⟩ + 2⟨Mh,x⟩ + ⟨Mh,h⟩) + ⟨c0,x⟩ + ⟨c0,h⟩ ≡ Q(x) + ⟨Mh,x⟩ + Q(h) (mod p)`!
  let a := fpDot p n (M x) x
  let b := fpDot p n (M h) x
  let c := fpDot p n (M h) h
  let d1 := fpDot p n c0 x
  let d2 := fpDot p n c0 h
  have hgoalL : (inv2 * (((a + b) % p + (b + c) % p) % p) + (d1 + d2) % p) % p =
      (inv2 * (a + c) + (2 * inv2) * b + d1 + d2) % p := by
    have h1 : ((a + b) % p + (b + c) % p) % p = (a + c + 2 * b) % p := by
      rw [← Nat.add_mod]; congr 1; omega
    rw [h1, Nat.add_mod, Nat.mul_mod inv2, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; rw [Nat.mul_add]; ac_rfl
  have hR : ((inv2 * a + d1) % p + b + (inv2 * c + d2) % p) % p =
      (inv2 * (a + c) + (2 * inv2) * b + d1 + d2) % p := by
    have h1 : ((inv2 * a + d1) % p + b + (inv2 * c + d2) % p) % p =
        (inv2 * a + d1 + b + (inv2 * c + d2)) % p := by
      have ha : ((inv2 * a + d1) % p + b) % p = (inv2 * a + d1 + b) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((inv2 * a + d1) % p + b), ha, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2b : ((2 * inv2) * b) % p = b % p := by
      rw [Nat.mul_mod, h2inv, Nat.one_mul, Nat.mod_mod]
    have hrew1 : inv2 * a + d1 + b + (inv2 * c + d2) = (inv2 * (a + c) + d1 + d2) + b := by
      rw [Nat.mul_add]; omega
    have hrew2 : inv2 * (a + c) + (2 * inv2) * b + d1 + d2 = (inv2 * (a + c) + d1 + d2) + (2 * inv2) * b := by omega
    rw [hrew1, hrew2, Nat.add_mod _ b, Nat.add_mod _ ((2 * inv2) * b), h2b]
  exact hgoalL.trans hR.symm

/-- **Explicit `𝔽_5^n` Instantiation (`op13_f5_u3_linearization_and_quadratic_phase`)**:
    Specializes BOTH Stage-2 `OP-13` crowns cleanly to `p = 5` (`IsPrimeNat 5`, `inv2 = 3`,
    `2 * 3 ≡ 1 (mod 5)`), giving quasipolynomial affine linearization + exact quadratic phase integration
    over `𝔽_5^n` for ALL `n : Nat`! -/
theorem op13_f5_u3_linearization_and_quadratic_phase (n K : Nat)
    (H : Nat → Bool) (φ : Nat → Nat)
    (hH : 0 < setCardFp 5 n H) (hφ_lt : ∀ h < 5 ^ n, φ h < 5 ^ n) (hK1 : 1 ≤ K)
    (hΓ_double :
      let Γ : Nat → Bool := fun z => H (fpPairFst 5 n z) && (fpPairSnd 5 n z == φ (fpPairFst 5 n z))
      setCardFp 5 (2 * n) (fpSumset 5 (2 * n) Γ Γ) ≤ K * setCardFp 5 (2 * n) Γ) :
    ∃ (M : Nat → Nat) (c0 : Nat) (H' : Nat → Bool),
      c0 < 5 ^ n ∧
      (∀ x < 5 ^ n, M x < 5 ^ n) ∧
      (∀ x < 5 ^ n, ∀ y < 5 ^ n, M (fpAdd 5 n x y) = fpAdd 5 n (M x) (M y)) ∧
      (∀ h < 5 ^ n, H' h = true → H h = true ∧ φ h = fpAdd 5 n (M h) c0) ∧
      setCardFp 5 n H ≤ setCardFp 5 n H' * (K ^ 4 * sandersFRCosetBound 5 K * sandersFRCosetBound 5 K) ∧
      ∀ (V : Nat → Bool), IsFpSubspace 5 n V →
        (∀ u < 5 ^ n, ∀ v < 5 ^ n, V u = true → V v = true → fpDot 5 n (M u) v = fpDot 5 n u (M v)) →
        let Q (x : Nat) : Nat := (3 * fpDot 5 n (M x) x + fpDot 5 n c0 x) % 5
        ∀ x < 5 ^ n, ∀ h < 5 ^ n, V x = true → V h = true →
          Q (fpAdd 5 n x h) = (Q x + fpDot 5 n (M h) x + Q h) % 5 := by
  have hp5 : IsPrimeNat 5 := ⟨by decide, fun d hd1 hd5 ⟨q, hq⟩ => by
    have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl | rfl <;> omega⟩
  obtain ⟨M, c0, H', hc0, hM_lt, hM_add, _, hH'_aff, hH'_card⟩ :=
    op13_quasipolynomial_u3_linearization_fp hp5 H φ hH hφ_lt hK1 hΓ_double
  refine ⟨M, c0, H', hc0, hM_lt, hM_add, hH'_aff, hH'_card, ?_⟩
  intro V hV hsym
  exact (op13_odd_prime_quadratic_phase_integration hp5 (by decide : 3 ≤ 5) V hV M c0 hM_add hsym).2

end Wave8Apex.AllPrimeFreimanRuzsaAndU3

