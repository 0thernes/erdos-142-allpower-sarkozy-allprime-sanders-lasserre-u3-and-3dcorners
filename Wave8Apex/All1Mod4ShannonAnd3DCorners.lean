/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

/-!
# Pillar 5 (`R369`):
# Complete All-`1 (mod 4)` Infinite `D = 8` Shannon Capacity Family (`n ≥ 17`)
# & Universal 3D Corners (5-Corner Parity Theorem, `c_3(ℤ/3ℤ) = 18`, & Order-4 2D-Tie vs 3D-Split)

Zero Mathlib, zero floats, zero `sorry`, zero `native_decide`, zero `maxHeartbeats` overrides.

## Principal Results
1. **Complete All-`1 (mod 4)` Infinite `D = 8` Shannon Capacity Family (`shannon_d8_beats_hales_all_1mod4`)**:
   Closes all 4 residue classes modulo 16 (`16t+1, 16t+5, 16t+9, 16t+13` for ALL `t ≥ 1`),
   proving via a unified 6-interval quotient certificate that for EVERY `n ≥ 17` with `n % 4 = 1`,
   the literal 8-fold strong product `C_n^{\boxtimes 8}` contains an explicit `Nodup` independent set
   of size `M * n^4 > halesD2(n)^4`, together with concrete improved records for `C_105`
   (`M = 465,465`, size `56,577,561,665,625`) and the 7 consecutive cycles `C_109, C_113, C_117,
   C_121, C_125, C_129, C_133`.
2. **Universal 3D Corners `3/4` Bound & 5-Corner Mod-2 Parity Obstruction**:
   - `corners3d_universal_three_quarters_bound`: For EVERY nontrivial finite group `G` (`|G| ≥ 2`),
     every 3D right-right corner-free `A ⊆ G^3` satisfies `4 * |A| ≤ 3 * |G|^3`.
   - `corners3d_five_corner_parity_obstruction`: For EVERY finite group `G` (Abelian or non-Abelian)
     containing ANY element `g` of order `≥ 3` (`g ≠ e ∧ g * g ≠ e`, i.e., every non-elementary-2-group),
     `4 * |A| < 3 * |G|^3` strictly (via a 5-corner mod-2 parity identity `5 = 2m`).
   - `corners3d_subgroup_coset_bound`: Universal 3D subgroup-coset lifting `c_3(G) ≤ [G:H]^3 * c_3(H)`.
3. **Pure-Kernel Exact 3D Corner Numbers & Order-4 2D-Tie vs 3D-Split**:
   - Exact `c_3(ℤ/2ℤ) = 6`, exact `c_3(ℤ/3ℤ) = 18` (pure-kernel 512-slice proof), exact `c_3(𝔽_2^2) = 48`
     (explicit `𝔽_4`-hyperplane saturating the `3/4` ceiling).
   - `order4_2d_tie_vs_3d_split`: In 2D, both order-4 groups tie at the `|G|^2/2` ceiling
     (`c_2(ℤ/4ℤ) = 8 = c_2(𝔽_2^2)`), whereas in 3D they strictly split
     (`42 ≤ c_3(ℤ/4ℤ) ≤ 47 < 48 = c_3(𝔽_2^2)`).
   - Universal order-3 and order-4 subgroup corollaries: `3 * |A| ≤ 2 * |G|^3` whenever `G` contains
     a `ℤ/3ℤ` subgroup, and `64 * |A| ≤ 47 * |G|^3` whenever `G` contains a `ℤ/4ℤ` subgroup.
-/

namespace Wave8Apex.All1Mod4ShannonAnd3DCorners

/-! ### Part A: Complete All-`1 (mod 4)` Infinite `D = 8` Shannon Capacity Family (`n ≥ 17`) -/

/-- Closed-neighborhood adjacency on the cycle `C_n`: `u` and `v` are equal or adjacent mod `n`. -/
def cycleClose (n u v : Nat) : Prop :=
  u = v ∨ (u + 1) % n = v ∨ (v + 1) % n = u

/-- Literal adjacency in the 8-fold strong product `C_n^{\boxtimes 8}` on `[0, n)^8`. -/
def strongProd8Adj (n : Nat) (u v : Fin 8 → Nat) : Prop :=
  u ≠ v ∧ ∀ i : Fin 8, cycleClose n (u i) (v i)

/-- Exact Hales (1973) `D = 2` baseline `α(C_n^{\boxtimes 2}) ≥ ⌊n * ⌊(n-1)/2⌋ / 2⌋`. -/
def halesD2 (n : Nat) : Nat := (n * ((n - 1) / 2)) / 2

/-- Constructive Bohman-type `D = 8` lattice code vertex from `(a, b0, b1, b2, b3)`
    with `a < M` and `b_j < n`:
    each coordinate pair `(2j, 2j+1)` is `(b_j, (2 * b_j + ⌊n * ((c_j * a) % M) / M⌋) % n)`. -/
def bohmanD8Vertex (n M c1 c2 c3 a b0 b1 b2 b3 : Nat) : Fin 8 → Nat
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => (2 * b0 + (n * (a % M)) / M) % n
  | ⟨2, _⟩ => b1
  | ⟨3, _⟩ => (2 * b1 + (n * ((c1 * a) % M)) / M) % n
  | ⟨4, _⟩ => b2
  | ⟨5, _⟩ => (2 * b2 + (n * ((c2 * a) % M)) / M) % n
  | ⟨6, _⟩ => b3
  | ⟨7, _⟩ => (2 * b3 + (n * ((c3 * a) % M)) / M) % n

/-- Explicit `M * n^4`-element vertex list in `[0, n)^8`. -/
def bohmanD8Code (n M c1 c2 c3 : Nat) : List (Fin 8 → Nat) :=
  (List.range M).flatMap fun a =>
    (List.range n).flatMap fun b0 =>
      (List.range n).flatMap fun b1 =>
        (List.range n).flatMap fun b2 =>
          (List.range n).map fun b3 =>
            bohmanD8Vertex n M c1 c2 c3 a b0 b1 b2 b3

/-- Helper: cyclic distance `≤ 3` on `ℤ/nℤ`. -/
def cyclicDistLe3 (n s1 s2 : Nat) : Prop :=
  s1 ≤ s2 + 3 ∧ s2 ≤ s1 + 3 ∨
  s1 + n ≤ s2 + 3 ∨
  s2 + n ≤ s1 + 3

/-- Helper: modular subtraction distance `≤ 1` on `ℤ/nℤ` (`cycleClose n u v`). -/
private theorem cycleClose_pair_implies_shift_le3 {n b1 b2 s1 s2 : Nat} (hn : 9 ≤ n)
    (hb1 : b1 < n) (hb2 : b2 < n) (hs1 : s1 < n) (hs2 : s2 < n)
    (hB : cycleClose n b1 b2)
    (hY : cycleClose n ((2 * b1 + s1) % n) ((2 * b2 + s2) % n)) :
    cyclicDistLe3 n s1 s2 := by
  -- Use signed residues mod `n`: `b1 - b2 ≡ δ ∈ {-1, 0, 1}`, `(2b1+s1) - (2b2+s2) ≡ ε ∈ {-1, 0, 1}`,
  -- so `s1 - s2 ≡ ε - 2δ ∈ {-3, -2, -1, 0, 1, 2, 3} (mod n)`!
  have hdiff_mod : ∀ u v : Nat, u < n → v < n → cycleClose n u v →
      (u : Int) - (v : Int) = 0 ∨ (u : Int) - (v : Int) = 1 ∨ (u : Int) - (v : Int) = -1 ∨
      (u : Int) - (v : Int) = (n : Int) - 1 ∨ (u : Int) - (v : Int) = 1 - (n : Int) := by
    intro u v hu hv hc
    rcases hc with rfl | h1 | h2
    · left; omega
    · by_cases hu1 : u + 1 < n
      · rw [Nat.mod_eq_of_lt hu1] at h1; right; right; left; omega
      · have : u + 1 = n := by omega
        rw [this, Nat.mod_self] at h1; right; right; right; left; omega
    · by_cases hv1 : v + 1 < n
      · rw [Nat.mod_eq_of_lt hv1] at h2; right; left; omega
      · have : v + 1 = n := by omega
        rw [this, Nat.mod_self] at h2; right; right; right; right; omega
  -- Convert `((2*b1 + s1) % n : Int)` via quotient `q1, q2 ∈ {0, 1, 2}`!
  let y1 := (2 * b1 + s1) % n
  let y2 := (2 * b2 + s2) % n
  let q1 := (2 * b1 + s1) / n
  let q2 := (2 * b2 + s2) / n
  have hdiv1 : 2 * b1 + s1 = n * q1 + y1 := (Nat.div_add_mod (2 * b1 + s1) n).symm
  have hdiv2 : 2 * b2 + s2 = n * q2 + y2 := (Nat.div_add_mod (2 * b2 + s2) n).symm
  have hy1 : y1 < n := Nat.mod_lt _ (by omega)
  have hy2 : y2 < n := Nat.mod_lt _ (by omega)
  have hB' := hdiff_mod b1 b2 hb1 hb2 hB
  have hY' := hdiff_mod y1 y2 hy1 hy2 hY
  -- In every combination, `(s1 : Int) - (s2 : Int) = k * n + r` with `-3 ≤ r ≤ 3`,
  -- and since `-n < s1 - s2 < n`, `k ∈ {-1, 0, 1}`!
  have hB_kr : ∃ kB : Int, ∃ dB : Int, (-1 ≤ dB ∧ dB ≤ 1) ∧ (b1 : Int) - (b2 : Int) = kB * (n : Int) + dB := by
    rcases hB' with h | h | h | h | h
    · exact ⟨0, 0, by omega, by omega⟩
    · exact ⟨0, 1, by omega, by omega⟩
    · exact ⟨0, -1, by omega, by omega⟩
    · exact ⟨1, -1, by omega, by omega⟩
    · exact ⟨-1, 1, by omega, by omega⟩
  have hY_kr : ∃ kY : Int, ∃ dY : Int, (-1 ≤ dY ∧ dY ≤ 1) ∧ (y1 : Int) - (y2 : Int) = kY * (n : Int) + dY := by
    rcases hY' with h | h | h | h | h
    · exact ⟨0, 0, by omega, by omega⟩
    · exact ⟨0, 1, by omega, by omega⟩
    · exact ⟨0, -1, by omega, by omega⟩
    · exact ⟨1, -1, by omega, by omega⟩
    · exact ⟨-1, 1, by omega, by omega⟩
  have hmod_r : ∃ k : Int, ∃ r : Int, (-3 ≤ r ∧ r ≤ 3) ∧ (s1 : Int) - (s2 : Int) = k * (n : Int) + r := by
    rcases hB_kr with ⟨kB, dB, hdB, hBeq⟩
    rcases hY_kr with ⟨kY, dY, hdY, hYeq⟩
    refine ⟨(q1 : Int) - (q2 : Int) + kY - 2 * kB, dY - 2 * dB, by omega, ?_⟩
    have hd1 : (2 : Int) * (b1 : Int) + (s1 : Int) = (n : Int) * (q1 : Int) + (y1 : Int) := by grind
    have hd2 : (2 : Int) * (b2 : Int) + (s2 : Int) = (n : Int) * (q2 : Int) + (y2 : Int) := by grind
    grind
  rcases hmod_r with ⟨k, r, ⟨hr1, hr2⟩, heq⟩
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have h1 : -(n : Int) < (s1 : Int) - (s2 : Int) := by omega
    have h2 : (s1 : Int) - (s2 : Int) < (n : Int) := by omega
    by_cases hk2 : 2 ≤ k
    · have := Int.mul_le_mul_of_nonneg_right hk2 (show (0 : Int) ≤ (n : Int) by omega); omega
    · by_cases hkm2 : k ≤ -2
      · have := Int.mul_le_mul_of_nonneg_right hkm2 (show (0 : Int) ≤ (n : Int) by omega); omega
      · omega
  unfold cyclicDistLe3
  rcases hk_cases with rfl | rfl | rfl
  · right; left; omega
  · left; omega
  · right; right; omega

/-- If `s1 = (n * w1) / M` and `s2 = (n * w2) / M` have `cyclicDistLe3 n s1 s2`,
    then `r = (w1 + M - w2) % M` satisfies `n * r < 4 * M ∨ (n - 4) * M < n * r`! -/
private theorem cyclicDistLe3_implies_mod_near_zero {n M w1 w2 : Nat} (hn : 9 ≤ n) (hM : 1 ≤ M)
    (hw1 : w1 < M) (hw2 : w2 < M)
    (hdist : cyclicDistLe3 n ((n * w1) / M) ((n * w2) / M)) :
    let r := (w1 + M - w2) % M
    n * r < 4 * M ∨ (n - 4) * M < n * r := by
  dsimp only
  let s1 := (n * w1) / M
  let s2 := (n * w2) / M
  have h1_lo : M * s1 ≤ n * w1 := Nat.mul_div_le (n * w1) M
  have h1_hi : n * w1 < M * (s1 + 1) := by
    have hdiv := Nat.div_add_mod (n * w1) M
    have hrem := Nat.mod_lt (n * w1) (by omega : 0 < M)
    dsimp only [s1]; rw [Nat.mul_add, Nat.mul_one]; omega
  have h2_lo : M * s2 ≤ n * w2 := Nat.mul_div_le (n * w2) M
  have h2_hi : n * w2 < M * (s2 + 1) := by
    have hdiv := Nat.div_add_mod (n * w2) M
    have hrem := Nat.mod_lt (n * w2) (by omega : 0 < M)
    dsimp only [s2]; rw [Nat.mul_add, Nat.mul_one]; omega
  -- Compute `(w1 + M - w2) % M` in both cases `w2 ≤ w1` and `w1 < w2`!
  by_cases hle : w2 ≤ w1
  · have hr : (w1 + M - w2) % M = w1 - w2 := by
      rw [show w1 + M - w2 = (w1 - w2) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hr]
    rcases hdist with ⟨h1, h2⟩ | hwrap1 | hwrap2
    · -- `s1 ≤ s2 + 3` → `n * (w1 - w2) < M * (s1 + 1 - s2) ≤ 4 * M`!
      left
      have hmul : M * (s1 + 1) ≤ M * (s2 + 4) := Nat.mul_le_mul_left M (by omega)
      have hsub : n * (w1 - w2) + n * w2 = n * w1 := by rw [← Nat.mul_add, show w1 - w2 + w2 = w1 by omega]
      simp only [Nat.mul_add, Nat.mul_one] at hmul h1_hi; omega
    · -- `s1 + n ≤ s2 + 3`: impossible since `s1 ≥ s2` (as `w1 ≥ w2`) and `n ≥ 9`!
      have : s2 ≤ s1 := Nat.div_le_div_right (Nat.mul_le_mul_left n hle)
      omega
    · -- `s2 + n ≤ s1 + 3` → `n * (w1 - w2) > M * (s1 - s2 - 1) ≥ (n - 4) * M`!
      right
      have hmul : M * (n - 4) + M * (s2 + 1) ≤ M * s1 := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left M (by omega)
      have hsub : n * (w1 - w2) + n * w2 = n * w1 := by rw [← Nat.mul_add, show w1 - w2 + w2 = w1 by omega]
      rw [Nat.mul_comm M (n - 4)] at hmul; omega
  · have hr : (w1 + M - w2) % M = w1 + M - w2 := Nat.mod_eq_of_lt (by omega)
    rw [hr]
    rcases hdist with ⟨h1, h2⟩ | hwrap1 | hwrap2
    · -- `s2 ≤ s1 + 3` → `n * (w2 - w1) < 4 * M` → `n * (w1 + M - w2) > (n - 4) * M`!
      right
      have hmul : M * (s2 + 1) ≤ M * (s1 + 4) := Nat.mul_le_mul_left M (by omega)
      have hsub : n * (w1 + M - w2) + n * w2 = n * w1 + n * M := by
        rw [← Nat.mul_add, ← Nat.mul_add, show w1 + M - w2 + w2 = w1 + M by omega]
      have hn4 : (n - 4) * M + 4 * M = n * M := by rw [← Nat.add_mul, show n - 4 + 4 = n by omega]
      simp only [Nat.mul_add, Nat.mul_one] at hmul h2_hi; omega
    · -- `s1 + n ≤ s2 + 3` → `n * (w1 + M - w2) < 4 * M`!
      left
      have hmul : M * (s1 + n + 1) ≤ M * (s2 + 4) := Nat.mul_le_mul_left M (by omega)
      have hsub : n * (w1 + M - w2) + n * w2 = n * w1 + n * M := by
        rw [← Nat.mul_add, ← Nat.mul_add, show w1 + M - w2 + w2 = w1 + M by omega]
      have hexp : M * (s1 + n + 1) = M * (s1 + 1) + n * M := by grind
      rw [hexp] at hmul; simp only [Nat.mul_add, Nat.mul_one] at hmul h1_hi; omega
    · -- `s2 + n ≤ s1 + 3`: impossible since `s1 ≤ s2` (as `w1 < w2`) and `n ≥ 9`!
      have : s1 ≤ s2 := Nat.div_le_div_right (Nat.mul_le_mul_left n (by omega))
      omega

/-- Helper: same-`a` distinct-`b` vertices are NEVER adjacent in `C_n^{\boxtimes 8}` (`n ≥ 5`). -/
private theorem same_shift_not_adj {n b1 b2 s : Nat} (hn : 5 ≤ n)
    (hb1 : b1 < n) (hb2 : b2 < n) (hne : b1 ≠ b2)
    (hB : cycleClose n b1 b2) :
    ¬cycleClose n ((2 * b1 + s) % n) ((2 * b2 + s) % n) := by
  intro hY
  have hstep : ∀ u v : Nat, u < n → v < n → (u + 1) % n = v →
      ¬cycleClose n ((2 * u + s) % n) ((2 * v + s) % n) := by
    intro u v hu hv huv hC
    have h2v : (2 * v + s) % n = ((2 * u + s) % n + 2) % n := by
      have : (2 * ((u + 1) % n) + s) % n = (2 * (u + 1) + s) % n := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [← huv, this, Nat.mul_add, Nat.mul_one, show 2 * u + 2 + s = (2 * u + s) + 2 by omega]
      symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    let x := (2 * u + s) % n
    have hx : x < n := Nat.mod_lt _ (by omega)
    rw [h2v] at hC
    rcases hC with h0 | h1 | h2
    · by_cases hx2 : x + 2 < n
      · rw [Nat.mod_eq_of_lt hx2] at h0; omega
      · have : (x + 2) % n = x + 2 - n := by
          have hs : x + 2 = (x + 2 - n) + n := by omega
          conv => lhs; rw [hs]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this] at h0; omega
    · by_cases hx2 : x + 2 < n
      · rw [Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt (by omega : x + 1 < n)] at h1; omega
      · have h1' : (x + 2) % n = x + 2 - n := by
          have hs : x + 2 = (x + 2 - n) + n := by omega
          conv => lhs; rw [hs]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hx1 : x + 1 < n
        · rw [h1', Nat.mod_eq_of_lt hx1] at h1; omega
        · have : x + 1 = n := by omega
          rw [h1', this, Nat.mod_self] at h1; omega
    · have h3 : ((x + 2) % n + 1) % n = (x + 3) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h3] at h2
      by_cases hx3 : x + 3 < n
      · rw [Nat.mod_eq_of_lt hx3] at h2; omega
      · have : (x + 3) % n = x + 3 - n := by
          have hs : x + 3 = (x + 3 - n) + n := by omega
          conv => lhs; rw [hs]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this] at h2; omega
  rcases hB with rfl | h1 | h2
  · exact hne rfl
  · exact hstep b1 b2 hb1 hb2 h1 hY
  · exact hstep b2 b1 hb2 hb1 h2 (by rcases hY with h | h | h; exact Or.inl h.symm; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))

/-- **Master `D = 8` Lattice Code Soundness Theorem (`bohmanD8Code_valid`)**:
    Given odd/any `n ≥ 9`, `M ≥ 1`, and `(c1, c2, c3)` satisfying the modular avoidance condition
    `∀ d, 1 ≤ d → n * d < 4 * M → ∃ c ∈ [c1, c2, c3], 4*M ≤ n*((c*d)%M) ≤ (n-4)*M`:
    1. `bohmanD8Code n M c1 c2 c3` has exact length `M * n^4`;
    2. Every vertex lies in `[0, n)^8`;
    3. `bohmanD8Code n M c1 c2 c3` is `Nodup` (all `M * n^4` vertices are pairwise distinct!);
    4. `bohmanD8Code n M c1 c2 c3` is an **INDEPENDENT SET** in `C_n^{\boxtimes 8}`! -/
theorem bohmanD8Code_valid {n M c1 c2 c3 : Nat} (hn : 9 ≤ n) (hM : 1 ≤ M)
    (hcover : ∀ d : Nat, 1 ≤ d → n * d < 4 * M →
      (4 * M ≤ n * ((c1 * d) % M) ∧ n * ((c1 * d) % M) ≤ (n - 4) * M) ∨
      (4 * M ≤ n * ((c2 * d) % M) ∧ n * ((c2 * d) % M) ≤ (n - 4) * M) ∨
      (4 * M ≤ n * ((c3 * d) % M) ∧ n * ((c3 * d) % M) ≤ (n - 4) * M)) :
    let S := bohmanD8Code n M c1 c2 c3
    S.length = M * n ^ 4 ∧
    (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
    S.Nodup ∧
    (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v) := by
  dsimp only
  -- Step 1: Show that ANY two parameter tuples `(a,b)` and `(a',b')` whose vertices are close in all 8 coords MUST be EQUAL!
  have hkey : ∀ a a' b0 b0' b1 b1' b2 b2' b3 b3' : Nat,
      a < M → a' < M →
      b0 < n → b0' < n → b1 < n → b1' < n → b2 < n → b2' < n → b3 < n → b3' < n →
      (∀ i : Fin 8, cycleClose n (bohmanD8Vertex n M c1 c2 c3 a b0 b1 b2 b3 i)
                                 (bohmanD8Vertex n M c1 c2 c3 a' b0' b1' b2' b3' i)) →
      a = a' ∧ b0 = b0' ∧ b1 = b1' ∧ b2 = b2' ∧ b3 = b3' := by
    intro a a' b0 b0' b1 b1' b2 b2' b3 b3' ha ha' hb0 hb0' hb1 hb1' hb2 hb2' hb3 hb3' hclose
    have hs_lt : ∀ w : Nat, w < M → (n * w) / M < n := fun w hw => by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < M)]
      exact Nat.mul_lt_mul_of_pos_left hw (by omega : 0 < n)
    have h0 := cycleClose_pair_implies_shift_le3 hn hb0 hb0' (hs_lt _ (Nat.mod_lt _ (by omega))) (hs_lt _ (Nat.mod_lt _ (by omega)))
      (hclose ⟨0, by decide⟩) (hclose ⟨1, by decide⟩)
    have h1 := cycleClose_pair_implies_shift_le3 hn hb1 hb1' (hs_lt _ (Nat.mod_lt _ (by omega))) (hs_lt _ (Nat.mod_lt _ (by omega)))
      (hclose ⟨2, by decide⟩) (hclose ⟨3, by decide⟩)
    have h2 := cycleClose_pair_implies_shift_le3 hn hb2 hb2' (hs_lt _ (Nat.mod_lt _ (by omega))) (hs_lt _ (Nat.mod_lt _ (by omega)))
      (hclose ⟨4, by decide⟩) (hclose ⟨5, by decide⟩)
    have h3 := cycleClose_pair_implies_shift_le3 hn hb3 hb3' (hs_lt _ (Nat.mod_lt _ (by omega))) (hs_lt _ (Nat.mod_lt _ (by omega)))
      (hclose ⟨6, by decide⟩) (hclose ⟨7, by decide⟩)
    -- First prove `a = a'`!
    have ha_eq : a = a' := by
      by_cases heq : a = a'
      · exact heq
      · exfalso
        have hm0 := cyclicDistLe3_implies_mod_near_zero hn hM (Nat.mod_lt a (by omega)) (Nat.mod_lt a' (by omega)) h0
        have hm1 := cyclicDistLe3_implies_mod_near_zero hn hM (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
        have hm2 := cyclicDistLe3_implies_mod_near_zero hn hM (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h2
        have hm3 := cyclicDistLe3_implies_mod_near_zero hn hM (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h3
        -- Helper: `((c*x)%M + M - (c*y)%M) % M = (c * ((x + M - y) % M)) % M`!
        have hlin : ∀ c x y : Nat, x < M → y < M →
            ((c * x) % M + M - (c * y) % M) % M = (c * ((x + M - y) % M)) % M := by
          intro c x y hx hy
          have hadd : ∀ u v : Nat, u < M → v < M → (((u + M - v) % M) + v) % M = u := fun u v hu hv => by
            rw [Nat.mod_add_mod, show u + M - v + v = u + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
          have hcancel : ∀ u v z : Nat, (u + z) % M = (v + z) % M → u % M = v % M := by
            intro u v z huv
            have h1' : u % M < M := Nat.mod_lt u (by omega)
            have h2' : v % M < M := Nat.mod_lt v (by omega)
            have h3' : z % M < M := Nat.mod_lt z (by omega)
            rw [Nat.add_mod u z, Nat.add_mod v z] at huv
            have hstep : ∀ s : Nat, s < 2 * M → s % M = if s < M then s else s - M := by
              intro s hs; split
              · rename_i hlt; exact Nat.mod_eq_of_lt hlt
              · rename_i hge
                have hs' : s = (s - M) + M := by omega
                conv => lhs; rw [hs']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hstep (u % M + z % M) (by omega), hstep (v % M + z % M) (by omega)] at huv
            split at huv <;> split at huv <;> omega
          have hL : (((c * x) % M + M - (c * y) % M) % M + (c * y) % M) % M = (c * x) % M :=
            hadd _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          have hR : ((c * ((x + M - y) % M)) % M + (c * y) % M) % M = (c * x) % M := by
            rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add,
                Nat.mul_mod c, hadd x y hx hy, Nat.mod_mul_mod]
          have hc' := hcancel (((c * x) % M + M - (c * y) % M) % M) ((c * ((x + M - y) % M)) % M) ((c * y) % M) (by rw [hL, hR])
          simp only [Nat.mod_mod] at hc'; exact hc'
        -- Helper: for `d1 = (a + M - a') % M` and `d2 = (a' + M - a) % M`, `d1 + d2 = M` and `(c*d1)%M + (c*d2)%M ∈ {0, M}`!
        let d1 := (a + M - a') % M
        let d2 := (a' + M - a) % M
        have hd1_pos : 1 ≤ d1 := by
          dsimp only [d1]; by_cases hlt : a' < a
          · rw [show a + M - a' = (a - a') + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : a + M - a' < M)]; omega
        have hd1_lt : d1 < M := Nat.mod_lt _ (by omega)
        have hd_sum : d1 + d2 = M := by
          dsimp only [d1, d2]; by_cases hlt : a' < a
          · rw [show a + M - a' = (a - a') + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega : a' + M - a < M)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : a + M - a' < M),
                show a' + M - a = (a' - a) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hcomp : ∀ c : Nat,
            (n * ((c * d1) % M) < 4 * M ∨ (n - 4) * M < n * ((c * d1) % M)) →
            (n * ((c * d2) % M) < 4 * M ∨ (n - 4) * M < n * ((c * d2) % M)) := by
          intro c hcd1
          have hsum0 : ((c * d1) % M + (c * d2) % M) % M = 0 := by
            rw [← Nat.add_mod, ← Nat.mul_add, hd_sum, Nat.mul_mod_left]
          have h1lt : (c * d1) % M < M := Nat.mod_lt _ (by omega)
          have h2lt : (c * d2) % M < M := Nat.mod_lt _ (by omega)
          by_cases hz : (c * d1) % M = 0
          · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt h2lt] at hsum0
            left; rw [hsum0, Nat.mul_zero]; omega
          · have hsumM : (c * d1) % M + (c * d2) % M = M := by
              have hne0 : 0 < (c * d1) % M + (c * d2) % M := by omega
              have hlt2M : (c * d1) % M + (c * d2) % M < 2 * M := by omega
              have hdvd : M ∣ (c * d1) % M + (c * d2) % M := Nat.dvd_of_mod_eq_zero hsum0
              rcases hdvd with ⟨q, hq⟩
              have : q = 1 := by
                by_cases hq0 : q = 0
                · subst hq0; omega
                · by_cases hq2 : 2 ≤ q
                  · have := Nat.mul_le_mul_left M hq2; omega
                  · omega
              subst this; omega
            have hmulM : n * ((c * d1) % M) + n * ((c * d2) % M) = n * M := by rw [← Nat.mul_add, hsumM]
            have hn4 : (n - 4) * M + 4 * M = n * M := by rw [← Nat.add_mul, show n - 4 + 4 = n by omega]
            rcases hcd1 with hlo | hhi
            · right; omega
            · left; omega
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hm0
        rw [hlin c1 a a' ha ha'] at hm1
        rw [hlin c2 a a' ha ha'] at hm2
        rw [hlin c3 a a' ha ha'] at hm3
        change n * d1 < 4 * M ∨ (n - 4) * M < n * d1 at hm0
        change n * ((c1 * d1) % M) < 4 * M ∨ (n - 4) * M < n * ((c1 * d1) % M) at hm1
        change n * ((c2 * d1) % M) < 4 * M ∨ (n - 4) * M < n * ((c2 * d1) % M) at hm2
        change n * ((c3 * d1) % M) < 4 * M ∨ (n - 4) * M < n * ((c3 * d1) % M) at hm3
        rcases hm0 with hlo | hhi
        · rcases hcover d1 hd1_pos hlo with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega
        · have hd2_pos : 1 ≤ d2 := by omega
          have hd2_lo : n * d2 < 4 * M := by
            have hmulM : n * d1 + n * d2 = n * M := by rw [← Nat.mul_add, hd_sum]
            have hn4 : (n - 4) * M + 4 * M = n * M := by rw [← Nat.add_mul, show n - 4 + 4 = n by omega]
            omega
          have hc1' := hcomp c1 hm1; have hc2' := hcomp c2 hm2; have hc3' := hcomp c3 hm3
          rcases hcover d2 hd2_pos hd2_lo with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega
    -- Once `a = a'`, `same_shift_not_adj` forces `b0 = b0', b1 = b1', b2 = b2', b3 = b3'`!
    subst ha_eq
    have hb0_eq : b0 = b0' := Classical.byContradiction fun hne =>
      same_shift_not_adj (by omega) hb0 hb0' hne (hclose ⟨0, by decide⟩) (hclose ⟨1, by decide⟩)
    have hb1_eq : b1 = b1' := Classical.byContradiction fun hne =>
      same_shift_not_adj (by omega) hb1 hb1' hne (hclose ⟨2, by decide⟩) (hclose ⟨3, by decide⟩)
    have hb2_eq : b2 = b2' := Classical.byContradiction fun hne =>
      same_shift_not_adj (by omega) hb2 hb2' hne (hclose ⟨4, by decide⟩) (hclose ⟨5, by decide⟩)
    have hb3_eq : b3 = b3' := Classical.byContradiction fun hne =>
      same_shift_not_adj (by omega) hb3 hb3' hne (hclose ⟨6, by decide⟩) (hclose ⟨7, by decide⟩)
    exact ⟨rfl, hb0_eq, hb1_eq, hb2_eq, hb3_eq⟩
  -- Helper: flatMap length & Nodup!
  have hflat_len : ∀ {α β : Type} (l : List α) (f : α → List β) (k : Nat),
      (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hk x (List.mem_cons_self ..), ih (fun y hy => hk y (List.mem_cons_of_mem x hy)), Nat.add_one_mul]
      omega
  have hflat_nd : ∀ {α β : Type} (l : List α) (f : α → List β),
      l.Nodup → (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) →
      (l.flatMap f).Nodup := by
    intro α β l f hnd hfn hdisj; induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hfn x (List.mem_cons_self ..),
        ih hnd.2 (fun y hy => hfn y (List.mem_cons_of_mem x hy))
          (fun a ha b hb hab => hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab), ?_⟩
      intro z hzx w hwx heq; subst heq
      rw [List.mem_flatMap] at hwx
      rcases hwx with ⟨y, hy, hzy⟩
      have hxy : x ≠ y := fun h => hnd.1 (h ▸ hy)
      exact hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hxy z hzx hzy
  have hmem_iff : ∀ u, u ∈ bohmanD8Code n M c1 c2 c3 ↔
      ∃ a < M, ∃ b0 < n, ∃ b1 < n, ∃ b2 < n, ∃ b3 < n,
        u = bohmanD8Vertex n M c1 c2 c3 a b0 b1 b2 b3 := by
    intro u; simp only [bohmanD8Code, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, ha, b0, hb0, b1, hb1, b2, hb2, b3, hb3, rfl⟩
      exact ⟨a, ha, b0, hb0, b1, hb1, b2, hb2, b3, hb3, rfl⟩
    · rintro ⟨a, ha, b0, hb0, b1, hb1, b2, hb2, b3, hb3, rfl⟩
      exact ⟨a, ha, b0, hb0, b1, hb1, b2, hb2, b3, hb3, rfl⟩
  have hinj : ∀ a a' b0 b0' b1 b1' b2 b2' b3 b3' : Nat,
      a < M → a' < M →
      b0 < n → b0' < n → b1 < n → b1' < n → b2 < n → b2' < n → b3 < n → b3' < n →
      bohmanD8Vertex n M c1 c2 c3 a b0 b1 b2 b3 = bohmanD8Vertex n M c1 c2 c3 a' b0' b1' b2' b3' →
      a = a' ∧ b0 = b0' ∧ b1 = b1' ∧ b2 = b2' ∧ b3 = b3' := by
    intro a a' b0 b0' b1 b1' b2 b2' b3 b3' ha ha' hb0 hb0' hb1 hb1' hb2 hb2' hb3 hb3' heq
    exact hkey a a' b0 b0' b1 b1' b2 b2' b3 b3' ha ha' hb0 hb0' hb1 hb1' hb2 hb2' hb3 hb3'
      (fun i => Or.inl (congrFun heq i))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Length = `M * n^4`!
    unfold bohmanD8Code
    rw [hflat_len _ _ (n * (n * (n * n)))]
    · rw [List.length_range]; simp only [Nat.pow_succ, Nat.pow_zero]; grind
    · intro a _
      rw [hflat_len _ _ (n * (n * n))]
      · rw [List.length_range]
      · intro b0 _
        rw [hflat_len _ _ (n * n)]
        · rw [List.length_range]
        · intro b1 _
          rw [hflat_len _ _ n]
          · rw [List.length_range]
          · intro b2 _; rw [List.length_map, List.length_range]
  · -- Range `< n`!
    intro u hu i
    rcases (hmem_iff u).mp hu with ⟨a, _, b0, hb0, b1, hb1, b2, hb2, b3, hb3, rfl⟩
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => exact hb0
    | 1 => exact Nat.mod_lt _ (by omega : 0 < n)
    | 2 => exact hb1
    | 3 => exact Nat.mod_lt _ (by omega : 0 < n)
    | 4 => exact hb2
    | 5 => exact Nat.mod_lt _ (by omega : 0 < n)
    | 6 => exact hb3
    | 7 => exact Nat.mod_lt _ (by omega : 0 < n)
    | _ + 8 => omega
  · -- `Nodup`!
    unfold bohmanD8Code
    refine hflat_nd _ _ List.nodup_range ?_ ?_
    · intro a ha; have ha' := List.mem_range.mp ha
      refine hflat_nd _ _ List.nodup_range ?_ ?_
      · intro b0 hb0; have hb0' := List.mem_range.mp hb0
        refine hflat_nd _ _ List.nodup_range ?_ ?_
        · intro b1 hb1; have hb1' := List.mem_range.mp hb1
          refine hflat_nd _ _ List.nodup_range ?_ ?_
          · intro b2 hb2; have hb2' := List.mem_range.mp hb2
            have hmap : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < n) →
                (l.map (bohmanD8Vertex n M c1 c2 c3 a b0 b1 b2)).Nodup := by
              intro l; induction l with
              | nil => intro _ _; exact List.nodup_nil
              | cons x xs ih =>
                intro hnd hlt; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ih hnd.2 (fun y hy => hlt y (List.mem_cons_of_mem x hy))⟩
                rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyx⟩
                have h := hinj a a b0 b0 b1 b1 b2 b2 y x ha' ha' hb0' hb0' hb1' hb1' hb2' hb2'
                  (hlt y (List.mem_cons_of_mem x hy)) (hlt x (List.mem_cons_self ..)) hyx
                exact hnd.1 (h.2.2.2.2 ▸ hy)
            exact hmap (List.range n) List.nodup_range (fun x hx => List.mem_range.mp hx)
          · intro x hx y hy hne z hzx hzy
            rw [List.mem_map] at hzx hzy
            rcases hzx with ⟨b3, hb3, rfl⟩; rcases hzy with ⟨b3', hb3', heq⟩
            have h := hinj a a b0 b0 b1 b1 y x b3' b3 ha' ha' hb0' hb0' hb1' hb1'
              (List.mem_range.mp hy) (List.mem_range.mp hx) (List.mem_range.mp hb3') (List.mem_range.mp hb3) heq
            exact hne h.2.2.2.1.symm
        · intro x hx y hy hne z hzx hzy
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hzx hzy
          rcases hzx with ⟨b2, hb2, b3, hb3, rfl⟩; rcases hzy with ⟨b2', hb2', b3', hb3', heq⟩
          have h := hinj a a b0 b0 y x b2' b2 b3' b3 ha' ha' hb0' hb0'
            (List.mem_range.mp hy) (List.mem_range.mp hx) hb2' hb2 hb3' hb3 heq
          exact hne h.2.2.1.symm
      · intro x hx y hy hne z hzx hzy
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hzx hzy
        rcases hzx with ⟨b1, hb1, b2, hb2, b3, hb3, rfl⟩; rcases hzy with ⟨b1', hb1', b2', hb2', b3', hb3', heq⟩
        have h := hinj a a y x b1' b1 b2' b2 b3' b3 ha' ha'
          (List.mem_range.mp hy) (List.mem_range.mp hx) hb1' hb1 hb2' hb2 hb3' hb3 heq
        exact hne h.2.1.symm
    · intro x hx y hy hne z hzx hzy
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hzx hzy
      rcases hzx with ⟨b0, hb0, b1, hb1, b2, hb2, b3, hb3, rfl⟩
      rcases hzy with ⟨b0', hb0', b1', hb1', b2', hb2', b3', hb3', heq⟩
      have h := hinj y x b0' b0 b1' b1 b2' b2 b3' b3
        (List.mem_range.mp hy) (List.mem_range.mp hx) hb0' hb0 hb1' hb1 hb2' hb2 hb3' hb3 heq
      exact hne h.1.symm
  · -- Independence in `C_n^{\boxtimes 8}`!
    intro u hu v hv ⟨hne, hclose⟩
    rcases (hmem_iff u).mp hu with ⟨a, ha, b0, hb0, b1, hb1, b2, hb2, b3, hb3, rfl⟩
    rcases (hmem_iff v).mp hv with ⟨a', ha', b0', hb0', b1', hb1', b2', hb2', b3', hb3', rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hkey a a' b0 b0' b1 b1' b2 b2' b3 b3' ha ha' hb0 hb0' hb1 hb1' hb2 hb2' hb3 hb3' hclose
    exact hne rfl

/-- Helper: exact quotient-remainder certification for `(c * d) % M`:
    if `q * M ≤ c * d` and `c * d < (q + 1) * M`, then `(c * d) % M = c * d - q * M`. -/
private theorem mod_eq_sub_mul_of_bounds {x M q : Nat} (hlo : q * M ≤ x) (hhi : x < (q + 1) * M) :
    x % M = x - q * M := by
  have h1 : x = (x - q * M) + M * q := by rw [Nat.mul_comm M q]; omega
  conv => lhs; rw [h1]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [Nat.add_one_mul] at hhi; omega)]

/-- Helper: exact Hales `D = 2` formula for `n = 4 * c1 + 1`: `halesD2 (4 * c1 + 1) = (4 * c1 + 1) * c1`! -/
theorem halesD2_of_1mod4 (c1 : Nat) : halesD2 (4 * c1 + 1) = (4 * c1 + 1) * c1 := by
  unfold halesD2
  have h1 : (4 * c1 + 1 - 1) / 2 = 2 * c1 := by omega
  rw [h1, show (4 * c1 + 1) * (2 * c1) = ((4 * c1 + 1) * c1) * 2 by grind, Nat.mul_div_cancel _ (by decide)]

/-- Unified exact-quotient cover lemma for any `(n, M, c1, c2, c3)` satisfying the 6-interval bounds! -/
private theorem unified_6int_cover {n M c1 c2 c3 d5 : Nat}
    (hn : 9 ≤ n) (hM : 1 ≤ M) (hc1 : 1 ≤ c1) (_hc1_le_c2 : c1 ≤ c2)
    (hI1_lo : 4 * M ≤ n * c3)
    (hI1_hi : n * (c3 * (c1 - 1)) ≤ (n - 4) * M)
    (hI2_lo : 4 * M ≤ n * (c2 * c1))
    (hI2_hi : n * (c2 * (c2 - c1)) ≤ (n - 4) * M)
    (hI3_lo : (c1 - 1) * M ≤ c3 * (c2 - c1 + 1) ∧ 4 * M ≤ n * (c3 * (c2 - c1 + 1) - (c1 - 1) * M))
    (hI3_hi : n * (c3 * (c2 - 1) - (c1 - 1) * M) ≤ (n - 4) * M)
    (hI4_lo : 4 * M ≤ n * (c1 * c2))
    (hI5_lo : ∀ d, (n - 4) * M < n * (c1 * d) → (c1 - 1) * M ≤ c2 * d ∧ 4 * M ≤ n * (c2 * d - (c1 - 1) * M))
    (hI5_hi : ∀ d, d ≤ d5 → n * (c2 * d - (c1 - 1) * M) ≤ (n - 4) * M)
    (hI6_lo : ∀ d, d5 < d → (c1 * c1 - 1) * M ≤ c3 * d ∧ 4 * M ≤ n * (c3 * d - (c1 * c1 - 1) * M))
    (hI6_hi : ∀ d, n * d < 4 * M → n * (c3 * d - (c1 * c1 - 1) * M) ≤ (n - 4) * M) :
    ∀ d : Nat, 1 ≤ d → n * d < 4 * M →
      (4 * M ≤ n * ((c1 * d) % M) ∧ n * ((c1 * d) % M) ≤ (n - 4) * M) ∨
      (4 * M ≤ n * ((c2 * d) % M) ∧ n * ((c2 * d) % M) ≤ (n - 4) * M) ∨
      (4 * M ≤ n * ((c3 * d) % M) ∧ n * ((c3 * d) % M) ≤ (n - 4) * M) := by
  intro d hd1 hdlim
  have hltM : ∀ x : Nat, n * x ≤ (n - 4) * M → x < M := fun x hx =>
    Classical.byContradiction fun hge => by
      have h1 : n * M ≤ n * x := Nat.mul_le_mul_left n (by omega)
      have h2 : (n - 4) * M + 4 * M = n * M := by rw [← Nat.add_mul, show n - 4 + 4 = n by omega]
      omega
  by_cases h1 : d < c1
  · -- Interval 1: `1 ≤ d ≤ c1 - 1` → `(c3, 0)`!
    right; right
    have hlo : 4 * M ≤ n * (c3 * d) := Nat.le_trans hI1_lo (by
      rw [← Nat.mul_assoc]; exact by simpa [Nat.mul_one] using Nat.mul_le_mul_left (n * c3) hd1)
    have hhi : n * (c3 * d) ≤ (n - 4) * M := Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c3 (by omega : d ≤ c1 - 1))) hI1_hi
    rw [Nat.mod_eq_of_lt (hltM (c3 * d) hhi)]; exact ⟨hlo, hhi⟩
  · by_cases h2 : d ≤ c2 - c1
    · -- Interval 2: `c1 ≤ d ≤ c2 - c1` → `(c2, 0)`!
      right; left
      have hlo : 4 * M ≤ n * (c2 * d) := Nat.le_trans hI2_lo (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c2 (by omega)))
      have hhi : n * (c2 * d) ≤ (n - 4) * M := Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c2 h2)) hI2_hi
      rw [Nat.mod_eq_of_lt (hltM (c2 * d) hhi)]; exact ⟨hlo, hhi⟩
    · by_cases h3 : d < c2
      · -- Interval 3: `c2 - c1 + 1 ≤ d ≤ c2 - 1` → `(c3, c1 - 1)`!
        right; right
        have hge : (c1 - 1) * M ≤ c3 * d := Nat.le_trans hI3_lo.1 (Nat.mul_le_mul_left c3 (by omega : c2 - c1 + 1 ≤ d))
        have hlo : 4 * M ≤ n * (c3 * d - (c1 - 1) * M) :=
          Nat.le_trans hI3_lo.2 (Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left c3 (by omega)) _))
        have hhi : n * (c3 * d - (c1 - 1) * M) ≤ (n - 4) * M :=
          Nat.le_trans (Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left c3 (by omega : d ≤ c2 - 1)) _)) hI3_hi
        have hmod := mod_eq_sub_mul_of_bounds hge (by have := hltM _ hhi; rw [Nat.add_one_mul]; omega)
        rw [hmod]; exact ⟨hlo, hhi⟩
      · by_cases h4 : n * (c1 * d) ≤ (n - 4) * M
        · -- Interval 4: `c2 ≤ d` and `n * c1 * d ≤ (n - 4) * M` → `(c1, 0)`!
          left
          have hlo : 4 * M ≤ n * (c1 * d) := Nat.le_trans hI4_lo (Nat.mul_le_mul_left n (Nat.mul_le_mul_left c1 (by omega)))
          rw [Nat.mod_eq_of_lt (hltM (c1 * d) h4)]; exact ⟨hlo, h4⟩
        · by_cases h5 : d ≤ d5
          · -- Interval 5: `n * c1 * d > (n - 4) * M` and `d ≤ d5` → `(c2, c1 - 1)`!
            right; left
            obtain ⟨hge, hlo⟩ := hI5_lo d (by omega)
            have hhi := hI5_hi d h5
            have hmod := mod_eq_sub_mul_of_bounds hge (by have := hltM _ hhi; rw [Nat.add_one_mul]; omega)
            rw [hmod]; exact ⟨hlo, hhi⟩
          · -- Interval 6: `d5 < d` and `n * d < 4 * M` → `(c3, c1^2 - 1)`!
            right; right
            obtain ⟨hge, hlo⟩ := hI6_lo d (by omega)
            have hhi := hI6_hi d hdlim
            have hmod := mod_eq_sub_mul_of_bounds hge (by have := hltM _ hhi; rw [Nat.add_one_mul]; omega)
            rw [hmod]; exact ⟨hlo, hhi⟩

/-- **Class 1 (`n = 16t + 1`, `t ≥ 1`)**: Infinite `D = 8` Shannon capacity family beating Hales! -/
theorem shannon_d8_16t_add_1 (t : Nat) (ht : 1 ≤ t) :
    let n := 16 * t + 1
    let c1 := 4 * t
    let c2 := t * n
    let c3 := 4 * t * t * n
    let M := c2 * c2
    let S := bohmanD8Code n M c1 c2 c3
    S.length = M * n ^ 4 ∧
    halesD2 n ^ 4 < S.length ∧
    S.Nodup ∧
    (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
    (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v) := by
  dsimp only
  let u := t - 1
  have htu : t = u + 1 := by omega
  let n := 16 * t + 1
  let c1 := 4 * t
  let c2 := t * n
  let c3 := 4 * t * t * n
  let M := c2 * c2
  have hn_u : n = 16 * u + 17 := by dsimp only [n]; omega
  have hn4_u : n - 4 = 16 * u + 13 := by omega
  have hc1_u : c1 = 4 * u + 4 := by dsimp only [c1]; omega
  have hc1m_u : c1 - 1 = 4 * u + 3 := by omega
  have hc1sq_u : c1 * c1 - 1 = 16 * u * u + 32 * u + 15 := Nat.sub_eq_of_eq_add (by rw [hc1_u]; grind)
  have hc2_u : c2 = 16 * u * u + 33 * u + 17 := by dsimp only [c2]; rw [htu, hn_u]; grind
  have hc2m_u : c2 - c1 = 16 * u * u + 29 * u + 13 := Nat.sub_eq_of_eq_add (by rw [hc2_u, hc1_u]; grind)
  have hc2m1_u : c2 - 1 = 16 * u * u + 33 * u + 16 := Nat.sub_eq_of_eq_add (by rw [hc2_u])
  have hc3_u : c3 = 4 * (u + 1) * (u + 1) * (16 * u + 17) := by dsimp only [c3]; rw [htu, hn_u]
  have hc3mc1_u : c3 - c1 = 64 * u ^ 3 + 196 * u ^ 2 + 196 * u + 64 := Nat.sub_eq_of_eq_add (by rw [hc3_u, hc1_u]; grind)
  have hc3m1_u : c3 - 1 = 64 * u ^ 3 + 196 * u ^ 2 + 200 * u + 67 := Nat.sub_eq_of_eq_add (by rw [hc3_u]; grind)
  have hM_u : M = (16 * u * u + 33 * u + 17) * (16 * u * u + 33 * u + 17) := by dsimp only [M]; rw [hc2_u]
  have hM1 : 1 ≤ M := by
    rw [hM_u]; exact Nat.mul_pos (by omega) (by omega)
  have hcover := unified_6int_cover (n := n) (M := M) (c1 := c1) (c2 := c2) (c3 := c3) (d5 := c3 - c1)
    (by omega) hM1 (by omega)
    (by have : c1 + (16 * u ^ 2 + 29 * u + 13) = c2 := by rw [hc1_u, hc2_u]; grind
        omega)
    (by have : 4 * M = n * c3 := by dsimp only [M, c2, c3, n]; grind
        omega)
    (by have : n * (c3 * (c1 - 1)) + (256 * u ^ 4 + 1056 * u ^ 3 + 1633 * u ^ 2 + 1122 * u + 289) = (n - 4) * M := by
          rw [hn4_u, hc1m_u, hn_u, hc3_u, hM_u]; grind
        omega)
    (by have : 4 * M = n * (c2 * c1) := by dsimp only [M, c1, c2, n]; grind
        omega)
    (by have : n * (c2 * (c2 - c1)) = (n - 4) * M := by rw [hn4_u, hc2m_u, hn_u, hc2_u, hM_u]; grind
        omega)
    ⟨by have : (c1 - 1) * M + (80 * u ^ 3 + 245 * u ^ 2 + 250 * u + 85) = c3 * (c2 - c1 + 1) := by
          rw [hc1m_u, hc2m_u, hc3_u, hM_u]; grind
        omega,
     by have hsub : c3 * (c2 - c1 + 1) - (c1 - 1) * M = 80 * u ^ 3 + 245 * u ^ 2 + 250 * u + 85 :=
          Nat.sub_eq_of_eq_add (by rw [hc1m_u, hc2m_u, hc3_u, hM_u]; grind)
        have : 4 * M + (256 * u ^ 4 + 1056 * u ^ 3 + 1633 * u ^ 2 + 1122 * u + 289) = n * (c3 * (c2 - c1 + 1) - (c1 - 1) * M) := by
          rw [hsub, hn_u, hM_u]; grind
        omega⟩
    (by rw [Nat.mul_sub_left_distrib]
        have : n * (c3 * (c2 - 1)) = (n - 4) * M + n * ((c1 - 1) * M) := by
          rw [hn4_u, hc1m_u, hc2m1_u, hn_u, hc3_u, hM_u]; grind
        omega)
    (by have : 4 * M = n * (c1 * c2) := by dsimp only [M, c1, c2, n]; grind
        omega)
    (fun d hd => by
      have haux : c2 * ((n - 4) * M) ≤ n * (c1 * (c2 * d)) := by
        have := Nat.mul_le_mul_left c2 (Nat.le_of_lt hd); grind
      have hge_mul : c1 * ((c1 - 1) * M) ≤ c1 * (c2 * d) := by
        have h1 : n * (c1 * (c1 - 1)) ≤ c2 * (n - 4) := by
          have : n * (c1 * (c1 - 1)) + (16 * u ^ 2 + 33 * u + 17) = c2 * (n - 4) := by
            rw [hn4_u, hc1m_u, hn_u, hc1_u, hc2_u]; grind
          omega
        have h2 : n * (c1 * ((c1 - 1) * M)) ≤ c2 * ((n - 4) * M) := by have := Nat.mul_le_mul_right M h1; grind
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 haux) (by omega)
      have hge : (c1 - 1) * M ≤ c2 * d := Nat.le_of_mul_le_mul_left hge_mul (by omega)
      have hlo_mul : c1 * (4 * M + n * ((c1 - 1) * M)) ≤ c1 * (n * (c2 * d)) := by
        have h1 : c1 * 4 + c1 * (n * (c1 - 1)) ≤ c2 * (n - 4) := by
          have : c1 * 4 + c1 * (n * (c1 - 1)) + (16 * u ^ 2 + 17 * u + 1) = c2 * (n - 4) := by
            rw [hn4_u, hc1m_u, hn_u, hc1_u, hc2_u]; grind
          omega
        have h2 : c1 * (4 * M + n * ((c1 - 1) * M)) ≤ c2 * ((n - 4) * M) := by have := Nat.mul_le_mul_right M h1; grind
        exact Nat.le_trans h2 (by grind)
      have hlo' : 4 * M + n * ((c1 - 1) * M) ≤ n * (c2 * d) := Nat.le_of_mul_le_mul_left hlo_mul (by omega)
      refine ⟨hge, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega)
    (fun d hd => by
      have hmono := Nat.mul_le_mul_left c2 hd
      have hbound : n * (c2 * (c3 - c1) - (c1 - 1) * M) ≤ (n - 4) * M := by
        rw [Nat.mul_sub_left_distrib]
        have : n * (c2 * (c3 - c1)) = (n - 4) * M + n * ((c1 - 1) * M) := by
          rw [hn4_u, hc1m_u, hc3mc1_u, hn_u, hc2_u, hM_u]; grind
        omega
      exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.sub_le_sub_right hmono _)) hbound)
    (fun d hd => by
      have h1 : c3 - c1 + 1 ≤ d := by omega
      have hsub : c3 * (c3 - c1 + 1) - (c1 * c1 - 1) * M = 80 * u ^ 3 + 245 * u ^ 2 + 250 * u + 85 :=
        Nat.sub_eq_of_eq_add (by rw [hc1sq_u, hc3mc1_u, hc3_u, hM_u]; grind)
      have hge : (c1 * c1 - 1) * M ≤ c3 * (c3 - c1 + 1) := by
        have : (c1 * c1 - 1) * M + (80 * u ^ 3 + 245 * u ^ 2 + 250 * u + 85) = c3 * (c3 - c1 + 1) := by
          rw [hc1sq_u, hc3mc1_u, hc3_u, hM_u]; grind
        omega
      have hlo : 4 * M ≤ n * (c3 * (c3 - c1 + 1) - (c1 * c1 - 1) * M) := by
        have : 4 * M + (256 * u ^ 4 + 1056 * u ^ 3 + 1633 * u ^ 2 + 1122 * u + 289) = n * (c3 * (c3 - c1 + 1) - (c1 * c1 - 1) * M) := by
          rw [hsub, hn_u, hM_u]; grind
        omega
      exact ⟨Nat.le_trans hge (Nat.mul_le_mul_left c3 h1),
        Nat.le_trans hlo (Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left c3 h1) _))⟩)
    (fun d hd => by
      have hd_le : d ≤ c3 - 1 := by
        have h4M : 4 * M = n * c3 := by dsimp only [M, c2, c3, n]; grind
        rw [h4M] at hd
        have : d < c3 := Nat.lt_of_mul_lt_mul_left hd
        omega
      have hbound : n * (c3 * (c3 - 1) - (c1 * c1 - 1) * M) ≤ (n - 4) * M := by
        rw [Nat.mul_sub_left_distrib]
        have : n * (c3 * (c3 - 1)) = (n - 4) * M + n * ((c1 * c1 - 1) * M) := by
          rw [hn4_u, hc1sq_u, hc3m1_u, hn_u, hc3_u, hM_u]; grind
        omega
      exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left c3 hd_le) _)) hbound)
  obtain ⟨hlen, hrng, hnd, hind⟩ := bohmanD8Code_valid (by omega) hM1 hcover
  have hbeat : halesD2 n ^ 4 < M * n ^ 4 := by
    have hn_eq : n = 4 * c1 + 1 := by dsimp only [n, c1]; omega
    rw [hn_eq, halesD2_of_1mod4 c1, ← hn_eq]
    have hpow : (n * c1) ^ 4 = c1 ^ 4 * n ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
    rw [hpow]
    have hMgt : c1 ^ 4 < M := by
      have : c1 ^ 4 + 1 + (32 * u ^ 3 + 97 * u ^ 2 + 98 * u + 32) = M := by
        rw [hc1_u, hM_u]; grind
      omega
    exact Nat.mul_lt_mul_of_pos_right hMgt (Nat.pow_pos (by omega))
  exact ⟨hlen, by rw [hlen]; exact hbeat, hnd, hrng, hind⟩

/-- **Class 2 (`n = 16t + 5`, `t ≥ 1`)**: Infinite `D = 8` Shannon capacity family beating Hales! -/
theorem shannon_d8_16t_add_5 (t : Nat) (ht : 1 ≤ t) :
    let n := 16 * t + 5
    let c1 := 4 * t + 1
    let c2 := 16 * t * t + 9 * t + 1
    let c3 := c1 * c2
    let M := (n * c3) / 4
    let S := bohmanD8Code n M c1 c2 c3
    S.length = M * n ^ 4 ∧
    halesD2 n ^ 4 < S.length ∧
    S.Nodup ∧
    (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
    (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v) := by
  dsimp only
  let u := t - 1
  have htu : t = u + 1 := by omega
  let n := 16 * t + 5
  let c1 := 4 * t + 1
  let c2 := 16 * t * t + 9 * t + 1
  let c3 := c1 * c2
  let M := (n * c3) / 4
  let rem := (n * c3) % 4
  let rem3 := 3 - rem
  have hrem_lt : rem < 4 := Nat.mod_lt _ (by decide)
  have hrem3 : rem + rem3 = 3 := by dsimp only [rem3]; omega
  have h4M : 4 * M + rem = n * c3 := Nat.div_add_mod (n * c3) 4
  have hn_u : n = 16 * u + 21 := by dsimp only [n]; omega
  have hn4_u : n - 4 = 16 * u + 17 := by omega
  have hc1_u : c1 = 4 * u + 5 := by dsimp only [c1]; omega
  have hc1m_u : c1 - 1 = 4 * u + 4 := by omega
  have hc1sq_u : c1 * c1 - 1 = 16 * u * u + 40 * u + 24 := Nat.sub_eq_of_eq_add (by rw [hc1_u]; grind)
  have hc2_u : c2 = 16 * u * u + 41 * u + 26 := by dsimp only [c2]; rw [htu]; grind
  have hc2m_u : c2 - c1 = 16 * u * u + 37 * u + 21 := Nat.sub_eq_of_eq_add (by rw [hc2_u, hc1_u]; grind)
  have hc2m1_u : c2 - 1 = 16 * u * u + 41 * u + 25 := Nat.sub_eq_of_eq_add (by rw [hc2_u])
  have hc3_u : c3 = (4 * u + 5) * (16 * u * u + 41 * u + 26) := by dsimp only [c3]; rw [hc1_u, hc2_u]
  have hd5_u : c3 - 3 * t - 1 = 64 * u ^ 3 + 244 * u ^ 2 + 306 * u + 126 := by
    have : c3 = (64 * u ^ 3 + 244 * u ^ 2 + 306 * u + 126) + 3 * t + 1 := by rw [hc3_u, htu]; grind
    omega
  have hc3m1_u : c3 - 1 = 64 * u ^ 3 + 244 * u ^ 2 + 309 * u + 129 := Nat.sub_eq_of_eq_add (by rw [hc3_u]; grind)
  have hM1 : 1 ≤ M := by
    have : 4 ≤ n * c3 := by
      rw [hn_u, hc3_u]
      exact Nat.le_trans (by decide : 4 ≤ 21 * (5 * 26)) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    omega
  have hle4 : ∀ A B : Nat, 4 * A ≤ 4 * B → A ≤ B := fun _ _ h => Nat.le_of_mul_le_mul_left h (by decide)
  have hcover := unified_6int_cover (n := n) (M := M) (c1 := c1) (c2 := c2) (c3 := c3) (d5 := c3 - 3 * t - 1)
    (by omega) hM1 (by omega)
    (by have : c1 + (16 * u ^ 2 + 37 * u + 21) = c2 := by rw [hc1_u, hc2_u]; grind
        omega)
    (by omega)
    (hle4 _ _ (by
      have : 4 * (n * (c3 * (c1 - 1))) + (1024 * u ^ 4 + 5248 * u ^ 3 + 10068 * u ^ 2 + 8521 * u + 2679) + rem3 * (16 * u + 17) = 4 * ((n - 4) * M) := by
        rw [hn4_u, hc1m_u]; rw [hn_u, hc3_u] at h4M ⊢; grind
      omega))
    (by dsimp only [c1, c2, c3] at h4M ⊢; grind)
    (hle4 _ _ (by
      have : 4 * (n * (c2 * (c2 - c1))) + (256 * u ^ 3 + 992 * u ^ 2 + 1229 * u + 495) + rem3 * (16 * u + 17) = 4 * ((n - 4) * M) := by
        rw [hn4_u, hc2m_u]; rw [hn_u, hc3_u] at h4M; rw [hn_u, hc2_u]; grind
      omega))
    ⟨hle4 _ _ (by
       have : 4 * ((c1 - 1) * M) + (256 * u ^ 3 + 976 * u ^ 2 + 1236 * u + 520) + rem * (4 * u + 4) = 4 * (c3 * (c2 - c1 + 1)) := by
         rw [hc1m_u, hc2m_u]; rw [hn_u, hc3_u] at h4M; rw [hc3_u]; grind
       omega),
     hle4 _ _ (by
       rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
       have : 4 * (4 * M) + 4 * (n * ((c1 - 1) * M)) + rem * (64 * u ^ 2 + 148 * u + 88) = 4 * (n * (c3 * (c2 - c1 + 1))) := by
         rw [hc1m_u, hc2m_u]; rw [hn_u, hc3_u] at h4M ⊢; grind
       omega)⟩
    (hle4 _ _ (by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      have : 4 * (n * (c3 * (c2 - 1))) + (1024 * u ^ 4 + 5248 * u ^ 3 + 9876 * u ^ 2 + 8077 * u + 2427) + rem3 * (64 * u ^ 2 + 164 * u + 101) = 4 * ((n - 4) * M) + 4 * (n * ((c1 - 1) * M)) := by
        rw [hn4_u, hc1m_u, hc2m1_u]; rw [hn_u, hc3_u] at h4M ⊢; grind
      omega))
    (by dsimp only [c3] at h4M; grind)
    (fun d hd => by
      have haux : c2 * ((n - 4) * M) ≤ n * (c1 * (c2 * d)) := by
        have := Nat.mul_le_mul_left c2 (Nat.le_of_lt hd); grind
      have hge_mul : c1 * ((c1 - 1) * M) ≤ c1 * (c2 * d) := by
        have h1 : n * (c1 * (c1 - 1)) ≤ c2 * (n - 4) := by
          have : n * (c1 * (c1 - 1)) + (16 * u ^ 2 + 37 * u + 22) = c2 * (n - 4) := by
            rw [hn4_u, hc1m_u, hn_u, hc1_u, hc2_u]; grind
          omega
        have h2 : n * (c1 * ((c1 - 1) * M)) ≤ c2 * ((n - 4) * M) := by have := Nat.mul_le_mul_right M h1; grind
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 haux) (by omega)
      have hge : (c1 - 1) * M ≤ c2 * d := Nat.le_of_mul_le_mul_left hge_mul (by omega)
      have hlo_mul : c1 * (4 * M + n * ((c1 - 1) * M)) ≤ c1 * (n * (c2 * d)) := by
        have h1 : c1 * 4 + c1 * (n * (c1 - 1)) ≤ c2 * (n - 4) := by
          have : c1 * 4 + c1 * (n * (c1 - 1)) + (16 * u ^ 2 + 21 * u + 2) = c2 * (n - 4) := by
            rw [hn4_u, hc1m_u, hn_u, hc1_u, hc2_u]; grind
          omega
        have h2 : c1 * (4 * M + n * ((c1 - 1) * M)) ≤ c2 * ((n - 4) * M) := by have := Nat.mul_le_mul_right M h1; grind
        exact Nat.le_trans h2 (by grind)
      have hlo' : 4 * M + n * ((c1 - 1) * M) ≤ n * (c2 * d) := Nat.le_of_mul_le_mul_left hlo_mul (by omega)
      refine ⟨hge, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega)
    (fun d hd => by
      have hmono := Nat.mul_le_mul_left c2 hd
      have hbound : n * (c2 * (c3 - 3 * t - 1) - (c1 - 1) * M) ≤ (n - 4) * M := hle4 _ _ (by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        have : 4 * (n * (c2 * (c3 - 3 * t - 1))) + (256 * u ^ 3 + 800 * u ^ 2 + 785 * u + 243) + rem3 * (64 * u ^ 2 + 164 * u + 101) = 4 * ((n - 4) * M) + 4 * (n * ((c1 - 1) * M)) := by
          rw [hn4_u, hc1m_u, hd5_u]; rw [hn_u, hc3_u] at h4M; rw [hn_u, hc2_u]; grind
        omega)
      exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.sub_le_sub_right hmono _)) hbound)
    (fun d hd => by
      have h1 : c3 - 3 * t - 1 + 1 ≤ d := by omega
      have hge : (c1 * c1 - 1) * M ≤ c3 * (c3 - 3 * t - 1 + 1) := hle4 _ _ (by
        have : 4 * ((c1 * c1 - 1) * M) + (256 * u ^ 3 + 976 * u ^ 2 + 1236 * u + 520) + rem * (16 * u ^ 2 + 40 * u + 24) = 4 * (c3 * (c3 - 3 * t - 1 + 1)) := by
          rw [hc1sq_u, hd5_u]; rw [hn_u, hc3_u] at h4M; rw [hc3_u]; grind
        omega)
      have hlo : 4 * M ≤ n * (c3 * (c3 - 3 * t - 1 + 1) - (c1 * c1 - 1) * M) := hle4 _ _ (by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        have : 4 * (4 * M) + 4 * (n * ((c1 * c1 - 1) * M)) + rem * (256 * u ^ 3 + 976 * u ^ 2 + 1224 * u + 508) = 4 * (n * (c3 * (c3 - 3 * t - 1 + 1))) := by
          rw [hc1sq_u, hd5_u]; rw [hn_u, hc3_u] at h4M ⊢; grind
        omega)
      exact ⟨Nat.le_trans hge (Nat.mul_le_mul_left c3 h1),
        Nat.le_trans hlo (Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left c3 h1) _))⟩)
    (fun d hd => by
      have hd_le : d ≤ c3 - 1 := by
        have : n * d < n * c3 := by omega
        have : d < c3 := Nat.lt_of_mul_lt_mul_left this
        omega
      have hbound : n * (c3 * (c3 - 1) - (c1 * c1 - 1) * M) ≤ (n - 4) * M := hle4 _ _ (by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        have : 4 * (n * (c3 * (c3 - 1))) + (4096 * u ^ 5 + 26112 * u ^ 4 + 65744 * u ^ 3 + 81688 * u ^ 2 + 50045 * u + 12087) + rem3 * (256 * u ^ 3 + 976 * u ^ 2 + 1240 * u + 521) = 4 * ((n - 4) * M) + 4 * (n * ((c1 * c1 - 1) * M)) := by
          rw [hn4_u, hc1sq_u, hc3m1_u]; rw [hn_u, hc3_u] at h4M ⊢; grind
        omega)
      exact Nat.le_trans (Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left c3 hd_le) _)) hbound)
  obtain ⟨hlen, hrng, hnd, hind⟩ := bohmanD8Code_valid (by omega) hM1 hcover
  have hbeat : halesD2 n ^ 4 < M * n ^ 4 := by
    have hn_eq : n = 4 * c1 + 1 := by dsimp only [n, c1]; omega
    rw [hn_eq, halesD2_of_1mod4 c1, ← hn_eq]
    have hpow : (n * c1) ^ 4 = c1 ^ 4 * n ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
    rw [hpow]
    have hMgt : c1 ^ 4 < M := by
      have : 4 * (c1 ^ 4) + 4 + (128 * u ^ 3 + 468 * u ^ 2 + 569 * u + 223) + rem3 = 4 * M := by
        rw [hn_u, hc3_u] at h4M; rw [hc1_u]; grind
      omega
    exact Nat.mul_lt_mul_of_pos_right hMgt (Nat.pow_pos (by omega))
  exact ⟨hlen, by rw [hlen]; exact hbeat, hnd, hrng, hind⟩

/-- **Class 3 (`n = 16t + 9`, `t ≥ 1`)**: Infinite `D = 8` Shannon capacity family beating Hales! -/
theorem shannon_d8_16t_add_9 (t : Nat) (ht : 1 ≤ t) :
    let n := 16 * t + 9
    let c1 := 4 * t + 2
    let c2 := 16 * t * t + 17 * t + 4
    let c3 := c1 * c2 + (t + 1)
    let M := (n * c1 * c2) / 4
    let S := bohmanD8Code n M c1 c2 c3
    S.length = M * n ^ 4 ∧
    halesD2 n ^ 4 < S.length ∧
    S.Nodup ∧
    (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
    (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v) := by
  dsimp only
  let u := t - 1
  have htu : t = u + 1 := by omega
  let n := 16 * t + 9
  let c1 := 4 * t + 2
  let c2 := 16 * t * t + 17 * t + 4
  let c3 := c1 * c2 + (t + 1)
  let M := (n * c1 * c2) / 4
  let rem := (n * c1 * c2) % 4
  let rem3 := 3 - rem
  have hrem_lt : rem < 4 := Nat.mod_lt _ (by decide)
  have hrem3 : rem + rem3 = 3 := by dsimp only [rem3]; omega
  have h4M : 4 * M + rem = n * c1 * c2 := Nat.div_add_mod (n * c1 * c2) 4
  have hn_u : n = 16 * u + 25 := by dsimp only [n]; omega
  have hn4_u : n - 4 = 16 * u + 21 := by omega
  have hc1_u : c1 = 4 * u + 6 := by dsimp only [c1]; omega
  have hc1m_u : c1 - 1 = 4 * u + 5 := by omega
  have hc1sq_u : c1 * c1 - 1 = 16 * u * u + 48 * u + 35 := Nat.sub_eq_of_eq_add (by rw [hc1_u]; grind)
  have hc2_u : c2 = 16 * u * u + 49 * u + 37 := by dsimp only [c2]; rw [htu]; grind
  have hc2m_u : c2 - c1 = 16 * u * u + 45 * u + 31 := Nat.sub_eq_of_eq_add (by rw [hc2_u, hc1_u]; grind)
  have hc2m1_u : c2 - 1 = 16 * u * u + 49 * u + 36 := Nat.sub_eq_of_eq_add (by rw [hc2_u])
  have hc3_u : c3 = (4 * u + 6) * (16 * u * u + 49 * u + 37) + (u + 2) := by dsimp only [c3]; rw [hc1_u, hc2_u, htu]
  have hnc1m4_u : n * c1 - 4 = 64 * u * u + 196 * u + 146 := Nat.sub_eq_of_eq_add (by rw [hn_u, hc1_u]; grind)
  have hnc1sq4_u : n * (c1 * c1) - 4 = (16 * u + 25) * (16 * u * u + 48 * u + 35) + (16 * u + 21) :=
    Nat.sub_eq_of_eq_add (by rw [hn_u, hc1_u]; grind)
  have hM1 : 1 ≤ M := by
    have : 4 ≤ n * c1 * c2 := by
      rw [hn_u, hc1_u, hc2_u]
      exact Nat.le_trans (by decide : 4 ≤ 25 * 6 * 37) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    omega
  have hle4 : ∀ A B : Nat, 4 * A ≤ 4 * B → A ≤ B := fun _ _ h => Nat.le_of_mul_le_mul_left h (by decide)
  let d5 := ((n * c1 - 4) * M) / (n * c2)
  have hnc2_pos : 0 < n * c2 := by rw [hn_u, hc2_u]; exact Nat.mul_pos (by omega) (by omega)
  have hcover := unified_6int_cover (n := n) (M := M) (c1 := c1) (c2 := c2) (c3 := c3) (d5 := d5)
    (by omega) hM1 (by omega)
    (by have : c1 + (16 * u ^ 2 + 45 * u + 31) = c2 := by rw [hc1_u, hc2_u]; grind
        omega)
    (by have : 4 * M + (16 * u ^ 2 + 57 * u + 50) + rem = n * c3 := by rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc3_u]; grind
        omega)
    (hle4 _ _ (by
      have : 4 * (n * (c3 * (c1 - 1))) + (1024 * u ^ 4 + 6016 * u ^ 3 + 13140 * u ^ 2 + 12614 * u + 4487) + rem3 * (16 * u + 21) = 4 * ((n - 4) * M) := by
        rw [hn4_u, hc1m_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc3_u]; grind
      omega))
    (by grind)
    (hle4 _ _ (by
      have : 4 * (n * (c2 * (c2 - c1))) + (512 * u ^ 3 + 2368 * u ^ 2 + 3586 * u + 1787) + rem3 * (16 * u + 21) = 4 * ((n - 4) * M) := by
        rw [hn4_u, hc2m_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc2_u]; grind
      omega))
    ⟨hle4 _ _ (by
       have : 4 * ((c1 - 1) * M) + (256 * u ^ 3 + 1184 * u ^ 2 + 1814 * u + 922) + rem * (4 * u + 5) = 4 * (c3 * (c2 - c1 + 1)) := by
         rw [hc1m_u, hc2m_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hc3_u]; grind
       omega),
     hle4 _ _ (by
       rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
       have : 4 * (4 * M) + 4 * (n * ((c1 - 1) * M)) + (256 * u ^ 3 + 1136 * u ^ 2 + 1694 * u + 850) + rem * (64 * u ^ 2 + 180 * u + 129) = 4 * (n * (c3 * (c2 - c1 + 1))) := by
         rw [hc1m_u, hc2m_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc3_u]; grind
       omega)⟩
    (hle4 _ _ (by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      have : 4 * (n * (c3 * (c2 - 1))) + (1024 * u ^ 4 + 5760 * u ^ 3 + 11876 * u ^ 2 + 10608 * u + 3462) + rem3 * (64 * u ^ 2 + 196 * u + 146) = 4 * ((n - 4) * M) + 4 * (n * ((c1 - 1) * M)) := by
        rw [hn4_u, hc1m_u, hc2m1_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc3_u]; grind
      omega))
    (by grind)
    (fun d hd => by
      have haux : c2 * ((n - 4) * M) ≤ n * (c1 * (c2 * d)) := by
        have := Nat.mul_le_mul_left c2 (Nat.le_of_lt hd); grind
      have hge_mul : c1 * ((c1 - 1) * M) ≤ c1 * (c2 * d) := by
        have h1 : n * (c1 * (c1 - 1)) ≤ c2 * (n - 4) := by
          have : n * (c1 * (c1 - 1)) + (16 * u ^ 2 + 41 * u + 27) = c2 * (n - 4) := by
            rw [hn4_u, hc1m_u, hn_u, hc1_u, hc2_u]; grind
          omega
        have h2 : n * (c1 * ((c1 - 1) * M)) ≤ c2 * ((n - 4) * M) := by have := Nat.mul_le_mul_right M h1; grind
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 haux) (by omega)
      have hge : (c1 - 1) * M ≤ c2 * d := Nat.le_of_mul_le_mul_left hge_mul (by omega)
      have hlo_mul : c1 * (4 * M + n * ((c1 - 1) * M)) ≤ c1 * (n * (c2 * d)) := by
        have h1 : c1 * 4 + c1 * (n * (c1 - 1)) ≤ c2 * (n - 4) := by
          have : c1 * 4 + c1 * (n * (c1 - 1)) + (16 * u ^ 2 + 25 * u + 3) = c2 * (n - 4) := by
            rw [hn4_u, hc1m_u, hn_u, hc1_u, hc2_u]; grind
          omega
        have h2 : c1 * (4 * M + n * ((c1 - 1) * M)) ≤ c2 * ((n - 4) * M) := by have := Nat.mul_le_mul_right M h1; grind
        exact Nat.le_trans h2 (by grind)
      have hlo' : 4 * M + n * ((c1 - 1) * M) ≤ n * (c2 * d) := Nat.le_of_mul_le_mul_left hlo_mul (by omega)
      refine ⟨hge, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega)
    (fun d hd => by
      have h1 : (n * c2) * d ≤ (n * c2) * d5 := Nat.mul_le_mul_left (n * c2) hd
      have h2 : (n * c2) * d5 ≤ (n * c1 - 4) * M := Nat.mul_div_le _ _
      have h3 : n * (c2 * d) ≤ (n * c1 - 4) * M := by grind
      have h4 : (n * c1 - 4) * M = n * ((c1 - 1) * M) + (n - 4) * M := by
        rw [hnc1m4_u, hn4_u, hc1m_u, hn_u]; grind
      rw [Nat.mul_sub_left_distrib]; omega)
    (fun d hd => by
      have hgt : (n * c1 - 4) * M < (n * c2) * d := by
        have hdiv := Nat.div_add_mod ((n * c1 - 4) * M) (n * c2)
        have hrem' := Nat.mod_lt ((n * c1 - 4) * M) hnc2_pos
        have hstep : (n * c2) * (d5 + 1) ≤ (n * c2) * d := Nat.mul_le_mul_left (n * c2) (by omega)
        dsimp only [d5] at hstep; rw [Nat.mul_add, Nat.mul_one] at hstep; omega
      have haux : c3 * ((n * c1 - 4) * M) ≤ c2 * (n * (c3 * d)) := by
        have := Nat.mul_le_mul_left c3 (Nat.le_of_lt hgt); grind
      have hpoly : c2 * (n * (c1 * c1 - 1) + 4) ≤ c3 * (n * c1 - 4) := by
        have : c2 * (n * (c1 * c1 - 1) + 4) + (64 * u ^ 3 + 276 * u ^ 2 + 391 * u + 181) = c3 * (n * c1 - 4) := by
          rw [hc1sq_u, hnc1m4_u, hn_u, hc2_u, hc3_u]; grind
        omega
      have hmulM : c2 * (n * ((c1 * c1 - 1) * M) + 4 * M) ≤ c3 * ((n * c1 - 4) * M) := by
        have := Nat.mul_le_mul_right M hpoly; grind
      have hcomb : n * ((c1 * c1 - 1) * M) + 4 * M ≤ n * (c3 * d) :=
        Nat.le_of_mul_le_mul_left (Nat.le_trans hmulM haux) (by rw [hc2_u]; omega)
      have hge : (c1 * c1 - 1) * M ≤ c3 * d := by
        have : n * ((c1 * c1 - 1) * M) ≤ n * (c3 * d) := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      refine ⟨hge, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega)
    (fun d hd => by
      have h1 : c3 * (n * d) ≤ c3 * (4 * M - 1) := Nat.mul_le_mul_left c3 (by omega)
      have hpoly : c3 * (4 * M - 1) ≤ (n * (c1 * c1) - 4) * M := hle4 _ _ (by
        have h4M1 : 4 * M - 1 + 1 = 4 * M := by omega
        have : 4 * (c3 * (4 * M - 1)) + (4096 * u ^ 5 + 25088 * u ^ 4 + 57744 * u ^ 3 + 59576 * u ^ 2 + 23960 * u + 896) + rem3 * (4 * u) = 4 * ((n * (c1 * c1) - 4) * M) := by
          rw [hnc1sq4_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hc3_u]; grind
        omega)
      have h2 : n * (c3 * d) ≤ (n * (c1 * c1) - 4) * M := Nat.le_trans (by grind) (Nat.le_trans h1 hpoly)
      have h3 : (n * (c1 * c1) - 4) * M = n * ((c1 * c1 - 1) * M) + (n - 4) * M := by
        rw [hnc1sq4_u, hn4_u, hc1sq_u, hn_u]; grind
      rw [Nat.mul_sub_left_distrib]; omega)
  obtain ⟨hlen, hrng, hnd, hind⟩ := bohmanD8Code_valid (by omega) hM1 hcover
  have hbeat : halesD2 n ^ 4 < M * n ^ 4 := by
    have hn_eq : n = 4 * c1 + 1 := by dsimp only [n, c1]; omega
    rw [hn_eq, halesD2_of_1mod4 c1, ← hn_eq]
    have hpow : (n * c1) ^ 4 = c1 ^ 4 * n ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
    rw [hpow]
    have hMgt : c1 ^ 4 < M := by
      have : 4 * (c1 ^ 4) + 4 + (128 * u ^ 3 + 548 * u ^ 2 + 778 * u + 359) + rem3 = 4 * M := by
        rw [hn_u, hc1_u, hc2_u] at h4M; rw [hc1_u]; grind
      omega
    exact Nat.mul_lt_mul_of_pos_right hMgt (Nat.pow_pos (by omega))
  exact ⟨hlen, by rw [hlen]; exact hbeat, hnd, hrng, hind⟩

/-- **Class 4 (`n = 16t + 13`, `t ≥ 1`)**: Infinite `D = 8` Shannon capacity family beating Hales! -/
theorem shannon_d8_16t_add_13 (t : Nat) (ht : 1 ≤ t) :
    let n := 16 * t + 13
    let c1 := 4 * t + 3
    let c2 := 16 * t * t + 25 * t + 9
    let c3 := c1 * c2 + (2 * t + 2)
    let M := (n * c1 * c2) / 4
    let S := bohmanD8Code n M c1 c2 c3
    S.length = M * n ^ 4 ∧
    halesD2 n ^ 4 < S.length ∧
    S.Nodup ∧
    (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
    (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v) := by
  dsimp only
  let u := t - 1
  have htu : t = u + 1 := by omega
  let n := 16 * t + 13
  let c1 := 4 * t + 3
  let c2 := 16 * t * t + 25 * t + 9
  let c3 := c1 * c2 + (2 * t + 2)
  let M := (n * c1 * c2) / 4
  let rem := (n * c1 * c2) % 4
  let rem3 := 3 - rem
  have hrem_lt : rem < 4 := Nat.mod_lt _ (by decide)
  have hrem3 : rem + rem3 = 3 := by dsimp only [rem3]; omega
  have h4M : 4 * M + rem = n * c1 * c2 := Nat.div_add_mod (n * c1 * c2) 4
  have hn_u : n = 16 * u + 29 := by dsimp only [n]; omega
  have hn4_u : n - 4 = 16 * u + 25 := by omega
  have hc1_u : c1 = 4 * u + 7 := by dsimp only [c1]; omega
  have hc1m_u : c1 - 1 = 4 * u + 6 := by omega
  have hc1sq_u : c1 * c1 - 1 = 16 * u * u + 56 * u + 48 := Nat.sub_eq_of_eq_add (by rw [hc1_u]; grind)
  have hc2_u : c2 = 16 * u * u + 57 * u + 50 := by dsimp only [c2]; rw [htu]; grind
  have hc2m_u : c2 - c1 = 16 * u * u + 53 * u + 43 := Nat.sub_eq_of_eq_add (by rw [hc2_u, hc1_u]; grind)
  have hc2m1_u : c2 - 1 = 16 * u * u + 57 * u + 49 := Nat.sub_eq_of_eq_add (by rw [hc2_u])
  have hc3_u : c3 = (4 * u + 7) * (16 * u * u + 57 * u + 50) + (2 * u + 4) := by dsimp only [c3]; rw [hc1_u, hc2_u, htu]; grind
  have hnc1m4_u : n * c1 - 4 = 64 * u * u + 228 * u + 199 := Nat.sub_eq_of_eq_add (by rw [hn_u, hc1_u]; grind)
  have hnc1sq4_u : n * (c1 * c1) - 4 = (16 * u + 29) * (16 * u * u + 56 * u + 48) + (16 * u + 25) :=
    Nat.sub_eq_of_eq_add (by rw [hn_u, hc1_u]; grind)
  have hM1 : 1 ≤ M := by
    have : 4 ≤ n * c1 * c2 := by
      rw [hn_u, hc1_u, hc2_u]
      exact Nat.le_trans (by decide : 4 ≤ 29 * 7 * 50) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    omega
  have hle4 : ∀ A B : Nat, 4 * A ≤ 4 * B → A ≤ B := fun _ _ h => Nat.le_of_mul_le_mul_left h (by decide)
  let d5 := ((n * c1 - 4) * M) / (n * c2)
  have hnc2_pos : 0 < n * c2 := by rw [hn_u, hc2_u]; exact Nat.mul_pos (by omega) (by omega)
  have hcover := unified_6int_cover (n := n) (M := M) (c1 := c1) (c2 := c2) (c3 := c3) (d5 := d5)
    (by omega) hM1 (by omega)
    (by have : c1 + (16 * u ^ 2 + 53 * u + 43) = c2 := by rw [hc1_u, hc2_u]; grind
        omega)
    (by have : 4 * M + (32 * u ^ 2 + 122 * u + 116) + rem = n * c3 := by rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc3_u]; grind
        omega)
    (hle4 _ _ (by
      have : 4 * (n * (c3 * (c1 - 1))) + (1024 * u ^ 4 + 6784 * u ^ 3 + 16724 * u ^ 2 + 18139 * u + 7291) + rem3 * (16 * u + 25) = 4 * ((n - 4) * M) := by
        rw [hn4_u, hc1m_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc3_u]; grind
      omega))
    (by grind)
    (hle4 _ _ (by
      have : 4 * (n * (c2 * (c2 - c1))) + (768 * u ^ 3 + 4128 * u ^ 2 + 7311 * u + 4275) + rem3 * (16 * u + 25) = 4 * ((n - 4) * M) := by
        rw [hn4_u, hc2m_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc2_u]; grind
      omega))
    ⟨hle4 _ _ (by
       have : 4 * ((c1 - 1) * M) + (256 * u ^ 3 + 1360 * u ^ 2 + 2398 * u + 1404) + rem * (4 * u + 6) = 4 * (c3 * (c2 - c1 + 1)) := by
         rw [hc1m_u, hc2m_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hc3_u]; grind
       omega),
     hle4 _ _ (by
       rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
       have : 4 * (4 * M) + 4 * (n * ((c1 - 1) * M)) + (32 * u ^ 2 + 122 * u + 116) + rem * (64 * u ^ 2 + 212 * u + 178) = 4 * (n * (c3 * (c2 - c1 + 1))) := by
         rw [hc1m_u, hc2m_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc3_u]; grind
       omega)⟩
    (hle4 _ _ (by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      have : 4 * (n * (c3 * (c2 - 1))) + (1024 * u ^ 4 + 6784 * u ^ 3 + 16628 * u ^ 2 + 17869 * u + 7117) + rem3 * (64 * u ^ 2 + 228 * u + 199) = 4 * ((n - 4) * M) + 4 * (n * ((c1 - 1) * M)) := by
        rw [hn4_u, hc1m_u, hc2m1_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hn_u, hc3_u]; grind
      omega))
    (by grind)
    (fun d hd => by
      have haux : c2 * ((n - 4) * M) ≤ n * (c1 * (c2 * d)) := by
        have := Nat.mul_le_mul_left c2 (Nat.le_of_lt hd); grind
      have hge_mul : c1 * ((c1 - 1) * M) ≤ c1 * (c2 * d) := by
        have h1 : n * (c1 * (c1 - 1)) ≤ c2 * (n - 4) := by
          have : n * (c1 * (c1 - 1)) + (16 * u ^ 2 + 45 * u + 32) = c2 * (n - 4) := by
            rw [hn4_u, hc1m_u, hn_u, hc1_u, hc2_u]; grind
          omega
        have h2 : n * (c1 * ((c1 - 1) * M)) ≤ c2 * ((n - 4) * M) := by have := Nat.mul_le_mul_right M h1; grind
        exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 haux) (by omega)
      have hge : (c1 - 1) * M ≤ c2 * d := Nat.le_of_mul_le_mul_left hge_mul (by omega)
      have hlo_mul : c1 * (4 * M + n * ((c1 - 1) * M)) ≤ c1 * (n * (c2 * d)) := by
        have h1 : c1 * 4 + c1 * (n * (c1 - 1)) ≤ c2 * (n - 4) := by
          have : c1 * 4 + c1 * (n * (c1 - 1)) + (16 * u ^ 2 + 29 * u + 4) = c2 * (n - 4) := by
            rw [hn4_u, hc1m_u, hn_u, hc1_u, hc2_u]; grind
          omega
        have h2 : c1 * (4 * M + n * ((c1 - 1) * M)) ≤ c2 * ((n - 4) * M) := by have := Nat.mul_le_mul_right M h1; grind
        exact Nat.le_trans h2 (by grind)
      have hlo' : 4 * M + n * ((c1 - 1) * M) ≤ n * (c2 * d) := Nat.le_of_mul_le_mul_left hlo_mul (by omega)
      refine ⟨hge, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega)
    (fun d hd => by
      have h1 : (n * c2) * d ≤ (n * c2) * d5 := Nat.mul_le_mul_left (n * c2) hd
      have h2 : (n * c2) * d5 ≤ (n * c1 - 4) * M := Nat.mul_div_le _ _
      have h3 : n * (c2 * d) ≤ (n * c1 - 4) * M := by grind
      have h4 : (n * c1 - 4) * M = n * ((c1 - 1) * M) + (n - 4) * M := by
        rw [hnc1m4_u, hn4_u, hc1m_u, hn_u]; grind
      rw [Nat.mul_sub_left_distrib]; omega)
    (fun d hd => by
      have hgt : (n * c1 - 4) * M < (n * c2) * d := by
        have hdiv := Nat.div_add_mod ((n * c1 - 4) * M) (n * c2)
        have hrem' := Nat.mod_lt ((n * c1 - 4) * M) hnc2_pos
        have hstep : (n * c2) * (d5 + 1) ≤ (n * c2) * d := Nat.mul_le_mul_left (n * c2) (by omega)
        dsimp only [d5] at hstep; rw [Nat.mul_add, Nat.mul_one] at hstep; omega
      have haux : c3 * ((n * c1 - 4) * M) ≤ c2 * (n * (c3 * d)) := by
        have := Nat.mul_le_mul_left c3 (Nat.le_of_lt hgt); grind
      have hpoly : c2 * (n * (c1 * c1 - 1) + 4) ≤ c3 * (n * c1 - 4) := by
        have : c2 * (n * (c1 * c1 - 1) + 4) + (128 * u ^ 3 + 664 * u ^ 2 + 1139 * u + 646) = c3 * (n * c1 - 4) := by
          rw [hc1sq_u, hnc1m4_u, hn_u, hc2_u, hc3_u]; grind
        omega
      have hmulM : c2 * (n * ((c1 * c1 - 1) * M) + 4 * M) ≤ c3 * ((n * c1 - 4) * M) := by
        have := Nat.mul_le_mul_right M hpoly; grind
      have hcomb : n * ((c1 * c1 - 1) * M) + 4 * M ≤ n * (c3 * d) :=
        Nat.le_of_mul_le_mul_left (Nat.le_trans hmulM haux) (by rw [hc2_u]; omega)
      have hge : (c1 * c1 - 1) * M ≤ c3 * d := by
        have : n * ((c1 * c1 - 1) * M) ≤ n * (c3 * d) := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      refine ⟨hge, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega)
    (fun d hd => by
      have h1 : c3 * (n * d) ≤ c3 * (4 * M - 1) := Nat.mul_le_mul_left c3 (by omega)
      have hpoly : c3 * (4 * M - 1) ≤ (n * (c1 * c1) - 4) * M := hle4 _ _ (by
        have h4M1 : 4 * M - 1 + 1 = 4 * M := by omega
        have : 4 * (c3 * (4 * M - 1)) + (4096 * u ^ 5 + 30208 * u ^ 4 + 85328 * u ^ 3 + 112688 * u ^ 2 + 65963 * u + 11563) + rem3 * (4 * u + 1) = 4 * ((n * (c1 * c1) - 4) * M) := by
          rw [hnc1sq4_u]; rw [hn_u, hc1_u, hc2_u] at h4M; rw [hc3_u]; grind
        omega)
      have h2 : n * (c3 * d) ≤ (n * (c1 * c1) - 4) * M := Nat.le_trans (by grind) (Nat.le_trans h1 hpoly)
      have h3 : (n * (c1 * c1) - 4) * M = n * ((c1 * c1 - 1) * M) + (n - 4) * M := by
        rw [hnc1sq4_u, hn4_u, hc1sq_u, hn_u]; grind
      rw [Nat.mul_sub_left_distrib]; omega)
  obtain ⟨hlen, hrng, hnd, hind⟩ := bohmanD8Code_valid (by omega) hM1 hcover
  have hbeat : halesD2 n ^ 4 < M * n ^ 4 := by
    have hn_eq : n = 4 * c1 + 1 := by dsimp only [n, c1]; omega
    rw [hn_eq, halesD2_of_1mod4 c1, ← hn_eq]
    have hpow : (n * c1) ^ 4 = c1 ^ 4 * n ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
    rw [hpow]
    have hMgt : c1 ^ 4 < M := by
      have : 4 * (c1 ^ 4) + 4 + (128 * u ^ 3 + 628 * u ^ 2 + 1019 * u + 539) + rem3 = 4 * M := by
        rw [hn_u, hc1_u, hc2_u] at h4M; rw [hc1_u]; grind
      omega
    exact Nat.mul_lt_mul_of_pos_right hMgt (Nat.pow_pos (by omega))
  exact ⟨hlen, by rw [hlen]; exact hbeat, hnd, hrng, hind⟩

/-- **CROWN THEOREM 5.1 (`R369a`, Complete 4/4 All-Residue `n ≡ 1 (mod 4)` Infinite `D = 8` Shannon Capacity Family)**:
    For **EVERY** integer `n ≥ 17` with `n % 4 = 1`, there exists an explicit `Nodup` independent
    set `S` in the 8-fold strong product `C_n^{\boxtimes 8}` strictly beating Hales's `D = 2`
    fourth-power baseline `halesD2(n)^4`! -/
theorem shannon_d8_beats_hales_all_1mod4 (n : Nat) (hn17 : 17 ≤ n) (hmod : n % 4 = 1) :
    ∃ S : List (Fin 8 → Nat),
      halesD2 n ^ 4 < S.length ∧
      S.Nodup ∧
      (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
      (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v) := by
  let t := n / 16
  have ht1 : 1 ≤ t := by omega
  have hr : n % 16 = 1 ∨ n % 16 = 5 ∨ n % 16 = 9 ∨ n % 16 = 13 := by omega
  rcases hr with h1 | h5 | h9 | h13
  · have hn_eq : n = 16 * t + 1 := by omega
    rw [hn_eq]
    obtain ⟨_, hbeat, hnd, hrng, hind⟩ := shannon_d8_16t_add_1 t ht1
    exact ⟨_, hbeat, hnd, hrng, hind⟩
  · have hn_eq : n = 16 * t + 5 := by omega
    rw [hn_eq]
    obtain ⟨_, hbeat, hnd, hrng, hind⟩ := shannon_d8_16t_add_5 t ht1
    exact ⟨_, hbeat, hnd, hrng, hind⟩
  · have hn_eq : n = 16 * t + 9 := by omega
    rw [hn_eq]
    obtain ⟨_, hbeat, hnd, hrng, hind⟩ := shannon_d8_16t_add_9 t ht1
    exact ⟨_, hbeat, hnd, hrng, hind⟩
  · have hn_eq : n = 16 * t + 13 := by omega
    rw [hn_eq]
    obtain ⟨_, hbeat, hnd, hrng, hind⟩ := shannon_d8_16t_add_13 t ht1
    exact ⟨_, hbeat, hnd, hrng, hind⟩

/-- **Concrete Certified Records Bundle (`shannon_d8_c105_and_7_records`)**:
    Instantiates the infinite theorem on improved `C_105` (`M = 465,465`, size `56,577,561,665,625`,
    beating Hales `55,545,718,410,000` by `+1,031,843,255,625`) plus 7 consecutive `1 mod 4` cycles
    `C_109, C_113, C_117, C_121, C_125, C_129, C_133`! -/
theorem shannon_d8_c105_and_7_records :
    (bohmanD8Code 105 465465 26 682 17739).length = 56577561665625 ∧
    (∀ u ∈ bohmanD8Code 105 465465 26 682 17739, ∀ v ∈ bohmanD8Code 105 465465 26 682 17739, ¬strongProd8Adj 105 u v) ∧
    (∀ n ∈ [109, 113, 117, 121, 125, 129, 133],
      ∃ S : List (Fin 8 → Nat),
        halesD2 n ^ 4 < S.length ∧ S.Nodup ∧
        (∀ u ∈ S, ∀ i : Fin 8, u i < n) ∧
        (∀ u ∈ S, ∀ v ∈ S, ¬strongProd8Adj n u v)) := by
  obtain ⟨hlen105, _, _, _, hind105⟩ := shannon_d8_16t_add_9 6 (by decide)
  refine ⟨by simpa using hlen105, by simpa using hind105, ?_⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact shannon_d8_beats_hales_all_1mod4 _ (by decide) (by decide)

/-! ### Part B: Universal Non-Abelian 3D Corners Theory, 5-Corner Parity Theorem, & Exact Extremals -/

/-- Zero-Mathlib abstract finite group of order `m` on `Fin m` (Abelian OR non-Abelian!). -/
structure FinGroup (m : Nat) where
  e : Fin m
  mul : Fin m → Fin m → Fin m
  inv : Fin m → Fin m
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  e_mul : ∀ a, mul e a = a
  mul_e : ∀ a, mul a e = a
  inv_mul : ∀ a, mul (inv a) a = e
  mul_inv : ∀ a, mul a (inv a) = e

theorem FinGroup.mul_right_cancel {m : Nat} (G : FinGroup m) {a b c : Fin m}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  simpa only [G.mul_assoc, G.mul_inv, G.mul_e] using h1

theorem FinGroup.mul_left_cancel {m : Nat} (G : FinGroup m) {a b c : Fin m}
    (h : G.mul c a = G.mul c b) : a = b := by
  have h1 := congrArg (fun x => G.mul (G.inv c) x) h
  simpa only [← G.mul_assoc, G.inv_mul, G.e_mul] using h1

/-- Right-right 2D corner-free subset `A ⊆ G × G`. -/
def IsCorner2DFree {m : Nat} (G : FinGroup m) (A : Fin m → Fin m → Bool) : Prop :=
  ∀ x y d : Fin m, d ≠ G.e →
    ¬(A x y = true ∧ A (G.mul x d) y = true ∧ A x (G.mul y d) = true)

/-- Right-right 3D corner-free subset `A ⊆ G × G × G`. -/
def IsCorner3DFree {m : Nat} (G : FinGroup m) (A : Fin m → Fin m → Fin m → Bool) : Prop :=
  ∀ x y z d : Fin m, d ≠ G.e →
    ¬(A x y z = true ∧
      A (G.mul x d) y z = true ∧
      A x (G.mul y d) z = true ∧
      A x y (G.mul z d) = true)

def natSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + natSum xs f

theorem natSum_congr {α : Type} (l : List α) {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    natSum l f = natSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [natSum, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem natSum_add {α : Type} (l : List α) (f g : α → Nat) :
    natSum l (fun x => f x + g x) = natSum l f + natSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [natSum, ih]; omega

theorem natSum_const {α : Type} (l : List α) (c : Nat) :
    natSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [natSum]
  | cons x xs ih => simp only [natSum, ih, List.length_cons, Nat.add_one_mul]; omega

theorem natSum_le_natSum {α : Type} (l : List α) {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    natSum l f ≤ natSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [natSum]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem natSum_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Nat) :
    natSum l1 f = natSum l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [natSum, ih]
  | swap x y xs => simp only [natSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem natSum_map {α β : Type} (l : List α) (σ : α → β) (f : β → Nat) :
    natSum (l.map σ) f = natSum l (fun x => f (σ x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, natSum, ih]

theorem natSum_eq_of_le_all {α : Type} (l : List α) {f g : α → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) (heq : natSum l f = natSum l g) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro _ h; cases h
  | cons a t ih =>
    simp only [natSum] at heq
    have ha := hle a (List.mem_cons_self ..)
    have ht := natSum_le_natSum t (fun y hy => hle y (List.mem_cons_of_mem a hy))
    have ha_eq : f a = g a := by omega
    have ht_eq : natSum t f = natSum t g := by omega
    intro x hx; rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha_eq
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) ht_eq x hxt

/-- Canonical enumeration of `Fin m`. -/
def finAll (m : Nat) : List (Fin m) := List.finRange m

theorem finAll_length (m : Nat) : (finAll m).length = m := List.length_finRange

theorem finAll_nodup (m : Nat) : (finAll m).Nodup := List.nodup_finRange m

theorem mem_finAll {m : Nat} (x : Fin m) : x ∈ finAll m := List.mem_finRange x

/-- Reindexing `natSum (finAll m)` by any right-multiplication `x ↦ G.mul x d`! -/
theorem natSum_finGroup_mul_right {m : Nat} (G : FinGroup m) (d : Fin m) (f : Fin m → Nat) :
    natSum (finAll m) (fun x => f (G.mul x d)) = natSum (finAll m) f := by
  rw [← natSum_map]
  apply natSum_perm
  have hnd : ((finAll m).map (fun x => G.mul x d)).Nodup := by
    have hmap : ∀ l : List (Fin m), l.Nodup → (l.map (fun x => G.mul x d)).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t iht =>
        intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, iht hnd.2⟩
        rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyx⟩
        have := G.mul_right_cancel hyx; subst this; exact hnd.1 hy
    exact hmap (finAll m) (finAll_nodup m)
  exact (List.perm_ext_iff_of_nodup hnd (finAll_nodup m)).mpr fun y => by
    simp only [List.mem_map, mem_finAll, true_and, iff_true]
    exact ⟨G.mul y (G.inv d), by rw [G.mul_assoc, G.inv_mul, G.mul_e]⟩

/-- Exact cardinality of `A ⊆ G × G` and `A ⊆ G × G × G`. -/
def card2D {m : Nat} (A : Fin m → Fin m → Bool) : Nat :=
  natSum (finAll m) fun x => natSum (finAll m) fun y => if A x y then 1 else 0

def card3D {m : Nat} (A : Fin m → Fin m → Fin m → Bool) : Nat :=
  natSum (finAll m) fun x => natSum (finAll m) fun y => natSum (finAll m) fun z =>
    if A x y z then 1 else 0

/-- **Universal 2D Involution Ceiling (`corners2d_le_half_sq_of_involution`)**:
    If `G` has an involution `τ ≠ e` (`τ * τ = e`), every 2D corner-free `A ⊆ G^2` satisfies `2 * |A| ≤ |G|^2`! -/
theorem corners2d_le_half_sq_of_involution {m : Nat} (G : FinGroup m)
    (τ : Fin m) (hτ_ne : τ ≠ G.e) (hτ2 : G.mul τ τ = G.e)
    (A : Fin m → Fin m → Bool) (hfree : IsCorner2DFree G A) :
    2 * card2D A ≤ m * m := by
  -- For EVERY `(x, y)`, `1_A(x, y) + 1_A(x*τ, y) + 1_A(x, y*τ) + 1_A(x*τ, y*τ) ≤ 2`
  -- Wait: `{(x,y), (x*τ,y), (x,y*τ)}` has ≤ 2, AND `{(x*τ,y*τ), (x,y*τ), (x*τ,y)}` has ≤ 2,
  -- Wait: sum over `{(x,y), (x*τ,y), (x,y*τ)}` gives `3|A| ≤ 2 m^2`! To get `2|A| ≤ m^2`,
  -- notice `1_A(x, y) + 1_A(x*τ, y) + 1_A(x, y*τ) + 1_A(x*τ, y*τ) ≤ 2` ALWAYS holds because any 3 of those 4 form a τ-corner!
  have h4 : ∀ x y : Fin m,
      (if A x y then 1 else 0) + (if A (G.mul x τ) y then 1 else 0) +
      (if A x (G.mul y τ) then 1 else 0) + (if A (G.mul x τ) (G.mul y τ) then 1 else 0) ≤ 2 := by
    intro x y
    have c1 := hfree x y τ hτ_ne
    have c2 := hfree (G.mul x τ) y τ hτ_ne
    have c3 := hfree x (G.mul y τ) τ hτ_ne
    have c4 := hfree (G.mul x τ) (G.mul y τ) τ hτ_ne
    simp only [G.mul_assoc, hτ2, G.mul_e] at c2 c3 c4
    cases hA1 : A x y <;> cases hA2 : A (G.mul x τ) y <;>
    cases hA3 : A x (G.mul y τ) <;> cases hA4 : A (G.mul x τ) (G.mul y τ) <;>
    simp_all
  have hsum : natSum (finAll m) (fun x => natSum (finAll m) (fun y =>
      (if A x y then 1 else 0) + (if A (G.mul x τ) y then 1 else 0) +
      (if A x (G.mul y τ) then 1 else 0) + (if A (G.mul x τ) (G.mul y τ) then 1 else 0))) ≤
      natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => 2)) :=
    natSum_le_natSum (finAll m) fun x _ => natSum_le_natSum (finAll m) fun y _ => h4 x y
  have hrhs : natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => 2)) = 2 * (m * m) := by
    have hi : ∀ x ∈ finAll m, natSum (finAll m) (fun _ => 2) = m * 2 := fun _ _ => by rw [natSum_const, finAll_length]
    rw [natSum_congr (finAll m) hi, natSum_const, finAll_length]; grind
  have hlhs : natSum (finAll m) (fun x => natSum (finAll m) (fun y =>
      (if A x y then 1 else 0) + (if A (G.mul x τ) y then 1 else 0) +
      (if A x (G.mul y τ) then 1 else 0) + (if A (G.mul x τ) (G.mul y τ) then 1 else 0))) = 4 * card2D A := by
    have hsp : ∀ x ∈ finAll m,
        natSum (finAll m) (fun y =>
          (if A x y then 1 else 0) + (if A (G.mul x τ) y then 1 else 0) +
          (if A x (G.mul y τ) then 1 else 0) + (if A (G.mul x τ) (G.mul y τ) then 1 else 0)) =
        natSum (finAll m) (fun y => if A x y then 1 else 0) +
        natSum (finAll m) (fun y => if A (G.mul x τ) y then 1 else 0) +
        natSum (finAll m) (fun y => if A x (G.mul y τ) then 1 else 0) +
        natSum (finAll m) (fun y => if A (G.mul x τ) (G.mul y τ) then 1 else 0) := fun _ _ => by simp only [natSum_add]
    rw [natSum_congr (finAll m) hsp]; simp only [natSum_add]
    have s1 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => if A (G.mul x τ) y then 1 else 0)) = card2D A :=
      natSum_finGroup_mul_right G τ (fun x => natSum (finAll m) (fun y => if A x y then 1 else 0))
    have s2 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => if A x (G.mul y τ) then 1 else 0)) = card2D A :=
      natSum_congr (finAll m) fun x _ => natSum_finGroup_mul_right G τ (fun y => if A x y then 1 else 0)
    have s3 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => if A (G.mul x τ) (G.mul y τ) then 1 else 0)) = card2D A := by
      rw [natSum_congr (finAll m) fun x _ => natSum_finGroup_mul_right G τ (fun y => if A (G.mul x τ) y then 1 else 0)]
      exact s1
    rw [s1, s2, s3]; unfold card2D; omega
  rw [hlhs, hrhs] at hsum; omega

/-- **Universal 3D Corners `3/4` Bound (`corners3d_universal_three_quarters_bound`)**:
    For **EVERY** nontrivial finite group `G` (`|G| ≥ 2`, Abelian OR non-Abelian, odd OR even order!)
    and EVERY 3D right-right corner-free `A ⊆ G^3`: `4 * |A| ≤ 3 * |G|^3`! -/
theorem corners3d_universal_three_quarters_bound {m : Nat} (G : FinGroup m)
    (d : Fin m) (hd : d ≠ G.e)
    (A : Fin m → Fin m → Fin m → Bool) (hfree : IsCorner3DFree G A) :
    4 * card3D A ≤ 3 * (m * m * m) := by
  have hpt : ∀ x y z : Fin m,
      (if A x y z then 1 else 0) + (if A (G.mul x d) y z then 1 else 0) +
      (if A x (G.mul y d) z then 1 else 0) + (if A x y (G.mul z d) then 1 else 0) ≤ 3 := by
    intro x y z
    have hc := hfree x y z d hd
    cases h1 : A x y z <;> cases h2 : A (G.mul x d) y z <;>
    cases h3 : A x (G.mul y d) z <;> cases h4 : A x y (G.mul z d) <;>
    simp_all
  have hsum := natSum_le_natSum (finAll m) fun x _ =>
    natSum_le_natSum (finAll m) fun y _ =>
      natSum_le_natSum (finAll m) fun z _ => hpt x y z
  have hrhs : natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => 3))) =
      3 * (m * m * m) := by
    have i1 : ∀ x ∈ finAll m, natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => 3)) = m * (m * 3) := fun _ _ => by
      have i2 : ∀ y ∈ finAll m, natSum (finAll m) (fun _ => 3) = m * 3 := fun _ _ => by rw [natSum_const, finAll_length]
      rw [natSum_congr (finAll m) i2, natSum_const, finAll_length]
    rw [natSum_congr (finAll m) i1, natSum_const, finAll_length]; grind
  have hlhs : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z =>
      (if A x y z then 1 else 0) + (if A (G.mul x d) y z then 1 else 0) +
      (if A x (G.mul y d) z then 1 else 0) + (if A x y (G.mul z d) then 1 else 0)))) = 4 * card3D A := by
    have sp1 : ∀ x ∈ finAll m, natSum (finAll m) (fun y => natSum (finAll m) (fun z =>
        (if A x y z then 1 else 0) + (if A (G.mul x d) y z then 1 else 0) +
        (if A x (G.mul y d) z then 1 else 0) + (if A x y (G.mul z d) then 1 else 0))) =
        natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y z then 1 else 0)) +
        natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A (G.mul x d) y z then 1 else 0)) +
        natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x (G.mul y d) z then 1 else 0)) +
        natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y (G.mul z d) then 1 else 0)) := by
      intro x _
      have sp2 : ∀ y ∈ finAll m, natSum (finAll m) (fun z =>
          (if A x y z then 1 else 0) + (if A (G.mul x d) y z then 1 else 0) +
          (if A x (G.mul y d) z then 1 else 0) + (if A x y (G.mul z d) then 1 else 0)) =
          natSum (finAll m) (fun z => if A x y z then 1 else 0) +
          natSum (finAll m) (fun z => if A (G.mul x d) y z then 1 else 0) +
          natSum (finAll m) (fun z => if A x (G.mul y d) z then 1 else 0) +
          natSum (finAll m) (fun z => if A x y (G.mul z d) then 1 else 0) := fun _ _ => by simp only [natSum_add]
      rw [natSum_congr (finAll m) sp2]; simp only [natSum_add]
    rw [natSum_congr (finAll m) sp1]; simp only [natSum_add]
    have s1 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A (G.mul x d) y z then 1 else 0))) = card3D A :=
      natSum_finGroup_mul_right G d (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y z then 1 else 0)))
    have s2 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x (G.mul y d) z then 1 else 0))) = card3D A :=
      natSum_congr (finAll m) fun x _ => natSum_finGroup_mul_right G d (fun y => natSum (finAll m) (fun z => if A x y z then 1 else 0))
    have s3 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y (G.mul z d) then 1 else 0))) = card3D A :=
      natSum_congr (finAll m) fun x _ => natSum_congr (finAll m) fun y _ => natSum_finGroup_mul_right G d (fun z => if A x y z then 1 else 0)
    rw [s1, s2, s3]; unfold card3D; omega
  rw [hlhs, hrhs] at hsum; exact hsum

/-- **CROWN THEOREM 5.2 (`R369b`, Universal 5-Corner Mod-2 Parity Obstruction for ALL Non-Exponent-2 Groups)**:
    For **EVERY** finite group `G` (Abelian OR non-Abelian!) containing ANY element `g` of order `≥ 3`
    (`g ≠ e` and `g * g ≠ e`), EVERY 3D right-right corner-free `A ⊆ G^3` satisfies the **STRICT**
    inequality `4 * |A| < 3 * |G|^3`!
    Proof: if `4 * |A| = 3 * |G|^3`, every `d`-corner (`d ≠ e`) must contain EXACTLY 3 elements of `A`
    (equivalently EXACTLY 1 element of the complement `B = G^3 \ A`), yielding `5 = 2 * k` across
    the 5 corners `C_g(e,e,e), C_g(g,e,e), C_g(e,g,e), C_g(e,e,g), C_{g²}(e,e,e)`! -/
theorem corners3d_five_corner_parity_obstruction {m : Nat} (G : FinGroup m)
    (g : Fin m) (hg1 : g ≠ G.e) (hg2 : G.mul g g ≠ G.e)
    (A : Fin m → Fin m → Fin m → Bool) (hfree : IsCorner3DFree G A) :
    4 * card3D A < 3 * (m * m * m) := by
  have hle := corners3d_universal_three_quarters_bound G g hg1 A hfree
  by_cases hlt : 4 * card3D A < 3 * (m * m * m)
  · exact hlt
  · exfalso
    have heq_card : 4 * card3D A = 3 * (m * m * m) := by omega
    -- Show that for EVERY `d ≠ e` and EVERY `(x, y, z) ∈ G^3`, `|C_d(x,y,z) ∩ A| = 3`!
    have hexact3 : ∀ d : Fin m, d ≠ G.e → ∀ x y z : Fin m,
        (if A x y z then 1 else 0) + (if A (G.mul x d) y z then 1 else 0) +
        (if A x (G.mul y d) z then 1 else 0) + (if A x y (G.mul z d) then 1 else 0) = 3 := by
      intro d hd
      let F (x y z : Fin m) : Nat :=
        (if A x y z then 1 else 0) + (if A (G.mul x d) y z then 1 else 0) +
        (if A x (G.mul y d) z then 1 else 0) + (if A x y (G.mul z d) then 1 else 0)
      have hpt : ∀ x y z : Fin m, F x y z ≤ 3 := fun x y z => by
        dsimp only [F]; have hc := hfree x y z d hd
        cases h1 : A x y z <;> cases h2 : A (G.mul x d) y z <;>
        cases h3 : A x (G.mul y d) z <;> cases h4 : A x y (G.mul z d) <;> simp_all
      have htot : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => F x y z))) =
          natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => 3))) := by
        have hrhs : natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => 3))) = 3 * (m * m * m) := by
          have i1 : ∀ x ∈ finAll m, natSum (finAll m) (fun _ => natSum (finAll m) (fun _ => 3)) = m * (m * 3) := fun _ _ => by
            have i2 : ∀ y ∈ finAll m, natSum (finAll m) (fun _ => 3) = m * 3 := fun _ _ => by rw [natSum_const, finAll_length]
            rw [natSum_congr (finAll m) i2, natSum_const, finAll_length]
          rw [natSum_congr (finAll m) i1, natSum_const, finAll_length]; grind
        have hlhs : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => F x y z))) = 4 * card3D A := by
          have sp1 : ∀ x ∈ finAll m, natSum (finAll m) (fun y => natSum (finAll m) (fun z => F x y z)) =
              natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y z then 1 else 0)) +
              natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A (G.mul x d) y z then 1 else 0)) +
              natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x (G.mul y d) z then 1 else 0)) +
              natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y (G.mul z d) then 1 else 0)) := by
            intro x _
            have sp2 : ∀ y ∈ finAll m, natSum (finAll m) (fun z => F x y z) =
                natSum (finAll m) (fun z => if A x y z then 1 else 0) +
                natSum (finAll m) (fun z => if A (G.mul x d) y z then 1 else 0) +
                natSum (finAll m) (fun z => if A x (G.mul y d) z then 1 else 0) +
                natSum (finAll m) (fun z => if A x y (G.mul z d) then 1 else 0) := fun _ _ => by simp only [F, natSum_add]
            rw [natSum_congr (finAll m) sp2]; simp only [natSum_add]
          rw [natSum_congr (finAll m) sp1]; simp only [natSum_add]
          have s1 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A (G.mul x d) y z then 1 else 0))) = card3D A :=
            natSum_finGroup_mul_right G d (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y z then 1 else 0)))
          have s2 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x (G.mul y d) z then 1 else 0))) = card3D A :=
            natSum_congr (finAll m) fun x _ => natSum_finGroup_mul_right G d (fun y => natSum (finAll m) (fun z => if A x y z then 1 else 0))
          have s3 : natSum (finAll m) (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y (G.mul z d) then 1 else 0))) = card3D A :=
            natSum_congr (finAll m) fun x _ => natSum_congr (finAll m) fun y _ => natSum_finGroup_mul_right G d (fun z => if A x y z then 1 else 0)
          rw [s1, s2, s3]; unfold card3D; omega
        rw [hlhs, hrhs, heq_card]
      have hx := natSum_eq_of_le_all (finAll m)
        (fun x _ => natSum_le_natSum (finAll m) fun y _ => natSum_le_natSum (finAll m) fun z _ => hpt x y z) htot
      intro x y z
      have hy := natSum_eq_of_le_all (finAll m)
        (fun y' _ => natSum_le_natSum (finAll m) fun z' _ => hpt x y' z') (hx x (mem_finAll x))
      exact natSum_eq_of_le_all (finAll m) (fun z' _ => hpt x y z') (hy y (mem_finAll y)) z (mem_finAll z)
    -- Apply `hexact3` to the 5 corners `C_g(e,e,e), C_g(g,e,e), C_g(e,g,e), C_g(e,e,g), C_{g²}(e,e,e)`!
    let e := G.e
    let g2 := G.mul g g
    have c1 := hexact3 g hg1 e e e
    have c2 := hexact3 g hg1 g e e
    have c3 := hexact3 g hg1 e g e
    have c4 := hexact3 g hg1 e e g
    have c5 := hexact3 g2 hg2 e e e
    dsimp only [e, g2] at c1 c2 c3 c4 c5
    simp only [G.e_mul] at c1 c2 c3 c4 c5
    -- Sum of the 5 equations is `15 = 2 * (sum of 10 terms)` — ODD = EVEN contradiction!!
    omega

/-- **Universal 3D Subgroup-Coset Lifting Bound (`corners3d_subgroup_coset_bound`)**:
    Given ANY finite group `G` of order `m`, subgroup `H` of order `h` embedded via an injective
    homomorphism `ι : Fin h → Fin m`, and a left-coset transversal `T : List (Fin m)` covering `G`
    (`∀ x : Fin m, ∃ t ∈ T, ∃ u : Fin h, x = G.mul t (ι u)`):
    if every 3D-corner-free subset of `H^3` has size `≤ c`, then every 3D-corner-free subset
    of `G^3` has size `≤ T.length ^ 3 * c`! -/
theorem corners3d_subgroup_coset_bound {m h c : Nat} (G : FinGroup m) (H : FinGroup h)
    (ι : Fin h → Fin m)
    (hι_mul : ∀ u v, ι (H.mul u v) = G.mul (ι u) (ι v))
    (hι_inj : ∀ u v, ι u = ι v → u = v)
    (T : List (Fin m))
    (hcover : ∀ x : Fin m, ∃ t ∈ T, ∃ u : Fin h, x = G.mul t (ι u))
    (hH_bound : ∀ B : Fin h → Fin h → Fin h → Bool, IsCorner3DFree H B → card3D B ≤ c)
    (A : Fin m → Fin m → Fin m → Bool) (hfree : IsCorner3DFree G A) :
    card3D A ≤ T.length * T.length * T.length * c := by
  -- Helper: `ι H.e = G.e`!
  have hι_e : ι H.e = G.e := by
    have h1 : G.mul (ι H.e) (ι H.e) = G.mul (ι H.e) G.e := by
      rw [← hι_mul, H.e_mul, G.mul_e]
    exact G.mul_left_cancel h1
  -- Each left-coset block `(t1 H) × (t2 H) × (t3 H)` pulls back to a 3D-corner-free subset of `H^3`!
  have hblock : ∀ t1 t2 t3 : Fin m,
      card3D (fun u v w => A (G.mul t1 (ι u)) (G.mul t2 (ι v)) (G.mul t3 (ι w))) ≤ c := by
    intro t1 t2 t3
    apply hH_bound
    intro u v w d hd ⟨h1, h2, h3, h4⟩
    have hιd : ι d ≠ G.e := fun heq => hd (hι_inj d H.e (by rw [heq, hι_e]))
    dsimp only at h1 h2 h3 h4
    rw [hι_mul, ← G.mul_assoc] at h2 h3 h4
    exact hfree (G.mul t1 (ι u)) (G.mul t2 (ι v)) (G.mul t3 (ι w)) (ι d) hιd ⟨h1, h2, h3, h4⟩
  -- Compare `card3D A` against the sum over all `(t1, t2, t3) ∈ T^3` of the block cardinalities!
  have hpt : ∀ x : Fin m, ∀ f : Fin m → Nat, f x ≤ natSum T (fun t => natSum (finAll h) (fun u => if G.mul t (ι u) == x then f x else 0)) := by
    intro x f
    rcases hcover x with ⟨t0, ht0, u0, hx_eq⟩
    have hmem_le : ∀ {α : Type} (l : List α) (g : α → Nat) (a : α), a ∈ l → g a ≤ natSum l g := by
      intro α l g a; induction l with
      | nil => intro hm; cases hm
      | cons b bs ih =>
        intro hm; simp only [natSum]; rcases List.mem_cons.mp hm with rfl | htl
        · omega
        · have := ih htl; omega
    have h1 := hmem_le T (fun t => natSum (finAll h) (fun u => if G.mul t (ι u) == x then f x else 0)) t0 ht0
    have h2 := hmem_le (finAll h) (fun u => if G.mul t0 (ι u) == x then f x else 0) u0 (mem_finAll u0)
    rw [← hx_eq] at h2; simp only [beq_self_eq_true, ↓reduceIte] at h2
    exact Nat.le_trans h2 h1
  -- Lift 1D cover inequality to 3D via iterated sum!
  have h1D : ∀ F : Fin m → Nat, natSum (finAll m) F ≤ natSum T (fun t => natSum (finAll h) (fun u => F (G.mul t (ι u)))) := by
    intro F
    have hstep1 : natSum (finAll m) F ≤ natSum (finAll m) (fun x => natSum T (fun t => natSum (finAll h) (fun u => if G.mul t (ι u) == x then F x else 0))) :=
      natSum_le_natSum (finAll m) fun x _ => hpt x F
    -- Swap sums to outer `t ∈ T`, middle `u ∈ finAll h`, inner `x ∈ finAll m`!
    have hswap : ∀ {α β : Type} (la : List α) (lb : List β) (g : α → β → Nat),
        natSum la (fun a => natSum lb (fun b => g a b)) = natSum lb (fun b => natSum la (fun a => g a b)) := by
      intro α β la lb g; induction la with
      | nil => induction lb with | nil => rfl | cons _ _ ihb => show 0 = 0 + _; rw [← ihb]; rfl
      | cons a as iha => simp only [natSum, iha, natSum_add]
    rw [hswap (finAll m) T] at hstep1
    have hinner : ∀ t ∈ T,
        natSum (finAll m) (fun x => natSum (finAll h) (fun u => if G.mul t (ι u) == x then F x else 0)) =
        natSum (finAll h) (fun u => F (G.mul t (ι u))) := by
      intro t _
      rw [hswap (finAll m) (finAll h)]
      apply natSum_congr (finAll h); intro u _
      let y := G.mul t (ι u)
      have hgen : ∀ l : List (Fin m), l.Nodup → natSum l (fun x => if y == x then F x else 0) = if y ∈ l then F y else 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a ts ih =>
          intro hnd; rw [List.nodup_cons] at hnd; simp only [natSum, List.mem_cons]
          by_cases hya : y = a
          · subst hya; simp only [beq_self_eq_true, true_or, ↓reduceIte]; rw [ih hnd.2]; simp [hnd.1]
          · rw [beq_false_of_ne hya]; simp only [Bool.false_eq_true, hya, false_or, ↓reduceIte, Nat.zero_add]; exact ih hnd.2
      have hres := hgen (finAll m) (finAll_nodup m)
      simp only [mem_finAll, ↓reduceIte] at hres; exact hres
    rw [natSum_congr T hinner] at hstep1; exact hstep1
  -- Apply `h1D` three times (x, y, z)!
  have s1 : card3D A ≤ natSum T (fun t1 => natSum (finAll h) (fun u =>
      natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A (G.mul t1 (ι u)) y z then 1 else 0)))) :=
    h1D (fun x => natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A x y z then 1 else 0)))
  have s2 : natSum T (fun t1 => natSum (finAll h) (fun u =>
      natSum (finAll m) (fun y => natSum (finAll m) (fun z => if A (G.mul t1 (ι u)) y z then 1 else 0)))) ≤
      natSum T (fun t1 => natSum (finAll h) (fun u =>
        natSum T (fun t2 => natSum (finAll h) (fun v =>
          natSum (finAll m) (fun z => if A (G.mul t1 (ι u)) (G.mul t2 (ι v)) z then 1 else 0))))) :=
    natSum_le_natSum T fun t1 _ => natSum_le_natSum (finAll h) fun u _ =>
      h1D (fun y => natSum (finAll m) (fun z => if A (G.mul t1 (ι u)) y z then 1 else 0))
  have s3 : natSum T (fun t1 => natSum (finAll h) (fun u =>
        natSum T (fun t2 => natSum (finAll h) (fun v =>
          natSum (finAll m) (fun z => if A (G.mul t1 (ι u)) (G.mul t2 (ι v)) z then 1 else 0))))) ≤
      natSum T (fun t1 => natSum (finAll h) (fun u =>
        natSum T (fun t2 => natSum (finAll h) (fun v =>
          natSum T (fun t3 => natSum (finAll h) (fun w =>
            if A (G.mul t1 (ι u)) (G.mul t2 (ι v)) (G.mul t3 (ι w)) then 1 else 0)))))) :=
    natSum_le_natSum T fun t1 _ => natSum_le_natSum (finAll h) fun u _ =>
      natSum_le_natSum T fun t2 _ => natSum_le_natSum (finAll h) fun v _ =>
        h1D (fun z => if A (G.mul t1 (ι u)) (G.mul t2 (ι v)) z then 1 else 0)
  have hswap : ∀ {α β : Type} (la : List α) (lb : List β) (g : α → β → Nat),
      natSum la (fun a => natSum lb (fun b => g a b)) = natSum lb (fun b => natSum la (fun a => g a b)) := by
    intro α β la lb g; induction la with
    | nil => induction lb with | nil => rfl | cons _ _ ihb => show 0 = 0 + _; rw [← ihb]; rfl
    | cons a as iha => simp only [natSum, iha, natSum_add]
  -- Swap `(t1, u, t2, v, t3, w)` to `(t1, t2, t3, u, v, w)`!
  have hreord : natSum T (fun t1 => natSum (finAll h) (fun u =>
        natSum T (fun t2 => natSum (finAll h) (fun v =>
          natSum T (fun t3 => natSum (finAll h) (fun w =>
            if A (G.mul t1 (ι u)) (G.mul t2 (ι v)) (G.mul t3 (ι w)) then 1 else 0)))))) =
      natSum T (fun t1 => natSum T (fun t2 => natSum T (fun t3 =>
        card3D (fun u v w => A (G.mul t1 (ι u)) (G.mul t2 (ι v)) (G.mul t3 (ι w)))))) := by
    apply natSum_congr T; intro t1 _
    rw [hswap (finAll h) T]
    apply natSum_congr T; intro t2 _
    have h1 : natSum (finAll h) (fun u => natSum (finAll h) (fun v => natSum T (fun t3 => natSum (finAll h) (fun w =>
        if A (G.mul t1 (ι u)) (G.mul t2 (ι v)) (G.mul t3 (ι w)) then 1 else 0)))) =
        natSum (finAll h) (fun u => natSum T (fun t3 => natSum (finAll h) (fun v => natSum (finAll h) (fun w =>
          if A (G.mul t1 (ι u)) (G.mul t2 (ι v)) (G.mul t3 (ι w)) then 1 else 0)))) :=
      natSum_congr (finAll h) fun u _ => hswap (finAll h) T _
    rw [h1, hswap (finAll h) T]; rfl
  have hbd : natSum T (fun t1 => natSum T (fun t2 => natSum T (fun t3 =>
        card3D (fun u v w => A (G.mul t1 (ι u)) (G.mul t2 (ι v)) (G.mul t3 (ι w)))))) ≤
      T.length * T.length * T.length * c := by
    have hle := natSum_le_natSum T fun t1 _ => natSum_le_natSum T fun t2 _ => natSum_le_natSum T fun t3 _ => hblock t1 t2 t3
    have hc : natSum T (fun _ => natSum T (fun _ => natSum T (fun _ => c))) = T.length * T.length * T.length * c := by
      have i1 : ∀ t1 ∈ T, natSum T (fun _ => natSum T (fun _ => c)) = T.length * (T.length * c) := fun _ _ => by
        have i2 : ∀ t2 ∈ T, natSum T (fun _ => c) = T.length * c := fun _ _ => natSum_const T c
        rw [natSum_congr T i2, natSum_const]
      rw [natSum_congr T i1, natSum_const]; grind
    rwa [hc] at hle
  exact Nat.le_trans s1 (Nat.le_trans s2 (Nat.le_trans s3 (by rw [hreord]; exact hbd)))

/-! ### Concrete Finite Groups `ℤ/2ℤ`, `ℤ/3ℤ`, `ℤ/4ℤ`, `𝔽_2^2` & Exact Pure-Kernel Extremals -/

def groupZmod (m : Nat) (hm : 1 ≤ m) : FinGroup m where
  e := ⟨0, hm⟩
  mul a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  inv a := ⟨(m - a.val) % m, Nat.mod_lt _ hm⟩
  mul_assoc a b c := Fin.ext (by simp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  e_mul a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  mul_e a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  inv_mul a := Fin.ext (by
    simp only
    by_cases ha : a.val = 0
    · simp [ha]
    · have hlt : m - a.val < m := by omega
      rw [Nat.mod_eq_of_lt hlt, show m - a.val + a.val = m by omega, Nat.mod_self])
  mul_inv a := Fin.ext (by
    simp only
    by_cases ha : a.val = 0
    · simp [ha]
    · have hlt : m - a.val < m := by omega
      rw [Nat.mod_eq_of_lt hlt, show a.val + (m - a.val) = m by omega, Nat.mod_self])

/-- Elementary Abelian 2-group `𝔽_2^2 = (ℤ/2ℤ)^2` of order 4 (XOR on `Fin 4`). -/
def groupF2Sq : FinGroup 4 where
  e := ⟨0, by decide⟩
  mul a b := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
  inv a := a
  mul_assoc := by decide
  e_mul := by decide
  mul_e := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Exact pure-kernel `c_3(ℤ/2ℤ) = 6`! -/
theorem exact_corners3d_z2 :
    (∀ A, IsCorner3DFree (groupZmod 2 (by decide)) A → card3D A ≤ 6) ∧
    (∃ A, IsCorner3DFree (groupZmod 2 (by decide)) A ∧ card3D A = 6) := by
  constructor
  · intro A hfree
    have h := corners3d_universal_three_quarters_bound (groupZmod 2 (by decide)) ⟨1, by decide⟩ (by decide) A hfree
    omega
  · -- Complement of `{(0,0,0), (1,1,1)}` has size `6`!
    let A : Fin 2 → Fin 2 → Fin 2 → Bool := fun x y z =>
      !((x.val == 0 && y.val == 0 && z.val == 0) || (x.val == 1 && y.val == 1 && z.val == 1))
    refine ⟨A, by unfold IsCorner3DFree; decide, by decide⟩

/-- Pure-kernel 512-mask 2D slice helpers for exact `c_3(ℤ/3ℤ) = 18`! -/
private def z3Pop (m : Nat) : Nat :=
  natSum (List.range 9) fun i => if (m >>> i) &&& 1 == 1 then 1 else 0

private def z3Forb (d : Nat) (m : Nat) : Nat :=
  (List.range 9).foldl (fun acc i =>
    let x := i / 3; let y := i % 3
    let i1 := 3 * ((x + d) % 3) + y
    let i2 := 3 * x + (y + d) % 3
    if ((m >>> i) &&& 1 == 1) && ((m >>> i1) &&& 1 == 1) && ((m >>> i2) &&& 1 == 1) then
      acc ||| (1 <<< i)
    else acc) 0

private def z3SliceOK (m : Nat) : Bool :=
  let p := z3Pop m
  if p ≤ 6 then true
  else if p == 7 then
    let f1 := z3Forb 1 m; let f2 := z3Forb 2 m
    let pf1 := z3Pop f1; let pf2 := z3Pop f2
    (3 ≤ pf1 && 3 ≤ pf2) &&
    (if pf1 == 3 && pf2 == 3 then
      let m1 := 511 ^^^ f1; let m2 := 511 ^^^ f2
      (m2 &&& z3Forb 1 m1 != 0) || (m1 &&& z3Forb 2 m2 != 0) ||
      (m &&& z3Forb 2 m1 != 0) || (m &&& z3Forb 1 m2 != 0)
     else true)
  else if p == 8 then (6 ≤ z3Pop (z3Forb 1 m)) && (6 ≤ z3Pop (z3Forb 2 m))
  else (z3Pop (z3Forb 1 m) == 9) && (z3Pop (z3Forb 2 m) == 9)

/-- Helper: 2D `16 × 32` grid checker over `[0, 512)` (max recursion depth = 32, 0 `native_decide`!). -/
private theorem all_lt_512_of_grid (P : Nat → Bool)
    (h : (List.range 16).all (fun hi => (List.range 32).all (fun lo => P (32 * hi + lo))) = true) :
    ∀ m < 512, P m = true := by
  intro m hm
  have hhi := List.all_eq_true.mp h (m / 32) (List.mem_range.mpr (by omega))
  have hlo := List.all_eq_true.mp hhi (m % 32) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod] at hlo

/-- Pure-kernel (`0 native_decide`) exhaustive check over all `512` 2D masks on `(ℤ/3ℤ)^2`! -/
private theorem z3SliceOK_all : ∀ m < 512, z3SliceOK m = true :=
  all_lt_512_of_grid z3SliceOK (by decide)

private def sliceMask3 (A : Fin 3 → Fin 3 → Fin 3 → Bool) (z : Fin 3) : Nat :=
  (List.range 9).foldl (fun acc i =>
    if h : i < 9 then
      if A ⟨i / 3, by omega⟩ ⟨i % 3, Nat.mod_lt i (by decide)⟩ z then acc ||| (1 <<< i) else acc
    else acc) 0

private theorem z3Mask_bit (A : Fin 3 → Fin 3 → Fin 3 → Bool) (z : Fin 3) (x y : Fin 3) :
    ((sliceMask3 A z >>> (3 * x.val + y.val)) &&& 1 == 1) = A x y z := by
  unfold sliceMask3
  have hgen : ∀ (k : Nat), k ≤ 9 → ∀ (i : Nat) (hi : i < 9),
      (((List.range k).foldl (fun acc j =>
          if h : j < 9 then
            if A ⟨j / 3, by omega⟩ ⟨j % 3, Nat.mod_lt j (by decide)⟩ z then acc ||| (1 <<< j) else acc
          else acc) 0 >>> i) &&& 1 == 1) =
        if i < k then A ⟨i / 3, by omega⟩ ⟨i % 3, Nat.mod_lt i (by decide)⟩ z else false := by
    intro k; induction k with
    | zero => intro _ i _; simp
    | succ s ih =>
      intro hs i hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let prev := (List.range s).foldl (fun acc j =>
          if h : j < 9 then
            if A ⟨j / 3, by omega⟩ ⟨j % 3, Nat.mod_lt j (by decide)⟩ z then acc ||| (1 <<< j) else acc
          else acc) 0
      have hprev := ih (by omega) i hi
      have hs9 : s < 9 := by omega
      simp only [hs9, ↓reduceDIte]
      by_cases his : i = s
      · subst his
        have hlt : ¬(i < i) := Nat.lt_irrefl i
        simp only [hlt, ↓reduceIte] at hprev
        have hprev0 : (prev >>> i) &&& 1 = 0 := by
          have : (prev >>> i) &&& 1 ≤ 1 := Nat.and_le_right
          cases h : ((prev >>> i) &&& 1 == 1)
          · have hne : (prev >>> i) &&& 1 ≠ 1 := by simp_all
            omega
          · rw [h] at hprev; cases hprev
        cases hA : A ⟨i / 3, by omega⟩ ⟨i % 3, Nat.mod_lt i (by decide)⟩ z
        · simp only [Bool.false_eq_true, ↓reduceIte, show i < i + 1 by omega]
          change (prev >>> i &&& 1 == 1) = false; simp [hprev0]
        · simp only [↓reduceIte, show i < i + 1 by omega]
          have hbit : ((prev ||| (1 <<< i)) >>> i) &&& 1 = 1 := by
            rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hprev0, Nat.zero_or]
            rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul, Nat.div_self (Nat.pow_pos (by decide))]; decide
          change ((prev ||| 1 <<< i) >>> i &&& 1 == 1) = true; rw [hbit]; rfl
      · have hne : i ≠ s := his
        have hiff : (i < s + 1) ↔ (i < s) := by omega
        cases hA : A ⟨s / 3, by omega⟩ ⟨s % 3, Nat.mod_lt s (by decide)⟩ z
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (prev >>> i &&& 1 == 1) = _; rw [hprev]; simp only [hiff]
        · simp only [↓reduceIte]
          have hbit0 : ((1 <<< s) >>> i) &&& 1 = 0 := by
            have : ∀ a b : Fin 9, a ≠ b → ((1 <<< a.val) >>> b.val) &&& 1 = 0 := by decide
            exact this ⟨s, hs9⟩ ⟨i, hi⟩ (fun h => hne (congrArg Fin.val h).symm)
          have hrew : ((prev ||| (1 <<< s)) >>> i) &&& 1 = (prev >>> i) &&& 1 := by
            rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hbit0, Nat.or_zero]
          change ((prev ||| 1 <<< s) >>> i &&& 1 == 1) = _; rw [hrew, hprev]; simp only [hiff]
  have hlt9 : 3 * x.val + y.val < 9 := by omega
  have h9 := hgen 9 (Nat.le_refl 9) (3 * x.val + y.val) hlt9
  simp only [hlt9, ↓reduceIte] at h9
  have hx_eq : (⟨(3 * x.val + y.val) / 3, by omega⟩ : Fin 3) = x := Fin.ext (by dsimp only; have := x.isLt; have := y.isLt; omega)
  have hy_eq : (⟨(3 * x.val + y.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = y := Fin.ext (by dsimp only; have := x.isLt; have := y.isLt; omega)
  rw [hx_eq, hy_eq] at h9; exact h9

private theorem z3Mask_lt_512 (A : Fin 3 → Fin 3 → Fin 3 → Bool) (z : Fin 3) : sliceMask3 A z < 512 := by
  unfold sliceMask3
  have hgen : ∀ k ≤ 9, (List.range k).foldl (fun acc j =>
      if h : j < 9 then
        if A ⟨j / 3, by omega⟩ ⟨j % 3, Nat.mod_lt j (by decide)⟩ z then acc ||| (1 <<< j) else acc
      else acc) 0 < 512 := by
    intro k; induction k with
    | zero => intro _; show 0 < 512; decide
    | succ s ih =>
      intro hs
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hp := ih (by omega)
      have hs9 : s < 9 := by omega
      simp only [hs9, ↓reduceDIte]
      cases A ⟨s / 3, by omega⟩ ⟨s % 3, Nat.mod_lt s (by decide)⟩ z
      · exact hp
      · simp only [↓reduceIte]
        have hsh : 1 <<< s < 512 := by
          have : ∀ j : Fin 9, 1 <<< j.val < 512 := by decide
          exact this ⟨s, hs9⟩
        exact Nat.or_lt_two_pow (n := 9) hp hsh
  exact hgen 9 (Nat.le_refl 9)

private theorem z3Pop_eq_sliceCard (A : Fin 3 → Fin 3 → Fin 3 → Bool) (z : Fin 3) :
    z3Pop (sliceMask3 A z) = natSum (finAll 3) (fun x => natSum (finAll 3) (fun y => if A x y z then 1 else 0)) := by
  have hr9 : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  have hf3 : finAll 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  have h0 : ((sliceMask3 A z >>> 0) &&& 1 == 1) = A ⟨0, by decide⟩ ⟨0, by decide⟩ z := z3Mask_bit A z ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 : ((sliceMask3 A z >>> 1) &&& 1 == 1) = A ⟨0, by decide⟩ ⟨1, by decide⟩ z := z3Mask_bit A z ⟨0, by decide⟩ ⟨1, by decide⟩
  have h2 : ((sliceMask3 A z >>> 2) &&& 1 == 1) = A ⟨0, by decide⟩ ⟨2, by decide⟩ z := z3Mask_bit A z ⟨0, by decide⟩ ⟨2, by decide⟩
  have h3 : ((sliceMask3 A z >>> 3) &&& 1 == 1) = A ⟨1, by decide⟩ ⟨0, by decide⟩ z := z3Mask_bit A z ⟨1, by decide⟩ ⟨0, by decide⟩
  have h4 : ((sliceMask3 A z >>> 4) &&& 1 == 1) = A ⟨1, by decide⟩ ⟨1, by decide⟩ z := z3Mask_bit A z ⟨1, by decide⟩ ⟨1, by decide⟩
  have h5 : ((sliceMask3 A z >>> 5) &&& 1 == 1) = A ⟨1, by decide⟩ ⟨2, by decide⟩ z := z3Mask_bit A z ⟨1, by decide⟩ ⟨2, by decide⟩
  have h6 : ((sliceMask3 A z >>> 6) &&& 1 == 1) = A ⟨2, by decide⟩ ⟨0, by decide⟩ z := z3Mask_bit A z ⟨2, by decide⟩ ⟨0, by decide⟩
  have h7 : ((sliceMask3 A z >>> 7) &&& 1 == 1) = A ⟨2, by decide⟩ ⟨1, by decide⟩ z := z3Mask_bit A z ⟨2, by decide⟩ ⟨1, by decide⟩
  have h8 : ((sliceMask3 A z >>> 8) &&& 1 == 1) = A ⟨2, by decide⟩ ⟨2, by decide⟩ z := z3Mask_bit A z ⟨2, by decide⟩ ⟨2, by decide⟩
  unfold z3Pop; rw [hr9, hf3]; simp only [natSum, h0, h1, h2, h3, h4, h5, h6, h7, h8]; omega

private theorem z3Forb_disjoint (A : Fin 3 → Fin 3 → Fin 3 → Bool)
    (hfree : IsCorner3DFree (groupZmod 3 (by decide)) A) (z : Fin 3) (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    let zd : Fin 3 := ⟨(z.val + d) % 3, Nat.mod_lt _ (by decide)⟩
    sliceMask3 A zd &&& z3Forb d (sliceMask3 A z) = 0 := by
  dsimp only
  let zd : Fin 3 := ⟨(z.val + d) % 3, Nat.mod_lt _ (by decide)⟩
  let m0 := sliceMask3 A z
  let m1 := sliceMask3 A zd
  have hm0 : m0 < 512 := z3Mask_lt_512 A z
  have hm1 : m1 < 512 := z3Mask_lt_512 A zd
  -- Prove bit-by-bit for `i < 9` that `m1` and `z3Forb d m0` share no 1-bit!
  have hforb_bit : ∀ m i : Nat, m < 512 → i < 9 →
      ((z3Forb d m >>> i) &&& 1 == 1) =
        (((m >>> i) &&& 1 == 1) &&
         ((m >>> (3 * ((i / 3 + d) % 3) + i % 3)) &&& 1 == 1) &&
         ((m >>> (3 * (i / 3) + (i % 3 + d) % 3)) &&& 1 == 1)) := by
    intro m i hm hi
    have hgen : ∀ k ≤ 9,
        (((List.range k).foldl (fun acc j =>
          let x := j / 3; let y := j % 3
          let i1 := 3 * ((x + d) % 3) + y; let i2 := 3 * x + (y + d) % 3
          if ((m >>> j) &&& 1 == 1) && ((m >>> i1) &&& 1 == 1) && ((m >>> i2) &&& 1 == 1) then acc ||| (1 <<< j) else acc) 0 >>> i) &&& 1 == 1) =
        if i < k then (((m >>> i) &&& 1 == 1) &&
          ((m >>> (3 * ((i / 3 + d) % 3) + i % 3)) &&& 1 == 1) &&
          ((m >>> (3 * (i / 3) + (i % 3 + d) % 3)) &&& 1 == 1)) else false := by
      intro k; induction k with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        let prev := (List.range s).foldl (fun acc j =>
          let x := j / 3; let y := j % 3
          let i1 := 3 * ((x + d) % 3) + y; let i2 := 3 * x + (y + d) % 3
          if ((m >>> j) &&& 1 == 1) && ((m >>> i1) &&& 1 == 1) && ((m >>> i2) &&& 1 == 1) then acc ||| (1 <<< j) else acc) 0
        have hprev := ih (by omega)
        by_cases his : i = s
        · subst his
          have hlt : ¬(i < i) := Nat.lt_irrefl i
          simp only [hlt, ↓reduceIte] at hprev
          have hprev0 : (prev >>> i) &&& 1 = 0 := by
            have : (prev >>> i) &&& 1 ≤ 1 := Nat.and_le_right
            cases h : ((prev >>> i) &&& 1 == 1)
            · have : (prev >>> i) &&& 1 ≠ 1 := by simp_all
              omega
            · rw [h] at hprev; cases hprev
          cases hcond : (((m >>> i) &&& 1 == 1) && ((m >>> (3 * ((i / 3 + d) % 3) + i % 3)) &&& 1 == 1) && ((m >>> (3 * (i / 3) + (i % 3 + d) % 3)) &&& 1 == 1))
          · simp only [Bool.false_eq_true, ↓reduceIte, show i < i + 1 by omega]
            change (prev >>> i &&& 1 == 1) = false; simp [hprev0]
          · simp only [↓reduceIte, show i < i + 1 by omega]
            have hbit : ((prev ||| (1 <<< i)) >>> i) &&& 1 = 1 := by
              rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hprev0, Nat.zero_or]
              rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul, Nat.div_self (Nat.pow_pos (by decide))]; decide
            change ((prev ||| 1 <<< i) >>> i &&& 1 == 1) = true; rw [hbit]; rfl
        · have hne : i ≠ s := his
          have hiff : (i < s + 1) ↔ (i < s) := by omega
          cases hcond : (((m >>> s) &&& 1 == 1) && ((m >>> (3 * ((s / 3 + d) % 3) + s % 3)) &&& 1 == 1) && ((m >>> (3 * (s / 3) + (s % 3 + d) % 3)) &&& 1 == 1))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            change (prev >>> i &&& 1 == 1) = _; rw [hprev]; simp only [hiff]
          · simp only [↓reduceIte]
            have hbit0 : ((1 <<< s) >>> i) &&& 1 = 0 := by
              have : ∀ a b : Fin 9, a ≠ b → ((1 <<< a.val) >>> b.val) &&& 1 = 0 := by decide
              exact this ⟨s, by omega⟩ ⟨i, hi⟩ (fun h => hne (congrArg Fin.val h).symm)
            have hrew : ((prev ||| (1 <<< s)) >>> i) &&& 1 = (prev >>> i) &&& 1 := by
              rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hbit0, Nat.or_zero]
            change ((prev ||| 1 <<< s) >>> i &&& 1 == 1) = _; rw [hrew, hprev]; simp only [hiff]
    have h9 := hgen 9 (Nat.le_refl 9)
    simp only [hi, ↓reduceIte] at h9; exact h9
  have hbit0 : ∀ i < 9, ((m1 &&& z3Forb d m0) >>> i) &&& 1 = 0 := by
    intro i hi
    have hdist : ((m1 &&& z3Forb d m0) >>> i) &&& 1 = ((m1 >>> i) &&& 1) &&& ((z3Forb d m0 >>> i) &&& 1) := by
      rw [Nat.shiftRight_and_distrib]
      have : ∀ u v : Nat, ((u &&& v) &&& 1) = ((u &&& 1) &&& (v &&& 1)) := fun u v => by
        symm; rw [Nat.and_assoc, Nat.and_comm 1 (v &&& 1), Nat.and_assoc, Nat.and_self, ← Nat.and_assoc]
      exact this (m1 >>> i) (z3Forb d m0 >>> i)
    rw [hdist]
    have hb1 : (m1 >>> i) &&& 1 ≤ 1 := Nat.and_le_right
    have hb2 : (z3Forb d m0 >>> i) &&& 1 ≤ 1 := Nat.and_le_right
    by_cases h1 : (m1 >>> i) &&& 1 == 1
    · by_cases h2 : (z3Forb d m0 >>> i) &&& 1 == 1
      · exfalso
        rw [hforb_bit m0 i hm0 hi] at h2
        let x : Fin 3 := ⟨i / 3, Nat.div_lt_of_lt_mul (by omega)⟩
        let y : Fin 3 := ⟨i % 3, Nat.mod_lt i (by decide)⟩
        let df : Fin 3 := ⟨d, by omega⟩
        have hxy : 3 * x.val + y.val = i := by dsimp only [x, y]; omega
        have hA_zd : A x y zd = true := by rw [← z3Mask_bit A zd x y, hxy]; exact h1
        have hA0 : A x y z = true := by
          rw [← z3Mask_bit A z x y, hxy]
          exact ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h2).1).1
        have hA1 : A ((groupZmod 3 (by decide)).mul x df) y z = true := by
          rw [← z3Mask_bit A z _ y]; dsimp only [groupZmod, x, y, df]
          exact ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h2).1).2
        have hA2 : A x ((groupZmod 3 (by decide)).mul y df) z = true := by
          rw [← z3Mask_bit A z x _]; dsimp only [groupZmod, x, y, df]
          exact ((Bool.and_eq_true ..).mp h2).2
        have hdf_ne : df ≠ (groupZmod 3 (by decide)).e := by intro heq; have := congrArg Fin.val heq; simp [df, groupZmod] at this; omega
        exact hfree x y z df hdf_ne ⟨hA0, hA1, hA2, hA_zd⟩
      · have h20 : (z3Forb d m0 >>> i) &&& 1 = 0 := by
          have : (z3Forb d m0 >>> i) &&& 1 ≠ 1 := fun heq => h2 (by simp [heq])
          omega
        rw [h20, Nat.and_zero]
    · have h10 : (m1 >>> i) &&& 1 = 0 := by
        have : (m1 >>> i) &&& 1 ≠ 1 := fun heq => h1 (by simp [heq])
        omega
      rw [h10, Nat.zero_and]
  have hlt : m1 &&& z3Forb d m0 < 512 := Nat.lt_of_le_of_lt Nat.and_le_left hm1
  have hzero_of_bits : ∀ v < 512, (∀ i < 9, (v >>> i) &&& 1 = 0) → v = 0 := by
    intro v hv hbits
    have htest := all_lt_512_of_grid (fun w => !((List.range 9).all (fun i => (w >>> i) &&& 1 == 0)) || (w == 0)) (by decide) v hv
    have h2 : (List.range 9).all (fun i => (v >>> i) &&& 1 == 0) = true :=
      List.all_eq_true.mpr (fun i hi => by simp [hbits i (List.mem_range.mp hi)])
    rw [h2] at htest; simpa using htest
  exact hzero_of_bits _ hlt hbit0

/-- **Exact Pure-Kernel `c_3(ℤ/3ℤ) = 18` (`exact_corners3d_z3`)**:
    ZERO `native_decide`, ZERO `2^27` search — proved via our 512-mask 2D slice certificate! -/
theorem exact_corners3d_z3 :
    (∀ A, IsCorner3DFree (groupZmod 3 (by decide)) A → card3D A ≤ 18) ∧
    (∃ A, IsCorner3DFree (groupZmod 3 (by decide)) A ∧ card3D A = 18) := by
  have hdisj_pop : ∀ a b : Nat, a < 512 → b < 512 → a &&& b = 0 →
      z3Pop a + z3Pop b ≤ 9 ∧ (z3Pop a + z3Pop b = 9 → a = 511 ^^^ b) := by
    intro a b ha hb hab
    have hbit_le : ∀ i ∈ List.range 9,
        (if (a >>> i) &&& 1 == 1 then 1 else 0) + (if (b >>> i) &&& 1 == 1 then 1 else 0) ≤ 1 := by
      intro i _
      have h0 : ((a &&& b) >>> i) &&& 1 = 0 := by rw [hab]; simp
      have h0' : ((a >>> i) &&& 1) &&& ((b >>> i) &&& 1) = 0 := by
        have hdist : ∀ u v : Nat, ((u &&& 1) &&& (v &&& 1)) = ((u &&& v) &&& 1) := by
          intro u v
          rw [Nat.and_assoc, Nat.and_comm 1 (v &&& 1), Nat.and_assoc, Nat.and_self, ← Nat.and_assoc]
        rw [hdist, ← Nat.shiftRight_and_distrib]; exact h0
      by_cases h1 : (a >>> i) &&& 1 = 1
      · by_cases h2 : (b >>> i) &&& 1 = 1
        · rw [h1, h2] at h0'; cases h0'
        · simp only [beq_iff_eq, h1, h2, ↓reduceIte]; omega
      · by_cases h2 : (b >>> i) &&& 1 = 1 <;> (simp only [beq_iff_eq, h1, h2, ↓reduceIte]; omega)
    have hsum_le : z3Pop a + z3Pop b ≤ 9 := by
      unfold z3Pop
      rw [← natSum_add]
      have h := natSum_le_natSum (List.range 9) hbit_le
      rw [natSum_const, List.length_range] at h; omega
    refine ⟨hsum_le, fun h9 => ?_⟩
    unfold z3Pop at h9; rw [← natSum_add] at h9
    have hall1 := natSum_eq_of_le_all (List.range 9) hbit_le (by rw [h9, natSum_const, List.length_range])
    -- Every bit `i < 9` of `a` equals bit `i` of `511 ^^^ b`, hence `a = 511 ^^^ b`!
    have hxor_lt : 511 ^^^ b < 512 := Nat.xor_lt_two_pow (n := 9) (by decide) hb
    have hbit_eq : ∀ i < 9, (a >>> i) &&& 1 = ((511 ^^^ b) >>> i) &&& 1 := by
      intro i hi
      have h1 := hall1 i (List.mem_range.mpr hi)
      have h511 : (511 >>> i) &&& 1 = 1 := by
        have : ∀ j : Fin 9, (511 >>> j.val) &&& 1 = 1 := by decide
        exact this ⟨i, hi⟩
      have hxb : ((511 ^^^ b) >>> i) &&& 1 = 1 ^^^ ((b >>> i) &&& 1) := by
        rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right, h511]
      rw [hxb]
      have ha1 : (a >>> i) &&& 1 ≤ 1 := Nat.and_le_right
      have hb1 : (b >>> i) &&& 1 ≤ 1 := Nat.and_le_right
      by_cases hA : (a >>> i) &&& 1 = 1
      · by_cases hB : (b >>> i) &&& 1 = 1
        · simp only [beq_iff_eq, hA, hB, ↓reduceIte] at h1; omega
        · have hB0 : (b >>> i) &&& 1 = 0 := by omega
          rw [hA, hB0]; rfl
      · have hA0 : (a >>> i) &&& 1 = 0 := by omega
        by_cases hB : (b >>> i) &&& 1 = 1
        · rw [hA0, hB]; rfl
        · simp only [beq_iff_eq, hA, hB, ↓reduceIte] at h1; omega
    have hEq_bits : ∀ k (x y : Nat), x < 2 ^ k → y < 2 ^ k →
        (∀ i < k, (x >>> i) &&& 1 = (y >>> i) &&& 1) → x = y := by
      intro k; induction k with
      | zero => intro x y hx hy _; omega
      | succ s ih =>
        intro x y hx hy hbits
        have h0 := hbits 0 (by omega)
        simp only [Nat.shiftRight_zero, Nat.and_one_is_mod] at h0
        have hdiv : x / 2 = y / 2 := ih (x / 2) (y / 2)
          (by rw [Nat.pow_succ] at hx; omega) (by rw [Nat.pow_succ] at hy; omega)
          (fun i hi => by
            have := hbits (i + 1) (by omega)
            simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.pow_succ] at this ⊢
            rwa [Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
        omega
    exact hEq_bits 9 a (511 ^^^ b) ha hxor_lt hbit_eq
  constructor
  · intro A hfree
    let m0 := sliceMask3 A ⟨0, by decide⟩
    let m1 := sliceMask3 A ⟨1, by decide⟩
    let m2 := sliceMask3 A ⟨2, by decide⟩
    have hcard : card3D A = z3Pop m0 + z3Pop m1 + z3Pop m2 := by
      have hswap : ∀ {α β : Type} (la : List α) (lb : List β) (g : α → β → Nat),
          natSum la (fun a => natSum lb (fun b => g a b)) = natSum lb (fun b => natSum la (fun a => g a b)) := by
        intro α β la lb g; induction la with
        | nil => induction lb with | nil => rfl | cons _ _ ihb => show 0 = 0 + _; rw [← ihb]; rfl
        | cons a as iha => simp only [natSum, iha, natSum_add]
      unfold card3D
      rw [natSum_congr (finAll 3) fun x _ => hswap (finAll 3) (finAll 3) (fun y z => if A x y z then 1 else 0),
          hswap (finAll 3) (finAll 3)]
      have h0 := z3Pop_eq_sliceCard A ⟨0, by decide⟩
      have h1 := z3Pop_eq_sliceCard A ⟨1, by decide⟩
      have h2 := z3Pop_eq_sliceCard A ⟨2, by decide⟩
      have houter : ∀ g : Fin 3 → Nat, natSum (finAll 3) g = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ := fun g => by
        rw [show finAll 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] by decide]; simp only [natSum]; omega
      rw [houter, ← h0, ← h1, ← h2]
    -- Helper: if ANY slice `z` has `z3Pop (sliceMask3 A z) ≥ 7`, then `card3D A ≤ 18`!
    have hbig : ∀ z : Fin 3, 7 ≤ z3Pop (sliceMask3 A z) → card3D A ≤ 18 := by
      intro z hz7
      let z1 : Fin 3 := ⟨(z.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      let z2 : Fin 3 := ⟨(z.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
      let a0 := sliceMask3 A z; let a1 := sliceMask3 A z1; let a2 := sliceMask3 A z2
      have hz_cases : z = ⟨0, by decide⟩ ∨ z = ⟨1, by decide⟩ ∨ z = ⟨2, by decide⟩ := by
        rcases z with ⟨zv, hzv⟩; match zv with
        | 0 => left; rfl
        | 1 => right; left; rfl
        | 2 => right; right; rfl
        | _ + 3 => omega
      have hsum_rot : card3D A = z3Pop a0 + z3Pop a1 + z3Pop a2 := by
        rw [hcard]; rcases hz_cases with rfl | rfl | rfl
        · rfl
        · change z3Pop m0 + z3Pop m1 + z3Pop m2 = z3Pop m1 + z3Pop m2 + z3Pop m0; omega
        · change z3Pop m0 + z3Pop m1 + z3Pop m2 = z3Pop m2 + z3Pop m0 + z3Pop m1; omega
      have ha0_lt : a0 < 512 := z3Mask_lt_512 A z
      have ha1_lt : a1 < 512 := z3Mask_lt_512 A z1
      have ha2_lt : a2 < 512 := z3Mask_lt_512 A z2
      have hok := z3SliceOK_all a0 ha0_lt
      have hd01 : a1 &&& z3Forb 1 a0 = 0 := z3Forb_disjoint A hfree z 1 (by decide) (by decide)
      have hd02 : a2 &&& z3Forb 2 a0 = 0 := z3Forb_disjoint A hfree z 2 (by decide) (by decide)
      have hf1_lt : z3Forb 1 a0 < 512 :=
        decide_eq_true_eq.mp (all_lt_512_of_grid (fun m => decide (z3Forb 1 m < 512)) (by decide) a0 ha0_lt)
      have hf2_lt : z3Forb 2 a0 < 512 :=
        decide_eq_true_eq.mp (all_lt_512_of_grid (fun m => decide (z3Forb 2 m < 512)) (by decide) a0 ha0_lt)
      have hp1 := hdisj_pop a1 (z3Forb 1 a0) ha1_lt hf1_lt hd01
      have hp2 := hdisj_pop a2 (z3Forb 2 a0) ha2_lt hf2_lt hd02
      have hpa0_le : z3Pop a0 ≤ 9 :=
        decide_eq_true_eq.mp (all_lt_512_of_grid (fun m => decide (z3Pop m ≤ 9)) (by decide) a0 ha0_lt)
      have ha0_ge7 : 7 ≤ z3Pop a0 := hz7
      rw [hsum_rot]; unfold z3SliceOK at hok
      have hnot6 : ¬(z3Pop a0 ≤ 6) := by omega
      simp only [hnot6, ↓reduceIte] at hok
      by_cases h7 : z3Pop a0 = 7
      · simp only [h7, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        by_cases h33 : z3Pop (z3Forb 1 a0) = 3 ∧ z3Pop (z3Forb 2 a0) = 3
        · by_cases h19 : z3Pop a1 = 6 ∧ z3Pop a2 = 6
          · exfalso
            have hm1_eq : a1 = 511 ^^^ z3Forb 1 a0 := hp1.2 (by omega)
            have hm2_eq : a2 = 511 ^^^ z3Forb 2 a0 := hp2.2 (by omega)
            have hd12 : a2 &&& z3Forb 1 a1 = 0 := by
              have h := z3Forb_disjoint A hfree z1 1 (by decide) (by decide)
              have hz12 : (⟨(z1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = z2 := Fin.ext (by dsimp only [z1, z2]; omega)
              rwa [hz12] at h
            have hd21 : a1 &&& z3Forb 2 a2 = 0 := by
              have h := z3Forb_disjoint A hfree z2 2 (by decide) (by decide)
              have hz21 : (⟨(z2.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = z1 := Fin.ext (by dsimp only [z1, z2]; omega)
              rwa [hz21] at h
            have hd10 : a0 &&& z3Forb 2 a1 = 0 := by
              have h := z3Forb_disjoint A hfree z1 2 (by decide) (by decide)
              have hz10 : (⟨(z1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = z := Fin.ext (by dsimp only [z1]; omega)
              rwa [hz10] at h
            have hd20 : a0 &&& z3Forb 1 a2 = 0 := by
              have h := z3Forb_disjoint A hfree z2 1 (by decide) (by decide)
              have hz20 : (⟨(z2.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = z := Fin.ext (by dsimp only [z2]; omega)
              rwa [hz20] at h
            have hok2 := hok.2
            simp only [h33.1, h33.2, beq_self_eq_true, ← hm1_eq, ← hm2_eq,
              hd12, hd21, hd10, hd20] at hok2
            cases hok2
          · omega
        · omega
      · by_cases h8 : z3Pop a0 = 8
        · rw [h8] at hok
          change (decide (6 ≤ z3Pop (z3Forb 1 a0)) && decide (6 ≤ z3Pop (z3Forb 2 a0))) = true at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          omega
        · have h9 : z3Pop a0 = 9 := by omega
          rw [h9] at hok
          change ((z3Pop (z3Forb 1 a0) == 9) && (z3Pop (z3Forb 2 a0) == 9)) = true at hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          omega
    by_cases h0 : 7 ≤ z3Pop m0
    · exact hbig ⟨0, by decide⟩ h0
    · by_cases h1 : 7 ≤ z3Pop m1
      · exact hbig ⟨1, by decide⟩ h1
      · by_cases h2 : 7 ≤ z3Pop m2
        · exact hbig ⟨2, by decide⟩ h2
        · omega
  · -- Explicit size-18 witness (`mask = 124411763` on `(ℤ/3ℤ)^3`)!
    let A : Fin 3 → Fin 3 → Fin 3 → Bool := fun x y z =>
      ((124411763 >>> (9 * x.val + 3 * y.val + z.val)) &&& 1) == 1
    refine ⟨A, by unfold IsCorner3DFree; decide, by decide⟩

/-- **CROWN THEOREM 5.3 (`R369c`, Order-4 Abelian 2D-Tie vs 3D-Split)**:
    1. **2D Tie at the Involution Ceiling `|G|^2 / 2 = 8`**:
       `c_2(ℤ/4ℤ) = 8 = c_2(𝔽_2^2)` (both upper bounds from `corners2d_le_half_sq_of_involution` + explicit size-8 witnesses!).
    2. **3D Strict Split (`42 ≤ c_3(ℤ/4ℤ) ≤ 47 < 48 = c_3(𝔽_2^2)`)**:
       - `𝔽_2^2` saturates the universal `3/4` ceiling (`c_3(𝔽_2^2) = 48`) via the explicit `𝔽_4`-hyperplane witness;
       - `ℤ/4ℤ` has a certified size-42 witness and is strictly forced `≤ 47 < 48` by our 5-Corner Parity Theorem! -/
theorem order4_2d_tie_vs_3d_split :
    -- 2D Tie: c_2(Z/4Z) = 8 = c_2(F_2^2)
    (∀ A, IsCorner2DFree (groupZmod 4 (by decide)) A → card2D A ≤ 8) ∧
    (∃ A, IsCorner2DFree (groupZmod 4 (by decide)) A ∧ card2D A = 8) ∧
    (∀ A, IsCorner2DFree groupF2Sq A → card2D A ≤ 8) ∧
    (∃ A, IsCorner2DFree groupF2Sq A ∧ card2D A = 8) ∧
    -- 3D Split: 42 ≤ c_3(Z/4Z) ≤ 47 < 48 = c_3(F_2^2)
    (∀ A, IsCorner3DFree groupF2Sq A → card3D A ≤ 48) ∧
    (∃ A, IsCorner3DFree groupF2Sq A ∧ card3D A = 48) ∧
    (∀ A, IsCorner3DFree (groupZmod 4 (by decide)) A → card3D A ≤ 47) ∧
    (∃ A, IsCorner3DFree (groupZmod 4 (by decide)) A ∧ card3D A = 42) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hf
    have h := corners2d_le_half_sq_of_involution (groupZmod 4 (by decide)) ⟨2, by decide⟩ (by decide) (by decide) A hf
    omega
  · -- Size-8 2D corner-free set on `ℤ/4ℤ`: `{(x, y) : (x + 2*y) % 4 ∈ {0, 1}}`!
    let A : Fin 4 → Fin 4 → Bool := fun x y => let s := (x.val + 2 * y.val) % 4; (s == 0) || (s == 1)
    refine ⟨A, by unfold IsCorner2DFree; decide, by decide⟩
  · intro A hf
    have h := corners2d_le_half_sq_of_involution groupF2Sq ⟨1, by decide⟩ (by decide) (by decide) A hf
    omega
  · -- Size-8 2D corner-free set on `𝔽_2^2`: `{(x, y) : (x ⊕ ω*y) ∈ {0, 1}}`!
    let A : Fin 4 → Fin 4 → Bool := fun x y =>
      let oy := if y.val == 0 then 0 else if y.val == 1 then 2 else if y.val == 2 then 3 else 1
      let s := x.val ^^^ oy
      (s == 0) || (s == 1)
    refine ⟨A, by unfold IsCorner2DFree; decide, by decide⟩
  · intro A hf
    have h := corners3d_universal_three_quarters_bound groupF2Sq ⟨1, by decide⟩ (by decide) A hf
    omega
  · -- Exact size-48 `𝔽_4`-hyperplane witness on `(𝔽_2^2)^3` (`mask = 13751697200355470205`)!
    let A : Fin 4 → Fin 4 → Fin 4 → Bool := fun x y z =>
      ((13751697200355470205 >>> (16 * x.val + 4 * y.val + z.val)) &&& 1) == 1
    refine ⟨A, by unfold IsCorner3DFree; decide, by decide⟩
  · -- `c_3(ℤ/4ℤ) ≤ 47` directly from our 5-Corner Parity Theorem (`g = 1`, `g² = 2 ≠ 0`)!
    intro A hf
    have h := corners3d_five_corner_parity_obstruction (groupZmod 4 (by decide)) ⟨1, by decide⟩ (by decide) (by decide) A hf
    omega
  · -- Certified size-42 3D corner-free witness on `(ℤ/4ℤ)^3` (`mask = 6822238472248224725`)!
    let A : Fin 4 → Fin 4 → Fin 4 → Bool := fun x y z =>
      ((6822238472248224725 >>> (16 * x.val + 4 * y.val + z.val)) &&& 1) == 1
    refine ⟨A, by unfold IsCorner3DFree; decide, by decide⟩

/-- **Universal Order-3 Subgroup Corollary (`corners3d_two_thirds_of_z3_subgroup`)**:
    For EVERY finite group `G` containing a `ℤ/3ℤ` subgroup (index `q`), EVERY 3D-corner-free
    `A ⊆ G^3` satisfies `card3D A ≤ 18 * q^3` (i.e. density `≤ 2/3`, beating `3/4`)! -/
theorem corners3d_two_thirds_of_z3_subgroup {m : Nat} (G : FinGroup m)
    (ι : Fin 3 → Fin m)
    (hι_mul : ∀ u v, ι ((groupZmod 3 (by decide)).mul u v) = G.mul (ι u) (ι v))
    (hι_inj : ∀ u v, ι u = ι v → u = v)
    (T : List (Fin m)) (hcover : ∀ x : Fin m, ∃ t ∈ T, ∃ u : Fin 3, x = G.mul t (ι u))
    (A : Fin m → Fin m → Fin m → Bool) (hfree : IsCorner3DFree G A) :
    card3D A ≤ T.length * T.length * T.length * 18 :=
  corners3d_subgroup_coset_bound G (groupZmod 3 (by decide)) ι hι_mul hι_inj T hcover
    exact_corners3d_z3.1 A hfree

/-- **Universal Order-4 Subgroup Corollary (`corners3d_47_64_of_z4_subgroup`)**:
    For EVERY finite group `G` containing a `ℤ/4ℤ` subgroup (index `q`), EVERY 3D-corner-free
    `A ⊆ G^3` satisfies `card3D A ≤ 47 * q^3` (i.e. density `≤ 47/64 < 3/4`)! -/
theorem corners3d_47_64_of_z4_subgroup {m : Nat} (G : FinGroup m)
    (ι : Fin 4 → Fin m)
    (hι_mul : ∀ u v, ι ((groupZmod 4 (by decide)).mul u v) = G.mul (ι u) (ι v))
    (hι_inj : ∀ u v, ι u = ι v → u = v)
    (T : List (Fin m)) (hcover : ∀ x : Fin m, ∃ t ∈ T, ∃ u : Fin 4, x = G.mul t (ι u))
    (A : Fin m → Fin m → Fin m → Bool) (hfree : IsCorner3DFree G A) :
    card3D A ≤ T.length * T.length * T.length * 47 :=
  corners3d_subgroup_coset_bound G (groupZmod 4 (by decide)) ι hι_mul hι_inj T hcover
    order4_2d_tie_vs_3d_split.2.2.2.2.2.2.1 A hfree

end Wave8Apex.All1Mod4ShannonAnd3DCorners
