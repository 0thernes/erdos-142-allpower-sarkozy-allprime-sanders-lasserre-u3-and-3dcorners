import Wave8Apex.AllPowerSarkozyZ

/-!
# Wave-8 Apex — Pillar 1C (`R365`): Regimes 2 & 3 & Unified All-Degree `k ≥ 2` Weyl Minor-Arc Engine

Completes the 3-regime zero-`log M` circle-method minor-arc theorem for all degrees `k ≥ 2`:
- **Regime 1** (`M < q^4`): proved in `AllPowerSarkozyZ.weyl_regime1_large_q`.
- **Regime 2** (`q^4 ≤ M` and `|q * r - a * P| * M^k > q * S^k * P`): residue-class Weyl differencing
  with coordinate threshold `U / S` (ZERO `log M`, ZERO `divisorCount`).
- **Regime 3** (`Q < q`, `q^4 ≤ M`, `|q * r - a * P| * M^k ≤ q * S^k * P`): direct `R : RatRootOfUnity P E`
  block Weyl differencing via `countPosDiv_bound` & `telescoping_inv_sq_sum_le`.
- **Unified Minor-Arc Theorem (`weyl_all_k_minor_arc_bound`)**: every frequency `r < P` outside the
  true major arcs (`1 ≤ q ≤ Q`, `|q * r - a * P| * M^k ≤ q * S^k * P`) satisfies the sharp
  `K`-parameterized decay `(64 * K^2) * |K_pow r|^2 ≤ M^2`.
-/

namespace Wave8Apex.AllPowerWeylArcs

open Wave8Apex
open Wave8Apex.RationalFourier
open Wave8Apex.RationalDFT
open Wave8Apex.WeylDifferencing
open Wave8Apex.AllPowerSarkozyZ

/-! ### Section 1: Exact `gSum` Range-Partition & Block/Residue-Class Splits -/

theorem gSum_range_add (A B : Nat) (F : Nat → GaussRat) :
    gSum (List.range (A + B)) F ≈g
      gSum (List.range A) F + gSum (List.range B) (fun i => F (A + i)) := by
  induction B with
  | zero =>
    simp only [Nat.add_zero, List.range_zero, gSum]
    exact GaussRat.eqv_symm (GaussRat.add_zero_eqv _)
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ (n := k)]
    have h1 := gSum_append (List.range (A + k)) [A + k] F
    have h2 := gSum_append (List.range k) [k] (fun i => F (A + i))
    simp only [gSum] at h1 h2
    exact GaussRat.eqv_trans h1
      (GaussRat.eqv_trans (GaussRat.eqv_add_congr ih (GaussRat.eqv_refl _))
        (GaussRat.eqv_trans (GaussRat.add_assoc_eqv _ _ _)
          (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.eqv_symm h2))))

theorem gSum_swap {α β : Type} (la : List α) (lb : List β) (F : α → β → GaussRat) :
    gSum la (fun a => gSum lb (fun b => F a b)) ≈g
      gSum lb (fun b => gSum la (fun a => F a b)) := by
  induction la with
  | nil =>
    simp only [gSum]
    induction lb with
    | nil => exact GaussRat.eqv_refl _
    | cons b bs ihb =>
      simp only [gSum]
      exact GaussRat.eqv_trans ihb (GaussRat.eqv_symm (GaussRat.zero_add_eqv _))
  | cons a as iha =>
    simp only [gSum]
    exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) iha)
      (GaussRat.eqv_symm (gSum_add lb (fun b => F a b) (fun b => gSum as (fun a' => F a' b))))

theorem gSum_range_mul_blocks (q U : Nat) (F : Nat → GaussRat) :
    gSum (List.range (q * U)) F ≈g
      gSum (List.range U) (fun u => gSum (List.range q) (fun j => F (q * u + j))) := by
  induction U with
  | zero => simp only [Nat.mul_zero, List.range_zero, gSum]; exact GaussRat.eqv_refl _
  | succ m ih =>
    rw [Nat.mul_succ, List.range_succ (n := m)]
    have h1 := gSum_range_add (q * m) q F
    have h2 := gSum_append (List.range m) [m] (fun u => gSum (List.range q) (fun j => F (q * u + j)))
    simp only [gSum] at h2
    exact GaussRat.eqv_trans h1
      (GaussRat.eqv_trans (GaussRat.eqv_add_congr ih (GaussRat.eqv_symm (GaussRat.add_zero_eqv _)))
        (GaussRat.eqv_symm h2))

theorem weylSum_split_blocks_q {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one)
    {P M q : Nat} (hq : 1 ≤ q) (f : Nat → Nat) :
    let U := M / q
    (weylSum ω P M f).normSq ≤
      QRat.ofNat (2 * U) * rSum (List.range U) (fun u => (weylSum ω P q (fun j => f (q * u + j))).normSq) +
      QRat.ofNat (2 * q * q) := by
  intro U
  have hdiv : q * U + M % q = M := Nat.div_add_mod M q
  have hrem_lt : M % q < q := Nat.mod_lt M (by omega)
  have hsp := gSum_range_add (q * U) (M % q) (fun d => χ ω P (f d))
  rw [hdiv] at hsp
  have hblk := gSum_range_mul_blocks q U (fun d => χ ω P (f d))
  let Smain := gSum (List.range U) (fun u => weylSum ω P q (fun j => f (q * u + j)))
  let Stail := gSum (List.range (M % q)) (fun i => χ ω P (f (q * U + i)))
  have htot : weylSum ω P M f ≈g Smain + Stail :=
    GaussRat.eqv_trans hsp (GaussRat.eqv_add_congr hblk (GaussRat.eqv_refl _))
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr htot) (normSq_add_le_two Smain Stail)
  have hmain_cs := normSq_gSum_le_rSum (List.range U) (fun u => weylSum ω P q (fun j => f (q * u + j)))
  rw [List.length_range] at hmain_cs
  have htail_bd : Stail.normSq ≤ QRat.ofNat (q * q) := by
    have h1 := weylSum_normSq_le_sq hunit P (M % q) (fun i => f (q * U + i))
    have h2 : QRat.ofNat (M % q * (M % q)) ≤ QRat.ofNat (q * q) := by
      change ((M % q * (M % q) : Nat) : Int) * 1 ≤ ((q * q : Nat) : Int) * 1
      have := Nat.mul_le_mul (Nat.le_of_lt hrem_lt) (Nat.le_of_lt hrem_lt); omega
    exact QRat.le_trans h1 h2
  have hcomb := QRat.le_trans htri (QRat.add_le_add
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hmain_cs)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) htail_bd))
  have hre1 : QRat.ofInt 2 * (QRat.ofNat U * rSum (List.range U) (fun u => (weylSum ω P q (fun j => f (q * u + j))).normSq)) ≈q
      QRat.ofNat (2 * U) * rSum (List.range U) (fun u => (weylSum ω P q (fun j => f (q * u + j))).normSq) := by
    let T := rSum (List.range U) (fun u => (weylSum ω P q (fun j => f (q * u + j))).normSq)
    unfold QRat.eqv QRat.ofNat QRat.ofInt
    change (2 * ((U : Int) * T.num)) * ((1 * T.den : Nat) : Int) =
      (((2 * U : Nat) : Int) * T.num) * ((1 * (1 * T.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hre2 : QRat.ofInt 2 * QRat.ofNat (q * q) ≈q QRat.ofNat (2 * q * q) := by
    unfold QRat.eqv QRat.ofNat QRat.ofInt
    change (2 * ((q * q : Nat) : Int)) * 1 = ((2 * q * q : Nat) : Int) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right hcomb (QRat.eqv_add_congr hre1 hre2)

theorem weylSum_split_mod_q {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one)
    {P M q : Nat} (hq : 1 ≤ q) (f : Nat → Nat) :
    let U := M / q
    (weylSum ω P M f).normSq ≤
      QRat.ofNat (2 * q) * rSum (List.range q) (fun j => (weylSum ω P U (fun u => f (q * u + j))).normSq) +
      QRat.ofNat (2 * q * q) := by
  intro U
  have hdiv : q * U + M % q = M := Nat.div_add_mod M q
  have hrem_lt : M % q < q := Nat.mod_lt M (by omega)
  have hsp := gSum_range_add (q * U) (M % q) (fun d => χ ω P (f d))
  rw [hdiv] at hsp
  have hblk := GaussRat.eqv_trans (gSum_range_mul_blocks q U (fun d => χ ω P (f d)))
    (gSum_swap (List.range U) (List.range q) (fun u j => χ ω P (f (q * u + j))))
  let Smain := gSum (List.range q) (fun j => weylSum ω P U (fun u => f (q * u + j)))
  let Stail := gSum (List.range (M % q)) (fun i => χ ω P (f (q * U + i)))
  have htot : weylSum ω P M f ≈g Smain + Stail :=
    GaussRat.eqv_trans hsp (GaussRat.eqv_add_congr hblk (GaussRat.eqv_refl _))
  have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr htot) (normSq_add_le_two Smain Stail)
  have hmain_cs := normSq_gSum_le_rSum (List.range q) (fun j => weylSum ω P U (fun u => f (q * u + j)))
  rw [List.length_range] at hmain_cs
  have htail_bd : Stail.normSq ≤ QRat.ofNat (q * q) := by
    have h1 := weylSum_normSq_le_sq hunit P (M % q) (fun i => f (q * U + i))
    have h2 : QRat.ofNat (M % q * (M % q)) ≤ QRat.ofNat (q * q) := by
      change ((M % q * (M % q) : Nat) : Int) * 1 ≤ ((q * q : Nat) : Int) * 1
      have := Nat.mul_le_mul (Nat.le_of_lt hrem_lt) (Nat.le_of_lt hrem_lt); omega
    exact QRat.le_trans h1 h2
  have hcomb := QRat.le_trans htri (QRat.add_le_add
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hmain_cs)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) htail_bd))
  have hre1 : QRat.ofInt 2 * (QRat.ofNat q * rSum (List.range q) (fun j => (weylSum ω P U (fun u => f (q * u + j))).normSq)) ≈q
      QRat.ofNat (2 * q) * rSum (List.range q) (fun j => (weylSum ω P U (fun u => f (q * u + j))).normSq) := by
    let T := rSum (List.range q) (fun j => (weylSum ω P U (fun u => f (q * u + j))).normSq)
    unfold QRat.eqv QRat.ofNat QRat.ofInt
    change (2 * ((q : Int) * T.num)) * ((1 * T.den : Nat) : Int) =
      (((2 * q : Nat) : Int) * T.num) * ((1 * (1 * T.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hre2 : QRat.ofInt 2 * QRat.ofNat (q * q) ≈q QRat.ofNat (2 * q * q) := by
    unfold QRat.eqv QRat.ofNat QRat.ofInt
    change (2 * ((q * q : Nat) : Int)) * 1 = ((2 * q * q : Nat) : Int) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_right hcomb (QRat.eqv_add_congr hre1 hre2)

/-! ### Section 2: Regime 2 (`q^4 ≤ M` and `|q * r - a * P| * M^k > q * S^k * P`) — Zero `log M`! -/

/-- Trivial upper bound `weylDiffSum ω P m L f ≤ U^(m + 2)` whenever `L ≤ U`. -/
theorem weylDiffSum_triv_le {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) (P U : Nat) :
    ∀ m L (f : Nat → Nat), L ≤ U →
      weylDiffSum ω P m L f ≤ QRat.ofNat (U ^ (m + 2)) := by
  intro m; induction m with
  | zero =>
    intro L f hLU
    unfold weylDiffSum
    have h1 := weylSum_normSq_le_sq hunit P L f
    have h2 : QRat.ofNat (L * L) ≤ QRat.ofNat (U ^ 2) := by
      change ((L * L : Nat) : Int) * 1 ≤ ((U ^ 2 : Nat) : Int) * 1
      have hsq : U ^ 2 = U * U := by rw [Nat.pow_succ, Nat.pow_one]
      rw [hsq]; have := Nat.mul_le_mul hLU hLU; omega
    exact QRat.le_trans h1 h2
  | succ r ih =>
    intro L f hLU
    unfold weylDiffSum
    have h1 := rSum_le_of_le_const (List.range (L - 1))
      (fun h _ => ih (L - (h + 1)) (fwdDiff f (h + 1)) (by omega))
    rw [List.length_range] at h1
    refine QRat.le_trans h1 ?_
    unfold QRat.ofNat
    change (((L - 1 : Nat) : Int) * ((U ^ (r + 2) : Nat) : Int)) * 1 ≤
      ((U ^ (r + 3) : Nat) : Int) * ((1 * 1 : Nat) : Int)
    have hnat : (L - 1) * U ^ (r + 2) ≤ U ^ (r + 3) := by
      calc (L - 1) * U ^ (r + 2) ≤ U * U ^ (r + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ (r + 2) * U := Nat.mul_comm _ _
        _ = U ^ (r + 3) := (Nat.pow_succ U (r + 2)).symm
    have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul, Int.natCast_one] at hi ⊢; grind

/-- **15-Line Coordinate-Threshold Lemma for Regime 2**:
    Splits `weylDiffSum` into tuples having some coordinate `h_i ≤ L0` vs ALL coordinates `> L0`! -/
theorem weylDiffSum_threshold_bound {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one)
    (P U L0 : Nat) (B_good : QRat) (hB : QRat.zero ≤ B_good) :
    ∀ m L (f : Nat → Nat), L ≤ U →
      (∀ hs : List Nat, hs.length = m → (∀ h ∈ hs, L0 < h ∧ h < U) →
        ∀ L', L' ≤ L → (weylSum ω P L' (fwdDiffList f hs)).normSq ≤ B_good) →
      weylDiffSum ω P m L f ≤
        QRat.ofNat (m * L0 * U ^ (m + 1)) + QRat.ofNat (U ^ m) * B_good := by
  intro m; induction m with
  | zero =>
    intro L f _ hgood
    simp only [Nat.zero_mul, Nat.pow_zero, weylDiffSum]
    have h1 := hgood [] rfl (fun _ hm => nomatch hm) L (Nat.le_refl L)
    have h2 : QRat.ofNat 0 + QRat.ofNat 1 * B_good ≈q B_good :=
      QRat.eqv_trans (QRat.zero_add_eqv _) (QRat.one_mul_eqv _)
    exact QRat.le_of_eqv_right h1 (QRat.eqv_symm h2)
  | succ r ih =>
    intro L f hLU hgood
    unfold weylDiffSum
    -- Pointwise split each h ∈ List.range (L - 1) into (h + 1 ≤ L0) vs (L0 < h + 1)!
    have hpt : ∀ h ∈ List.range (L - 1),
        weylDiffSum ω P r (L - (h + 1)) (fwdDiff f (h + 1)) ≤
        (if h < L0 then QRat.ofNat (U ^ (r + 2)) else QRat.zero) +
        (QRat.ofNat (r * L0 * U ^ (r + 1)) + QRat.ofNat (U ^ r) * B_good) := by
      intro h hh; rw [List.mem_range] at hh
      have hR_nn : QRat.zero ≤ QRat.ofNat (r * L0 * U ^ (r + 1)) + QRat.ofNat (U ^ r) * B_good := by
        have h0 : QRat.zero ≈q QRat.ofNat (U ^ r) * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((U ^ r : Nat) : Int) * 0) * 1; grind
        have h2 := QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (U ^ r)) hB)
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (qrat_ofNat_nonneg _) h2)
      by_cases hlt : h < L0
      · simp only [hlt, ↓reduceIte]
        have htriv := weylDiffSum_triv_le hunit P U r (L - (h + 1)) (fwdDiff f (h + 1)) (by omega)
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add htriv hR_nn)
      · simp only [hlt, ↓reduceIte]
        have hrec := ih (L - (h + 1)) (fwdDiff f (h + 1)) (by omega) (by
          intro hs hlen hmem L' hL'
          exact hgood ((h + 1) :: hs) (by simp [hlen]) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hr
            · exact ⟨by omega, by omega⟩
            · exact hmem x hr) L' (by omega))
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
          (QRat.add_le_add (QRat.le_refl QRat.zero) hrec)
    have hsum1 := rSum_le_rSum (List.range (L - 1)) hpt
    have hadd := rSum_add (List.range (L - 1))
      (fun h => if h < L0 then QRat.ofNat (U ^ (r + 2)) else QRat.zero)
      (fun _ => QRat.ofNat (r * L0 * U ^ (r + 1)) + QRat.ofNat (U ^ r) * B_good)
    have hconst := rSum_const (List.range (L - 1)) (QRat.ofNat (r * L0 * U ^ (r + 1)) + QRat.ofNat (U ^ r) * B_good)
    rw [List.length_range] at hconst
    -- Count h ∈ List.range (L - 1) with h < L0 is at most L0!
    have hbad_le : rSum (List.range (L - 1)) (fun h => if h < L0 then QRat.ofNat (U ^ (r + 2)) else QRat.zero) ≤
        QRat.ofNat (L0 * U ^ (r + 2)) := by
      have hgen : ∀ N, rSum (List.range N) (fun h => if h < L0 then QRat.ofNat (U ^ (r + 2)) else QRat.zero) ≤
          QRat.ofNat (min N L0 * U ^ (r + 2)) := by
        intro N; induction N with
        | zero => simp [rSum]; exact QRat.le_refl _
        | succ m ihm =>
          rw [List.range_succ]
          have ha := rSum_append (List.range m) [m] (fun h => if h < L0 then QRat.ofNat (U ^ (r + 2)) else QRat.zero)
          simp only [rSum] at ha
          by_cases hm : m < L0
          · simp only [hm, ↓reduceIte] at ha
            have h1 := QRat.le_of_eqv_left ha
              (QRat.add_le_add ihm (QRat.le_of_eqv (QRat.add_zero_eqv _)))
            refine QRat.le_trans h1 ?_
            unfold QRat.ofNat
            change (((min m L0 * U ^ (r + 2) : Nat) : Int) * 1 + ((U ^ (r + 2) : Nat) : Int) * 1) * 1 ≤
              ((min (m + 1) L0 * U ^ (r + 2) : Nat) : Int) * ((1 * 1 : Nat) : Int)
            have hmin : min (m + 1) L0 = min m L0 + 1 := by omega
            rw [hmin, Nat.add_mul, Nat.one_mul]
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind
          · simp only [hm, ↓reduceIte] at ha
            have hmin : min (m + 1) L0 = min m L0 := by omega
            rw [hmin]
            exact QRat.le_of_eqv_left (QRat.eqv_trans ha
              (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _)) (QRat.add_zero_eqv _))) ihm
      refine QRat.le_trans (hgen (L - 1)) ?_
      change ((min (L - 1) L0 * U ^ (r + 2) : Nat) : Int) * 1 ≤ ((L0 * U ^ (r + 2) : Nat) : Int) * 1
      have := Int.ofNat_le.mpr (Nat.mul_le_mul_right (U ^ (r + 2)) (Nat.min_le_right (L - 1) L0)); omega
    -- Bound second term: (L - 1) * (r * L0 * U^(r+1) + U^r * B_good) ≤ r * L0 * U^(r+2) + U^(r+1) * B_good!
    have hR_nn : QRat.zero ≤ QRat.ofNat (r * L0 * U ^ (r + 1)) + QRat.ofNat (U ^ r) * B_good := by
      have h0 : QRat.zero ≈q QRat.ofNat (U ^ r) * QRat.zero := by
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((U ^ r : Nat) : Int) * 0) * 1; grind
      have h2 := QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (U ^ r)) hB)
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (qrat_ofNat_nonneg _) h2)
    have hLm1_U : QRat.ofNat (L - 1) ≤ QRat.ofNat U := by
      change ((L - 1 : Nat) : Int) * 1 ≤ (U : Int) * 1; omega
    have hgood_le : QRat.ofNat (L - 1) * (QRat.ofNat (r * L0 * U ^ (r + 1)) + QRat.ofNat (U ^ r) * B_good) ≤
        QRat.ofNat (r * L0 * U ^ (r + 2)) + QRat.ofNat (U ^ (r + 1)) * B_good := by
      have h1 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hR_nn hLm1_U) (QRat.mul_comm_eqv _ _))
      have hdist := QRat.mul_add_eqv (QRat.ofNat U) (QRat.ofNat (r * L0 * U ^ (r + 1))) (QRat.ofNat (U ^ r) * B_good)
      have ha : QRat.ofNat U * QRat.ofNat (r * L0 * U ^ (r + 1)) ≈q QRat.ofNat (r * L0 * U ^ (r + 2)) := by
        have hpow : U * (r * L0 * U ^ (r + 1)) = r * L0 * U ^ (r + 2) := by
          rw [Nat.pow_succ U (r + 1)]; grind
        unfold QRat.eqv QRat.ofNat
        change ((U : Int) * ((r * L0 * U ^ (r + 1) : Nat) : Int)) * 1 =
          ((r * L0 * U ^ (r + 2) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        have hi := congrArg (fun x : Nat => (x : Int)) hpow
        simp only [Int.natCast_mul, Int.natCast_one] at hi ⊢; grind
      have hb : QRat.ofNat U * (QRat.ofNat (U ^ r) * B_good) ≈q QRat.ofNat (U ^ (r + 1)) * B_good := by
        have hpow : U * U ^ r = U ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        unfold QRat.eqv QRat.ofNat
        change ((U : Int) * (((U ^ r : Nat) : Int) * B_good.num)) * ((1 * B_good.den : Nat) : Int) =
          (((U ^ (r + 1) : Nat) : Int) * B_good.num) * ((1 * (1 * B_good.den) : Nat) : Int)
        have hi := congrArg (fun x : Nat => (x : Int)) hpow
        simp only [Int.natCast_mul, Int.natCast_one] at hi ⊢; grind
      exact QRat.le_of_eqv_right h1 (QRat.eqv_trans hdist (QRat.eqv_add_congr ha hb))
    have hcomb := QRat.le_trans (QRat.le_of_eqv_right hsum1 (QRat.eqv_trans hadd (QRat.eqv_add_congr (QRat.eqv_refl _) hconst)))
      (QRat.add_le_add hbad_le hgood_le)
    have hfin : QRat.ofNat (L0 * U ^ (r + 2)) + (QRat.ofNat (r * L0 * U ^ (r + 2)) + QRat.ofNat (U ^ (r + 1)) * B_good) ≈q
        QRat.ofNat ((r + 1) * L0 * U ^ (r + 2)) + QRat.ofNat (U ^ (r + 1)) * B_good := by
      have ha : QRat.ofNat (L0 * U ^ (r + 2)) + QRat.ofNat (r * L0 * U ^ (r + 2)) ≈q QRat.ofNat ((r + 1) * L0 * U ^ (r + 2)) := by
        unfold QRat.eqv QRat.ofNat
        change (((L0 * U ^ (r + 2) : Nat) : Int) * 1 + ((r * L0 * U ^ (r + 2) : Nat) : Int) * 1) * 1 =
          (((r + 1) * L0 * U ^ (r + 2) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      exact QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc_eqv _ _ _)) (QRat.eqv_add_congr ha (QRat.eqv_refl _))
    exact QRat.le_of_eqv_right hcomb hfin

/-- Constant for Regime 2: `weylC2 k := 2^(2^k) * weylConst (k - 1) * (k + 1 + 2048 * 4^k)`. -/
def weylC2 (k : Nat) : Nat :=
  2 ^ (2 ^ k) * weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k)

theorem weylC2_pos (k : Nat) : 1 ≤ weylC2 k :=
  Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) (weylConst_pos (k - 1))) (by omega)

/-- **REGIME 2 (`q^4 ≤ M` and `|q * r - a * P| * M^k > q * S^k * P`):**
    Pure `1 / S` decay with ZERO `log M`, ZERO `divisorCount`!
    `qPow (weylSum R.ω P M (fun d => r * d^k)).normSq (2^(k-1)) ≤ weylC2 k * M^(2^k) / S`! -/
theorem weyl_regime2_off_major {k P E M r q a S : Nat} (hk : 2 ≤ k) (hP : 128 ≤ P) (hE : P * P ≤ E)
    (R : RatRootOfUnity P E) (hM : 16 ≤ M) (hMP : 2 * M ≤ P)
    (hq1 : 1 ≤ q) (hq4 : q ^ 4 ≤ M) (hS1 : 1 ≤ S) (hSU : S ≤ M / q)
    (hΔ_hi : (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * (4 * fact k * M ^ (k - 1)) ≤ P)
    (hΔ_lo : q * S ^ k * P < (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * M ^ k) :
    qPow (weylSum R.ω P M (fun d => r * d ^ k)).normSq (2 ^ (k - 1)) ≤
      QRat.mkPos ((weylC2 k * M ^ (2 ^ k) : Nat) : Int) S (by omega) := by
  let U := M / q
  let Δ := if a * P ≤ q * r then q * r - a * P else a * P - q * r
  have hq_le_M : q ≤ M := by
    calc q = q ^ 1 := (Nat.pow_one q).symm
      _ ≤ q ^ 4 := Nat.pow_le_pow_right hq1 (by omega)
      _ ≤ M := hq4
  have h2q_le_M : 2 * q ≤ M := by
    by_cases hq1' : q = 1
    · omega
    · have hq2 : 2 ≤ q := by omega
      have h8 : 8 ≤ q ^ 3 := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ q ^ 3 := Nat.pow_le_pow_left hq2 3
      calc 2 * q ≤ 8 * q := Nat.mul_le_mul_right q (by omega)
        _ ≤ q ^ 3 * q := Nat.mul_le_mul_right q h8
        _ = q ^ 4 := (Nat.pow_succ q 3).symm
        _ ≤ M := hq4
  have hqU_le_M : q * U ≤ M := Nat.mul_div_le M q
  have hM_le_2qU : M ≤ 2 * (q * U) := by
    have hdiv := Nat.div_add_mod M q
    have hmod := Nat.mod_lt M (by omega : 0 < q)
    dsimp only [U]; omega
  have hU_pos : 1 ≤ U := by dsimp only [U]; omega
  have hU_le_M : U ≤ M := Nat.div_le_self M q
  have hE_4U2 : 4 * U * U ≤ E := by
    have h1 : 4 * U * U ≤ 4 * M * M := by
      have := Nat.mul_le_mul hU_le_M hU_le_M; grind
    have h2 : 4 * M * M ≤ P * P := by have := Nat.mul_le_mul hMP hMP; grind
    exact Nat.le_trans (Nat.le_trans h1 h2) hE
  -- Per-residue bound for EVERY j < q:
  let C_res := weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k)
  have hres_bd : ∀ j ∈ List.range q,
      qPow (weylSum R.ω P U (fun u => r * (q * u + j) ^ k)).normSq (2 ^ (k - 1)) ≤
        QRat.mkPos ((C_res * U ^ (2 ^ k) : Nat) : Int) S (by omega) := by
    intro j _
    let f_j : Nat → Nat := fun u => r * (q * u + j) ^ k
    let L0 := U / S
    let B_good := QRat.mkPos ((2048 * 4 ^ k * (U * U) : Nat) : Int) S (by omega)
    have hB_nn : QRat.zero ≤ B_good := qrat_mkPos_nat_nonneg _ _ _
    -- Verify the good-tuple bound when all h ∈ hs satisfy L0 < h < U!
    have hgood : ∀ hs : List Nat, hs.length = k - 1 → (∀ h ∈ hs, L0 < h ∧ h < U) →
        ∀ L', L' ≤ U → (weylSum R.ω P L' (fwdDiffList f_j hs)).normSq ≤ B_good := by
      intro hs hlen hmem L' hL'
      rcases affine_pow_fwdDiffList_linear hk r q j hs hlen with ⟨C, hC⟩
      have hsum_eq : weylSum R.ω P L' (fwdDiffList f_j hs) =
          weylSum R.ω P L' (fun x => C + (r * q ^ k * fact k * prodNat hs) * x) := by
        unfold weylSum; congr 1; funext x; exact congrArg (χ R.ω P) (hC x)
      rw [hsum_eq]
      let B := fact k * q ^ (k - 1) * prodNat hs
      have hfreq : r * q ^ k * fact k * prodNat hs = q * r * B := by
        have hqk : q ^ k = q * q ^ (k - 1) := by
          calc q ^ k = q ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
            _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
            _ = q * q ^ (k - 1) := Nat.mul_comm _ _
        dsimp only [B]; rw [hqk]; grind
      rw [hfreq]
      -- Upper bound on prodNat hs ≤ U^(k-1) ⟹ B ≤ fact k * M^(k-1) ⟹ 2 * Δ * B ≤ P!
      have hprod_le : prodNat hs ≤ U ^ (k - 1) := by
        have hgen : ∀ l : List Nat, (∀ h ∈ l, h < U) → prodNat l ≤ U ^ l.length := by
          intro l; induction l with
          | nil => intro _; simp [prodNat]
          | cons x xs ihx =>
            intro hm; simp only [prodNat, List.length_cons, Nat.pow_succ, Nat.mul_comm (U ^ xs.length) U]
            exact Nat.mul_le_mul (Nat.le_of_lt (hm x (List.mem_cons_self ..)))
              (ihx (fun y hy => hm y (List.mem_cons_of_mem x hy)))
        rw [← hlen]; exact hgen hs (fun h hh => (hmem h hh).2)
      have hB_le : B ≤ fact k * M ^ (k - 1) := by
        dsimp only [B]
        calc fact k * q ^ (k - 1) * prodNat hs
            ≤ fact k * q ^ (k - 1) * U ^ (k - 1) := Nat.mul_le_mul_left _ hprod_le
          _ = fact k * (q * U) ^ (k - 1) := by rw [Nat.mul_assoc, ← Nat.mul_pow]
          _ ≤ fact k * M ^ (k - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqU_le_M _)
      have h2ΔB : 2 * (Δ * B) ≤ P := by
        have h1 : 2 * (Δ * B) ≤ Δ * (4 * fact k * M ^ (k - 1)) := by
          have := Nat.mul_le_mul_left (2 * Δ) hB_le; grind
        exact Nat.le_trans h1 hΔ_hi
      have hcd_eq : circDist P (q * r * B) = Δ * B := circDist_qr_exact (by omega : 1 ≤ P) h2ΔB
      -- Lower bound on prodNat hs: U^(k-1) ≤ S^(k-1) * prodNat hs!
      have hprod_ge : U ^ (k - 1) ≤ S ^ (k - 1) * prodNat hs := by
        have hgen : ∀ l : List Nat, (∀ h ∈ l, L0 < h) → U ^ l.length ≤ S ^ l.length * prodNat l := by
          intro l; induction l with
          | nil => intro _; simp [prodNat]
          | cons x xs ihx =>
            intro hm; simp only [prodNat, List.length_cons, Nat.pow_succ]
            have hx : U ≤ S * x := by
              have hdiv := Nat.div_add_mod U S
              have hmod := Nat.mod_lt U (by omega : 0 < S)
              have hxl : L0 + 1 ≤ x := hm x (List.mem_cons_self ..)
              have h1 := Nat.mul_le_mul_left S hxl
              dsimp only [L0] at h1; rw [Nat.mul_add, Nat.mul_one] at h1; omega
            have hrec := ihx (fun y hy => hm y (List.mem_cons_of_mem x hy))
            calc U ^ xs.length * U ≤ (S ^ xs.length * prodNat xs) * (S * x) := Nat.mul_le_mul hrec hx
              _ = S ^ xs.length * S * (x * prodNat xs) := by grind
        rw [← hlen]; exact hgen hs (fun h hh => (hmem h hh).1)
      -- Deduce S * P ≤ 2^k * U * (Δ * B) (and in particular Δ * B ≥ 1 ⟹ (q*r*B) % P ≠ 0)!
      have hSP_le : S * P ≤ 2 ^ k * U * (Δ * B) := by
        have hMk_le : M ^ k ≤ 2 ^ k * q ^ k * U ^ k := by
          calc M ^ k ≤ (2 * (q * U)) ^ k := Nat.pow_le_pow_left hM_le_2qU k
            _ = 2 ^ k * (q * U) ^ k := Nat.mul_pow 2 (q * U) k
            _ = 2 ^ k * (q ^ k * U ^ k) := by rw [Nat.mul_pow q U k]
            _ = 2 ^ k * q ^ k * U ^ k := (Nat.mul_assoc ..).symm
        have h1 : q * S ^ k * P ≤ Δ * (2 ^ k * q ^ k * U ^ k) :=
          Nat.le_trans (Nat.le_of_lt hΔ_lo) (Nat.mul_le_mul_left Δ hMk_le)
        have hqk : q ^ k = q * q ^ (k - 1) := by
          calc q ^ k = q ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
            _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
            _ = q * q ^ (k - 1) := Nat.mul_comm _ _
        have hUk : U ^ k = U * U ^ (k - 1) := by
          calc U ^ k = U ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
            _ = U ^ (k - 1) * U := Nat.pow_succ U (k - 1)
            _ = U * U ^ (k - 1) := Nat.mul_comm _ _
        have hSk : S ^ k = S * S ^ (k - 1) := by
          calc S ^ k = S ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
            _ = S ^ (k - 1) * S := Nat.pow_succ S (k - 1)
            _ = S * S ^ (k - 1) := Nat.mul_comm _ _
        -- Multiply h1 by prodNat hs and fact k, cancel q * S^(k-1) * U^(k-1)!
        have hf1 : 1 ≤ fact k := fact_pos k
        have h2 : q * S ^ (k - 1) * U ^ (k - 1) * (S * P) ≤
            q * S ^ (k - 1) * (S ^ (k - 1) * prodNat hs) * (S * P) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod_ge)
        -- Wait: simpler! Multiply h1 by prodNat hs directly:
        have h3 : (q * S ^ k * P) * prodNat hs ≤ (Δ * (2 ^ k * q ^ k * U ^ k)) * prodNat hs :=
          Nat.mul_le_mul_right (prodNat hs) h1
        have h4 : (q * S ^ (k - 1) * U ^ (k - 1)) * (S * P) ≤
            (q * S ^ (k - 1) * U ^ (k - 1)) * (2 ^ k * U * (Δ * B)) := by
          have hL : (q * S ^ (k - 1) * U ^ (k - 1)) * (S * P) ≤ (q * S ^ k * P) * (S ^ (k - 1) * prodNat hs) := by
            have hmul := Nat.mul_le_mul_right (q * S ^ k * P) hprod_ge
            have hrew1 : U ^ (k - 1) * (q * S ^ k * P) = (q * S ^ (k - 1) * U ^ (k - 1)) * (S * P) := by
              rw [hSk]; grind
            have hrew2 : S ^ (k - 1) * prodNat hs * (q * S ^ k * P) = (q * S ^ k * P) * (S ^ (k - 1) * prodNat hs) :=
              Nat.mul_comm _ _
            omega
          have hM : (q * S ^ k * P) * (S ^ (k - 1) * prodNat hs) ≤
              (Δ * (2 ^ k * q ^ k * U ^ k)) * (S ^ (k - 1) * prodNat hs) :=
            Nat.mul_le_mul_right _ h1
          have hR : (Δ * (2 ^ k * q ^ k * U ^ k)) * (S ^ (k - 1) * prodNat hs) ≤
              (q * S ^ (k - 1) * U ^ (k - 1)) * (2 ^ k * U * (Δ * B)) := by
            have hfact_le : 1 * (Δ * (2 ^ k * q ^ k * U ^ k) * (S ^ (k - 1) * prodNat hs)) ≤
                fact k * (Δ * (2 ^ k * q ^ k * U ^ k) * (S ^ (k - 1) * prodNat hs)) :=
              Nat.mul_le_mul_right _ hf1
            have heqR : fact k * (Δ * (2 ^ k * q ^ k * U ^ k) * (S ^ (k - 1) * prodNat hs)) =
                (q * S ^ (k - 1) * U ^ (k - 1)) * (2 ^ k * U * (Δ * B)) := by
              dsimp only [B]; rw [hqk, hUk]; grind
            simpa [heqR] using hfact_le
          exact Nat.le_trans hL (Nat.le_trans hM hR)
        have hpos_fac : 0 < q * S ^ (k - 1) * U ^ (k - 1) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ S (by omega))) (Nat.one_le_pow _ U (by omega))
        exact Nat.le_of_mul_le_mul_left h4 hpos_fac
      have hmod_ne : (q * r * B) % P ≠ 0 := by
        intro h0
        have hc0 : circDist P (q * r * B) = 0 := (circDist_eq_zero_iff (by omega : 1 ≤ P) _).mpr h0
        rw [hcd_eq] at hc0
        rw [hc0, Nat.mul_zero] at hSP_le
        have := Nat.mul_pos (by omega : 0 < S) (by omega : 0 < P); omega
      have hlin := weylSum_linear_sharp hP hE R (C := C) (s := q * r * B) (L := L') (by omega) hmod_ne
      rw [hcd_eq] at hlin
      -- S² * P² * W ≤ 4^k * U² * (Δ*B)² * W ≤ 4^k * U² * 2048 * P² ⟹ S * W ≤ S² * W ≤ 2048 * 4^k * U²!
      let W := (weylSum R.ω P L' (fun x => C + q * r * B * x)).normSq
      have hW_nn : QRat.zero ≤ W := GaussRat.normSq_nonneg _
      have h4k : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← Nat.mul_pow]
      have hsq_nat : S * S * (P * P) ≤ 4 ^ k * (U * U) * (Δ * B * (Δ * B)) := by
        have := Nat.mul_le_mul hSP_le hSP_le
        have hre : 2 ^ k * U * (Δ * B) * (2 ^ k * U * (Δ * B)) = 4 ^ k * (U * U) * (Δ * B * (Δ * B)) := by
          rw [← h4k]; grind
        grind
      have hsq_q : QRat.ofNat (S * S * (P * P)) ≤ QRat.ofNat (4 ^ k * (U * U) * (Δ * B * (Δ * B))) := by
        change ((S * S * (P * P) : Nat) : Int) * 1 ≤ ((4 ^ k * (U * U) * (Δ * B * (Δ * B)) : Nat) : Int) * 1
        have := Int.ofNat_le.mpr hsq_nat; omega
      have hq1 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hW_nn hsq_q) (QRat.mul_comm_eqv _ _))
      have hre : QRat.ofNat (4 ^ k * (U * U) * (Δ * B * (Δ * B))) * W ≈q
          QRat.ofNat (4 ^ k * (U * U)) * (QRat.ofNat (Δ * B * (Δ * B)) * W) := by
        unfold QRat.eqv QRat.ofNat
        change (((4 ^ k * (U * U) * (Δ * B * (Δ * B)) : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int) =
          (((4 ^ k * (U * U) : Nat) : Int) * (((Δ * B * (Δ * B) : Nat) : Int) * W.num)) * ((1 * W.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hq2 := QRat.le_trans (QRat.le_of_eqv_right hq1 hre)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (4 ^ k * (U * U))) hlin)
      have hW_num_nn : (0 : Int) ≤ W.num := by
        unfold QRat.zero QRat.ofInt at hW_nn; change (0 : Int) * (W.den : Int) ≤ W.num * 1 at hW_nn; omega
      dsimp only [B_good]; unfold QRat.mkPos
      change W.num * (S : Int) ≤ ((2048 * 4 ^ k * (U * U) : Nat) : Int) * (W.den : Int)
      change (((S * S * (P * P) : Nat) : Int) * W.num) * ((1 * 1 : Nat) : Int) ≤
        (((4 ^ k * (U * U) : Nat) : Int) * ((2048 * P * P : Nat) : Int)) * ((1 * W.den : Nat) : Int) at hq2
      simp only [Int.natCast_mul, Int.natCast_one] at hq2 ⊢
      have hS_le_S2 : W.num * (S : Int) ≤ W.num * ((S : Int) * (S : Int)) := by
        have h1 : (S : Int) ≤ (S : Int) * (S : Int) := by
          have := Nat.le_mul_of_pos_right S (by omega : 1 ≤ S); exact_mod_cast this
        exact Int.mul_le_mul_of_nonneg_left h1 hW_num_nn
      have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
      have hmulP : ((P : Int) * (P : Int)) * (W.num * ((S : Int) * (S : Int))) ≤
          ((P : Int) * (P : Int)) * (((2048 : Nat) : Int) * ((4 ^ k : Nat) : Int) * ((U : Int) * (U : Int)) * (W.den : Int)) := by
        grind
      exact Int.le_trans hS_le_S2 (Int.le_of_mul_le_mul_left hmulP hP2_pos)
    -- Apply weylDiffSum_threshold_bound + weyl_differencing_iterated!
    have hdiff := weylDiffSum_threshold_bound R.unit P U L0 B_good hB_nn (k - 1) U f_j (Nat.le_refl U) hgood
    have hiter := weyl_differencing_iterated (by omega : 3 ≤ P) hU_pos hE_4U2 R (k - 1) U f_j (Nat.le_refl U)
      (fun hs _ x y hxy => affine_pow_fwdDiffList_mono r q j k hs x y hxy)
    have hUk_eq : U ^ (k - 1 + 1) = U ^ k := by rw [Nat.sub_add_cancel (by omega)]
    have h2k_eq : 2 ^ (k - 1 + 1) = 2 ^ k := by rw [Nat.sub_add_cancel (by omega)]
    have hk2_eq : k - 1 + 2 = k + 1 := by omega
    rw [hUk_eq, h2k_eq, hk2_eq] at hiter
    -- Bound U^k + weylDiffSum ≤ (k + 1 + 2048 * 4^k) * U^(k+1) / S!
    have hsum_le : QRat.ofNat (U ^ k) + weylDiffSum R.ω P (k - 1) U f_j ≤
        QRat.mkPos (((k + 1 + 2048 * 4 ^ k) * U ^ (k + 1) : Nat) : Int) S (by omega) := by
      have ht1 : QRat.ofNat (U ^ k) ≤ QRat.mkPos ((U ^ (k + 1) : Nat) : Int) S (by omega) := by
        unfold QRat.ofNat QRat.mkPos
        change ((U ^ k : Nat) : Int) * (S : Int) ≤ ((U ^ (k + 1) : Nat) : Int) * 1
        have hnat : U ^ k * S ≤ U ^ (k + 1) := by
          rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hSU
        have := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at this; omega
      have ht2 : QRat.ofNat ((k - 1) * L0 * U ^ (k - 1 + 1)) ≤
          QRat.mkPos (((k - 1) * U ^ (k + 1) : Nat) : Int) S (by omega) := by
        rw [hUk_eq]; unfold QRat.ofNat QRat.mkPos
        change (((k - 1) * L0 * U ^ k : Nat) : Int) * (S : Int) ≤ (((k - 1) * U ^ (k + 1) : Nat) : Int) * 1
        have hL0S : L0 * S ≤ U := Nat.div_mul_le_self U S
        have hnat : (k - 1) * L0 * U ^ k * S ≤ (k - 1) * U ^ (k + 1) := by
          calc (k - 1) * L0 * U ^ k * S = (k - 1) * (U ^ k * (L0 * S)) := by grind
            _ ≤ (k - 1) * (U ^ k * U) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL0S)
            _ = (k - 1) * U ^ (k + 1) := by rw [← Nat.pow_succ]
        have := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at this; omega
      have ht3 : QRat.ofNat (U ^ (k - 1)) * B_good ≤
          QRat.mkPos ((2048 * 4 ^ k * U ^ (k + 1) : Nat) : Int) S (by omega) := by
        dsimp only [B_good]; unfold QRat.ofNat QRat.mkPos
        change (((U ^ (k - 1) : Nat) : Int) * ((2048 * 4 ^ k * (U * U) : Nat) : Int)) * (S : Int) ≤
          ((2048 * 4 ^ k * U ^ (k + 1) : Nat) : Int) * ((1 * S : Nat) : Int)
        have hUeq : U ^ (k - 1) * (U * U) = U ^ (k + 1) := by
          calc U ^ (k - 1) * (U * U) = (U ^ (k - 1) * U) * U := (Nat.mul_assoc ..).symm
            _ = U ^ ((k - 1) + 1) * U := by rw [← Nat.pow_succ, Nat.succ_eq_add_one]
            _ = U ^ k * U := by rw [Nat.sub_add_cancel (by omega)]
            _ = U ^ (k + 1) := (Nat.pow_succ U k).symm
        have hnat : U ^ (k - 1) * (2048 * 4 ^ k * (U * U)) * S = 2048 * 4 ^ k * U ^ (k + 1) * (1 * S) := by
          rw [← hUeq]; grind
        have hi := congrArg (fun x : Nat => (x : Int)) hnat
        simp only [Int.natCast_mul] at hi; exact Int.le_of_eq hi
      have hcomb := QRat.add_le_add ht1 (QRat.le_trans hdiff (QRat.add_le_add ht2 ht3))
      refine QRat.le_trans hcomb ?_
      unfold QRat.mkPos
      change (((U ^ (k + 1) : Nat) : Int) * ((S * S : Nat) : Int) +
        ((((k - 1) * U ^ (k + 1) : Nat) : Int) * (S : Int) +
         ((2048 * 4 ^ k * U ^ (k + 1) : Nat) : Int) * (S : Int)) * (S : Int)) * (S : Int) ≤
        (((k + 1 + 2048 * 4 ^ k) * U ^ (k + 1) : Nat) : Int) * ((S * (S * S) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add]
      have hnat : (1 + (k - 1) + 2048 * 4 ^ k) * U ^ (k + 1) ≤ (k + 1 + 2048 * 4 ^ k) * U ^ (k + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hi := Int.ofNat_le.mpr hnat
      simp only [Int.natCast_mul, Int.natCast_add] at hi
      have hS3 : (0 : Int) ≤ (S : Int) * ((S : Int) * (S : Int)) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
      have hsc := Int.mul_le_mul_of_nonneg_right hi hS3
      grind
    have hstep := QRat.le_trans hiter (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hsum_le)
    refine QRat.le_trans hstep ?_
    dsimp only [C_res]; unfold QRat.ofNat QRat.mkPos
    change (((weylConst (k - 1) * U ^ (2 ^ k - (k + 1)) : Nat) : Int) *
        (((k + 1 + 2048 * 4 ^ k) * U ^ (k + 1) : Nat) : Int)) * (S : Int) ≤
      ((weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k) * U ^ (2 ^ k) : Nat) : Int) * ((1 * S : Nat) : Int)
    have h2k_ge : k + 1 ≤ 2 ^ k := by
      have hgen : ∀ n, n + 1 ≤ 2 ^ n := by
        intro n; induction n with
        | zero => decide
        | succ m ihm => rw [Nat.pow_succ]; omega
      exact hgen k
    have hUcomb : U ^ (2 ^ k - (k + 1)) * U ^ (k + 1) = U ^ (2 ^ k) := by
      rw [← Nat.pow_add, Nat.sub_add_cancel h2k_ge]
    have hnat : weylConst (k - 1) * U ^ (2 ^ k - (k + 1)) * ((k + 1 + 2048 * 4 ^ k) * U ^ (k + 1)) * S =
        weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k) * U ^ (2 ^ k) * (1 * S) := by
      rw [← hUcomb]; grind
    have hi := congrArg (fun x : Nat => (x : Int)) hnat
    simp only [Int.natCast_mul] at hi; exact Int.le_of_eq hi
  -- Combine over all j < q via weylSum_split_mod_q + qPow2_add_le + rSum_pow2_le!
  have hsp := weylSum_split_mod_q R.unit (P := P) (M := M) hq1 (fun d => r * d ^ k)
  let Ssum := rSum (List.range q) (fun j => (weylSum R.ω P U (fun u => r * (q * u + j) ^ k)).normSq)
  have hSsum_nn : QRat.zero ≤ Ssum := rSum_nonneg _ (fun _ _ => GaussRat.normSq_nonneg _)
  have h2qS_nn : QRat.zero ≤ QRat.ofNat (2 * q) * Ssum := by
    have h0 : QRat.zero ≈q QRat.ofNat (2 * q) * QRat.zero := by
      unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((2 * q : Nat) : Int) * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hSsum_nn)
  have hp1 := QRat.le_trans (qPow_mono (GaussRat.normSq_nonneg _) hsp (2 ^ (k - 1)))
    (qPow2_add_le h2qS_nn (qrat_ofNat_nonneg (2 * q * q)) (k - 1))
  -- Term 1: ((2 * q) * Ssum)^(2^(k-1)) ≤ 2^(2^(k-1)) * C_res * M^(2^k) / S!
  have hcs := rSum_pow2_le (List.range q) (fun j => (weylSum R.ω P U (fun u => r * (q * u + j) ^ k)).normSq)
    (fun _ _ => GaussRat.normSq_nonneg _) (k - 1)
  rw [List.length_range] at hcs
  have hsum_pow := rSum_le_of_le_const (List.range q) hres_bd
  rw [List.length_range] at hsum_pow
  have ht1 : qPow (QRat.ofNat (2 * q) * Ssum) (2 ^ (k - 1)) ≤
      QRat.mkPos ((2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) : Nat) : Int) S (by omega) := by
    have hm := qPow_mul_eqv (QRat.ofNat (2 * q)) Ssum (2 ^ (k - 1))
    have hc := qPow_ofNat_eqv (2 * q) (2 ^ (k - 1))
    have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hsum_pow)
    have h2 := QRat.le_of_eqv_left (QRat.eqv_trans hm (QRat.eqv_mul_congr hc (QRat.eqv_refl _)))
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) h1)
    refine QRat.le_trans h2 ?_
    unfold QRat.ofNat QRat.mkPos
    change ((((2 * q) ^ (2 ^ (k - 1)) : Nat) : Int) *
      (((q ^ (2 ^ (k - 1) - 1) : Nat) : Int) * ((q : Int) * ((C_res * U ^ (2 ^ k) : Nat) : Int)))) * (S : Int) ≤
      ((2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) : Nat) : Int) * ((1 * (1 * (1 * S)) : Nat) : Int)
    have hq_exp : q ^ (2 ^ (k - 1)) * (q ^ (2 ^ (k - 1) - 1) * q) = q ^ (2 ^ k) := by
      have h1' : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
      have h2' : q ^ (2 ^ (k - 1) - 1) * q = q ^ (2 ^ (k - 1)) := by
        rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1']
      rw [h2', ← Nat.pow_add]
      congr 1
      calc 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ (k - 1) * 2 := by omega
        _ = 2 ^ ((k - 1) + 1) := (Nat.pow_succ 2 (k - 1)).symm
        _ = 2 ^ k := by rw [Nat.sub_add_cancel (by omega)]
    have hnat : (2 * q) ^ (2 ^ (k - 1)) * (q ^ (2 ^ (k - 1) - 1) * (q * (C_res * U ^ (2 ^ k)))) ≤
        2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) := by
      rw [Nat.mul_pow 2 q (2 ^ (k - 1))]
      calc 2 ^ (2 ^ (k - 1)) * q ^ (2 ^ (k - 1)) * (q ^ (2 ^ (k - 1) - 1) * (q * (C_res * U ^ (2 ^ k))))
          = 2 ^ (2 ^ (k - 1)) * C_res * ((q ^ (2 ^ (k - 1)) * (q ^ (2 ^ (k - 1) - 1) * q)) * U ^ (2 ^ k)) := by grind
        _ = 2 ^ (2 ^ (k - 1)) * C_res * ((q * U) ^ (2 ^ k)) := by rw [hq_exp, Nat.mul_pow]
        _ ≤ 2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqU_le_M _)
    have hnatS : (2 * q) ^ (2 ^ (k - 1)) * (q ^ (2 ^ (k - 1) - 1) * (q * (C_res * U ^ (2 ^ k)))) * S ≤
        2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) * (1 * (1 * (1 * S))) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right S hnat
    have hi := Int.ofNat_le.mpr hnatS
    simpa only [Int.natCast_mul] using hi
  -- Term 2: (2 * q * q)^(2^(k-1)) ≤ 2^(2^(k-1)) * M^(2^k) / S!
  have ht2 : qPow (QRat.ofNat (2 * q * q)) (2 ^ (k - 1)) ≤
      QRat.mkPos ((2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) : Nat) : Int) S (by omega) := by
    refine QRat.le_of_eqv_left (qPow_ofNat_eqv (2 * q * q) (2 ^ (k - 1))) ?_
    unfold QRat.ofNat QRat.mkPos
    change (((2 * q * q) ^ (2 ^ (k - 1)) : Nat) : Int) * (S : Int) ≤
      ((2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) : Nat) : Int) * 1
    have hnat : (2 * q * q) ^ (2 ^ (k - 1)) * S ≤ 2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) := by
      have h1 : 2 * q * q = 2 * q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; grind
      have hq2_pow : (q ^ 2) ^ (2 ^ (k - 1)) ≤ M ^ (2 ^ (k - 2)) := by
        rw [← Nat.pow_mul]
        have heq : 2 * 2 ^ (k - 1) = 4 * 2 ^ (k - 2) := by
          have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
            calc 2 ^ (k - 1) = 2 ^ ((k - 2) + 1) := by rw [show (k - 2) + 1 = k - 1 by omega]
              _ = 2 ^ (k - 2) * 2 := Nat.pow_succ 2 (k - 2)
              _ = 2 * 2 ^ (k - 2) := Nat.mul_comm _ _
          omega
        rw [heq, Nat.pow_mul]; exact Nat.pow_le_pow_left hq4 _
      have hC_pos : 1 ≤ C_res := Nat.mul_pos (weylConst_pos (k - 1)) (by omega)
      have hS_le_M : S ≤ M := Nat.le_trans hSU hU_le_M
      have hexp : 2 ^ (k - 2) + 1 ≤ 2 ^ k := by
        have h1' : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ 2 (by omega)
        have h2' : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3' : 2 ^ k = 2 * 2 ^ (k - 1) := by
          calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
            _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
            _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ _
        omega
      rw [h1, Nat.mul_pow]
      calc 2 ^ (2 ^ (k - 1)) * (q ^ 2) ^ (2 ^ (k - 1)) * S
          ≤ 2 ^ (2 ^ (k - 1)) * M ^ (2 ^ (k - 2)) * M :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hq2_pow) hS_le_M
        _ = 2 ^ (2 ^ (k - 1)) * 1 * M ^ (2 ^ (k - 2) + 1) := by rw [Nat.mul_one, Nat.pow_succ, Nat.mul_assoc]
        _ ≤ 2 ^ (2 ^ (k - 1)) * C_res * M ^ (2 ^ k) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hC_pos) (Nat.pow_le_pow_right (by omega) hexp)
    have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at hi; omega
  -- Combine Term 1 + Term 2!
  have hcomb := QRat.le_trans hp1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (QRat.add_le_add ht1 ht2))
  refine QRat.le_trans hcomb ?_
  dsimp only [weylC2, C_res]; unfold QRat.ofNat QRat.mkPos
  change (((2 ^ (2 ^ (k - 1) - 1) : Nat) : Int) *
      ((((2 ^ (2 ^ (k - 1)) * (weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k)) * M ^ (2 ^ k) : Nat) : Int) * (S : Int)) +
       (((2 ^ (2 ^ (k - 1)) * (weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k)) * M ^ (2 ^ k) : Nat) : Int) * (S : Int)))) * (S : Int) ≤
    ((2 ^ (2 ^ k) * weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k) * M ^ (2 ^ k) : Nat) : Int) * ((1 * (S * S) : Nat) : Int)
  have hpow2 : 2 ^ (2 ^ (k - 1) - 1) * 2 * 2 ^ (2 ^ (k - 1)) = 2 ^ (2 ^ k) := by
    have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 2 ^ (2 ^ (k - 1) - 1) * 2 = 2 ^ (2 ^ (k - 1)) := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
    rw [h2, ← Nat.pow_add]
    congr 1
    calc 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ (k - 1) * 2 := by omega
      _ = 2 ^ ((k - 1) + 1) := (Nat.pow_succ 2 (k - 1)).symm
      _ = 2 ^ k := by rw [Nat.sub_add_cancel (by omega)]
  have hnat_eq : 2 ^ (2 ^ (k - 1) - 1) *
      (2 ^ (2 ^ (k - 1)) * (weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k)) * M ^ (2 ^ k) * S +
       2 ^ (2 ^ (k - 1)) * (weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k)) * M ^ (2 ^ k) * S) * S =
      2 ^ (2 ^ k) * weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k) * M ^ (2 ^ k) * (1 * (S * S)) := by
    let X := weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k) * M ^ (2 ^ k)
    have hX1 : 2 ^ (2 ^ (k - 1)) * (weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k)) * M ^ (2 ^ k) = 2 ^ (2 ^ (k - 1)) * X := by
      dsimp only [X]; rw [Nat.mul_assoc]
    have hX2 : 2 ^ (2 ^ k) * weylConst (k - 1) * (k + 1 + 2048 * 4 ^ k) * M ^ (2 ^ k) = 2 ^ (2 ^ k) * X := by
      dsimp only [X]; rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [hX1, hX2, ← hpow2, Nat.one_mul]
    have h2X : 2 ^ (2 ^ (k - 1)) * X * S + 2 ^ (2 ^ (k - 1)) * X * S = 2 * (2 ^ (2 ^ (k - 1)) * X * S) := by omega
    rw [h2X]; grind
  have hi := congrArg (fun x : Nat => (x : Int)) hnat_eq
  simp only [Int.natCast_mul, Int.natCast_add] at hi
  exact Int.le_of_eq hi

/-! ### Section 3: Regime 3 (`Q < q`, `q^4 ≤ M`, `2 * Δ * fact k * q^(k-1) ≤ P`) — Direct Block Decay! -/

/-- Inner-sum bound over `h_{k-1} ∈ [1, q)` for a fixed multiplier `A`:
    `∑_{h=1}^{q-1} min(q^2, 8192 q^2 / (circDist q (a * A * h))^2) ≤ (gcd(q, A) + 65536) * q^2`! -/
private theorem regime3_inner_h_sum {P E q r a A C_len : Nat}
    (hP : 128 ≤ P) (hE : P * P ≤ E) (R : RatRootOfUnity P E)
    (hq1 : 1 ≤ q) (hqP : q ≤ P) (hcop : Nat.gcd a q = 1) (hC_len : C_len ≤ q)
    (hΔ : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * (A * q) ≤ P)
    (C_of : Nat → Nat) (L_of : Nat → Nat) (hL_le : ∀ h, L_of h ≤ q) :
    rSum (List.range (C_len - 1)) (fun h =>
      (weylSum R.ω P (L_of h) (fun x => C_of h + (r * A * (h + 1)) * x)).normSq) ≤
      QRat.ofNat ((Nat.gcd q A + 65536) * (q * q)) := by
  let g := Nat.gcd q A
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left A (by omega)
  let q' := q / g
  have hqg : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q A)
  have hq'_pos : 1 ≤ q' := by
    cases Nat.eq_zero_or_pos q' with
    | inl h0 => rw [h0, Nat.mul_zero] at hqg; omega
    | inr hp => exact hp
  let A' := A / g
  have hAg : g * A' = A := Nat.mul_div_cancel' (Nat.gcd_dvd_right q A)
  have hcop_A' : Nat.gcd A' q' = 1 := by
    have hm := Nat.gcd_mul_left g A' q'
    rw [hAg, hqg, Nat.gcd_comm] at hm
    have : g * 1 = g * Nat.gcd A' q' := by rw [Nat.mul_one]; exact hm
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) this).symm
  have hcop_a' : Nat.gcd a q' = 1 :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [Nat.mul_comm]; exact hqg.symm⟩ hcop
  let c := a * A'
  have hcop_c : Nat.gcd c q' = 1 := Nat.Coprime.mul_left hcop_a' hcop_A'
  -- Pointwise bound each h < q - 1!
  let G : Nat → QRat := fun h =>
    let b := circDist q' (c * (h + 1))
    if hb : b = 0 then QRat.ofNat (q * q)
    else QRat.mkPos ((8192 * q' * q' : Nat) : Int) (b * b) (Nat.mul_pos (by omega) (by omega))
  have hG_nn : ∀ h, QRat.zero ≤ G h := by
    intro h; dsimp only [G]; split
    · exact qrat_ofNat_nonneg _
    · exact qrat_mkPos_nat_nonneg _ _ _
  have hpt : ∀ h ∈ List.range (C_len - 1),
      (weylSum R.ω P (L_of h) (fun x => C_of h + (r * A * (h + 1)) * x)).normSq ≤ G h := by
    intro h hh; rw [List.mem_range] at hh
    dsimp only [G]
    let b := circDist q' (c * (h + 1))
    split
    · exact QRat.le_trans (weylSum_normSq_le_sq R.unit P (L_of h) _) (by
        change ((L_of h * L_of h : Nat) : Int) * 1 ≤ ((q * q : Nat) : Int) * 1
        have := Nat.mul_le_mul (hL_le h) (hL_le h); omega)
    · rename_i hb0
      have hb_pos : 1 ≤ b := by dsimp only [b] at hb0 ⊢; omega
      let m := A * (h + 1)
      have hΔ_m : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * m ≤ P := by
        have hm_le : m ≤ A * q := Nat.mul_le_mul_left A (by omega)
        exact Nat.le_trans (Nat.mul_le_mul_left _ hm_le) hΔ
      have hcd_rel : circDist q (a * m) = g * b := by
        have ham : a * m = g * (c * (h + 1)) := by dsimp only [m, c]; rw [← hAg]; grind
        rw [ham, ← hqg]; dsimp only [b]; unfold circDist
        have hmod : (g * (c * (h + 1))) % (g * q') = g * ((c * (h + 1)) % q') := Nat.mul_mod_mul_left g _ q'
        rw [hmod, ← Nat.mul_sub_left_distrib]
        by_cases hle : (c * (h + 1)) % q' ≤ q' - (c * (h + 1)) % q'
        · have hle2 : g * ((c * (h + 1)) % q') ≤ g * (q' - (c * (h + 1)) % q') := Nat.mul_le_mul_left g hle
          rw [Nat.min_eq_left hle, Nat.min_eq_left hle2]
        · have hle2 : g * (q' - (c * (h + 1)) % q') ≤ g * ((c * (h + 1)) % q') := Nat.mul_le_mul_left g (by omega)
          rw [Nat.min_eq_right hle2, Nat.min_eq_right (by omega : q' - (c * (h + 1)) % q' ≤ (c * (h + 1)) % q')]
      have hcd_pos : 1 ≤ circDist q (a * m) := by rw [hcd_rel]; exact Nat.mul_pos hg_pos hb_pos
      rcases circDist_approx_lower (by omega : 1 ≤ P) hq1 hΔ_m hcd_pos with ⟨hcd_lo, hmod_ne⟩
      rw [hcd_rel, ← hqg] at hcd_lo
      have hbP_le : b * P ≤ 2 * q' * circDist P (r * m) := by
        have h1 : g * (b * P) ≤ g * (2 * q' * circDist P (r * m)) := by grind
        exact Nat.le_of_mul_le_mul_left h1 hg_pos
      have hlin := weylSum_linear_sharp hP hE R (C := C_of h) (s := r * m) (L := L_of h) (by have := hL_le h; omega) hmod_ne
      have hs_eq : r * A * (h + 1) = r * m := by dsimp only [m]; rw [Nat.mul_assoc]
      rw [hs_eq]
      let W := (weylSum R.ω P (L_of h) (fun x => C_of h + r * m * x)).normSq
      have hW_nn : QRat.zero ≤ W := GaussRat.normSq_nonneg _
      have hbP_sq : b * b * (P * P) ≤ 4 * q' * q' * (circDist P (r * m) * circDist P (r * m)) := by
        have := Nat.mul_le_mul hbP_le hbP_le; grind
      have hbP_q : QRat.ofNat (b * b * (P * P)) ≤ QRat.ofNat (4 * q' * q' * (circDist P (r * m) * circDist P (r * m))) := by
        change ((b * b * (P * P) : Nat) : Int) * 1 ≤ ((4 * q' * q' * (circDist P (r * m) * circDist P (r * m)) : Nat) : Int) * 1
        have := Int.ofNat_le.mpr hbP_sq; omega
      have hq1' := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hW_nn hbP_q) (QRat.mul_comm_eqv _ _))
      have hre : QRat.ofNat (4 * q' * q' * (circDist P (r * m) * circDist P (r * m))) * W ≈q
          QRat.ofNat (4 * q' * q') * (QRat.ofNat (circDist P (r * m) * circDist P (r * m)) * W) := by
        unfold QRat.eqv QRat.ofNat
        change (((4 * q' * q' * (circDist P (r * m) * circDist P (r * m)) : Nat) : Int) * W.num) * ((1 * (1 * W.den) : Nat) : Int) =
          (((4 * q' * q' : Nat) : Int) * (((circDist P (r * m) * circDist P (r * m) : Nat) : Int) * W.num)) * ((1 * W.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hq2 := QRat.le_trans (QRat.le_of_eqv_right hq1' hre)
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
  -- Extend range (C_len - 1) to range (q - 1) and decompose by b = 0, b = 1, b ≥ 2!
  have hext : rSum (List.range (C_len - 1)) G ≤ rSum (List.range (q - 1)) G := by
    have hsplit : ∀ u v, rSum (List.range u) G ≤ rSum (List.range (u + v)) G := by
      intro u v; induction v with
      | zero => simp; exact QRat.le_refl _
      | succ s ihs =>
        rw [← Nat.add_assoc, List.range_succ]
        have ha := rSum_append (List.range (u + s)) [u + s] G
        simp only [rSum] at ha
        exact QRat.le_trans ihs (QRat.le_of_eqv_right
          (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
            (QRat.add_le_add (QRat.le_refl _) (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (hG_nn _) (QRat.le_refl _)))))
          (QRat.eqv_symm ha))
    rw [show q - 1 = (C_len - 1) + ((q - 1) - (C_len - 1)) by omega]
    exact hsplit _ _
  have h1 := QRat.le_trans (rSum_le_rSum (List.range (C_len - 1)) hpt) hext
  -- Bound ∑_{h < q - 1} G h ≤ (g + 65536) * q^2!
  let S0 := rSum (List.range (q - 1)) (fun h => if circDist q' (c * (h + 1)) = 0 then QRat.ofNat (q * q) else QRat.zero)
  let S1 := rSum (List.range (q - 1)) (fun h => if circDist q' (c * (h + 1)) = 1 then QRat.ofNat (8192 * q' * q') else QRat.zero)
  let S2 := rSum (List.range q') (fun t =>
    rSum (List.range (q - 1)) (fun h =>
      if circDist q' (c * (h + 1)) = 1 + t + 1 then
        QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega))
      else QRat.zero))
  have hrSum_ite : ∀ (l : List Nat) (p : Nat → Bool) (C : QRat),
      rSum l (fun x => if p x = true then C else QRat.zero) ≈q QRat.ofNat (l.filter p).length * C := by
    intro l p C; induction l with
    | nil =>
      simp only [rSum, List.filter_nil, List.length_nil]
      unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * C.den : Nat) : Int) = (0 * C.num) * 1; grind
    | cons x xs ihx =>
      simp only [rSum, List.filter_cons]
      cases hp : p x
      · simp only [Bool.false_eq_true, ite_false]; exact QRat.eqv_trans (QRat.zero_add_eqv _) ihx
      · simp only [ite_true, List.length_cons]
        have s1 := QRat.eqv_add_congr (QRat.eqv_refl C) ihx
        have s2 : C + QRat.ofNat (xs.filter p).length * C ≈q QRat.ofNat ((xs.filter p).length + 1) * C := by
          unfold QRat.eqv QRat.ofNat
          change (C.num * ((1 * C.den : Nat) : Int) + (((xs.filter p).length : Int) * C.num) * (C.den : Int)) *
              ((1 * C.den : Nat) : Int) =
            ((((xs.filter p).length + 1 : Nat) : Int) * C.num) * ((C.den * (1 * C.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        exact QRat.eqv_trans s1 s2
  -- Pointwise G h ≤ S0_h + (S1_h + S2_h)!
  have hpt_G : ∀ h ∈ List.range (q - 1), G h ≤
      (if circDist q' (c * (h + 1)) = 0 then QRat.ofNat (q * q) else QRat.zero) +
      ((if circDist q' (c * (h + 1)) = 1 then QRat.ofNat (8192 * q' * q') else QRat.zero) +
       rSum (List.range q') (fun t =>
        if circDist q' (c * (h + 1)) = 1 + t + 1 then
          QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega))
        else QRat.zero)) := by
    intro h _
    dsimp only [G]
    let b := circDist q' (c * (h + 1))
    have hb_lt : b < q' := by
      have h1' := circDist_le_half hq'_pos (c * (h + 1))
      by_cases hq1' : q' = 1
      · dsimp only [b]; rw [hq1']; unfold circDist; simp [Nat.mod_one]
      · omega
    have hnn0 : QRat.zero ≤ (if b = 0 then QRat.ofNat (q * q) else QRat.zero) := by
      split; exact qrat_ofNat_nonneg _; exact QRat.le_refl _
    have hnn1 : QRat.zero ≤ (if b = 1 then QRat.ofNat (8192 * q' * q') else QRat.zero) := by
      split; exact qrat_ofNat_nonneg _; exact QRat.le_refl _
    have hnn2 : QRat.zero ≤ rSum (List.range q') (fun t =>
        if b = 1 + t + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega))
        else QRat.zero) :=
      rSum_nonneg _ (fun _ _ => by split; exact qrat_mkPos_nat_nonneg _ _ _; exact QRat.le_refl _)
    have hmem_rSum : ∀ (R : Nat) (F : Nat → QRat) (idx : Nat), idx < R → (∀ x, QRat.zero ≤ F x) →
        F idx ≤ rSum (List.range R) F := by
      intro R F idx hidx hF; induction R with
      | zero => omega
      | succ m ihm =>
        rw [List.range_succ]; have ha := rSum_append (List.range m) [m] F; simp only [rSum] at ha
        by_cases he : idx = m
        · subst he
          exact QRat.le_of_eqv_right (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
            (QRat.add_le_add (rSum_nonneg _ (fun x _ => hF x)) (QRat.le_of_eqv (QRat.eqv_symm (QRat.add_zero_eqv _))))) (QRat.eqv_symm ha)
        · exact QRat.le_trans (ihm (by omega)) (QRat.le_of_eqv_right
            (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
              (QRat.add_le_add (QRat.le_refl _) (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (hF m) (QRat.le_refl _)))))
            (QRat.eqv_symm ha))
    by_cases hb0 : circDist q' (c * (h + 1)) = 0
    · simp only [hb0, ↓reduceIte]
      have hnn1' : QRat.zero ≤ (if (0 : Nat) = 1 then QRat.ofNat (8192 * q' * q') else QRat.zero) := by
        simp; exact QRat.le_refl _
      have hnn2' : QRat.zero ≤ rSum (List.range q') (fun t =>
          if (0 : Nat) = 1 + t + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega))
          else QRat.zero) :=
        rSum_nonneg _ (fun _ _ => by split; exact qrat_mkPos_nat_nonneg _ _ _; exact QRat.le_refl _)
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
        (QRat.add_le_add (QRat.le_refl _) (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add hnn1' hnn2')))
    · simp only [hb0, ↓reduceIte]
      by_cases hb1 : b = 1
      · have h1e : (if circDist q' (c * (h + 1)) = 1 then QRat.ofNat (8192 * q' * q') else QRat.zero) = QRat.ofNat (8192 * q' * q') := by
          simp only [show circDist q' (c * (h + 1)) = 1 from hb1, ↓reduceIte]
        rw [h1e]
        have hmk1 : QRat.mkPos ((8192 * q' * q' : Nat) : Int) (b * b) (Nat.mul_pos (by dsimp only [b] at hb0 ⊢; omega) (by dsimp only [b] at hb0 ⊢; omega)) ≤
            QRat.ofNat (8192 * q' * q') := by
          unfold QRat.mkPos QRat.ofNat
          have hbb : b * b = 1 := by rw [hb1]
          change ((8192 * q' * q' : Nat) : Int) * 1 ≤ ((8192 * q' * q' : Nat) : Int) * ((b * b : Nat) : Int)
          rw [hbb]; omega
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.eqv_trans (QRat.zero_add_eqv _) (QRat.add_zero_eqv _)))
          (QRat.add_le_add (QRat.le_refl QRat.zero) (QRat.add_le_add hmk1 hnn2))
      · have hhit := hmem_rSum q' (fun t =>
            if b = 1 + t + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega))
            else QRat.zero) (b - 2) (by dsimp only [b] at hb0 hb1 hb_lt ⊢; omega)
          (fun _ => by split; exact qrat_mkPos_nat_nonneg _ _ _; exact QRat.le_refl _)
        have hidx : 1 + (b - 2) + 1 = b := by dsimp only [b] at hb0 hb1 ⊢; omega
        have heqt : (if b = 1 + (b - 2) + 1 then QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + (b - 2) + 1) * (1 + (b - 2) + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero) =
            QRat.mkPos ((8192 * q' * q' : Nat) : Int) (b * b) (Nat.mul_pos (by dsimp only [b] at hb0 ⊢; omega) (by dsimp only [b] at hb0 ⊢; omega)) := by
          simp [hidx]
        rw [heqt] at hhit
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.eqv_trans (QRat.zero_add_eqv _) (QRat.zero_add_eqv _)))
          (QRat.add_le_add (QRat.le_refl QRat.zero) (QRat.add_le_add hnn1 hhit))
  have hsumG : rSum (List.range (q - 1)) G ≤ S0 + (S1 + S2) := by
    have hs := rSum_le_rSum (List.range (q - 1)) hpt_G
    have ha1 := rSum_add (List.range (q - 1))
      (fun h => if circDist q' (c * (h + 1)) = 0 then QRat.ofNat (q * q) else QRat.zero)
      (fun h => (if circDist q' (c * (h + 1)) = 1 then QRat.ofNat (8192 * q' * q') else QRat.zero) +
        rSum (List.range q') (fun t => if circDist q' (c * (h + 1)) = 1 + t + 1 then
          QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero))
    have ha2 := rSum_add (List.range (q - 1))
      (fun h => if circDist q' (c * (h + 1)) = 1 then QRat.ofNat (8192 * q' * q') else QRat.zero)
      (fun h => rSum (List.range q') (fun t => if circDist q' (c * (h + 1)) = 1 + t + 1 then
        QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero))
    have hsw := rSum_swap (List.range (q - 1)) (List.range q')
      (fun h t => if circDist q' (c * (h + 1)) = 1 + t + 1 then
        QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega)) else QRat.zero)
    exact QRat.le_of_eqv_right hs (QRat.eqv_trans ha1 (QRat.eqv_add_congr (QRat.eqv_refl S0)
      (QRat.eqv_trans ha2 (QRat.eqv_add_congr (QRat.eqv_refl S1) hsw))))
  -- Bound S0 ≤ g * q^2!
  have hS0 : S0 ≤ QRat.ofNat (g * (q * q)) := by
    have heq : S0 ≈q rSum (List.range (q - 1)) (fun h => if ((h + 1) % q' == 0) = true then QRat.ofNat (q * q) else QRat.zero) := by
      apply rSum_eqv_congr; intro h _
      have hiff : circDist q' (c * (h + 1)) = 0 ↔ (h + 1) % q' = 0 := by
        rw [circDist_eq_zero_iff hq'_pos]
        constructor
        · intro h0; exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_c) (Nat.dvd_of_mod_eq_zero h0))
        · intro h0; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨td, htd⟩; exact Nat.mod_eq_zero_of_dvd ⟨c * td, by rw [htd]; grind⟩
      by_cases h0 : (h + 1) % q' = 0
      · simp [h0, hiff.mpr h0]; exact QRat.eqv_refl _
      · have hne : circDist q' (c * (h + 1)) ≠ 0 := fun hc => h0 (hiff.mp hc)
        simp [h0, hne]; exact QRat.eqv_refl _
    have h2 := hrSum_ite (List.range (q - 1)) (fun h => (h + 1) % q' == 0) (QRat.ofNat (q * q))
    have hcnt : ((List.range (q - 1)).filter (fun h => (h + 1) % q' == 0)).length ≤ g := by
      have h1' := count_pos_multiples_lt q q' hq'_pos
      have hqg' : q / q' = g := by rw [← hqg, Nat.mul_div_cancel g (by omega : 0 < q')]
      omega
    refine QRat.le_of_eqv_left (QRat.eqv_trans heq h2) ?_
    unfold QRat.ofNat
    change (((List.range (q - 1)).filter (fun h => (h + 1) % q' == 0)).length : Int) * ((q * q : Nat) : Int) * 1 ≤
      ((g * (q * q) : Nat) : Int) * ((1 * 1 : Nat) : Int)
    have hi := Int.ofNat_le.mpr (Nat.mul_le_mul_right (q * q) hcnt)
    simp only [Int.natCast_mul, Int.natCast_one] at hi ⊢; grind
  -- Count bound for j ≥ 1: ≤ 2 * ((q - 1) / q' + 1) ≤ 4 * g!
  have hcnt_4g : ∀ j, 1 ≤ j →
      ((List.range (q - 1)).filter (fun h => circDist q' (c * (h + 1)) == j)).length ≤ 4 * g := by
    intro j hj
    have h1' := count_coprime_circDist_eq (N := q - 1) hq'_pos hcop_c hj
    have hdiv_le : (q - 1) / q' ≤ g := by
      have hqg' : q / q' = g := by rw [← hqg, Nat.mul_div_cancel g (by omega : 0 < q')]
      exact Nat.le_trans (Nat.div_le_div_right (by omega : q - 1 ≤ q)) (Nat.le_of_eq hqg')
    omega
  -- Notice g * (q' * q') ≤ g * g * (q' * q') = q * q!
  have hgq'2 : g * (q' * q') ≤ q * q := by
    calc g * (q' * q') ≤ g * g * (q' * q') := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right g hg_pos)
      _ = (g * q') * (g * q') := by grind
      _ = q * q := by rw [hqg]
  -- Bound S1 ≤ 32768 * q^2!
  have hS1 : S1 ≤ QRat.ofNat (32768 * (q * q)) := by
    have heq : S1 ≈q rSum (List.range (q - 1)) (fun h => if (circDist q' (c * (h + 1)) == 1) = true then QRat.ofNat (8192 * q' * q') else QRat.zero) :=
      rSum_eqv_congr _ fun h _ => by simp only [beq_iff_eq]; exact QRat.eqv_refl _
    have h2 := hrSum_ite (List.range (q - 1)) (fun h => circDist q' (c * (h + 1)) == 1) (QRat.ofNat (8192 * q' * q'))
    have hcnt := hcnt_4g 1 (by omega)
    refine QRat.le_of_eqv_left (QRat.eqv_trans heq h2) ?_
    unfold QRat.ofNat
    change ((((List.range (q - 1)).filter (fun h => circDist q' (c * (h + 1)) == 1)).length : Int) *
      ((8192 * q' * q' : Nat) : Int)) * 1 ≤ ((32768 * (q * q) : Nat) : Int) * ((1 * 1 : Nat) : Int)
    have hnat : ((List.range (q - 1)).filter (fun h => circDist q' (c * (h + 1)) == 1)).length * (8192 * q' * q') ≤ 32768 * (q * q) := by
      calc _ ≤ (4 * g) * (8192 * q' * q') := Nat.mul_le_mul_right _ hcnt
        _ = 32768 * (g * (q' * q')) := by grind
        _ ≤ 32768 * (q * q) := Nat.mul_le_mul_left 32768 hgq'2
    have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul, Int.natCast_one] at hi ⊢; grind
  -- Bound S2 ≤ 32768 * q^2 via telescoping_inv_sq_sum_le 1 q'!
  have hS2 : S2 ≤ QRat.ofNat (32768 * (q * q)) := by
    have hper : ∀ t ∈ List.range q',
        rSum (List.range (q - 1)) (fun h =>
          if circDist q' (c * (h + 1)) = 1 + t + 1 then
            QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega))
          else QRat.zero) ≤
        QRat.ofNat (32768 * (q * q)) * QRat.mkPos 1 ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega)) := by
      intro t _
      let C := QRat.mkPos ((8192 * q' * q' : Nat) : Int) ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega))
      have h1' : rSum (List.range (q - 1)) (fun h => if circDist q' (c * (h + 1)) = 1 + t + 1 then C else QRat.zero) ≈q
          rSum (List.range (q - 1)) (fun h => if (circDist q' (c * (h + 1)) == 1 + t + 1) = true then C else QRat.zero) :=
        rSum_eqv_congr _ fun _ _ => by simp only [beq_iff_eq]; exact QRat.eqv_refl _
      have h2 := hrSum_ite (List.range (q - 1)) (fun h => circDist q' (c * (h + 1)) == 1 + t + 1) C
      have hcnt := hcnt_4g (1 + t + 1) (by omega)
      refine QRat.le_of_eqv_left (QRat.eqv_trans h1' h2) ?_
      dsimp only [C]; unfold QRat.ofNat QRat.mkPos
      change ((((List.range (q - 1)).filter (fun h => circDist q' (c * (h + 1)) == 1 + t + 1)).length : Int) *
          ((8192 * q' * q' : Nat) : Int)) * ((1 * ((1 + t + 1) * (1 + t + 1)) : Nat) : Int) ≤
        (((32768 * (q * q) : Nat) : Int) * 1) * ((1 * ((1 + t + 1) * (1 + t + 1)) : Nat) : Int)
      have hnat : ((List.range (q - 1)).filter (fun h => circDist q' (c * (h + 1)) == 1 + t + 1)).length * (8192 * q' * q') ≤
          32768 * (q * q) := by
        calc _ ≤ (4 * g) * (8192 * q' * q') := Nat.mul_le_mul_right _ hcnt
          _ = 32768 * (g * (q' * q')) := by grind
          _ ≤ 32768 * (q * q) := Nat.mul_le_mul_left 32768 hgq'2
      have hi := Int.ofNat_le.mpr hnat
      have hd_nn : (0 : Int) ≤ (((1 + t + 1) * (1 + t + 1) : Nat) : Int) := Int.natCast_nonneg _
      have hsc := Int.mul_le_mul_of_nonneg_right hi hd_nn
      simp only [Int.natCast_mul, Int.natCast_one] at hsc ⊢; grind
    have hs1 := rSum_le_rSum (List.range q') hper
    have hs2 := rSum_mul_left (List.range q') (QRat.ofNat (32768 * (q * q)))
      (fun t => QRat.mkPos 1 ((1 + t + 1) * (1 + t + 1)) (Nat.mul_pos (by omega) (by omega)))
    have htel := telescoping_inv_sq_sum_le 1 q' (by omega)
    have h11 : QRat.ofNat (32768 * (q * q)) * QRat.mkPos 1 1 (by omega) ≈q QRat.ofNat (32768 * (q * q)) :=
      QRat.mul_one_eqv _
    exact QRat.le_of_eqv_right (QRat.le_trans (QRat.le_of_eqv_right hs1 hs2)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) htel)) h11
  -- Sum S0 + S1 + S2 ≤ (g + 65536) * q^2!
  have htot := QRat.le_trans h1 (QRat.le_trans hsumG (QRat.add_le_add hS0 (QRat.add_le_add hS1 hS2)))
  refine QRat.le_trans htot ?_
  unfold QRat.ofNat
  change (((g * (q * q) : Nat) : Int) * ((1 * 1 : Nat) : Int) +
    (((32768 * (q * q) : Nat) : Int) * 1 + ((32768 * (q * q) : Nat) : Int) * 1) * 1) * 1 ≤
    (((g + 65536) * (q * q) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind

/-- Pure-`Nat` sum of `gcd(q, c * h_1 * ... * h_m)` over `(h_1, ..., h_m) ∈ [1, q)^m`:
    bounded by `c * (divisorCount q) ^ m * q ^ m` for all `m ≥ 0`, `q ≥ 1`, `c ≥ 1`! -/
def sumGcdProd (q : Nat) : Nat → Nat → Nat
  | 0, c => Nat.gcd q c
  | m + 1, c =>
    ((List.range (q - 1)).map (fun h => sumGcdProd q m (c * (h + 1)))).foldl (· + ·) 0

theorem sumGcdProd_le (q : Nat) (hq : 1 ≤ q) :
    ∀ m c, 1 ≤ c → sumGcdProd q m c ≤ c * (divisorCount q) ^ m * q ^ m := by
  intro m; induction m with
  | zero =>
    intro c _
    simp only [sumGcdProd, Nat.pow_zero, Nat.mul_one]
    exact Nat.gcd_le_right q (by omega)
  | succ r ih =>
    intro c hc
    unfold sumGcdProd
    -- Wait: gcd(q, c * H) ≤ c * gcd(q, H), OR prove directly by induction on m!
    -- Even better: directly show sumGcdProd q (r+1) c ≤ sum over d ∣ q of d * countPosProdDvd (r+1) q (c'...)!
    -- WAIT: look at the 5-line direct induction on r using gcd(q, c * (h+1)) = g * gcd(q/g, (c/g)*(h+1))!
    -- Wait: for ANY q, c, h: Nat.gcd q (c * H) ≤ Nat.gcd q c * Nat.gcd q H? YES!
    -- Even simpler: prove `∀ c, sumGcdProd q m c ≤ Nat.gcd q c * (divisorCount q)^m * q^m`?!
    -- CHECK THE INDUCTION STEP FOR `sumGcdProd q (r+1) c ≤ gcd(q, c) * (divisorCount q)^(r+1) * q^(r+1)`!!
    -- By IH on `sumGcdProd q r (c * (h+1))`:
    -- `sumGcdProd q r (c * (h+1)) ≤ gcd(q, c * (h+1)) * (divisorCount q)^r * q^r`!
    -- Now use `gcd(q, c * (h+1)) ≤ gcd(q, c) * gcd(q, h+1)`!
    -- AND we ALREADY know `∑_{h=1}^{q-1} gcd(q, h+1) ≤ divisorCount q * q`!!
    -- MULTIPLY THEM:
    -- `∑_{h=1}^{q-1} gcd(q, c) * gcd(q, h+1) * (divisorCount q)^r * q^r`
    -- `≤ gcd(q, c) * (divisorCount q * q) * (divisorCount q)^r * q^r = gcd(q, c) * (divisorCount q)^(r+1) * q^(r+1)`!!
    -- OH!! MY!! GOD!! THAT IS A 10-LINE PROOF WITH ZERO `countPosDiv` NEEDED!!
    have hstrong : ∀ m c, sumGcdProd q m c ≤ Nat.gcd q c * (divisorCount q) ^ m * q ^ m := by
      intro m; induction m with
      | zero => intro c; simp [sumGcdProd]
      | succ s ihs =>
        intro c
        unfold sumGcdProd
        -- Helper: gcd(q, c * x) ≤ gcd(q, c) * gcd(q, x)!
        have hgcd_submul : ∀ x, Nat.gcd q (c * x) ≤ Nat.gcd q c * Nat.gcd q x := by
          intro x
          let g1 := Nat.gcd q c
          have hg1_pos : 1 ≤ g1 := Nat.gcd_pos_of_pos_left c (by omega)
          let q1 := q / g1
          let c1 := c / g1
          have hq1 : g1 * q1 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q c)
          have hc1 : g1 * c1 = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right q c)
          have hcop1 : Nat.gcd q1 c1 = 1 := by
            have hm := Nat.gcd_mul_left g1 q1 c1; rw [hq1, hc1] at hm
            have : g1 * 1 = g1 * Nat.gcd q1 c1 := by rw [Nat.mul_one]; exact hm
            exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g1) this).symm
          have heq : Nat.gcd q (c * x) = g1 * Nat.gcd q1 (c1 * x) := by
            conv => lhs; rw [← hq1, ← hc1, Nat.mul_assoc]
            exact Nat.gcd_mul_left g1 q1 (c1 * x)
          have hdiv : Nat.gcd q1 (c1 * x) ∣ Nat.gcd q x := by
            have hd1 : Nat.gcd q1 (c1 * x) ∣ q1 := Nat.gcd_dvd_left _ _
            have hd2 : Nat.gcd q1 (c1 * x) ∣ c1 * x := Nat.gcd_dvd_right _ _
            have hcop2 : Nat.Coprime (Nat.gcd q1 (c1 * x)) c1 := Nat.Coprime.coprime_dvd_left hd1 hcop1
            have hdx : Nat.gcd q1 (c1 * x) ∣ x := Nat.Coprime.dvd_of_dvd_mul_left hcop2 hd2
            have hdq : Nat.gcd q1 (c1 * x) ∣ q := Nat.dvd_trans hd1 ⟨g1, by rw [Nat.mul_comm]; exact hq1.symm⟩
            exact Nat.dvd_gcd hdq hdx
          rw [heq]
          exact Nat.mul_le_mul_left g1 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (by omega)) hdiv)
        have h1 := foldl_add_le_of_le (List.range (q - 1))
          (fun h => sumGcdProd q s (c * (h + 1)))
          (fun h => Nat.gcd q (h + 1) * (Nat.gcd q c * (divisorCount q) ^ s * q ^ s))
          (fun h _ => by
            have ha := ihs (c * (h + 1))
            have hb := hgcd_submul (h + 1)
            have hc' := Nat.mul_le_mul_right ((divisorCount q) ^ s * q ^ s) hb
            calc sumGcdProd q s (c * (h + 1))
                ≤ Nat.gcd q (c * (h + 1)) * (divisorCount q) ^ s * q ^ s := ha
              _ = Nat.gcd q (c * (h + 1)) * ((divisorCount q) ^ s * q ^ s) := Nat.mul_assoc _ _ _
              _ ≤ (Nat.gcd q c * Nat.gcd q (h + 1)) * ((divisorCount q) ^ s * q ^ s) := hc'
              _ = Nat.gcd q (h + 1) * (Nat.gcd q c * (divisorCount q) ^ s * q ^ s) := by grind)
        have hfac : ∀ (l : List Nat) (f : Nat → Nat) (C : Nat),
            (l.map (fun h => f h * C)).foldl (· + ·) 0 = (l.map f).foldl (· + ·) 0 * C := by
          intro l f C; induction l with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
            rw [foldl_add_shift (xs.map (fun h => f h * C)), foldl_add_shift (xs.map f), Nat.add_mul, ihx]
        rw [hfac] at h1
        -- Bound ∑_{h=0}^{q-2} gcd(q, h+1) ≤ divisorCount q * q!
        let Dq := (List.range q).filter (fun x => q % (x + 1) == 0)
        have hgcd_sum : ((List.range (q - 1)).map (fun h => Nat.gcd q (h + 1))).foldl (· + ·) 0 ≤ divisorCount q * q := by
          have hpt : ∀ h ∈ List.range (q - 1),
              Nat.gcd q (h + 1) ≤ (Dq.map (fun x => if (h + 1) % (x + 1) == 0 then x + 1 else 0)).foldl (· + ·) 0 := by
            intro h _
            let g0 := Nat.gcd q (h + 1)
            have hg0_pos : 1 ≤ g0 := Nat.gcd_pos_of_pos_left _ (by omega)
            have hg0_le : g0 ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q (h + 1))
            have hg0_mem : g0 - 1 ∈ Dq := by
              dsimp only [Dq]; rw [List.mem_filter, List.mem_range, beq_iff_eq]
              exact ⟨by omega, by rw [show g0 - 1 + 1 = g0 by omega]; exact Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left q (h + 1))⟩
            have hmem_le : ∀ (l : List Nat) (f : Nat → Nat) (a : Nat), a ∈ l → f a ≤ (l.map f).foldl (· + ·) 0 := by
              intro l f a hm; induction l with
              | nil => cases hm
              | cons y ys ihy =>
                simp only [List.map_cons, List.foldl_cons, Nat.zero_add]; rw [foldl_add_shift]
                rcases List.mem_cons.mp hm with rfl | hr
                · omega
                · have := ihy hr; omega
            have h2 := hmem_le Dq (fun x => if (h + 1) % (x + 1) == 0 then x + 1 else 0) (g0 - 1) hg0_mem
            rw [show g0 - 1 + 1 = g0 by omega] at h2
            have hmod : (h + 1) % g0 = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right q (h + 1))
            simpa [beq_iff_eq, hmod] using h2
          have hsum1 := foldl_add_le_of_le (List.range (q - 1)) _ _ hpt
          have hswap : ∀ (la lb : List Nat) (F : Nat → Nat → Nat),
              (la.map (fun a => (lb.map (fun b => F a b)).foldl (· + ·) 0)).foldl (· + ·) 0 =
              (lb.map (fun b => (la.map (fun a => F a b)).foldl (· + ·) 0)).foldl (· + ·) 0 := by
            intro la lb F; induction la with
            | nil =>
              simp only [List.map_nil, List.foldl_nil]
              have h0 : ∀ l : List Nat, (l.map (fun _ => 0)).foldl (· + ·) 0 = 0 := by
                intro l; induction l with | nil => rfl | cons _ xs ihs => simp only [List.map_cons, List.foldl_cons, Nat.zero_add]; exact ihs
              exact (h0 lb).symm
            | cons a as iha =>
              simp only [List.map_cons, List.foldl_cons, Nat.zero_add]; rw [foldl_add_shift, iha]
              have hadd_m : ∀ (l : List Nat) (f g : Nat → Nat),
                  (l.map (fun b => f b + g b)).foldl (· + ·) 0 = (l.map f).foldl (· + ·) 0 + (l.map g).foldl (· + ·) 0 := by
                intro l f g; induction l with
                | nil => simp
                | cons y ys ihy =>
                  simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
                  rw [foldl_add_shift (ys.map (fun b => f b + g b)), foldl_add_shift (ys.map f), foldl_add_shift (ys.map g), ihy]; omega
              have hcg : lb.map (fun b => List.foldl (· + ·) (F a b) (List.map (fun x => F x b) as)) =
                  lb.map (fun b => F a b + List.foldl (· + ·) 0 (List.map (fun x => F x b) as)) :=
                List.map_congr_left (fun b _ => foldl_add_shift _ (F a b))
              rw [hcg, hadd_m]
          rw [hswap] at hsum1
          have hinner : ∀ x ∈ Dq, ((List.range (q - 1)).map (fun h => if (h + 1) % (x + 1) == 0 then x + 1 else 0)).foldl (· + ·) 0 ≤ q := by
            intro x _
            have hlm : ∀ l : List Nat,
                (l.map (fun h => if (h + 1) % (x + 1) == 0 then x + 1 else 0)).foldl (· + ·) 0 =
                (l.filter (fun h => (h + 1) % (x + 1) == 0)).length * (x + 1) := by
              intro l; induction l with
              | nil => simp
              | cons y ys ihy =>
                simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.filter_cons]; rw [foldl_add_shift, ihy]
                cases ((y + 1) % (x + 1) == 0) <;> simp [Nat.succ_mul] <;> omega
            rw [hlm, Nat.mul_comm]
            exact Nat.le_trans (Nat.mul_le_mul_left (x + 1) (count_pos_multiples_lt q (x + 1) (by omega))) (Nat.mul_div_le q (x + 1))
          have hsum2 := foldl_add_le_of_le Dq _ (fun _ => q) hinner
          have hcDq : (Dq.map (fun _ => q)).foldl (· + ·) 0 = Dq.length * q := by
            have hgen : ∀ l : List Nat, (l.map (fun _ => q)).foldl (· + ·) 0 = l.length * q := by
              intro l; induction l with
              | nil => simp
              | cons _ xs ihx => simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]; rw [foldl_add_shift, ihx]; omega
            exact hgen Dq
          rw [hcDq] at hsum2
          exact Nat.le_trans hsum1 hsum2
        calc ((List.range (q - 1)).map (fun h => sumGcdProd q s (c * (h + 1)))).foldl (· + ·) 0
            ≤ ((List.range (q - 1)).map (fun h => Nat.gcd q (h + 1))).foldl (· + ·) 0 * (Nat.gcd q c * (divisorCount q) ^ s * q ^ s) := h1
          _ ≤ (divisorCount q * q) * (Nat.gcd q c * (divisorCount q) ^ s * q ^ s) := Nat.mul_le_mul_right _ hgcd_sum
          _ = Nat.gcd q c * (divisorCount q) ^ (s + 1) * q ^ (s + 1) := by
              rw [Nat.pow_succ (divisorCount q) s, Nat.pow_succ q s]; grind
    have hfin := hstrong (r + 1) c
    exact Nat.le_trans hfin (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.gcd_le_right q (by omega))))

/-- Recursive lifting of `regime3_inner_h_sum` across all `k - 2` outer differencing variables! -/
private theorem regime3_weylDiffSum_block {k P E q r a u : Nat}
    (hk : 2 ≤ k) (hP : 128 ≤ P) (hE : P * P ≤ E) (R : RatRootOfUnity P E)
    (hq1 : 1 ≤ q) (hqP : q ≤ P) (hcop : Nat.gcd a q = 1)
    (hΔ : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * (fact k * q ^ (k - 1)) ≤ P) :
    weylDiffSum R.ω P (k - 1) q (fun j => r * (1 * j + q * u) ^ k) ≤
      QRat.ofNat ((fact k * (divisorCount q) ^ (k - 2) + 65536) * q ^ k) := by
  let f0 : Nat → Nat := fun j => r * (1 * j + q * u) ^ k
  -- General induction on `m` remaining outer steps (with accumulated prefix `pref` of length `k - 2 - m`,
  -- so `pref.length + m + 1 = k - 1`)!
  have hgen : ∀ (m : Nat) (pref : List Nat) (L : Nat),
      pref.length + m + 1 = k - 1 → L ≤ q → (∀ h ∈ pref, 1 ≤ h ∧ h < q) →
      weylDiffSum R.ω P (m + 1) L (fwdDiffList f0 pref) ≤
        QRat.ofNat ((sumGcdProd q m (fact k * prodNat pref) + 65536 * q ^ m) * (q * q)) := by
    intro m; induction m with
    | zero =>
      intro pref L hlen hLq hmem
      unfold weylDiffSum sumGcdProd
      simp only [Nat.pow_zero, Nat.mul_one]
      have hpref_len : pref.length = k - 2 := by omega
      -- For each h < L - 1, fwdDiff (fwdDiffList f0 pref) (h+1) = fwdDiffList f0 (pref ++ [h+1])!
      have hfwd_app : ∀ (f : Nat → Nat) (l : List Nat) (h : Nat),
          fwdDiff (fwdDiffList f l) h = fwdDiffList f (l ++ [h]) := by
        intro f l h; induction l generalizing f with
        | nil => rfl
        | cons x xs ihx => simp only [fwdDiffList, List.cons_append]; exact ihx (fwdDiff f x)
      have hprod_app : ∀ (l : List Nat) (h : Nat), prodNat (l ++ [h]) = prodNat l * h := by
        intro l h; induction l with
        | nil => simp [prodNat]
        | cons x xs ihx => simp only [List.cons_append, prodNat, ihx, Nat.mul_assoc]
      have hlin_each : ∀ h : Nat, ∃ C : Nat, ∀ x : Nat,
          fwdDiff (fwdDiffList f0 pref) (h + 1) x = C + (r * (fact k * prodNat pref) * (h + 1)) * x := by
        intro h
        have hlen_app : (pref ++ [h + 1]).length = k - 1 := by simp [hpref_len]; omega
        rcases affine_pow_fwdDiffList_linear hk r 1 (q * u) (pref ++ [h + 1]) hlen_app with ⟨C, hC⟩
        refine ⟨C, fun x => ?_⟩
        rw [hfwd_app f0 pref (h + 1), hC x, hprod_app, Nat.one_pow, Nat.mul_one]
        congr 1; grind
      -- Use Classical.choose on hlin_each to get C_of : Nat → Nat!
      let C_of : Nat → Nat := fun h => Classical.choose (hlin_each h)
      have hC_spec : ∀ h x, fwdDiff (fwdDiffList f0 pref) (h + 1) x = C_of h + (r * (fact k * prodNat pref) * (h + 1)) * x :=
        fun h => Classical.choose_spec (hlin_each h)
      have hrew : rSum (List.range (L - 1)) (fun h => (weylSum R.ω P (L - (h + 1)) (fwdDiff (fwdDiffList f0 pref) (h + 1))).normSq) =
          rSum (List.range (L - 1)) (fun h => (weylSum R.ω P (L - (h + 1)) (fun x => C_of h + (r * (fact k * prodNat pref) * (h + 1)) * x)).normSq) := by
        congr 1; funext h; congr 2; funext x; exact hC_spec h x
      simp only [weylDiffSum]
      rw [hrew]
      have hprod_le : prodNat pref ≤ q ^ (k - 2) := by
        have hgl : ∀ l : List Nat, (∀ h ∈ l, h < q) → prodNat l ≤ q ^ l.length := by
          intro l; induction l with
          | nil => intro _; simp [prodNat]
          | cons x xs ihx =>
            intro hm; simp only [prodNat, List.length_cons, Nat.pow_succ, Nat.mul_comm (q ^ xs.length) q]
            exact Nat.mul_le_mul (Nat.le_of_lt (hm x (List.mem_cons_self ..))) (ihx (fun y hy => hm y (List.mem_cons_of_mem x hy)))
        rw [← hpref_len]; exact hgl pref (fun h hh => (hmem h hh).2)
      have hΔ_pref : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * (fact k * prodNat pref * q) ≤ P := by
        have hm_le : fact k * prodNat pref * q ≤ fact k * q ^ (k - 1) := by
          calc fact k * prodNat pref * q ≤ fact k * q ^ (k - 2) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hprod_le)
            _ = fact k * (q ^ (k - 2) * q) := Nat.mul_assoc _ _ _
            _ = fact k * q ^ (k - 1) := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, show k - 2 + 1 = k - 1 by omega]
        exact Nat.le_trans (Nat.mul_le_mul_left _ hm_le) hΔ
      exact regime3_inner_h_sum hP hE R hq1 hqP hcop hLq hΔ_pref C_of (fun h => L - (h + 1)) (fun h => by omega)
    | succ s ihs =>
      intro pref L hlen hLq hmem
      change rSum (List.range (L - 1)) (fun h => weylDiffSum R.ω P (s + 1) (L - (h + 1)) (fwdDiff (fwdDiffList f0 pref) (h + 1))) ≤ _
      have hfwd_app : ∀ (f : Nat → Nat) (l : List Nat) (h : Nat),
          fwdDiff (fwdDiffList f l) h = fwdDiffList f (l ++ [h]) := by
        intro f l h; induction l generalizing f with
        | nil => rfl
        | cons x xs ihx => simp only [fwdDiffList, List.cons_append]; exact ihx (fwdDiff f x)
      have hprod_app : ∀ (l : List Nat) (h : Nat), prodNat (l ++ [h]) = prodNat l * h := by
        intro l h; induction l with
        | nil => simp [prodNat]
        | cons x xs ihx => simp only [List.cons_append, prodNat, ihx, Nat.mul_assoc]
      have hterm : ∀ h ∈ List.range (L - 1),
          weylDiffSum R.ω P (s + 1) (L - (h + 1)) (fwdDiff (fwdDiffList f0 pref) (h + 1)) ≤
          QRat.ofNat ((sumGcdProd q s (fact k * prodNat pref * (h + 1)) + 65536 * q ^ s) * (q * q)) := by
        intro h hh; rw [List.mem_range] at hh
        rw [hfwd_app f0 pref (h + 1)]
        have hrec := ihs (pref ++ [h + 1]) (L - (h + 1)) (by simp; omega) (by omega) (by
          intro x hx; rcases List.mem_append.mp hx with hp | hl
          · exact hmem x hp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact ⟨by omega, by omega⟩)
        rw [hprod_app, ← Nat.mul_assoc (fact k) (prodNat pref) (h + 1)] at hrec; exact hrec
      have h1 := rSum_le_rSum (List.range (L - 1)) hterm
      -- Extend range (L - 1) to range (q - 1)!
      have hext : rSum (List.range (L - 1)) (fun h => QRat.ofNat ((sumGcdProd q s (fact k * prodNat pref * (h + 1)) + 65536 * q ^ s) * (q * q))) ≤
          rSum (List.range (q - 1)) (fun h => QRat.ofNat ((sumGcdProd q s (fact k * prodNat pref * (h + 1)) + 65536 * q ^ s) * (q * q))) := by
        let F := fun h => QRat.ofNat ((sumGcdProd q s (fact k * prodNat pref * (h + 1)) + 65536 * q ^ s) * (q * q))
        have hsp : ∀ u v, rSum (List.range u) F ≤ rSum (List.range (u + v)) F := by
          intro u v; induction v with
          | zero => simp; exact QRat.le_refl _
          | succ t iht =>
            rw [← Nat.add_assoc, List.range_succ]; have ha := rSum_append (List.range (u + t)) [u + t] F; simp only [rSum] at ha
            exact QRat.le_trans iht (QRat.le_of_eqv_right
              (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
                (QRat.add_le_add (QRat.le_refl _) (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (qrat_ofNat_nonneg _) (QRat.le_refl _)))))
              (QRat.eqv_symm ha))
        rw [show q - 1 = (L - 1) + ((q - 1) - (L - 1)) by omega]; exact hsp _ _
      -- Collapse rSum of QRat.ofNat into QRat.ofNat of foldl!
      have hrSum_ofNat : ∀ (l : List Nat) (f : Nat → Nat),
          rSum l (fun x => QRat.ofNat (f x)) ≈q QRat.ofNat ((l.map f).foldl (· + ·) 0) := by
        intro l f; induction l with
        | nil => exact QRat.eqv_refl _
        | cons x xs ihx =>
          simp only [rSum, List.map_cons, List.foldl_cons, Nat.zero_add]; rw [foldl_add_shift]
          have s1 := QRat.eqv_add_congr (QRat.eqv_refl (QRat.ofNat (f x))) ihx
          have s2 : QRat.ofNat (f x) + QRat.ofNat ((xs.map f).foldl (· + ·) 0) ≈q QRat.ofNat (f x + (xs.map f).foldl (· + ·) 0) := by
            unfold QRat.eqv QRat.ofNat
            change ((f x : Int) * 1 + (((xs.map f).foldl (· + ·) 0 : Nat) : Int) * 1) * 1 =
              (((f x + (xs.map f).foldl (· + ·) 0 : Nat) : Int)) * ((1 * 1 : Nat) : Int)
            simp only [Int.natCast_add]; grind
          exact QRat.eqv_trans s1 s2
      have hcol := hrSum_ofNat (List.range (q - 1)) (fun h => (sumGcdProd q s (fact k * prodNat pref * (h + 1)) + 65536 * q ^ s) * (q * q))
      refine QRat.le_trans (QRat.le_trans h1 hext) (QRat.le_of_eqv_left hcol ?_)
      change ((((List.range (q - 1)).map (fun h => (sumGcdProd q s (fact k * prodNat pref * (h + 1)) + 65536 * q ^ s) * (q * q))).foldl (· + ·) 0 : Nat) : Int) * 1 ≤
        (((sumGcdProd q (s + 1) (fact k * prodNat pref) + 65536 * q ^ (s + 1)) * (q * q) : Nat) : Int) * 1
      have hfac : ∀ (l : List Nat) (f : Nat → Nat) (C : Nat),
          (l.map (fun h => f h * C)).foldl (· + ·) 0 = (l.map f).foldl (· + ·) 0 * C := by
        intro l f C; induction l with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.foldl_cons, Nat.zero_add]; rw [foldl_add_shift (xs.map (fun h => f h * C)), foldl_add_shift (xs.map f), Nat.add_mul, ihx]
      have hadd_f : ∀ (l : List Nat) (f : Nat → Nat) (C : Nat),
          (l.map (fun h => f h + C)).foldl (· + ·) 0 = (l.map f).foldl (· + ·) 0 + l.length * C := by
        intro l f C; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
          rw [foldl_add_shift (xs.map (fun h => f h + C)), foldl_add_shift (xs.map f), ihx]; omega
      rw [hfac, hadd_f, List.length_range]
      have hnat : ((List.range (q - 1)).map (fun h => sumGcdProd q s (fact k * prodNat pref * (h + 1)))).foldl (· + ·) 0 +
          (q - 1) * (65536 * q ^ s) ≤ sumGcdProd q (s + 1) (fact k * prodNat pref) + 65536 * q ^ (s + 1) := by
        have hq1_le : (q - 1) * (65536 * q ^ s) ≤ 65536 * q ^ (s + 1) := by
          calc (q - 1) * (65536 * q ^ s) ≤ q * (65536 * q ^ s) := Nat.mul_le_mul_right _ (by omega)
            _ = 65536 * (q ^ s * q) := by grind
            _ = 65536 * q ^ (s + 1) := by rw [← Nat.pow_succ]
        change ((List.range (q - 1)).map (fun h => sumGcdProd q s (fact k * prodNat pref * (h + 1)))).foldl (· + ·) 0 +
            (q - 1) * (65536 * q ^ s) ≤
          ((List.range (q - 1)).map (fun h => sumGcdProd q s (fact k * prodNat pref * (h + 1)))).foldl (· + ·) 0 +
            65536 * q ^ (s + 1)
        exact Nat.add_le_add_left hq1_le _
      have := Int.ofNat_le.mpr (Nat.mul_le_mul_right (q * q) hnat); omega
  -- Instantiate hgen at m = k - 2, pref = [], L = q!
  have hres := hgen (k - 2) [] q (by simp; omega) (Nat.le_refl q) (fun _ hm => nomatch hm)
  rw [show k - 2 + 1 = k - 1 by omega] at hres
  simp only [fwdDiffList, prodNat, Nat.mul_one] at hres
  have hsg := sumGcdProd_le q hq1 (k - 2) (fact k) (fact_pos k)
  refine QRat.le_trans hres ?_
  unfold QRat.ofNat
  change (((sumGcdProd q (k - 2) (fact k) + 65536 * q ^ (k - 2)) * (q * q) : Nat) : Int) * 1 ≤
    (((fact k * divisorCount q ^ (k - 2) + 65536) * q ^ k : Nat) : Int) * 1
  have hnat : (sumGcdProd q (k - 2) (fact k) + 65536 * q ^ (k - 2)) * (q * q) ≤
      (fact k * divisorCount q ^ (k - 2) + 65536) * q ^ k := by
    have hqk : q ^ (k - 2) * (q * q) = q ^ k := by
      calc q ^ (k - 2) * (q * q) = (q ^ (k - 2) * q) * q := (Nat.mul_assoc ..).symm
        _ = q ^ (k - 1) * q := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, show k - 2 + 1 = k - 1 by omega]
        _ = q ^ k := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    calc (sumGcdProd q (k - 2) (fact k) + 65536 * q ^ (k - 2)) * (q * q)
        ≤ (fact k * divisorCount q ^ (k - 2) * q ^ (k - 2) + 65536 * q ^ (k - 2)) * (q * q) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right hsg _)
      _ = (fact k * divisorCount q ^ (k - 2) + 65536) * (q ^ (k - 2) * (q * q)) := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ = (fact k * divisorCount q ^ (k - 2) + 65536) * q ^ k := by rw [hqk]
  have := Int.ofNat_le.mpr hnat; omega

/-- Constant for Regime 3: `weylC3 k := 2^(2^(k+1)) * (weylConst (k - 1) * (fact k + 65537))^2 * divConst (2 * k)`. -/
def weylC3 (k : Nat) : Nat :=
  2 ^ (2 ^ (k + 1)) * (weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k)

theorem weylC3_pos (k : Nat) (hk : 2 ≤ k) : 1 ≤ weylC3 k :=
  Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ 2 (by omega))
    (Nat.one_le_pow 2 _ (Nat.mul_pos (weylConst_pos (k - 1)) (by omega))))
    (divConst_pos (2 * k) (by omega))

/-- **REGIME 3 (`1 ≤ q`, `q^4 ≤ M`, `2 * Δ * fact k * q^(k-1) ≤ P`):**
    Direct block Weyl decay `1 / q` with ZERO modulus switching and ZERO `log M`!
    `qPow (weylSum R.ω P M (fun d => r * d^k)).normSq (2^k) ≤ weylC3 k * M^(2 * 2^k) / q`! -/
theorem weyl_regime3_medium_q {k P E M r q a : Nat} (hk : 2 ≤ k) (hP : 128 ≤ P) (hE : P * P ≤ E)
    (R : RatRootOfUnity P E) (hMP : 2 * M ≤ P)
    (hq1 : 1 ≤ q) (hq4 : q ^ 4 ≤ M) (hcop : Nat.gcd a q = 1)
    (hΔ : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * (fact k * q ^ (k - 1)) ≤ P) :
    qPow (weylSum R.ω P M (fun d => r * d ^ k)).normSq (2 ^ k) ≤
      QRat.mkPos ((weylC3 k * M ^ (2 * 2 ^ k) : Nat) : Int) q (by omega) := by
  let U := M / q
  have hq_le_M : q ≤ M := by
    calc q = q ^ 1 := (Nat.pow_one q).symm
      _ ≤ q ^ 4 := Nat.pow_le_pow_right hq1 (by omega)
      _ ≤ M := hq4
  have hqP : q ≤ P := by omega
  have hE_4q2 : 4 * q * q ≤ E := by
    have h1 : 4 * q * q ≤ 4 * M * M := by have := Nat.mul_le_mul hq_le_M hq_le_M; grind
    have h2 : 4 * M * M ≤ P * P := by have := Nat.mul_le_mul hMP hMP; grind
    exact Nat.le_trans (Nat.le_trans h1 h2) hE
  have hqU_le_M : q * U ≤ M := Nat.mul_div_le M q
  -- Single-block bound for EVERY u < U:
  let C_blk := (weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k)
  have hblk_bd : ∀ u ∈ List.range U,
      qPow (weylSum R.ω P q (fun j => r * (q * u + j) ^ k)).normSq (2 ^ k) ≤
        QRat.ofNat (C_blk * q ^ (2 * 2 ^ k - 1)) := by
    intro u _
    have hfun : (fun j => r * (q * u + j) ^ k) = (fun j => r * (1 * j + q * u) ^ k) := by
      funext j; simp [Nat.add_comm]
    rw [hfun]
    have hiter := weyl_differencing_iterated (by omega : 3 ≤ P) hq1 hE_4q2 R (k - 1) q
      (fun j => r * (1 * j + q * u) ^ k) (Nat.le_refl q)
      (fun hs _ x y hxy => affine_pow_fwdDiffList_mono r 1 (q * u) k hs x y hxy)
    have hdiff := regime3_weylDiffSum_block (u := u) hk hP hE R hq1 hqP hcop hΔ
    have hqk_eq : q ^ (k - 1 + 1) = q ^ k := by rw [Nat.sub_add_cancel (by omega)]
    have h2k_eq : 2 ^ (k - 1 + 1) = 2 ^ k := by rw [Nat.sub_add_cancel (by omega)]
    have hk2_eq : k - 1 + 2 = k + 1 := by omega
    rw [hqk_eq, h2k_eq, hk2_eq] at hiter
    have hstep1 := QRat.le_trans hiter (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _)
      (QRat.add_le_add (QRat.le_refl _) hdiff))
    -- Collapse RHS to a single QRat.ofNat and square both sides!
    have h2k_ge : k + 1 ≤ 2 ^ k := by
      have hgen : ∀ n, n + 1 ≤ 2 ^ n := by
        intro n; induction n with | zero => decide | succ m ihm => rw [Nat.pow_succ]; omega
      exact hgen k
    have hq_comb : q ^ (2 ^ k - (k + 1)) * q ^ k = q ^ (2 ^ k - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have htau_ge : 1 ≤ (divisorCount q) ^ (k - 2) := Nat.one_le_pow _ _ (divisorCount_pos hq1)
    have hlin_nat : QRat.ofNat (weylConst (k - 1) * q ^ (2 ^ k - (k + 1))) *
        (QRat.ofNat (q ^ k) + QRat.ofNat ((fact k * divisorCount q ^ (k - 2) + 65536) * q ^ k)) ≤
        QRat.ofNat (weylConst (k - 1) * (fact k + 65537) * divisorCount q ^ (k - 2) * q ^ (2 ^ k - 1)) := by
      unfold QRat.ofNat
      change (((weylConst (k - 1) * q ^ (2 ^ k - (k + 1)) : Nat) : Int) *
        (((q ^ k : Nat) : Int) * 1 + (((fact k * divisorCount q ^ (k - 2) + 65536) * q ^ k : Nat) : Int) * 1)) * 1 ≤
        ((weylConst (k - 1) * (fact k + 65537) * divisorCount q ^ (k - 2) * q ^ (2 ^ k - 1) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      have hnat : weylConst (k - 1) * q ^ (2 ^ k - (k + 1)) * (q ^ k + (fact k * divisorCount q ^ (k - 2) + 65536) * q ^ k) ≤
          weylConst (k - 1) * (fact k + 65537) * divisorCount q ^ (k - 2) * q ^ (2 ^ k - 1) := by
        have h1 : 1 + (fact k * divisorCount q ^ (k - 2) + 65536) ≤ (fact k + 65537) * divisorCount q ^ (k - 2) := by
          calc 1 + (fact k * divisorCount q ^ (k - 2) + 65536)
              = fact k * divisorCount q ^ (k - 2) + 65537 * 1 := by omega
            _ ≤ fact k * divisorCount q ^ (k - 2) + 65537 * divisorCount q ^ (k - 2) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left 65537 htau_ge) _
            _ = (fact k + 65537) * divisorCount q ^ (k - 2) := (Nat.add_mul ..).symm
        have hdist : q ^ k + (fact k * divisorCount q ^ (k - 2) + 65536) * q ^ k =
            (1 + (fact k * divisorCount q ^ (k - 2) + 65536)) * q ^ k := by
          rw [Nat.add_mul 1, Nat.one_mul]
        calc weylConst (k - 1) * q ^ (2 ^ k - (k + 1)) * (q ^ k + (fact k * divisorCount q ^ (k - 2) + 65536) * q ^ k)
            = weylConst (k - 1) * q ^ (2 ^ k - (k + 1)) * ((1 + (fact k * divisorCount q ^ (k - 2) + 65536)) * q ^ k) := by rw [hdist]
          _ = weylConst (k - 1) * (1 + (fact k * divisorCount q ^ (k - 2) + 65536)) * (q ^ (2 ^ k - (k + 1)) * q ^ k) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (q ^ (2 ^ k - (k + 1))), ← Nat.mul_assoc]
          _ ≤ weylConst (k - 1) * ((fact k + 65537) * divisorCount q ^ (k - 2)) * q ^ (2 ^ k - 1) := by
              rw [hq_comb]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
          _ = weylConst (k - 1) * (fact k + 65537) * divisorCount q ^ (k - 2) * q ^ (2 ^ k - 1) := by
              rw [Nat.mul_assoc (weylConst (k - 1)) (fact k + 65537)]
      have hi := Int.ofNat_le.mpr hnat
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.mul_one] at hi ⊢
      exact hi
    have hhalf := QRat.le_trans hstep1 hlin_nat
    -- Square both sides: 2^(k-1) * 2 = 2^k!
    have hsq_lhs : qPow (weylSum R.ω P q (fun j => r * (1 * j + q * u) ^ k)).normSq (2 ^ k) ≈q
        qPow (qPow (weylSum R.ω P q (fun j => r * (1 * j + q * u) ^ k)).normSq (2 ^ (k - 1))) 2 := by
      have heq : 2 ^ (k - 1) * 2 = 2 ^ k := by
        rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [← heq]; exact QRat.eqv_symm (qPow_pow_eqv _ _ 2)
    have hsq := QRat.le_of_eqv_left hsq_lhs (qPow_mono (qPow_nonneg (GaussRat.normSq_nonneg _) _) hhalf 2)
    refine QRat.le_trans hsq (QRat.le_of_eqv_left (qPow_ofNat_eqv _ 2) ?_)
    unfold QRat.ofNat
    change (((weylConst (k - 1) * (fact k + 65537) * divisorCount q ^ (k - 2) * q ^ (2 ^ k - 1)) ^ 2 : Nat) : Int) * 1 ≤
      ((C_blk * q ^ (2 * 2 ^ k - 1) : Nat) : Int) * 1
    -- Use divisor_count_le_pow_root at t = 2 * k!
    have hdiv := divisor_count_le_pow_root (t := 2 * k) (by omega) hq1
    have htau2 : (divisorCount q ^ (k - 2)) ^ 2 ≤ divConst (2 * k) * q := by
      calc (divisorCount q ^ (k - 2)) ^ 2 = divisorCount q ^ ((k - 2) * 2) := (Nat.pow_mul ..).symm
        _ ≤ divisorCount q ^ (2 * k) := Nat.pow_le_pow_right (divisorCount_pos hq1) (by omega)
        _ ≤ divConst (2 * k) * q := hdiv
    have hq_sq : (q ^ (2 ^ k - 1)) ^ 2 * q = q ^ (2 * 2 ^ k - 1) := by
      rw [← Nat.pow_mul, ← Nat.pow_succ]; congr 1
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); omega
    have hnat : (weylConst (k - 1) * (fact k + 65537) * divisorCount q ^ (k - 2) * q ^ (2 ^ k - 1)) ^ 2 ≤
        C_blk * q ^ (2 * 2 ^ k - 1) := by
      dsimp only [C_blk]
      rw [Nat.mul_pow, Nat.mul_pow]
      calc (weylConst (k - 1) * (fact k + 65537)) ^ 2 * (divisorCount q ^ (k - 2)) ^ 2 * (q ^ (2 ^ k - 1)) ^ 2
          ≤ (weylConst (k - 1) * (fact k + 65537)) ^ 2 * (divConst (2 * k) * q) * (q ^ (2 ^ k - 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htau2)
        _ = (weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k) * ((q ^ (2 ^ k - 1)) ^ 2 * q) := by grind
        _ = (weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k) * q ^ (2 * 2 ^ k - 1) := by rw [hq_sq]
    have := Int.ofNat_le.mpr hnat; omega
  -- Combine all blocks u < U via weylSum_split_blocks_q + qPow2_add_le + rSum_pow2_le!
  have hsp := weylSum_split_blocks_q R.unit (P := P) (M := M) hq1 (fun d => r * d ^ k)
  let Bsum := rSum (List.range U) (fun u => (weylSum R.ω P q (fun j => r * (q * u + j) ^ k)).normSq)
  have hBsum_nn : QRat.zero ≤ Bsum := rSum_nonneg _ (fun _ _ => GaussRat.normSq_nonneg _)
  have h2UB_nn : QRat.zero ≤ QRat.ofNat (2 * U) * Bsum := by
    have h0 : QRat.zero ≈q QRat.ofNat (2 * U) * QRat.zero := by
      unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((2 * U : Nat) : Int) * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hBsum_nn)
  have hp1 := QRat.le_trans (qPow_mono (GaussRat.normSq_nonneg _) hsp (2 ^ k))
    (qPow2_add_le h2UB_nn (qrat_ofNat_nonneg (2 * q * q)) k)
  have hcs := rSum_pow2_le (List.range U) (fun u => (weylSum R.ω P q (fun j => r * (q * u + j) ^ k)).normSq)
    (fun _ _ => GaussRat.normSq_nonneg _) k
  rw [List.length_range] at hcs
  have hsum_pow := rSum_le_of_le_const (List.range U) hblk_bd
  rw [List.length_range] at hsum_pow
  -- Term 1: ((2 * U) * Bsum)^(2^k) ≤ 2^(2^k) * C_blk * M^(2 * 2^k) / q!
  have ht1 : qPow (QRat.ofNat (2 * U) * Bsum) (2 ^ k) ≤
      QRat.mkPos ((2 ^ (2 ^ k) * C_blk * M ^ (2 * 2 ^ k) : Nat) : Int) q (by omega) := by
    have hm := qPow_mul_eqv (QRat.ofNat (2 * U)) Bsum (2 ^ k)
    have hc := qPow_ofNat_eqv (2 * U) (2 ^ k)
    have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hsum_pow)
    have h2 := QRat.le_of_eqv_left (QRat.eqv_trans hm (QRat.eqv_mul_congr hc (QRat.eqv_refl _)))
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) h1)
    refine QRat.le_trans h2 ?_
    unfold QRat.ofNat QRat.mkPos
    change ((((2 * U) ^ (2 ^ k) : Nat) : Int) *
      (((U ^ (2 ^ k - 1) : Nat) : Int) * ((U : Int) * ((C_blk * q ^ (2 * 2 ^ k - 1) : Nat) : Int)))) * (q : Int) ≤
      ((2 ^ (2 ^ k) * C_blk * M ^ (2 * 2 ^ k) : Nat) : Int) * ((1 * (1 * (1 * 1)) : Nat) : Int)
    have hU_exp : U ^ (2 ^ k) * (U ^ (2 ^ k - 1) * U) = U ^ (2 * 2 ^ k) := by
      have h1' : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have h2' : U ^ (2 ^ k - 1) * U = U ^ (2 ^ k) := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1']
      rw [h2', ← Nat.pow_add]; congr 1; omega
    have hq_exp : q ^ (2 * 2 ^ k - 1) * q = q ^ (2 * 2 ^ k) := by
      have h1' : 1 ≤ 2 * 2 ^ k := by have := Nat.one_le_pow k 2 (by omega); omega
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1']
    have hnat : (2 * U) ^ (2 ^ k) * (U ^ (2 ^ k - 1) * (U * (C_blk * q ^ (2 * 2 ^ k - 1)))) * q ≤
        2 ^ (2 ^ k) * C_blk * M ^ (2 * 2 ^ k) := by
      rw [Nat.mul_pow 2 U (2 ^ k)]
      calc 2 ^ (2 ^ k) * U ^ (2 ^ k) * (U ^ (2 ^ k - 1) * (U * (C_blk * q ^ (2 * 2 ^ k - 1)))) * q
          = 2 ^ (2 ^ k) * C_blk * ((q ^ (2 * 2 ^ k - 1) * q) * (U ^ (2 ^ k) * (U ^ (2 ^ k - 1) * U))) := by grind
        _ = 2 ^ (2 ^ k) * C_blk * ((q * U) ^ (2 * 2 ^ k)) := by rw [hq_exp, hU_exp, Nat.mul_pow]
        _ ≤ 2 ^ (2 ^ k) * C_blk * M ^ (2 * 2 ^ k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqU_le_M _)
    have hi := Int.ofNat_le.mpr hnat
    simpa only [Int.natCast_mul, Int.natCast_one, Int.mul_one] using hi
  -- Term 2: (2 * q * q)^(2^k) ≤ 2^(2^k) * C_blk * M^(2 * 2^k) / q!
  have ht2 : qPow (QRat.ofNat (2 * q * q)) (2 ^ k) ≤
      QRat.mkPos ((2 ^ (2 ^ k) * C_blk * M ^ (2 * 2 ^ k) : Nat) : Int) q (by omega) := by
    refine QRat.le_of_eqv_left (qPow_ofNat_eqv (2 * q * q) (2 ^ k)) ?_
    unfold QRat.ofNat QRat.mkPos
    change (((2 * q * q) ^ (2 ^ k) : Nat) : Int) * (q : Int) ≤
      ((2 ^ (2 ^ k) * C_blk * M ^ (2 * 2 ^ k) : Nat) : Int) * 1
    have hnat : (2 * q * q) ^ (2 ^ k) * q ≤ 2 ^ (2 ^ k) * C_blk * M ^ (2 * 2 ^ k) := by
      have h1 : 2 * q * q = 2 * q ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; grind
      have hq2 : (q ^ 2) ^ (2 ^ k) ≤ M ^ (2 ^ (k - 1)) := by
        rw [← Nat.pow_mul]
        have heq : 2 * 2 ^ k = 4 * 2 ^ (k - 1) := by
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by
            calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
              _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
              _ = 2 * 2 ^ (k - 1) := Nat.mul_comm _ _
          omega
        rw [heq, Nat.pow_mul]; exact Nat.pow_le_pow_left hq4 _
      have hC_pos : 1 ≤ C_blk :=
        Nat.mul_pos (Nat.one_le_pow 2 _ (Nat.mul_pos (weylConst_pos (k - 1)) (by omega)))
          (divConst_pos (2 * k) (by omega))
      have hexp : 2 ^ (k - 1) + 1 ≤ 2 * 2 ^ k := by
        have h1' : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
        have h2' : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [h1, Nat.mul_pow]
      calc 2 ^ (2 ^ k) * (q ^ 2) ^ (2 ^ k) * q
          ≤ 2 ^ (2 ^ k) * M ^ (2 ^ (k - 1)) * M := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq2) hq_le_M
        _ = 2 ^ (2 ^ k) * 1 * M ^ (2 ^ (k - 1) + 1) := by rw [Nat.mul_one, Nat.pow_succ, Nat.mul_assoc]
        _ ≤ 2 ^ (2 ^ k) * C_blk * M ^ (2 * 2 ^ k) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hC_pos) (Nat.pow_le_pow_right (by omega : 1 ≤ M) hexp)
    have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at hi; omega
  -- Combine Term 1 + Term 2!
  have hcomb := QRat.le_trans hp1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (QRat.add_le_add ht1 ht2))
  refine QRat.le_trans hcomb ?_
  dsimp only [weylC3, C_blk]; unfold QRat.ofNat QRat.mkPos
  change (((2 ^ (2 ^ k - 1) : Nat) : Int) *
      ((((2 ^ (2 ^ k) * ((weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k)) * M ^ (2 * 2 ^ k) : Nat) : Int) * (q : Int)) +
       (((2 ^ (2 ^ k) * ((weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k)) * M ^ (2 * 2 ^ k) : Nat) : Int) * (q : Int)))) * (q : Int) ≤
    ((2 ^ (2 ^ (k + 1)) * (weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k) * M ^ (2 * 2 ^ k) : Nat) : Int) * ((1 * (q * q) : Nat) : Int)
  have hpow2 : 2 ^ (2 ^ k - 1) * 2 * 2 ^ (2 ^ k) = 2 ^ (2 ^ (k + 1)) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2 : 2 ^ (2 ^ k - 1) * 2 = 2 ^ (2 ^ k) := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
    rw [h2, ← Nat.pow_add]; congr 1; rw [Nat.pow_succ]; omega
  have hnat_eq : 2 ^ (2 ^ k - 1) *
      (2 ^ (2 ^ k) * ((weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k)) * M ^ (2 * 2 ^ k) * q +
       2 ^ (2 ^ k) * ((weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k)) * M ^ (2 * 2 ^ k) * q) * q =
      2 ^ (2 ^ (k + 1)) * (weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k) * M ^ (2 * 2 ^ k) * (1 * (q * q)) := by
    let X := (weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k) * M ^ (2 * 2 ^ k)
    have hX1 : 2 ^ (2 ^ k) * ((weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k)) * M ^ (2 * 2 ^ k) = 2 ^ (2 ^ k) * X := by
      dsimp only [X]; rw [Nat.mul_assoc]
    have hX2 : 2 ^ (2 ^ (k + 1)) * (weylConst (k - 1) * (fact k + 65537)) ^ 2 * divConst (2 * k) * M ^ (2 * 2 ^ k) = 2 ^ (2 ^ (k + 1)) * X := by
      dsimp only [X]; rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [hX1, hX2, ← hpow2, Nat.one_mul]
    have h2X : 2 ^ (2 ^ k) * X * q + 2 ^ (2 ^ k) * X * q = 2 * (2 ^ (2 ^ k) * X * q) := by omega
    rw [h2X]; grind
  have hi := congrArg (fun x : Nat => (x : Int)) hnat_eq
  simp only [Int.natCast_mul, Int.natCast_add] at hi
  exact Int.le_of_eq hi

/-! ### Section 4: Unified All-Degree `k ≥ 2` Weyl Minor-Arc Decay Theorem -/

/-- Exact major-arc predicate for degree `k ≥ 2`:
    `1 ≤ q ≤ Q`, `a ≤ q`, and `|q * r - a * P| * M^k ≤ q * S^k * P`. -/
def isMajorPow (k P M Q S r : Nat) : Prop :=
  ∃ q a : Nat, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧
    (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * M ^ k ≤ q * S ^ k * P

/-- Helper: extracting `X ≤ B` from `qPow X n ≤ qPow B n` (`0 ≤ X`, `0 ≤ B`, `1 ≤ n`). -/
theorem qrat_le_of_qPow_le {X B : QRat} (hX : QRat.zero ≤ X) (hB : QRat.zero ≤ B)
    {n : Nat} (hn : 1 ≤ n) (hpow : qPow X n ≤ qPow B n) : X ≤ B := by
  by_cases hle : X ≤ B
  · exact hle
  · exfalso
    -- Since ¬(X ≤ B), B < X, so B.num * X.den < X.num * B.den!
    -- Prove strict monotonicity of qPow on nonnegative QRat!
    have hlt_BX : B.num * (X.den : Int) < X.num * (B.den : Int) := by
      change ¬ (X.num * (B.den : Int) ≤ B.num * (X.den : Int)) at hle; omega
    have hX_pos : (0 : Int) < X.num := by
      unfold QRat.zero QRat.ofInt at hB; change (0 : Int) * (B.den : Int) ≤ B.num * 1 at hB
      have hB_nn : (0 : Int) ≤ B.num := by omega
      have hXd : (0 : Int) < (X.den : Int) := by have := X.den_pos; omega
      have hBd : (0 : Int) < (B.den : Int) := by have := B.den_pos; omega
      have h0 : (0 : Int) ≤ B.num * (X.den : Int) := Int.mul_nonneg hB_nn (by omega)
      have h1 : (0 : Int) < X.num * (B.den : Int) := by omega
      by_cases hxn : X.num ≤ 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg hxn (by omega : (0 : Int) ≤ (B.den : Int)); omega
      · omega
    have hstrict : ∀ m, 1 ≤ m → (qPow B m).num * ((qPow X m).den : Int) < (qPow X m).num * ((qPow B m).den : Int) := by
      intro m hm; induction m with
      | zero => omega
      | succ r ihr =>
        cases r with
        | zero =>
          simp only [qPow]; unfold QRat.one QRat.ofInt
          change (B.num * 1) * ((X.den * 1 : Nat) : Int) < (X.num * 1) * ((B.den * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        | succ s =>
          have hrec := ihr (by omega)
          have hqB_nn : (0 : Int) ≤ (qPow B (s + 1)).num := by
            have := qPow_nonneg hB (s + 1)
            unfold QRat.zero QRat.ofInt at this; change (0 : Int) * _ ≤ _ * 1 at this; omega
          have hqX_nn : (0 : Int) ≤ (qPow X (s + 1)).num := by
            have := qPow_nonneg hX (s + 1)
            unfold QRat.zero QRat.ofInt at this; change (0 : Int) * _ ≤ _ * 1 at this; omega
          have hB_nn : (0 : Int) ≤ B.num := by
            unfold QRat.zero QRat.ofInt at hB; change (0 : Int) * _ ≤ _ * 1 at hB; omega
          have hBd : (0 : Int) < (B.den : Int) := by have := B.den_pos; omega
          have hXd : (0 : Int) < (X.den : Int) := by have := X.den_pos; omega
          have hqBd : (0 : Int) < ((qPow B (s + 1)).den : Int) := by have := (qPow B (s + 1)).den_pos; omega
          have hqXd : (0 : Int) < ((qPow X (s + 1)).den : Int) := by have := (qPow X (s + 1)).den_pos; omega
          unfold qPow
          change (B.num * (qPow B (s + 1)).num) * ((X.den * (qPow X (s + 1)).den : Nat) : Int) <
            (X.num * (qPow X (s + 1)).num) * ((B.den * (qPow B (s + 1)).den : Nat) : Int)
          simp only [Int.natCast_mul]
          have h1 : (B.num * (X.den : Int)) * ((qPow B (s + 1)).num * ((qPow X (s + 1)).den : Int)) ≤
              (X.num * (B.den : Int)) * ((qPow B (s + 1)).num * ((qPow X (s + 1)).den : Int)) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg hqB_nn (by omega))
          have h2 : (X.num * (B.den : Int)) * ((qPow B (s + 1)).num * ((qPow X (s + 1)).den : Int)) <
              (X.num * (B.den : Int)) * ((qPow X (s + 1)).num * ((qPow B (s + 1)).den : Int)) :=
            Int.mul_lt_mul_of_pos_left hrec (Int.mul_pos hX_pos hBd)
          grind
    have hcontra := hstrict n hn
    change (qPow X n).num * ((qPow B n).den : Int) ≤ (qPow B n).num * ((qPow X n).den : Int) at hpow
    omega

/-- **CROWN ENGINE 1B — Unified All-Degree `k ≥ 2` Weyl Minor-Arc Bound (`weyl_all_k_minor_arc_bound`)**:
    For EVERY degree `k ≥ 2`, `P ≥ 128`, `E ≥ P^2`, `R : RatRootOfUnity P E`, `M ≥ 16`, `2 * M ≤ P`,
    reciprocal density bound `B_den ≥ 1` (targeting `|weylSum|^2 ≤ M^2 / B_den`):
    provided:
    - `weylC1 k * B_den ^ (4 * 2 ^ k) ≤ M` (clears Regime 1),
    - `weylC2 k * B_den ^ (2 ^ (k - 1)) ≤ S` (clears Regime 2),
    - `weylC3 k * B_den ^ (2 ^ k) ≤ Q` (clears Regime 3),
    - `S * S * S * S ≤ M` and `(2 * fact k * S ^ k) ^ 4 ≤ M ^ 3` (ensures `S ≤ M/q` and `2*Δ*fact k*q^(k-1) ≤ P` whenever `q^4 ≤ M`),
    then for EVERY `r < P` with `¬ isMajorPow k P M Q S r`:
    **`B_den * (weylSum R.ω P M (fun d => r * d ^ k)).normSq ≤ M ^ 2`**!! -/
theorem weyl_all_k_minor_arc_bound {k P E M Q S B_den r : Nat}
    (hk : 2 ≤ k) (hP : 128 ≤ P) (hE : P * P ≤ E) (R : RatRootOfUnity P E)
    (hM : 16 ≤ M) (hMP : 2 * M ≤ P) (hr : r < P) (hB : 1 ≤ B_den)
    (hReg1 : weylC1 k * B_den ^ (4 * 2 ^ k) ≤ M)
    (hReg2 : weylC2 k * B_den ^ (2 ^ (k - 1)) ≤ S)
    (hReg3 : weylC3 k * B_den ^ (2 ^ k) ≤ Q)
    (hS_M : 2 * S ^ 4 ≤ M)
    (hT_M : (2 * fact k * S ^ k) ^ 4 ≤ M ^ 3)
    (hminor : ¬ isMajorPow k P M Q S r) :
    QRat.ofNat B_den * (weylSum R.ω P M (fun d => r * d ^ k)).normSq ≤ QRat.ofNat (M * M) := by
  let H := 4 * fact k * M ^ (k - 1)
  have hH_pos : 1 ≤ H := Nat.mul_pos (Nat.mul_pos (by omega) (fact_pos k)) (Nat.one_le_pow _ M (by omega))
  rcases dirichlet_approx_coprime (by omega : 2 ≤ P) hH_pos r hr with ⟨q, a, hq1, hqH, hcop, haq, hΔ, _⟩
  let W := (weylSum R.ω P M (fun d => r * d ^ k)).normSq
  let B_tgt := QRat.mkPos ((M * M : Nat) : Int) B_den (by omega)
  have hW_nn : QRat.zero ≤ W := GaussRat.normSq_nonneg _
  have hBt_nn : QRat.zero ≤ B_tgt := qrat_mkPos_nat_nonneg _ _ _
  -- Helper: qPow B_tgt e ≈q QRat.mkPos (M^(2*e)) (B_den^e)!
  have hBt_pow : ∀ e : Nat, qPow B_tgt e ≈q QRat.mkPos ((M ^ (2 * e) : Nat) : Int) (B_den ^ e) (Nat.pow_pos (by omega)) := by
    intro e; induction e with
    | zero => unfold qPow QRat.eqv QRat.mkPos QRat.one QRat.ofInt; simp
    | succ m ihm =>
      unfold qPow
      have s1 := QRat.eqv_mul_congr (QRat.eqv_refl B_tgt) ihm
      have s2 : B_tgt * QRat.mkPos ((M ^ (2 * m) : Nat) : Int) (B_den ^ m) (Nat.pow_pos (by omega)) ≈q
          QRat.mkPos ((M ^ (2 * (m + 1)) : Nat) : Int) (B_den ^ (m + 1)) (Nat.pow_pos (by omega)) := by
        dsimp only [B_tgt]; unfold QRat.eqv QRat.mkPos
        change (((M * M : Nat) : Int) * ((M ^ (2 * m) : Nat) : Int)) * ((B_den ^ (m + 1) : Nat) : Int) =
          ((M ^ (2 * (m + 1)) : Nat) : Int) * ((B_den * B_den ^ m : Nat) : Int)
        have hM2 : M * M * M ^ (2 * m) = M ^ (2 * (m + 1)) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_succ, Nat.pow_succ]; grind
        have hB1 : B_den * B_den ^ m = B_den ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hi1 := congrArg (fun x : Nat => (x : Int)) hM2
        have hi2 := congrArg (fun x : Nat => (x : Int)) hB1
        simp only [Int.natCast_mul] at hi1 hi2 ⊢; grind
      exact QRat.eqv_trans s1 s2
  -- Show W ≤ B_tgt in all 3 regimes, then multiply by B_den!
  have hW_le : W ≤ B_tgt := by
    by_cases hq_big : M < q ^ 4
    · -- REGIME 1: M < q^4!
      have hr1 := weyl_regime1_large_q hk hP hE R (by omega) hMP hq1 hqH hcop hΔ hq_big
      apply qrat_le_of_qPow_le hW_nn hBt_nn (by have := Nat.one_le_pow k 2 (by omega); omega : 1 ≤ 4 * 2 ^ k)
      refine QRat.le_trans hr1 (QRat.le_of_eqv_right ?_ (QRat.eqv_symm (hBt_pow (4 * 2 ^ k))))
      unfold QRat.ofNat QRat.mkPos
      change ((weylC1 k * M ^ (8 * 2 ^ k - 1) : Nat) : Int) * ((B_den ^ (4 * 2 ^ k) : Nat) : Int) ≤
        ((M ^ (2 * (4 * 2 ^ k)) : Nat) : Int) * 1
      have hnat : weylC1 k * M ^ (8 * 2 ^ k - 1) * B_den ^ (4 * 2 ^ k) ≤ M ^ (2 * (4 * 2 ^ k)) := by
        have hexp : 8 * 2 ^ k - 1 + 1 = 2 * (4 * 2 ^ k) := by
          have := Nat.one_le_pow k 2 (by omega); omega
        calc weylC1 k * M ^ (8 * 2 ^ k - 1) * B_den ^ (4 * 2 ^ k)
            = M ^ (8 * 2 ^ k - 1) * (weylC1 k * B_den ^ (4 * 2 ^ k)) := by grind
          _ ≤ M ^ (8 * 2 ^ k - 1) * M := Nat.mul_le_mul_left _ hReg1
          _ = M ^ (2 * (4 * 2 ^ k)) := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, hexp]
      have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at hi; omega
    · have hq4 : q ^ 4 ≤ M := by omega
      have hS1 : 1 ≤ S := by
        have := Nat.mul_pos (weylC2_pos k) (Nat.one_le_pow (2 ^ (k - 1)) B_den hB); omega
      by_cases hΔ_big : q * S ^ k * P < (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * M ^ k
      · -- REGIME 2: q^4 ≤ M and Δ * M^k > q * S^k * P!
        have hSU : S ≤ M / q := by
          -- From 2 * S^4 ≤ M and q^4 ≤ M, prove q * S ≤ M (so S ≤ M / q)!
          have hqS4 : (q * S) ^ 4 ≤ M ^ 4 := by
            rw [Nat.mul_pow]
            have hM2 : M * M ≤ M ^ 4 := by
              rw [show M * M = M ^ 2 by rw [Nat.pow_succ, Nat.pow_one]]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            calc q ^ 4 * S ^ 4 ≤ M * M := Nat.mul_le_mul hq4 (by omega)
              _ ≤ M ^ 4 := hM2
          have hqS_le : q * S ≤ M := by
            by_cases hle : q * S ≤ M
            · exact hle
            · exfalso
              have hlt : M < q * S := by omega
              have h1 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
              have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 h1
              have hM4 : M ^ 4 = M * M * (M * M) := by simp [Nat.pow_succ]; grind
              have hqS4' : (q * S) ^ 4 = q * S * (q * S) * (q * S * (q * S)) := by simp [Nat.pow_succ]; grind
              omega
          exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by rw [Nat.mul_comm]; exact hqS_le)
        have hr2 := weyl_regime2_off_major hk hP hE R hM hMP hq1 hq4 hS1 hSU hΔ hΔ_big
        apply qrat_le_of_qPow_le hW_nn hBt_nn (Nat.one_le_pow _ 2 (by omega))
        refine QRat.le_trans hr2 (QRat.le_of_eqv_right ?_ (QRat.eqv_symm (hBt_pow (2 ^ (k - 1)))))
        unfold QRat.mkPos
        have hexp : 2 * 2 ^ (k - 1) = 2 ^ k := by
          calc 2 * 2 ^ (k - 1) = 2 ^ (k - 1) * 2 := Nat.mul_comm _ _
            _ = 2 ^ ((k - 1) + 1) := (Nat.pow_succ 2 (k - 1)).symm
            _ = 2 ^ k := by rw [Nat.sub_add_cancel (by omega)]
        rw [hexp]
        change ((weylC2 k * M ^ (2 ^ k) : Nat) : Int) * ((B_den ^ (2 ^ (k - 1)) : Nat) : Int) ≤
          ((M ^ (2 ^ k) : Nat) : Int) * (S : Int)
        have hnat : weylC2 k * M ^ (2 ^ k) * B_den ^ (2 ^ (k - 1)) ≤ M ^ (2 ^ k) * S := by
          calc weylC2 k * M ^ (2 ^ k) * B_den ^ (2 ^ (k - 1))
              = M ^ (2 ^ k) * (weylC2 k * B_den ^ (2 ^ (k - 1))) := by grind
            _ ≤ M ^ (2 ^ k) * S := Nat.mul_le_mul_left _ hReg2
        have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at hi; omega
      · -- REGIME 3: q^4 ≤ M and Δ * M^k ≤ q * S^k * P ⟹ MUST have Q < q (else major arc!)!
        have hΔ_le : (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * M ^ k ≤ q * S ^ k * P := by omega
        have hq_gt_Q : Q < q := by
          by_cases hle : q ≤ Q
          · exact absurd ⟨q, a, hq1, hle, haq, hΔ_le⟩ hminor
          · omega
        -- Verify 2 * Δ * (fact k * q^(k-1)) ≤ P from hΔ_le, hq4, and hT_M!
        have hΔ_q : 2 * (if a * P ≤ q * r then q * r - a * P else a * P - q * r) * (fact k * q ^ (k - 1)) ≤ P := by
          let Δ := if a * P ≤ q * r then q * r - a * P else a * P - q * r
          -- Multiply by M^k: 2 * Δ * (fact k * q^(k-1)) * M^k = 2 * fact k * q^(k-1) * (Δ * M^k)
          -- ≤ 2 * fact k * q^k * S^k * P! So it suffices to show 2 * fact k * S^k * q^k ≤ M^k!
          have hmain_pow : 2 * fact k * S ^ k * q ^ k ≤ M ^ k := by
            -- Raise to 4th power: (2 * fact k * S^k)^4 * (q^4)^k ≤ M^3 * M^k ≤ M^(4*k) (since k ≥ 2 ⟹ 3 + k ≤ 4*k)!
            have h4 : (2 * fact k * S ^ k * q ^ k) ^ 4 ≤ (M ^ k) ^ 4 := by
              rw [Nat.mul_pow, ← Nat.pow_mul q k 4, Nat.mul_comm k 4, Nat.pow_mul q 4 k, ← Nat.pow_mul M k 4]
              calc (2 * fact k * S ^ k) ^ 4 * (q ^ 4) ^ k
                  ≤ M ^ 3 * M ^ k := Nat.mul_le_mul hT_M (Nat.pow_le_pow_left hq4 k)
                _ = M ^ (3 + k) := (Nat.pow_add M 3 k).symm
                _ ≤ M ^ (k * 4) := Nat.pow_le_pow_right (by omega) (by omega)
            by_cases hle : 2 * fact k * S ^ k * q ^ k ≤ M ^ k
            · exact hle
            · exfalso
              have hlt : M ^ k < 2 * fact k * S ^ k * q ^ k := by omega
              have h1 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
              have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 h1
              have hL : (M ^ k) ^ 4 = M ^ k * M ^ k * (M ^ k * M ^ k) := by simp [Nat.pow_succ]; grind
              have hR : (2 * fact k * S ^ k * q ^ k) ^ 4 =
                  2 * fact k * S ^ k * q ^ k * (2 * fact k * S ^ k * q ^ k) *
                  (2 * fact k * S ^ k * q ^ k * (2 * fact k * S ^ k * q ^ k)) := by simp [Nat.pow_succ]; grind
              omega
          have hqk : q ^ (k - 1) * q = q ^ k := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          have hmul : 2 * Δ * (fact k * q ^ (k - 1)) * M ^ k ≤ P * M ^ k := by
            calc 2 * Δ * (fact k * q ^ (k - 1)) * M ^ k
                = 2 * fact k * q ^ (k - 1) * (Δ * M ^ k) := by grind
              _ ≤ 2 * fact k * q ^ (k - 1) * (q * S ^ k * P) := Nat.mul_le_mul_left _ hΔ_le
              _ = (2 * fact k * S ^ k * (q ^ (k - 1) * q)) * P := by grind
              _ = (2 * fact k * S ^ k * q ^ k) * P := by rw [hqk]
              _ ≤ M ^ k * P := Nat.mul_le_mul_right P hmain_pow
              _ = P * M ^ k := Nat.mul_comm _ _
          exact Nat.le_of_mul_le_mul_right hmul (Nat.one_le_pow k M (by omega))
        have hr3 := weyl_regime3_medium_q hk hP hE R hMP hq1 hq4 hcop hΔ_q
        apply qrat_le_of_qPow_le hW_nn hBt_nn (Nat.one_le_pow k 2 (by omega))
        refine QRat.le_trans hr3 (QRat.le_of_eqv_right ?_ (QRat.eqv_symm (hBt_pow (2 ^ k))))
        unfold QRat.mkPos
        change ((weylC3 k * M ^ (2 * 2 ^ k) : Nat) : Int) * ((B_den ^ (2 ^ k) : Nat) : Int) ≤
          ((M ^ (2 * 2 ^ k) : Nat) : Int) * (q : Int)
        have hnat : weylC3 k * M ^ (2 * 2 ^ k) * B_den ^ (2 ^ k) ≤ M ^ (2 * 2 ^ k) * q := by
          calc weylC3 k * M ^ (2 * 2 ^ k) * B_den ^ (2 ^ k)
              = M ^ (2 * 2 ^ k) * (weylC3 k * B_den ^ (2 ^ k)) := by grind
            _ ≤ M ^ (2 * 2 ^ k) * Q := Nat.mul_le_mul_left _ hReg3
            _ ≤ M ^ (2 * 2 ^ k) * q := Nat.mul_le_mul_left _ (by omega)
        have hi := Int.ofNat_le.mpr hnat; simp only [Int.natCast_mul] at hi; omega
  -- Multiply W ≤ (M*M) / B_den by B_den!
  dsimp only [W, B_tgt] at hW_le
  unfold QRat.ofNat
  unfold QRat.mkPos at hW_le
  change ((B_den : Int) * W.num) * 1 ≤ ((M * M : Nat) : Int) * ((1 * W.den : Nat) : Int)
  change W.num * (B_den : Int) ≤ ((M * M : Nat) : Int) * (W.den : Int) at hW_le
  simp only [Int.natCast_mul, Int.natCast_one]; grind

end Wave8Apex.AllPowerWeylArcs
