import Wave8Apex.AllPrimeKhintchineChang

/-!
# All-Prime `p ≥ 2` Croot–Sisask Almost-Periodicity & Tom Sanders (2012) Quasipolynomial Bogolyubov–Ruzsa

Zero-Mathlib, zero-`Real`, zero-`Complex`, zero-square-root proof of Tom Sanders's (2012)
Quasipolynomial Bogolyubov–Ruzsa Theorem over `𝔽_p^n` for **EVERY prime `p ≥ 2`**, with
codimension `|Λ| = O((log_2(2/α))^4)` **completely independent of `p` and `n`**:
- `croot_sisask_l2r_almost_periods_fp`: pure-`Int` all-prime Croot–Sisask `L^{2r}` almost-periodicity.
- `sanders_quasipolynomial_bogolyubov_ruzsa_fp`: for every prime `p ≥ 2`, `n`, and nonempty
  `A ⊆ 𝔽_p^n`, there exists an `𝔽_p`-linear subspace `V = Λ^⊥ ⊆ 2A - 2A` of codimension
  `|Λ| ≤ 1536 * (R * (512 * R * (R + 3)^2 + 1) + 2)` where `R = ⌈log_2(p^n / |A|)⌉ + 1`.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

namespace Wave8Apex.AllPrimeSandersBogolyubov

open Wave8Apex
open Wave8Apex.RationalFourier
open Wave8Apex.RationalDFT
open Wave8Apex.FpVectorSpace
open Wave8Apex.AllPrimeKhintchineChang

/-! ### Section 1: Pure-`Int` Convolution, Translation Invariance, & Cartesian Power Lists on `𝔽_p^n` -/

/-- Integer indicator of `A : Nat → Bool`. -/
def indInt (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0

/-- Pure-`Int` additive convolution on `𝔽_p^n`: `(f * g)(x) = ∑_{a < p^n} f(a) * g(x - a)`. -/
def fpConvInt (p n : Nat) (f g : Nat → Int) (x : Nat) : Int :=
  sumInt (List.range (p ^ n)) (fun a => f a * g (fpSub p n x a))

/-- Pure-`Int` `m`-fold self-convolution `f^{*m}` on `𝔽_p^n` (`m = 0` gives Kronecker delta `δ_0`). -/
def fpConvPowInt (p n : Nat) (f : Nat → Int) : Nat → Nat → Int
  | 0, x => if x = 0 then 1 else 0
  | m + 1, x => fpConvInt p n f (fpConvPowInt p n f m) x

/-- Explicit membership in `2A - 2A` over `𝔽_p^n`. -/
def In2Asub2AFp (p n : Nat) (A : Nat → Bool) (v : Nat) : Prop :=
  ∃ a1 < p ^ n, ∃ a2 < p ^ n, ∃ a3 < p ^ n, ∃ a4 < p ^ n,
    A a1 = true ∧ A a2 = true ∧ A a3 = true ∧ A a4 = true ∧
    fpSub p n (fpAdd p n a1 a2) (fpAdd p n a3 a4) = v

/-- Decidable difference-set membership `v ∈ A - A` (`∃ a < p^n, a ∈ A ∧ a + v ∈ A`). -/
def inDiff2Fp (p n : Nat) (A : Nat → Bool) (v : Nat) : Bool :=
  (List.range (p ^ n)).any (fun a => A a && A (fpAdd p n a v))

/-- Cartesian power list `A^k`. -/
def powList {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => l.flatMap (fun a => (powList l k).map (fun t => a :: t))

theorem powList_length {α : Type} (l : List α) : ∀ k : Nat, (powList l k).length = l.length ^ k
  | 0 => rfl
  | k + 1 => by
    unfold powList
    have hflat : ∀ (xs : List α) (m : Nat), (xs.flatMap (fun a => (powList l k).map (fun t => a :: t))).length =
        xs.length * (powList l k).length := by
      intro xs _; induction xs with
      | nil => simp
      | cons _ ts ih => simp [List.flatMap_cons, List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]
    rw [hflat l k, powList_length l k, Nat.pow_succ, Nat.mul_comm]

theorem sumNat_powList_succ {α : Type} (l : List α) (k : Nat) (F : List α → Nat) :
    sumNat (powList l (k + 1)) F = sumNat l (fun a => sumNat (powList l k) (fun t => F (a :: t))) := by
  change sumNat (l.flatMap (fun a => (powList l k).map (fun t => a :: t))) F = _
  have hflat : ∀ xs : List α,
      sumNat (xs.flatMap (fun a => (powList l k).map (fun t => a :: t))) F =
      sumNat xs (fun a => sumNat (powList l k) (fun t => F (a :: t))) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a ts ih =>
      simp only [List.flatMap_cons, sumNat_append, sumNat_map, sumNat_cons, ih]
  exact hflat l

theorem sumInt_powList_succ {α : Type} (l : List α) (k : Nat) (F : List α → Int) :
    sumInt (powList l (k + 1)) F = sumInt l (fun a => sumInt (powList l k) (fun t => F (a :: t))) := by
  change sumInt (l.flatMap (fun a => (powList l k).map (fun t => a :: t))) F = _
  have hflat : ∀ xs : List α,
      sumInt (xs.flatMap (fun a => (powList l k).map (fun t => a :: t))) F =
      sumInt xs (fun a => sumInt (powList l k) (fun t => F (a :: t))) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a ts ih =>
      simp only [List.flatMap_cons, sumInt_append, sumInt_map, sumInt_cons, ih]
  exact hflat l

/-- Permutation invariance for any bijection on `List.range N`. -/
theorem perm_map_range_bijection (N : Nat) (f g : Nat → Nat)
    (hf : ∀ x < N, f x < N) (hg : ∀ x < N, g x < N)
    (hfg : ∀ x < N, g (f x) = x) (hgf : ∀ x < N, f (g x) = x) :
    ((List.range N).map f).Perm (List.range N) := by
  have hnd : ((List.range N).map f).Nodup := by
    have hgen : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
      intro l; induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a ts ih =>
        intro hnd hj; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy => hj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
        rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
        exact hnd.1 ((hj a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy) hfy.symm) ▸ hy)
    exact hgen (List.range N) List.nodup_range fun x hx y hy hxy => by
      rw [List.mem_range] at hx hy; have := congrArg g hxy; rwa [hfg x hx, hfg y hy] at this
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun y => by
    constructor
    · intro hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      exact List.mem_range.mpr (hf x (List.mem_range.mp hx))
    · intro hy; rw [List.mem_range] at hy; rw [List.mem_map]
      exact ⟨g y, List.mem_range.mpr (hg y hy), hgf y hy⟩

theorem sumInt_fp_translate {p : Nat} (hp : 1 ≤ p) (n t : Nat) (F : Nat → Int) :
    sumInt (List.range (p ^ n)) (fun x => F (fpAdd p n x t)) = sumInt (List.range (p ^ n)) F := by
  have hperm := perm_map_range_bijection (p ^ n) (fun x => fpAdd p n x t) (fun y => fpSub p n y t)
    (fun _ _ => fpAdd_lt hp n _ _) (fun _ _ => fpSub_lt hp n _ _)
    (fun x hx => fpAdd_sub_cancel hp hx) (fun y hy => fpSub_add_cancel hp hy)
  rw [← sumInt_map]; exact sumInt_perm hperm F

theorem sumNat_fp_translate {p : Nat} (hp : 1 ≤ p) (n t : Nat) (F : Nat → Nat) :
    sumNat (List.range (p ^ n)) (fun x => F (fpAdd p n x t)) = sumNat (List.range (p ^ n)) F := by
  have hperm := perm_map_range_bijection (p ^ n) (fun x => fpAdd p n x t) (fun y => fpSub p n y t)
    (fun _ _ => fpAdd_lt hp n _ _) (fun _ _ => fpSub_lt hp n _ _)
    (fun x hx => fpAdd_sub_cancel hp hx) (fun y hy => fpSub_add_cancel hp hy)
  rw [← sumNat_map]; exact sumNat_perm hperm F

theorem sumInt_fp_neg {p : Nat} (hp : 1 ≤ p) (n : Nat) (F : Nat → Int) :
    sumInt (List.range (p ^ n)) (fun x => F (fpNeg p n x)) = sumInt (List.range (p ^ n)) F := by
  have hperm := perm_map_range_bijection (p ^ n) (fun x => fpNeg p n x) (fun x => fpNeg p n x)
    (fun _ _ => fpNeg_lt hp n _) (fun _ _ => fpNeg_lt hp n _)
    (fun x hx => fpNeg_neg hp hx) (fun x hx => fpNeg_neg hp hx)
  rw [← sumInt_map]; exact sumInt_perm hperm F

theorem sumNat_powList_fp_translate {p : Nat} (hp : 1 ≤ p) (n t : Nat) :
    ∀ (k : Nat) (F : List Nat → Nat),
      sumNat (powList (List.range (p ^ n)) k) (fun y => F (y.map (fun yi => fpAdd p n yi t))) =
      sumNat (powList (List.range (p ^ n)) k) F := by
  intro k; induction k with
  | zero => intro F; simp [powList, sumNat]
  | succ k ih =>
    intro F
    rw [sumNat_powList_succ, sumNat_powList_succ]
    have hstep : ∀ a ∈ List.range (p ^ n),
        sumNat (powList (List.range (p ^ n)) k) (fun y => F ((a :: y).map (fun yi => fpAdd p n yi t))) =
        sumNat (powList (List.range (p ^ n)) k) (fun y => F (fpAdd p n a t :: y)) :=
      fun a _ => ih (fun y => F (fpAdd p n a t :: y))
    rw [sumNat_congr _ _ _ hstep]
    exact sumNat_fp_translate hp n t (fun a => sumNat (powList (List.range (p ^ n)) k) (fun y => F (a :: y)))

theorem sumNat_exists_mul_ge {α : Type} (l : List α) (f : α → Nat) (hne : l ≠ []) :
    ∃ x ∈ l, sumNat l f ≤ l.length * f x := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => refine ⟨a, List.mem_cons_self .., ?_⟩; simp [sumNat]
    | cons b t' =>
      obtain ⟨x, hx, hfx⟩ := ih (by simp)
      by_cases hax : f a ≤ f x
      · refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
        rw [sumNat_cons, List.length_cons, Nat.succ_mul]; omega
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        rw [sumNat_cons, List.length_cons, Nat.succ_mul]
        have : sumNat (b :: t') f ≤ (b :: t').length * f a :=
          Nat.le_trans hfx (Nat.mul_le_mul_left _ (by omega))
        omega

/-! ### Section 2: Pure-`Int` Empirical Moment Bound & All-Prime Croot–Sisask `L^{2r}` -/

def signedDiffSum (Y : Nat → Int) (u : Nat) : List Nat → List Nat → Int
  | a :: as, b :: bs => (if u % 2 = 0 then (Y a - Y b) else -(Y a - Y b)) + signedDiffSum Y (u / 2) as bs
  | _, _ => 0

theorem signedDiffSum_eq_rademacherSum (Y : Nat → Int) :
    ∀ (as bs : List Nat) (u : Nat), as.length = bs.length →
      signedDiffSum Y u as bs = rademacherSum (List.zipWith (fun a b => Y a - Y b) as bs) u := by
  intro as; induction as with
  | nil => intro bs u hlen; cases bs with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih =>
    intro bs u hlen; cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [signedDiffSum, List.zipWith_cons_cons, rademacherSum]
      rw [ih bs (u / 2) (by simp at hlen; omega)]

theorem sumInt_symmetrize_mask (A_list : List Nat) (Y : Nat → Int) :
    ∀ (k : Nat) (F : Int → Int) (u : Nat),
      sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs => F (signedDiffSum Y u as bs))) =
      sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs => F (signedDiffSum Y 0 as bs))) := by
  intro k; induction k with
  | zero => intro F u; simp [powList, sumInt, signedDiffSum]
  | succ k ih =>
    intro F u
    rw [sumInt_powList_succ, sumInt_powList_succ]
    have hinner : ∀ a b : Nat,
        sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs =>
          F ((if u % 2 = 0 then (Y a - Y b) else -(Y a - Y b)) + signedDiffSum Y (u / 2) as bs))) =
        sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs =>
          F ((if u % 2 = 0 then (Y a - Y b) else -(Y a - Y b)) + signedDiffSum Y 0 as bs))) :=
      fun a b => ih (fun z => F ((if u % 2 = 0 then (Y a - Y b) else -(Y a - Y b)) + z)) (u / 2)
    have hrearr : ∀ (u0 : Nat),
        sumInt A_list (fun a => sumInt (powList A_list k) (fun as =>
          sumInt (powList A_list (k + 1)) (fun bs => F (signedDiffSum Y u0 (a :: as) bs)))) =
        sumInt A_list (fun a => sumInt A_list (fun b =>
          sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs =>
            F ((if u0 % 2 = 0 then (Y a - Y b) else -(Y a - Y b)) + signedDiffSum Y (u0 / 2) as bs))))) := by
      intro u0; apply sumInt_congr; intro a _
      calc sumInt (powList A_list k) (fun as => sumInt (powList A_list (k + 1)) (fun bs => F (signedDiffSum Y u0 (a :: as) bs)))
          = sumInt (powList A_list k) (fun as => sumInt A_list (fun b =>
              sumInt (powList A_list k) (fun bs => F (signedDiffSum Y u0 (a :: as) (b :: bs))))) := by
            apply sumInt_congr; intro as _; exact sumInt_powList_succ ..
        _ = sumInt A_list (fun b => sumInt (powList A_list k) (fun as =>
              sumInt (powList A_list k) (fun bs => F (signedDiffSum Y u0 (a :: as) (b :: bs))))) := sumInt_swap ..
        _ = _ := rfl
    rw [hrearr u, hrearr 0]
    by_cases hev : u % 2 = 0
    · apply sumInt_congr; intro a _; apply sumInt_congr; intro b _
      have h1 := hinner a b; simp only [hev, ↓reduceIte] at h1 ⊢; exact h1
    · rw [sumInt_swap A_list A_list]
      apply sumInt_congr; intro b _; apply sumInt_congr; intro a _
      have h1 := hinner a b; simp only [hev, ↓reduceIte] at h1 ⊢
      have hneg : -(Y a - Y b) = Y b - Y a := by omega
      have h02 : (0 : Nat) / 2 = 0 := rfl
      rw [h02]; rw [hneg] at h1 ⊢; exact h1

/-- Pure-`Int` `L^{2r}` empirical mean-zero moment bound. -/
theorem empirical_mean_zero_moment_bound (A_list : List Nat) (Y : Nat → Int) (M k r : Nat)
    (hA : 0 < A_list.length) (hMean : sumInt A_list Y = 0)
    (hDiff : ∀ a ∈ A_list, ∀ b ∈ A_list, Int.natAbs (Y a - Y b) ≤ M) :
    sumInt (powList A_list k) (fun as => (sumInt as Y) ^ (2 * r)) ≤
    ((A_list.length ^ k * (2 * r * k) ^ r * M ^ (2 * r) : Nat) : Int) := by
  have hmean_pow : sumInt (powList A_list k) (fun bs => sumInt bs Y) = 0 := by
    clear hDiff; induction k with
    | zero => simp [powList, sumInt]
    | succ k' ihk =>
      rw [sumInt_powList_succ]
      have h1 : ∀ a : Nat, sumInt (powList A_list k') (fun bs => sumInt (a :: bs) Y) =
          ((A_list.length ^ k' : Nat) : Int) * Y a := fun a => by
        calc sumInt (powList A_list k') (fun bs => Y a + sumInt bs Y)
            = sumInt (powList A_list k') (fun _ => Y a) + sumInt (powList A_list k') (fun bs => sumInt bs Y) := sumInt_add ..
          _ = ((powList A_list k').length : Int) * Y a + 0 := by rw [sumInt_const, ihk]
          _ = ((A_list.length ^ k' : Nat) : Int) * Y a := by rw [powList_length, Int.add_zero]
      rw [sumInt_congr _ _ _ (fun a _ => h1 a), sumInt_mul_left, hMean, Int.mul_zero]
  have hjensen : ((A_list.length ^ k : Nat) : Int) *
      sumInt (powList A_list k) (fun as => (sumInt as Y) ^ (2 * r)) ≤
      sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs =>
        (signedDiffSum Y 0 as bs) ^ (2 * r))) := by
    rw [← sumInt_mul_left]; apply sumInt_le_sumInt; intro as has
    have hmem_len : ∀ (m : Nat) (xs : List Nat), xs ∈ powList A_list m → xs.length = m := by
      intro m; induction m with
      | zero => intro xs hx; simp [powList] at hx; subst hx; rfl
      | succ m' ihm =>
        intro xs hx; simp only [powList, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, _, t, ht, rfl⟩ := hx; simp [ihm t ht]
    have hs0 : ∀ (xs ys : List Nat), xs.length = ys.length →
        signedDiffSum Y 0 xs ys = sumInt xs Y - sumInt ys Y := by
      intro xs; induction xs with
      | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => simp at h
      | cons a xs ihx =>
        intro ys h; cases ys with
        | nil => simp at h
        | cons b ys =>
          simp only [signedDiffSum, sumInt_cons]
          have hd : (0 : Nat) / 2 = 0 := rfl
          rw [hd, ihx ys (by simp at h; omega)]; simp; omega
    have hsum_eq : sumInt (powList A_list k) (fun bs => signedDiffSum Y 0 as bs) =
        ((A_list.length ^ k : Nat) : Int) * sumInt as Y := by
      have h1 : sumInt (powList A_list k) (fun bs => signedDiffSum Y 0 as bs) =
          sumInt (powList A_list k) (fun bs => sumInt as Y - sumInt bs Y) :=
        sumInt_congr _ _ _ (fun bs hbs => hs0 as bs (by rw [hmem_len k as has, hmem_len k bs hbs]))
      rw [h1, sumInt_sub, sumInt_const, powList_length, hmean_pow, Int.sub_zero]
    cases r with
    | zero => simp only [Nat.mul_zero, Int.pow_zero, sumInt_const, powList_length, Int.mul_one]; exact Int.le_refl _
    | succ r' =>
      have hpm := pow_sumNat_le_length_mul_sumNat_pow (powList A_list k)
        (fun bs => Int.natAbs (signedDiffSum Y 0 as bs)) (2 * (r' + 1)) (by omega)
      rw [powList_length] at hpm
      have habs := abs_sumInt_le (powList A_list k) (fun bs => signedDiffSum Y 0 as bs)
      rw [hsum_eq, Int.natAbs_mul, Int.natAbs_natCast] at habs
      have hpow_le : (A_list.length ^ k * Int.natAbs (sumInt as Y)) ^ (2 * (r' + 1)) ≤
          (A_list.length ^ k) ^ (2 * (r' + 1) - 1) *
            sumNat (powList A_list k) (fun bs => Int.natAbs (signedDiffSum Y 0 as bs) ^ (2 * (r' + 1))) :=
        Nat.le_trans (Nat.pow_le_pow_left habs _) hpm
      rw [Nat.mul_pow] at hpow_le
      have hsplit_pow : (A_list.length ^ k) ^ (2 * (r' + 1)) =
          (A_list.length ^ k) ^ (2 * (r' + 1) - 1) * (A_list.length ^ k) := by
        rw [← Nat.pow_succ]; congr 1
      rw [hsplit_pow, Nat.mul_assoc] at hpow_le
      have hnat := Nat.le_of_mul_le_mul_left hpow_le (Nat.pow_pos (Nat.pow_pos hA))
      rw [int_even_pow_eq_natAbs, sumInt_even_pow_eq_ofNat]
      have := Int.ofNat_le.mpr hnat
      simpa [Int.natCast_mul] using this
  have havg : ((2 ^ k : Nat) : Int) *
      sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs => (signedDiffSum Y 0 as bs) ^ (2 * r))) =
      sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs =>
        sumInt (List.range (2 ^ k)) (fun u => (signedDiffSum Y u as bs) ^ (2 * r)))) := by
    have h1 : ((2 ^ k : Nat) : Int) *
        sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs => (signedDiffSum Y 0 as bs) ^ (2 * r))) =
        sumInt (List.range (2 ^ k)) (fun u => sumInt (powList A_list k) (fun as =>
          sumInt (powList A_list k) (fun bs => (signedDiffSum Y u as bs) ^ (2 * r)))) := by
      have hc : ((2 ^ k : Nat) : Int) *
          sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs => (signedDiffSum Y 0 as bs) ^ (2 * r))) =
          sumInt (List.range (2 ^ k)) (fun _ => sumInt (powList A_list k) (fun as =>
            sumInt (powList A_list k) (fun bs => (signedDiffSum Y 0 as bs) ^ (2 * r)))) := by
        rw [sumInt_const, List.length_range]
      rw [hc]; apply sumInt_congr; intro u _
      exact (sumInt_symmetrize_mask A_list Y k (fun z => z ^ (2 * r)) u).symm
    rw [h1, sumInt_swap]; apply sumInt_congr; intro as _; exact sumInt_swap ..
  have hmem_pow : ∀ (m : Nat) (xs : List Nat), xs ∈ powList A_list m →
      xs.length = m ∧ ∀ a ∈ xs, a ∈ A_list := by
    intro m; induction m with
    | zero => intro xs hx; simp [powList] at hx; subst hx; exact ⟨rfl, fun _ h => by cases h⟩
    | succ m' ihm =>
      intro xs hx; simp only [powList, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨a, ha, t, ht, rfl⟩ := hx; obtain ⟨hl, hm⟩ := ihm t ht
      refine ⟨by simp [hl], fun x hx' => ?_⟩
      cases List.mem_cons.mp hx' with | inl h => subst h; exact ha | inr h => exact hm x h
  have hinner_kh : ∀ as ∈ powList A_list k, ∀ bs ∈ powList A_list k,
      sumInt (List.range (2 ^ k)) (fun u => (signedDiffSum Y u as bs) ^ (2 * r)) ≤
      ((2 ^ k * (2 * r) ^ r * k ^ r * M ^ (2 * r) : Nat) : Int) := by
    intro as has bs hbs
    obtain ⟨hla, hma⟩ := hmem_pow k as has
    obtain ⟨hlb, hmb⟩ := hmem_pow k bs hbs
    let cs := List.zipWith (fun a b => Y a - Y b) as bs
    have hcs_len : cs.length = k := by simp [cs, hla, hlb]
    have heq_rad : sumInt (List.range (2 ^ k)) (fun u => (signedDiffSum Y u as bs) ^ (2 * r)) =
        sumInt (List.range (2 ^ cs.length)) (fun u => rademacherSum cs u ^ (2 * r)) := by
      rw [hcs_len]; apply sumInt_congr; intro u _; rw [signedDiffSum_eq_rademacherSum Y as bs u (by omega)]
    rw [heq_rad]
    have hkh := rademacher_khintchine_simple_int cs r; rw [hcs_len] at hkh
    have hcs_sq_le : sumInt cs (fun c => c ^ 2) ≤ ((k * M ^ 2 : Nat) : Int) := by
      have hzip : ∀ (xs ys : List Nat), (∀ a ∈ xs, a ∈ A_list) → (∀ b ∈ ys, b ∈ A_list) →
          sumInt (List.zipWith (fun a b => Y a - Y b) xs ys) (fun c => c ^ 2) ≤
          ((min xs.length ys.length * M ^ 2 : Nat) : Int) := by
        intro xs; induction xs with
        | nil => intro ys _ _; simp [sumInt]
        | cons a xs ihx =>
          intro ys hxa hyb; cases ys with
          | nil => simp [sumInt]
          | cons b ys =>
            simp only [List.zipWith_cons_cons, sumInt_cons, List.length_cons]
            have h1 : (Y a - Y b) ^ 2 ≤ ((M ^ 2 : Nat) : Int) := by
              rw [int_even_pow_eq_natAbs (Y a - Y b) 1]
              exact Int.ofNat_le.mpr (Nat.pow_le_pow_left
                (hDiff a (hxa a (List.mem_cons_self ..)) b (hyb b (List.mem_cons_self ..))) 2)
            have h2 := ihx ys (fun x hx => hxa x (List.mem_cons_of_mem a hx)) (fun y hy => hyb y (List.mem_cons_of_mem b hy))
            have hmin : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by omega
            rw [hmin, Nat.succ_mul, Int.natCast_add]; omega
      have hz := hzip as bs hma hmb; rw [hla, hlb, Nat.min_self] at hz; exact hz
    have hcs_nn : 0 ≤ sumInt cs (fun c => c ^ 2) :=
      sumInt_nonneg cs _ (fun c _ => by rw [show c ^ 2 = c * c by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]]; exact int_sq_nonneg c)
    have hpow_le : (sumInt cs (fun c => c ^ 2)) ^ r ≤ ((k ^ r * M ^ (2 * r) : Nat) : Int) := by
      have hp : ∀ m : Nat, (sumInt cs (fun c => c ^ 2)) ^ m ≤ (((k * M ^ 2 : Nat) : Int)) ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m' ihm' =>
          rw [Int.pow_succ, Int.pow_succ]
          have h1 : 0 ≤ (sumInt cs (fun c => c ^ 2)) ^ m' := by
            clear ihm'; induction m' with | zero => simp | succ j ihj => rw [Int.pow_succ]; exact Int.mul_nonneg ihj hcs_nn
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hcs_sq_le h1)
            (Int.mul_le_mul_of_nonneg_right ihm' (Int.natCast_nonneg _))
      have h2 := hp r; rw [← Int.natCast_pow, Nat.mul_pow, ← Nat.pow_mul] at h2; exact h2
    calc sumInt (List.range (2 ^ cs.length)) (fun u => rademacherSum cs u ^ (2 * r))
        ≤ ((2 ^ k * (2 * r) ^ r : Nat) : Int) * (sumInt cs (fun c => c ^ 2)) ^ r := by rw [hcs_len]; exact hkh
      _ ≤ ((2 ^ k * (2 * r) ^ r : Nat) : Int) * ((k ^ r * M ^ (2 * r) : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_left hpow_le (Int.natCast_nonneg _)
      _ = ((2 ^ k * (2 * r) ^ r * k ^ r * M ^ (2 * r) : Nat) : Int) := by simp [Int.natCast_mul, Int.mul_assoc]
  have htotal_inner : sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs =>
        sumInt (List.range (2 ^ k)) (fun u => (signedDiffSum Y u as bs) ^ (2 * r)))) ≤
      ((A_list.length ^ k * A_list.length ^ k * (2 ^ k * (2 * r) ^ r * k ^ r * M ^ (2 * r)) : Nat) : Int) := by
    have h1 : sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs =>
          sumInt (List.range (2 ^ k)) (fun u => (signedDiffSum Y u as bs) ^ (2 * r)))) ≤
        sumInt (powList A_list k) (fun _ =>
          ((A_list.length ^ k : Nat) : Int) * ((2 ^ k * (2 * r) ^ r * k ^ r * M ^ (2 * r) : Nat) : Int)) := by
      apply sumInt_le_sumInt; intro as has
      rw [← powList_length A_list k, ← sumInt_const]
      apply sumInt_le_sumInt; intro bs hbs; exact hinner_kh as has bs hbs
    rw [sumInt_const, powList_length] at h1
    simpa [Int.natCast_mul, Int.mul_assoc] using h1
  have hcancel_pos : (0 : Int) < ((2 ^ k * A_list.length ^ k : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.mul_pos (Nat.two_pow_pos k) (Nat.pow_pos hA))
  have hbig : ((2 ^ k * A_list.length ^ k : Nat) : Int) *
      sumInt (powList A_list k) (fun as => (sumInt as Y) ^ (2 * r)) ≤
      ((2 ^ k * A_list.length ^ k : Nat) : Int) *
      ((A_list.length ^ k * (2 * r * k) ^ r * M ^ (2 * r) : Nat) : Int) := by
    calc ((2 ^ k * A_list.length ^ k : Nat) : Int) * sumInt (powList A_list k) (fun as => (sumInt as Y) ^ (2 * r))
        = ((2 ^ k : Nat) : Int) * (((A_list.length ^ k : Nat) : Int) * sumInt (powList A_list k) (fun as => (sumInt as Y) ^ (2 * r))) := by
            simp [Int.natCast_mul, Int.mul_assoc]
      _ ≤ ((2 ^ k : Nat) : Int) * sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs => (signedDiffSum Y 0 as bs) ^ (2 * r))) :=
            Int.mul_le_mul_of_nonneg_left hjensen (Int.natCast_nonneg _)
      _ = sumInt (powList A_list k) (fun as => sumInt (powList A_list k) (fun bs =>
            sumInt (List.range (2 ^ k)) (fun u => (signedDiffSum Y u as bs) ^ (2 * r)))) := havg
      _ ≤ ((A_list.length ^ k * A_list.length ^ k * (2 ^ k * (2 * r) ^ r * k ^ r * M ^ (2 * r)) : Nat) : Int) := htotal_inner
      _ = ((2 ^ k * A_list.length ^ k : Nat) : Int) * ((A_list.length ^ k * (2 * r * k) ^ r * M ^ (2 * r) : Nat) : Int) := by
            have hpk : (2 * r * k) ^ r = (2 * r) ^ r * k ^ r := Nat.mul_pow (2 * r) k r
            rw [hpk]; simp [Int.natCast_mul, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc]
  exact Int.le_of_mul_le_mul_left hbig hcancel_pos

/-- **Theorem 2.3 (All-Prime `p ≥ 2` Croot–Sisask `L^{2r}` Almost-Periodicity on `𝔽_p^n`)**:
    For EVERY prime `p ≥ 2`, `n`, `k ≥ 1`, `r ≥ 1`, nonempty `A ⊆ 𝔽_p^n`, and `g : 𝔽_p^n → Bool`,
    letting `f = 1_A * 1_g`, there exists `T ⊆ A` with `|A|^{k+1} ≤ 2 * (p^n)^k * |T|` such that
    EVERY `t1, t2 ∈ T` yields an `L^{2r}` almost-period `t1 - t2` of `f`:
    `k^{2r} ∑_{x < p^n} (f(x + (t1 - t2)) - f(x))^{2r} ≤ 2^{2r+1} * p^n * (2 r k)^r * |A|^{2r}`! -/
theorem croot_sisask_l2r_almost_periods_fp {p : Nat} (hp : IsPrimeNat p) (n k r : Nat)
    (A g : Nat → Bool) (hA : 0 < setCardFp p n A) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let f : Nat → Int := fpConvInt p n (indInt A) (indInt g)
    ∃ T : Nat → Bool,
      (∀ t < p ^ n, T t = true → A t = true) ∧
      (setCardFp p n A) ^ (k + 1) ≤ 2 * (p ^ n) ^ k * setCardFp p n T ∧
      ∀ t1 < p ^ n, ∀ t2 < p ^ n, T t1 = true → T t2 = true →
        ((k ^ (2 * r) : Nat) : Int) *
          sumInt (List.range (p ^ n)) (fun x => (f (fpAdd p n x (fpSub p n t1 t2)) - f x) ^ (2 * r)) ≤
        ((2 ^ (2 * r + 1) * p ^ n * (2 * r * k) ^ r * (setCardFp p n A) ^ (2 * r) : Nat) : Int) := by
  intro f
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let N := p ^ n
  have hN_pos : 0 < N := Nat.one_le_pow n p hp1
  let A_list := (List.range N).filter A
  have hAlen : A_list.length = setCardFp p n A := rfl
  have hAlen_pos : 0 < A_list.length := hA
  let sizeA := setCardFp p n A
  let E : List Nat → Nat → Int := fun as x =>
    (k : Int) * f x - (sizeA : Int) * sumInt as (fun a => indInt g (fpSub p n x a))
  let errSum : List Nat → Int := fun as => sumInt (List.range N) (fun x => E as x ^ (2 * r))
  let thresh : Nat := 2 * N * (2 * r * k) ^ r * sizeA ^ (2 * r)
  have havg_err : sumInt (powList A_list k) errSum ≤ ((sizeA ^ k * (N * (2 * r * k) ^ r * sizeA ^ (2 * r)) : Nat) : Int) := by
    have hswap : sumInt (powList A_list k) errSum =
        sumInt (List.range N) (fun x => sumInt (powList A_list k) (fun as => E as x ^ (2 * r))) := sumInt_swap ..
    rw [hswap]
    have hper_x : ∀ x ∈ List.range N,
        sumInt (powList A_list k) (fun as => E as x ^ (2 * r)) ≤ ((sizeA ^ k * (2 * r * k) ^ r * sizeA ^ (2 * r) : Nat) : Int) := by
      intro x _
      let Y : Nat → Int := fun a => (sizeA : Int) * indInt g (fpSub p n x a) - f x
      have hMean : sumInt A_list Y = 0 := by
        have hfilt : sumInt A_list (fun a => indInt g (fpSub p n x a)) = f x := by
          unfold f fpConvInt A_list; generalize List.range N = l
          induction l with
          | nil => rfl
          | cons a t iht => cases ha : A a <;> simp only [List.filter, ha, sumInt_cons, iht] <;> simp [indInt, ha]
        calc sumInt A_list Y = (sizeA : Int) * sumInt A_list (fun a => indInt g (fpSub p n x a)) - sumInt A_list (fun _ => f x) := by
              rw [sumInt_sub, sumInt_mul_left]
          _ = (sizeA : Int) * f x - (A_list.length : Int) * f x := by rw [hfilt, sumInt_const]
          _ = 0 := by rw [hAlen]; exact Int.sub_self _
      have hDiff : ∀ a ∈ A_list, ∀ b ∈ A_list, Int.natAbs (Y a - Y b) ≤ sizeA := by
        intro a _ b _
        have hsub : Y a - Y b = (sizeA : Int) * (indInt g (fpSub p n x a) - indInt g (fpSub p n x b)) := by
          dsimp only [Y]; rw [Int.mul_sub]; omega
        rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
        have hbd : Int.natAbs (indInt g (fpSub p n x a) - indInt g (fpSub p n x b)) ≤ 1 := by
          unfold indInt; cases g (fpSub p n x a) <;> cases g (fpSub p n x b) <;> decide
        calc sizeA * Int.natAbs (indInt g (fpSub p n x a) - indInt g (fpSub p n x b))
            ≤ sizeA * 1 := Nat.mul_le_mul_left sizeA hbd
          _ = sizeA := Nat.mul_one sizeA
      have hmem_len : ∀ (m : Nat) (xs : List Nat), xs ∈ powList A_list m → xs.length = m := by
        intro m; induction m with
        | zero => intro xs hx; simp [powList] at hx; subst hx; rfl
        | succ m' ihm =>
          intro xs hx; simp only [powList, List.mem_flatMap, List.mem_map] at hx
          obtain ⟨_, _, t, ht, rfl⟩ := hx; simp [ihm t ht]
      have hE_eq : ∀ as ∈ powList A_list k, E as x ^ (2 * r) = (sumInt as Y) ^ (2 * r) := by
        intro as has
        have hlen := hmem_len k as has
        have hneg : E as x = -(sumInt as Y) := by
          have hs : sumInt as Y = (sizeA : Int) * sumInt as (fun a => indInt g (fpSub p n x a)) - (k : Int) * f x := by
            dsimp only [Y]; rw [sumInt_sub, sumInt_mul_left, sumInt_const, hlen]
          dsimp only [E]; omega
        rw [hneg, int_even_pow_eq_natAbs, int_even_pow_eq_natAbs, Int.natAbs_neg]
      rw [sumInt_congr _ _ _ hE_eq]
      have hbd := empirical_mean_zero_moment_bound A_list Y sizeA k r hAlen_pos hMean hDiff
      rw [hAlen] at hbd; exact hbd
    have hsum := sumInt_le_sumInt (List.range N) _ _ hper_x
    rw [sumInt_const, List.length_range] at hsum
    simpa [Int.natCast_mul, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc] using hsum
  let isGood : List Nat → Bool := fun as => decide (errSum as ≤ (thresh : Int))
  let isGoodInA : List Nat → Bool := fun as => as.all A && isGood as
  let G_list := (powList A_list k).filter isGood
  have hG_size : sizeA ^ k ≤ 2 * G_list.length := by
    let B_list := (powList A_list k).filter (fun as => !isGood as)
    have hpart : G_list.length + B_list.length = sizeA ^ k := by
      have h1 := sumNat_filter_add_not (powList A_list k) isGood (fun _ => 1)
      simp only [sumNat_const, Nat.mul_one, powList_length, hAlen] at h1; exact h1
    have hB_bound : ((B_list.length * thresh : Nat) : Int) ≤
        ((sizeA ^ k * (N * (2 * r * k) ^ r * sizeA ^ (2 * r)) : Nat) : Int) := by
      have h1 : ((B_list.length * thresh : Nat) : Int) ≤ sumInt B_list errSum := by
        rw [Int.natCast_mul, ← sumInt_const B_list (thresh : Int)]
        apply sumInt_le_sumInt; intro as has
        simp only [B_list, List.mem_filter, Bool.not_eq_true'] at has
        have hgt : ¬ (errSum as ≤ (thresh : Int)) := of_decide_eq_false has.2; omega
      have h2 : sumInt B_list errSum ≤ sumInt (powList A_list k) errSum := by
        have hnn : ∀ as : List Nat, 0 ≤ errSum as := fun as =>
          sumInt_nonneg (List.range N) _ (fun x _ => int_even_pow_nonneg _ r)
        dsimp only [B_list]; clear h1 hpart havg_err; generalize powList A_list k = l
        induction l with
        | nil => exact Int.le_refl 0
        | cons a t iht =>
          cases hg : isGood a
          · simp only [List.filter, hg, Bool.not_false, sumInt_cons]; omega
          · simp only [List.filter, hg, Bool.not_true, sumInt_cons]; have := hnn a; omega
      exact Int.le_trans (Int.le_trans h1 h2) havg_err
    have hB_nat := Int.ofNat_le.mp hB_bound
    have hM_pos : 0 < N * (2 * r * k) ^ r * sizeA ^ (2 * r) :=
      Nat.mul_pos (Nat.mul_pos hN_pos (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) hr) hk))) (Nat.pow_pos hA)
    have hthr_eq : thresh = 2 * (N * (2 * r * k) ^ r * sizeA ^ (2 * r)) := by dsimp only [thresh]; simp [Nat.mul_assoc]
    rw [hthr_eq, ← Nat.mul_assoc] at hB_nat
    have h2B := Nat.le_of_mul_le_mul_right hB_nat hM_pos
    omega
  have hsum_good_space : sumNat (powList (List.range N) k) (fun z => if isGoodInA z then 1 else 0) = G_list.length := by
    have hgen : ∀ (m : Nat) (F : List Nat → Nat),
        (∀ xs, F xs ≠ 0 → xs.all A = true) →
        sumNat (powList (List.range N) m) F = sumNat (powList A_list m) F := by
      intro m; induction m with
      | zero => intro F _; simp [powList, sumNat]
      | succ m' ihm =>
        intro F hsupp
        rw [sumNat_powList_succ, sumNat_powList_succ]
        have hstep : ∀ a : Nat, A a = true →
            sumNat (powList (List.range N) m') (fun t => F (a :: t)) = sumNat (powList A_list m') (fun t => F (a :: t)) :=
          fun a _ => ihm (fun t => F (a :: t)) (fun t hne => ((Bool.and_eq_true ..).mp (hsupp (a :: t) hne)).2)
        have hzero : ∀ a : Nat, A a = false → sumNat (powList (List.range N) m') (fun t => F (a :: t)) = 0 := by
          intro a ha
          have h0 : sumNat (powList (List.range N) m') (fun t => F (a :: t)) = sumNat (powList (List.range N) m') (fun _ => 0) :=
            sumNat_congr _ _ _ fun t _ => by
              by_cases hz : F (a :: t) = 0; exact hz
              have h1 := hsupp (a :: t) hz; simp [List.all_cons, ha] at h1
          rw [h0, sumNat_const, Nat.mul_zero]
        have hfilt_sum : ∀ (l : List Nat) (h : Nat → Nat), (∀ a, A a = false → h a = 0) →
            sumNat l h = sumNat (l.filter A) h := by
          intro l h hz; induction l with
          | nil => rfl
          | cons a t iht => cases ha : A a <;> simp [List.filter, ha, sumNat, hz, iht]
        rw [hfilt_sum (List.range N) _ hzero]
        apply sumNat_congr; intro a ha; exact hstep a (List.mem_filter.mp ha).2
    rw [hgen k (fun z => if isGoodInA z then 1 else 0)]
    · have hallA : ∀ xs ∈ powList A_list k, xs.all A = true := by
        have hmem_pow : ∀ (m : Nat) (xs : List Nat), xs ∈ powList A_list m → xs.all A = true := by
          intro m; induction m with
          | zero => intro xs hx; simp [powList] at hx; subst hx; rfl
          | succ m' ihm =>
            intro xs hx; simp only [powList, List.mem_flatMap, List.mem_map] at hx
            obtain ⟨a, ha, t, ht, rfl⟩ := hx; simp only [List.all_cons, Bool.and_eq_true]
            exact ⟨(List.mem_filter.mp ha).2, ihm t ht⟩
        exact hmem_pow k
      calc sumNat (powList A_list k) (fun z => if isGoodInA z then 1 else 0)
          = sumNat (powList A_list k) (fun z => if isGood z then 1 else 0) :=
            sumNat_congr _ _ _ fun z hz => by simp [isGoodInA, hallA z hz]
        _ = G_list.length := by
            dsimp only [G_list]; generalize powList A_list k = l
            induction l with | nil => rfl | cons a t iht => cases hg : isGood a <;> simp [List.filter, hg, sumNat, iht] <;> omega
    · intro xs hne; cases h : isGoodInA xs; simp [h] at hne; exact ((Bool.and_eq_true ..).mp h).1
  let fiberCard : List Nat → Nat := fun y =>
    sumNat A_list (fun t => if isGoodInA (y.map (fun yi => fpAdd p n yi t)) then 1 else 0)
  have hsum_fibers : sumNat (powList (List.range N) k) fiberCard = sizeA * G_list.length := by
    dsimp only [fiberCard]; rw [sumNat_swap]
    have hper_t : ∀ t ∈ A_list,
        sumNat (powList (List.range N) k) (fun y => if isGoodInA (y.map (fun yi => fpAdd p n yi t)) then 1 else 0) =
        G_list.length := fun t _ => by
      rw [sumNat_powList_fp_translate hp1 n t k (fun z => if isGoodInA z then 1 else 0)]; exact hsum_good_space
    rw [sumNat_congr _ _ _ hper_t, sumNat_const, hAlen]
  have hne_space : powList (List.range N) k ≠ [] := by
    intro h; have hlen := powList_length (List.range N) k
    rw [h, List.length_nil, List.length_range] at hlen
    have := Nat.pow_pos hN_pos (n := k); omega
  obtain ⟨y, _, hy_ge⟩ := sumNat_exists_mul_ge (powList (List.range N) k) fiberCard hne_space
  rw [hsum_fibers, powList_length, List.length_range] at hy_ge
  let T : Nat → Bool := fun t => A t && isGoodInA (y.map (fun yi => fpAdd p n yi t))
  have hT_card : setCardFp p n T = fiberCard y := by
    rw [setCardFp_eq_sumNat]; dsimp only [fiberCard, A_list, T]
    generalize List.range N = l
    induction l with
    | nil => rfl
    | cons t rest ihr =>
      cases ht : A t
      · simp only [List.filter, ht, Bool.false_and, sumNat_cons, ihr]; simp
      · simp only [List.filter, ht, Bool.true_and, sumNat_cons, ihr]
  refine ⟨T, fun t _ hTt => ((Bool.and_eq_true ..).mp hTt).1, ?_, ?_⟩
  · rw [hT_card]
    calc sizeA ^ (k + 1) = sizeA * sizeA ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ sizeA * (2 * G_list.length) := Nat.mul_le_mul_left sizeA hG_size
      _ = 2 * (sizeA * G_list.length) := by simp [Nat.mul_left_comm]
      _ ≤ 2 * (N ^ k * fiberCard y) := Nat.mul_le_mul_left 2 hy_ge
      _ = 2 * N ^ k * fiberCard y := by rw [Nat.mul_assoc]
  · intro t1 ht1 t2 ht2 hT1 hT2
    let a1 := y.map (fun yi => fpAdd p n yi t1)
    let a2 := y.map (fun yi => fpAdd p n yi t2)
    have hG1 : errSum a1 ≤ (thresh : Int) :=
      of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp hT1).2).2
    have hG2 : errSum a2 ≤ (thresh : Int) :=
      of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp hT2).2).2
    -- Key abelian group identity: `(x + (t1 - t2)) - (yi + t1) = x - (yi + t2)`!
    have hshift_eq : ∀ x < N,
        sumInt a1 (fun a => indInt g (fpSub p n (fpAdd p n x (fpSub p n t1 t2)) a)) =
        sumInt a2 (fun a => indInt g (fpSub p n x a)) := by
      intro x hx; simp only [a1, a2, sumInt_map]
      apply sumInt_congr; intro yi _
      have harg : fpSub p n (fpAdd p n x (fpSub p n t1 t2)) (fpAdd p n yi t1) = fpSub p n x (fpAdd p n yi t2) := by
        unfold fpSub
        calc fpAdd p n (fpAdd p n x (fpAdd p n t1 (fpNeg p n t2))) (fpNeg p n (fpAdd p n yi t1))
            = fpAdd p n (fpAdd p n x (fpAdd p n t1 (fpNeg p n t2))) (fpAdd p n (fpNeg p n yi) (fpNeg p n t1)) := by
                rw [fpNeg_add hp1]
          _ = fpAdd p n x (fpAdd p n (fpAdd p n t1 (fpNeg p n t2)) (fpAdd p n (fpNeg p n t1) (fpNeg p n yi))) := by
                rw [fpAdd_assoc hp1, fpAdd_comm hp1 n (fpNeg p n yi)]
          _ = fpAdd p n x (fpAdd p n (fpNeg p n t2) (fpAdd p n (fpAdd p n t1 (fpNeg p n t1)) (fpNeg p n yi))) := by
                rw [fpAdd_comm hp1 n t1 (fpNeg p n t2), fpAdd_assoc hp1, ← fpAdd_assoc hp1 n t1]
          _ = fpAdd p n x (fpAdd p n (fpNeg p n t2) (fpNeg p n yi)) := by
                rw [fpAdd_neg hp1, fpZero_add hp1 (fpNeg_lt hp1 n yi)]
          _ = fpAdd p n x (fpNeg p n (fpAdd p n yi t2)) := by
                rw [fpAdd_comm hp1 n (fpNeg p n t2), ← fpNeg_add hp1]
      rw [harg]
    have hdiff_E : ∀ x < N, (k : Int) * (f (fpAdd p n x (fpSub p n t1 t2)) - f x) =
        E a1 (fpAdd p n x (fpSub p n t1 t2)) - E a2 x := by
      intro x hx; dsimp only [E]; rw [hshift_eq x hx, Int.mul_sub]; omega
    have htwo_pow : ∀ u v : Int, (u - v) ^ (2 * r) ≤ ((2 ^ (2 * r - 1) : Nat) : Int) * (u ^ (2 * r) + v ^ (2 * r)) := by
      intro u v
      have hpm := pow_sumNat_le_length_mul_sumNat_pow [Int.natAbs u, Int.natAbs v] id (2 * r) (by omega)
      simp only [List.length_cons, List.length_nil, sumNat_cons, sumNat_nil, id, Nat.add_zero] at hpm
      have htri : Int.natAbs (u - v) ≤ Int.natAbs u + Int.natAbs v := by
        have hsub : u - v = u + (-v) := by omega
        rw [hsub]
        have := Int.natAbs_add_le u (-v); rwa [Int.natAbs_neg] at this
      have hnat := Nat.le_trans (Nat.pow_le_pow_left htri (2 * r)) hpm
      rw [int_even_pow_eq_natAbs (u - v), int_even_pow_eq_natAbs u, int_even_pow_eq_natAbs v]
      have hcast := Int.ofNat_le.mpr hnat
      simpa [Int.natCast_mul, Int.natCast_add] using hcast
    have hsum_tr : sumInt (List.range N) (fun x => E a1 (fpAdd p n x (fpSub p n t1 t2)) ^ (2 * r)) = errSum a1 :=
      sumInt_fp_translate hp1 n (fpSub p n t1 t2) (fun x => E a1 x ^ (2 * r))
    calc ((k ^ (2 * r) : Nat) : Int) * sumInt (List.range N) (fun x => (f (fpAdd p n x (fpSub p n t1 t2)) - f x) ^ (2 * r))
        = sumInt (List.range N) (fun x => ((k : Int) * (f (fpAdd p n x (fpSub p n t1 t2)) - f x)) ^ (2 * r)) := by
          rw [← sumInt_mul_left]; apply sumInt_congr; intro x _; rw [Int.mul_pow, Int.natCast_pow]
      _ = sumInt (List.range N) (fun x => (E a1 (fpAdd p n x (fpSub p n t1 t2)) - E a2 x) ^ (2 * r)) := by
          apply sumInt_congr; intro x hx; rw [hdiff_E x (List.mem_range.mp hx)]
      _ ≤ sumInt (List.range N) (fun x => ((2 ^ (2 * r - 1) : Nat) : Int) *
            (E a1 (fpAdd p n x (fpSub p n t1 t2)) ^ (2 * r) + E a2 x ^ (2 * r))) :=
          sumInt_le_sumInt _ _ _ (fun x _ => htwo_pow _ _)
      _ = ((2 ^ (2 * r - 1) : Nat) : Int) * (errSum a1 + errSum a2) := by rw [sumInt_mul_left, sumInt_add, hsum_tr]
      _ ≤ ((2 ^ (2 * r - 1) : Nat) : Int) * ((thresh : Int) + (thresh : Int)) :=
          Int.mul_le_mul_of_nonneg_left (Int.add_le_add hG1 hG2) (Int.natCast_nonneg _)
      _ = ((2 ^ (2 * r + 1) * N * (2 * r * k) ^ r * sizeA ^ (2 * r) : Nat) : Int) := by
          have h2r : 2 ^ (2 * r - 1) * 4 = 2 ^ (2 * r + 1) := by
            have hadd : 2 * r + 1 = (2 * r - 1) + 2 := by omega
            rw [hadd, Nat.pow_add]
          let M := N * (2 * r * k) ^ r * sizeA ^ (2 * r)
          have hth : thresh = 2 * M := by dsimp only [thresh, M]; simp [Nat.mul_assoc]
          rw [hth, ← Int.natCast_add, ← Int.natCast_mul]; congr 1
          calc 2 ^ (2 * r - 1) * (2 * M + 2 * M) = 2 ^ (2 * r - 1) * (4 * M) := by congr 1; omega
            _ = 2 ^ (2 * r - 1) * 4 * M := (Nat.mul_assoc ..).symm
            _ = 2 ^ (2 * r + 1) * M := by rw [h2r]
            _ = 2 ^ (2 * r + 1) * N * (2 * r * k) ^ r * sizeA ^ (2 * r) := by dsimp only [M]; simp [Nat.mul_assoc]

/-! ### Section 3: Symmetric Convolution Support, DFT Lift Error Bounds, & Sanders's Theorem -/

/-- Lift `φ : Nat → Int` to `GaussRat`. -/
def liftG (φ : Nat → Int) (x : Nat) : GaussRat := ⟨QRat.ofInt (φ x), QRat.zero⟩

theorem liftG_normSq (φ : Nat → Int) (x : Nat) :
    (liftG φ x).normSq ≈q QRat.ofNat (Int.natAbs (φ x) * Int.natAbs (φ x)) := by
  unfold liftG GaussRat.normSq QRat.eqv QRat.ofInt QRat.ofNat QRat.zero
  have hsq : φ x * φ x = ((Int.natAbs (φ x) * Int.natAbs (φ x) : Nat) : Int) := by
    have := int_even_pow_eq_natAbs (φ x) 1
    rw [show 2 * 1 = 2 from rfl, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
        Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at this
    exact this
  change (φ x * φ x * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
    ((Int.natAbs (φ x) * Int.natAbs (φ x) : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
  rw [hsq]; grind

theorem liftG_fpConvInt_eqv (p n : Nat) (f g : Nat → Int) (x : Nat) :
    liftG (fpConvInt p n f g) x ≈g fpConv p n (liftG f) (liftG g) x := by
  unfold liftG fpConvInt fpConv
  generalize List.range (p ^ n) = l
  induction l with
  | nil => exact GaussRat.eqv_refl _
  | cons a t ih =>
    simp only [sumInt_cons, gSum]
    have hmul : (⟨QRat.ofInt (f a * g (fpSub p n x a)), QRat.zero⟩ : GaussRat) ≈g
        ⟨QRat.ofInt (f a), QRat.zero⟩ * ⟨QRat.ofInt (g (fpSub p n x a)), QRat.zero⟩ := by
      constructor
      · unfold QRat.eqv QRat.ofInt QRat.zero
        change (f a * g (fpSub p n x a)) * (((1 * 1) * (1 * 1) : Nat) : Int) =
          ((f a * g (fpSub p n x a)) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((1 * 1 : Nat) : Int)) * 1; grind
      · unfold QRat.eqv QRat.ofInt QRat.zero
        change 0 * (((1 * 1) * (1 * 1) : Nat) : Int) =
          ((f a * 0) * ((1 * 1 : Nat) : Int) + (0 * g (fpSub p n x a)) * ((1 * 1 : Nat) : Int)) * 1; grind
    have hadd : ∀ u v : Int, (⟨QRat.ofInt (u + v), QRat.zero⟩ : GaussRat) ≈g
        ⟨QRat.ofInt u, QRat.zero⟩ + ⟨QRat.ofInt v, QRat.zero⟩ := fun u v => by
      constructor
      · unfold QRat.eqv QRat.ofInt; change (u + v) * ((1 * 1 : Nat) : Int) = (u * 1 + v * 1) * 1; grind
      · change QRat.zero ≈q QRat.zero + QRat.zero; decide
    exact GaussRat.eqv_trans (hadd _ _) (GaussRat.eqv_add_congr hmul ih)

/-- `|fpDft (1_{-B}) γ - (fpDft (1_B) γ).conj|^2 ≤ N^2 / E^2` for any `B : Nat → Bool`! -/
theorem fpDft_neg_ind_conj_approx {p n E : Nat} (hp : IsPrimeNat p) (R : FpRoot p E)
    (B : Nat → Bool) (γ : Nat) :
    QRat.ofNat (E * E) *
      (fpDft R.ω p n (liftG (fun z => indInt B (fpNeg p n z))) γ - (fpDft R.ω p n (indG B) γ).conj).normSq ≤
    QRat.ofNat (p ^ (2 * n)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let N := p ^ n
  have hL : fpDft R.ω p n (liftG (fun z => indInt B (fpNeg p n z))) γ ≈g
      gSum (List.range N) (fun y => indG B y * fpChi R.ω p n γ (fpNeg p n y)) := by
    unfold fpDft
    have him : ∀ l (h : Nat → GaussRat), (gSum l h).im ≈q rSum l (fun z => (h z).im) := by
      intro l h; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
    have hre_neg := rSum_reindex_range N (fun y => fpNeg p n y) (fun y => fpNeg p n y)
      (fun _ _ => fpNeg_lt hp1 n _) (fun _ _ => fpNeg_lt hp1 n _)
      (fun y hy => fpNeg_neg hp1 hy) (fun y hy => fpNeg_neg hp1 hy)
      (fun z => (liftG (fun w => indInt B (fpNeg p n w)) z * fpChi R.ω p n γ z).re)
    have him_neg := rSum_reindex_range N (fun y => fpNeg p n y) (fun y => fpNeg p n y)
      (fun _ _ => fpNeg_lt hp1 n _) (fun _ _ => fpNeg_lt hp1 n _)
      (fun y hy => fpNeg_neg hp1 hy) (fun y hy => fpNeg_neg hp1 hy)
      (fun z => (liftG (fun w => indInt B (fpNeg p n w)) z * fpChi R.ω p n γ z).im)
    have hbij : gSum (List.range N) (fun z => liftG (fun w => indInt B (fpNeg p n w)) z * fpChi R.ω p n γ z) ≈g
        gSum (List.range N) (fun y => liftG (fun w => indInt B (fpNeg p n w)) (fpNeg p n y) * fpChi R.ω p n γ (fpNeg p n y)) :=
      ⟨QRat.eqv_trans (gSum_re_eqv _ _) (QRat.eqv_trans (QRat.eqv_symm hre_neg) (QRat.eqv_symm (gSum_re_eqv _ _))),
       QRat.eqv_trans (him _ _) (QRat.eqv_trans (QRat.eqv_symm him_neg) (QRat.eqv_symm (him _ _)))⟩
    refine GaussRat.eqv_trans hbij (gSum_eqv_congr (List.range N) fun y hy => ?_)
    rw [List.mem_range] at hy
    have hind : liftG (fun w => indInt B (fpNeg p n w)) (fpNeg p n y) ≈g indG B y := by
      dsimp only [liftG]; rw [fpNeg_neg hp1 hy]
      unfold indInt indG; cases B y <;> exact GaussRat.eqv_refl _
    exact GaussRat.eqv_mul_congr hind (GaussRat.eqv_refl _)
  have hR : (fpDft R.ω p n (indG B) γ).conj ≈g
      gSum (List.range N) (fun y => indG B y * (fpChi R.ω p n γ y).conj) := by
    unfold fpDft
    have hconj_sum : ∀ (l : List Nat) (h : Nat → GaussRat), (gSum l h).conj ≈g gSum l (fun x => (h x).conj) := by
      intro l h; induction l with
      | nil => exact ⟨QRat.eqv_refl _, by change -QRat.zero ≈q QRat.zero; decide⟩
      | cons a ts ih =>
        simp only [gSum]
        have hca : ∀ u v : GaussRat, (u + v).conj ≈g u.conj + v.conj := fun u v => by
          unfold GaussRat.conj; refine ⟨QRat.eqv_refl _, ?_⟩
          unfold QRat.eqv
          change (-(u.im.num * (v.im.den : Int) + v.im.num * (u.im.den : Int))) * ((u.im.den * v.im.den : Nat) : Int) =
            ((-u.im.num) * (v.im.den : Int) + (-v.im.num) * (u.im.den : Int)) * ((u.im.den * v.im.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact GaussRat.eqv_trans (hca _ _) (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ih)
    refine GaussRat.eqv_trans (hconj_sum _ _) (gSum_eqv_congr (List.range N) fun y _ => ?_)
    unfold indG; cases B y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0L := GaussRat.eqv_trans (GaussRat.mul_comm_eqv GaussRat.zero (fpChi R.ω p n γ y)) (gauss_mul_zero_eqv _)
      have h0R := GaussRat.eqv_trans (GaussRat.mul_comm_eqv GaussRat.zero (fpChi R.ω p n γ y).conj) (gauss_mul_zero_eqv _)
      exact GaussRat.eqv_trans ⟨h0L.1, QRat.eqv_neg_congr h0L.2⟩
        (GaussRat.eqv_trans ⟨QRat.eqv_refl _, by change -QRat.zero ≈q QRat.zero; decide⟩ (GaussRat.eqv_symm h0R))
    · have h1 := GaussRat.one_mul_eqv (fpChi R.ω p n γ y)
      have h2 := GaussRat.one_mul_eqv (fpChi R.ω p n γ y).conj
      have hcc : ∀ u v : GaussRat, u ≈g v → u.conj ≈g v.conj := fun _ _ h => ⟨h.1, QRat.eqv_neg_congr h.2⟩
      exact GaussRat.eqv_trans (hcc _ _ h1) (GaussRat.eqv_symm h2)
  have hdiff := GaussRat.eqv_trans (GaussRat.eqv_sub_congr hL hR)
    (GaussRat.eqv_trans (GaussRat.eqv_symm (gSum_sub (List.range N) _ _))
      (gSum_eqv_congr (List.range N) fun y _ => GaussRat.eqv_symm (GaussRat.mul_sub_eqv (indG B y) _ _)))
  have hcs := normSq_gSum_le_rSum (List.range N) (fun y => indG B y * (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj))
  rw [List.length_range] at hcs
  have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E))
    (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hdiff) hcs)
  have hpull : QRat.ofNat (E * E) * (QRat.ofNat N * rSum (List.range N) (fun y => (indG B y * (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj)).normSq)) ≈q
      QRat.ofNat N * rSum (List.range N) (fun y => QRat.ofNat (E * E) * (indG B y * (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj)).normSq) := by
    let S := rSum (List.range N) (fun y => (indG B y * (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj)).normSq)
    have hsw : QRat.ofNat (E * E) * (QRat.ofNat N * S) ≈q QRat.ofNat N * (QRat.ofNat (E * E) * S) := by
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * ((N : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int) =
        ((N : Int) * (((E * E : Nat) : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans hsw (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_mul_left _ _ _)))
  have hpt : ∀ y ∈ List.range N,
      QRat.ofNat (E * E) * (indG B y * (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj)).normSq ≤ QRat.one := by
    intro y _
    have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E)))
      (normSq_mul (indG B y) (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj))
    have hsymm : (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj).normSq ≈q
        ((fpChi R.ω p n γ y).conj - fpChi R.ω p n γ (fpNeg p n y)).normSq := by
      have hsq : ∀ u v : QRat, (u - v) * (u - v) ≈q (v - u) * (v - u) := fun u v => by
        unfold QRat.eqv
        change ((u.num * (v.den : Int) - v.num * (u.den : Int)) * (u.num * (v.den : Int) - v.num * (u.den : Int))) * (((v.den * u.den) * (v.den * u.den) : Nat) : Int) =
          ((v.num * (u.den : Int) - u.num * (v.den : Int)) * (v.num * (u.den : Int) - u.num * (v.den : Int))) * (((u.den * v.den) * (u.den * v.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (hsq _ _) (hsq _ _)
    have hclose := QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E))
      (QRat.le_of_eqv_left hsymm (fpChi_conj_approx R.unit hp1 n γ y))) R.pow_p_close
    have hind_le : (indG B y).normSq ≤ QRat.one := by unfold indG; cases B y <;> decide
    have hcomm : QRat.ofNat (E * E) * ((indG B y).normSq * (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj).normSq) ≈q
        (indG B y).normSq * (QRat.ofNat (E * E) * (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj).normSq) := by
      let U := (indG B y).normSq; let V := (fpChi R.ω p n γ (fpNeg p n y) - (fpChi R.ω p n γ y).conj).normSq
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * (U.num * V.num)) * ((U.den * (1 * V.den) : Nat) : Int) =
        (U.num * (((E * E : Nat) : Int) * V.num)) * ((1 * (U.den * V.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm)
      (QRat.le_trans (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg _) hclose) (QRat.mul_one_eqv _)) hind_le)
  have hsum := rSum_le_of_le_const (List.range N) hpt; rw [List.length_range] at hsum
  have hfin := QRat.le_trans (QRat.le_of_eqv_right hmulE hpull) (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum)
  refine QRat.le_of_eqv_right hfin ?_
  have hNN : N * N = p ^ (2 * n) := by dsimp only [N]; rw [← Nat.pow_add, show n + n = 2 * n by omega]
  unfold QRat.eqv QRat.ofNat QRat.one QRat.ofInt
  change ((N : Int) * ((N : Int) * 1)) * 1 = ((p ^ (2 * n) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
  rw [← hNN]; simp only [Int.natCast_mul, Int.natCast_one]; grind

/-- Uniform DFT normSq bound: if `∀ x < p^n, |h x|^2 ≤ B`, then `|fpDft h γ|^2 ≤ N^2 * B`. -/
theorem fpDft_normSq_le {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one) (p n : Nat)
    (h : Nat → GaussRat) {B : QRat} (hh : ∀ x < p ^ n, (h x).normSq ≤ B) (γ : Nat) :
    (fpDft ω p n h γ).normSq ≤ QRat.ofNat (p ^ (2 * n)) * B := by
  let N := p ^ n
  have hcs := normSq_gSum_le_rSum (List.range N) (fun x => h x * fpChi ω p n γ x)
  rw [List.length_range] at hcs
  have hpt : ∀ x ∈ List.range N, (h x * fpChi ω p n γ x).normSq ≤ B := fun x hx => by
    have h1 := QRat.eqv_trans (normSq_mul (h x) (fpChi ω p n γ x))
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (fpChi_normSq hunit p n γ x)) (QRat.mul_one_eqv _))
    exact QRat.le_of_eqv_left h1 (hh x (List.mem_range.mp hx))
  have hsum := rSum_le_of_le_const (List.range N) hpt; rw [List.length_range] at hsum
  refine QRat.le_of_eqv_right (QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum)) ?_
  have hNN : N * N = p ^ (2 * n) := by dsimp only [N]; rw [← Nat.pow_add, show n + n = 2 * n by omega]
  unfold QRat.eqv QRat.ofNat
  change ((N : Int) * ((N : Int) * B.num)) * ((1 * B.den : Nat) : Int) =
    (((p ^ (2 * n) : Nat) : Int) * B.num) * ((1 * (1 * B.den) : Nat) : Int)
  rw [← hNN]; simp only [Int.natCast_mul, Int.natCast_one]; grind

/-- Nonnegativity & total mass of `fpConvInt`. -/
theorem fpConvInt_nonneg (p n : Nat) (f g : Nat → Int)
    (hf : ∀ x < p ^ n, 0 ≤ f x) (hg : ∀ x < p ^ n, 0 ≤ g x)
    {hp1 : 1 ≤ p} (x : Nat) : 0 ≤ fpConvInt p n f g x :=
  sumInt_nonneg (List.range (p ^ n)) _ fun a ha =>
    Int.mul_nonneg (hf a (List.mem_range.mp ha)) (hg _ (fpSub_lt hp1 n x a))

theorem sumInt_fpConvInt {p : Nat} (hp : 1 ≤ p) (n : Nat) (f g : Nat → Int) :
    sumInt (List.range (p ^ n)) (fpConvInt p n f g) =
    sumInt (List.range (p ^ n)) f * sumInt (List.range (p ^ n)) g := by
  unfold fpConvInt
  rw [sumInt_swap]
  have hper : ∀ a ∈ List.range (p ^ n),
      sumInt (List.range (p ^ n)) (fun x => f a * g (fpSub p n x a)) = f a * sumInt (List.range (p ^ n)) g := by
    intro a _
    rw [sumInt_mul_left]
    congr 1
    exact sumInt_fp_translate hp n (fpNeg p n a) g
  rw [sumInt_congr _ _ _ hper, sumInt_mul_right]

theorem fpConvPowInt_nonneg {p : Nat} (hp : 1 ≤ p) (n : Nat) (f : Nat → Int)
    (hf : ∀ x < p ^ n, 0 ≤ f x) : ∀ (m x : Nat), 0 ≤ fpConvPowInt p n f m x
  | 0, x => by unfold fpConvPowInt; split <;> omega
  | m + 1, x => fpConvInt_nonneg p n f (fpConvPowInt p n f m) hf (fun y _ => fpConvPowInt_nonneg hp n f hf m y) (hp1 := hp) x

theorem sumInt_fpConvPowInt {p : Nat} (hp : 1 ≤ p) (n : Nat) (f : Nat → Int) :
    ∀ m : Nat, sumInt (List.range (p ^ n)) (fpConvPowInt p n f m) = (sumInt (List.range (p ^ n)) f) ^ m
  | 0 => by
    change sumInt (List.range (p ^ n)) (fun x => if x = 0 then (1 : Int) else 0) = _
    have hpos : 0 < p ^ n := Nat.one_le_pow n p hp
    have hpick : ∀ k, 0 < k → sumInt (List.range k) (fun x => if x = 0 then (1 : Int) else 0) = 1 := by
      intro k; induction k with
      | zero => intro h; omega
      | succ s ih =>
        intro _; cases s with
        | zero => simp [List.range_succ, sumInt]
        | succ t =>
          rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil, ih (by omega)]
          simp
    rw [hpick (p ^ n) hpos, Int.pow_zero]
  | m + 1 => by
    change sumInt (List.range (p ^ n)) (fpConvInt p n f (fpConvPowInt p n f m)) = _
    rw [sumInt_fpConvInt hp n f (fpConvPowInt p n f m), sumInt_fpConvPowInt hp n f m, Int.pow_succ, Int.mul_comm]

theorem fpConvInt_le_sum {p : Nat} (_hp : 1 ≤ p) (n : Nat) (f : Nat → Int)
    (hf : ∀ x < p ^ n, 0 ≤ f x) {x : Nat} (hx : x < p ^ n) :
    f x ≤ sumInt (List.range (p ^ n)) f := by
  have hgen : ∀ (l : List Nat), (∀ y ∈ l, 0 ≤ f y) → x ∈ l → f x ≤ sumInt l f := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons a t ih =>
      intro hnn hm; rw [sumInt_cons]
      rcases List.mem_cons.mp hm with rfl | ht
      · have := sumInt_nonneg t f (fun y hy => hnn y (List.mem_cons_of_mem x hy)); omega
      · have h1 := ih (fun y hy => hnn y (List.mem_cons_of_mem a hy)) ht
        have h2 := hnn a (List.mem_cons_self ..); omega
  exact hgen (List.range (p ^ n)) (fun y hy => hf y (List.mem_range.mp hy)) (List.mem_range.mpr hx)

/-- `m`-step almost-periodicity bound along support of `(1_T * 1_{-T})^{*m}`! -/
theorem fpConvPow_symm_almost_period_bound {p : Nat} (hp : IsPrimeNat p) (n m r : Nat)
    (T : Nat → Bool) (f : Nat → Int) (B : Nat) (hr : 1 ≤ r)
    (hstep : ∀ t1 < p ^ n, ∀ t2 < p ^ n, T t1 = true → T t2 = true →
      sumInt (List.range (p ^ n)) (fun x => (f (fpAdd p n x (fpSub p n t1 t2)) - f x) ^ (2 * r)) ≤ (B : Int)) :
    let S_T := fpConvInt p n (indInt T) (fun z => indInt T (fpNeg p n z))
    ∀ h < p ^ n, fpConvPowInt p n S_T m h ≠ 0 →
      sumInt (List.range (p ^ n)) (fun x => (f (fpSub p n x h) - f x) ^ (2 * r)) ≤ ((m ^ (2 * r) * B : Nat) : Int) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  intro S_T
  -- Every `h` in support of `S_T^{*m}` is a sum of `m` steps `t2 - t1` (so `-h` is a sum of `m` steps `t1 - t2`!)
  have hrep : ∀ (j h : Nat), h < p ^ n → fpConvPowInt p n S_T j h ≠ 0 →
      ∃ ds : List Nat, ds.length = j ∧
        (∀ d ∈ ds, d < p ^ n ∧ ∃ t1 < p ^ n, ∃ t2 < p ^ n, T t1 = true ∧ T t2 = true ∧ d = fpSub p n t1 t2) ∧
        ds.foldr (fpAdd p n) 0 = fpNeg p n h := by
    intro j; induction j with
    | zero =>
      intro h _ hne; unfold fpConvPowInt at hne
      have hh0 : h = 0 := by by_cases h0 : h = 0; exact h0; simp [h0] at hne
      subst hh0; refine ⟨[], rfl, (fun _ hm => nomatch hm), ?_⟩
      apply fpVec_ext hp1 n (Nat.one_le_pow n p hp1) (fpNeg_lt hp1 n 0)
      intro i hi; rw [fpCoord_neg hp1 hi, fpCoord_zero, Nat.sub_zero, Nat.mod_self]
    | succ j' ihj =>
      intro h hh hne; unfold fpConvPowInt fpConvInt at hne
      have hex : ∀ (l : List Nat) (φ : Nat → Int), sumInt l φ ≠ 0 → ∃ a ∈ l, φ a ≠ 0 := by
        intro l φ; induction l with
        | nil => intro h0; exact absurd rfl h0
        | cons a t iht =>
          intro h0; rw [sumInt_cons] at h0
          by_cases ha : φ a ≠ 0
          · exact ⟨a, List.mem_cons_self .., ha⟩
          · obtain ⟨b, hb, hfb⟩ := iht (by omega); exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩
      obtain ⟨d0, hd0m, hd0_ne⟩ := hex (List.range (p ^ n)) _ hne
      have hd0 : d0 < p ^ n := List.mem_range.mp hd0m
      have hS_ne : S_T d0 ≠ 0 := fun h0 => hd0_ne (by rw [h0, Int.zero_mul])
      have hP_ne : fpConvPowInt p n S_T j' (fpSub p n h d0) ≠ 0 := fun h0 => hd0_ne (by rw [h0, Int.mul_zero])
      -- Extract `t1, t2 ∈ T` with `d0 = t2 - t1`, hence `-d0 = t1 - t2`!
      unfold S_T fpConvInt at hS_ne
      obtain ⟨t2, ht2m, ht2_ne⟩ := hex (List.range (p ^ n)) _ hS_ne
      have ht2 : t2 < p ^ n := List.mem_range.mp ht2m
      have hTt2 : T t2 = true := by cases h' : T t2; simp [indInt, h'] at ht2_ne; rfl
      let t1 := fpNeg p n (fpSub p n d0 t2)
      have ht1 : t1 < p ^ n := fpNeg_lt hp1 n _
      have hTt1 : T t1 = true := by cases h' : T t1; simp [indInt, hTt2, t1, h'] at ht2_ne; rfl
      have hneg_d0 : fpNeg p n d0 = fpSub p n t1 t2 := by
        dsimp only [t1]; unfold fpSub
        rw [fpNeg_add hp1, fpNeg_neg hp1 ht2, fpAdd_comm hp1 n (fpNeg p n d0)]
        rw [fpAdd_assoc hp1, fpAdd_comm hp1 n (fpNeg p n d0) (fpNeg p n t2), ← fpAdd_assoc hp1,
            fpAdd_neg hp1, fpZero_add hp1 (fpNeg_lt hp1 n d0)]
      obtain ⟨ds, hlen, hds_mem, hfold⟩ := ihj (fpSub p n h d0) (fpSub_lt hp1 n h d0) hP_ne
      refine ⟨fpNeg p n d0 :: ds, by simp [hlen], ?_, ?_⟩
      · intro d hd; rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨fpNeg_lt hp1 n d0, t1, ht1, t2, ht2, hTt1, hTt2, hneg_d0⟩
        · exact hds_mem d hd'
      · simp only [List.foldr_cons, hfold]; unfold fpSub
        rw [fpNeg_add hp1, fpNeg_neg hp1 hd0, fpAdd_comm hp1 n (fpNeg p n h), ← fpAdd_assoc hp1,
            fpAdd_comm hp1 n (fpNeg p n d0), fpAdd_neg hp1, fpZero_add hp1 (fpNeg_lt hp1 n h)]
  intro h hh hne
  obtain ⟨ds, hlen, hds_mem, hfold⟩ := hrep m h hh hne
  -- Telescope `f(x - h) - f(x) = f(x + (-h)) - f(x)` along `ds`!
  cases m with
  | zero =>
    have hds0 : ds = [] := List.eq_nil_of_length_eq_zero hlen
    subst hds0; simp only [List.foldr_nil] at hfold
    have hh0 : h = 0 := by
      have := congrArg (fpNeg p n) hfold
      rw [fpNeg_neg hp1 hh] at this
      have hn0 : fpNeg p n 0 = 0 := by
        apply fpVec_ext hp1 n (fpNeg_lt hp1 n 0) (Nat.one_le_pow n p hp1)
        intro i hi; rw [fpCoord_neg hp1 hi, fpCoord_zero, Nat.sub_zero, Nat.mod_self]
      rw [hn0] at this; exact this.symm
    subst hh0
    have hsub0 : ∀ x < p ^ n, fpSub p n x 0 = x := fun x hx => by
      unfold fpSub
      have hn0 : fpNeg p n 0 = 0 := by
        apply fpVec_ext hp1 n (fpNeg_lt hp1 n 0) (Nat.one_le_pow n p hp1)
        intro i hi; rw [fpCoord_neg hp1 hi, fpCoord_zero, Nat.sub_zero, Nat.mod_self]
      rw [hn0, fpAdd_zero hp1 hx]
    have hz : sumInt (List.range (p ^ n)) (fun x => (f (fpSub p n x 0) - f x) ^ (2 * r)) = 0 := by
      have h0 : ∀ x ∈ List.range (p ^ n), (f (fpSub p n x 0) - f x) ^ (2 * r) = 0 := fun x hx => by
        rw [hsub0 x (List.mem_range.mp hx), Int.sub_self]
        rw [show 2 * r = (2 * r - 1) + 1 by omega, Int.pow_succ]; simp
      rw [sumInt_congr _ _ _ h0, sumInt_const]; simp
    rw [hz]; exact Int.natCast_nonneg _
  | succ m' =>
    -- Prefix sums `pref k = (ds.take k).foldr (fpAdd p n) 0`!
    let pref (j : Nat) : Nat := (ds.take j).foldr (fpAdd p n) 0
    have hpref0 : pref 0 = 0 := rfl
    have hpref_full : pref (m' + 1) = fpNeg p n h := by dsimp only [pref]; rw [List.take_of_length_le (by omega), hfold]
    have hpref_step : ∀ j, (hj : j < m' + 1) → pref (j + 1) = fpAdd p n (pref j) (ds[j]'(by omega)) := by
      intro j hj; dsimp only [pref]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega : j < ds.length)]; simp only [Option.toList_some]
      have hfold_app : ∀ (l : List Nat) (a : Nat), a < p ^ n →
          (l ++ [a]).foldr (fpAdd p n) 0 = fpAdd p n (l.foldr (fpAdd p n) 0) a := by
        intro l a ha; induction l with
        | nil => rw [List.nil_append, List.foldr_cons, List.foldr_nil, fpAdd_zero hp1 ha, fpZero_add hp1 ha]
        | cons u ts ih => simp only [List.cons_append, List.foldr_cons, ih, fpAdd_assoc hp1]
      exact hfold_app (ds.take j) (ds[j]'(by omega)) (hds_mem _ (List.getElem_mem (by omega : j < ds.length))).1
    have htelesc : ∀ x < p ^ n,
        f (fpSub p n x h) - f x =
        sumInt (List.range (m' + 1)) (fun j => f (fpAdd p n x (pref (j + 1))) - f (fpAdd p n x (pref j))) := by
      intro x hx
      have hgen : ∀ k, k ≤ m' + 1 →
          sumInt (List.range k) (fun j => f (fpAdd p n x (pref (j + 1))) - f (fpAdd p n x (pref j))) =
          f (fpAdd p n x (pref k)) - f x := by
        intro k; induction k with
        | zero => intro _; simp [sumInt, hpref0, fpAdd_zero hp1 hx]
        | succ s ihs =>
          intro hs; rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil, ihs (by omega)]; omega
      rw [hgen (m' + 1) (Nat.le_refl _), hpref_full]; rfl
    have hpt : ∀ x ∈ List.range (p ^ n),
        (f (fpSub p n x h) - f x) ^ (2 * r) ≤
        (((m' + 1) ^ (2 * r - 1) : Nat) : Int) *
          sumInt (List.range (m' + 1)) (fun j => (f (fpAdd p n x (pref (j + 1))) - f (fpAdd p n x (pref j))) ^ (2 * r)) := by
      intro x hx
      rw [htelesc x (List.mem_range.mp hx)]
      have habs := abs_sumInt_le (List.range (m' + 1)) (fun j => f (fpAdd p n x (pref (j + 1))) - f (fpAdd p n x (pref j)))
      have hpm := pow_sumNat_le_length_mul_sumNat_pow (List.range (m' + 1))
        (fun j => Int.natAbs (f (fpAdd p n x (pref (j + 1))) - f (fpAdd p n x (pref j)))) (2 * r) (by omega)
      rw [List.length_range] at hpm
      have hnat := Nat.le_trans (Nat.pow_le_pow_left habs (2 * r)) hpm
      rw [int_even_pow_eq_natAbs, sumInt_even_pow_eq_ofNat]
      have hcast := Int.ofNat_le.mpr hnat
      simpa [Int.natCast_mul] using hcast
    have hsum := sumInt_le_sumInt (List.range (p ^ n)) _ _ hpt
    rw [sumInt_mul_left, sumInt_swap] at hsum
    have hper_j : ∀ j ∈ List.range (m' + 1),
        sumInt (List.range (p ^ n)) (fun x => (f (fpAdd p n x (pref (j + 1))) - f (fpAdd p n x (pref j))) ^ (2 * r)) ≤ (B : Int) := by
      intro j hj; rw [List.mem_range] at hj
      have hrew : sumInt (List.range (p ^ n)) (fun x => (f (fpAdd p n x (pref (j + 1))) - f (fpAdd p n x (pref j))) ^ (2 * r)) =
          sumInt (List.range (p ^ n)) (fun x => (f (fpAdd p n (fpAdd p n x (pref j)) (ds[j]'(by omega))) - f (fpAdd p n x (pref j))) ^ (2 * r)) := by
        apply sumInt_congr; intro x _; rw [hpref_step j hj, fpAdd_assoc hp1]
      rw [hrew, sumInt_fp_translate hp1 n (pref j) (fun y => (f (fpAdd p n y (ds[j]'(by omega))) - f y) ^ (2 * r))]
      obtain ⟨_, t1, ht1, t2, ht2, hT1, hT2, hdeq⟩ := hds_mem (ds[j]'(by omega)) (List.getElem_mem (by omega))
      rw [hdeq]; exact hstep t1 ht1 t2 ht2 hT1 hT2
    have hsum_B := sumInt_le_sumInt (List.range (m' + 1)) _ (fun _ => (B : Int)) hper_j
    rw [sumInt_const, List.length_range] at hsum_B
    calc sumInt (List.range (p ^ n)) (fun x => (f (fpSub p n x h) - f x) ^ (2 * r))
        ≤ (((m' + 1) ^ (2 * r - 1) : Nat) : Int) * (((m' + 1 : Nat) : Int) * (B : Int)) :=
          Int.le_trans hsum (Int.mul_le_mul_of_nonneg_left hsum_B (Int.natCast_nonneg _))
      _ = (((m' + 1) ^ (2 * r) * B : Nat) : Int) := by
          have hpow : (m' + 1) ^ (2 * r - 1) * (m' + 1) = (m' + 1) ^ (2 * r) := by
            rw [← Nat.pow_succ, Nat.succ_eq_add_one]; congr 1; omega
          rw [← Int.mul_assoc, ← Int.natCast_mul, hpow, Int.natCast_mul]

/-- Explicit `E`-independent error constant for `fpDft (S_T^{*j}) γ - (|T̂(γ)|^2)^j`. -/
def symmPowDftErr (N : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => 4 * (N ^ (4 * j + 6) + N ^ 4 * symmPowDftErr N j + N ^ (4 * j) * (2 * N ^ 4 + 2 * N ^ 4))

/-- Explicit `E`-independent error bound on `fpDft (S_T^{*j}) γ` vs `⟨(|T̂(γ)|^2)^j, 0⟩`! -/
theorem fpDft_symmPow_approx {p n E : Nat} (hp : IsPrimeNat p) (R : FpRoot p E)
    (T : Nat → Bool) (γ : Nat) :
    let N := p ^ n
    let S_T := fpConvInt p n (indInt T) (fun z => indInt T (fpNeg p n z))
    ∀ j : Nat,
      QRat.ofNat (E * E) *
        (fpDft R.ω p n (liftG (fpConvPowInt p n S_T j)) γ -
         ⟨qpow (fpDft R.ω p n (indG T) γ).normSq j, QRat.zero⟩).normSq ≤
      QRat.ofNat (symmPowDftErr N j) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  intro N S_T
  -- Pointwise bounds: `0 ≤ S_T(x) ≤ N` and `0 ≤ S_T^{*j}(x) ≤ N^(2j)`!
  have hST_nn : ∀ x < N, 0 ≤ S_T x := fun x _ =>
    fpConvInt_nonneg p n (indInt T) (fun z => indInt T (fpNeg p n z))
      (fun _ _ => by unfold indInt; split <;> omega) (fun _ _ => by unfold indInt; split <;> omega) (hp1 := hp1) x
  have hST_sum : sumInt (List.range N) S_T = ((setCardFp p n T * setCardFp p n T : Nat) : Int) := by
    dsimp only [S_T]; rw [sumInt_fpConvInt hp1 n]
    have hT : sumInt (List.range N) (indInt T) = (setCardFp p n T : Int) := by
      rw [setCardFp_eq_sumNat, ← sumInt_ofNat]; apply sumInt_congr; intro x _; unfold indInt; cases T x <;> rfl
    rw [sumInt_fp_neg hp1 n (indInt T), hT, Int.natCast_mul]
  have hST_le : ∀ x < N, (liftG S_T x).normSq ≤ QRat.ofNat (N * N) := by
    intro x hx
    have hnn := hST_nn x hx
    have hle1 := fpConvInt_le_sum hp1 n S_T hST_nn hx
    rw [hST_sum] at hle1
    have hT_le : setCardFp p n T ≤ N := setCardFp_le p n T
    have habs : Int.natAbs (S_T x) ≤ N * N := by
      have h1 : setCardFp p n T * setCardFp p n T ≤ N * N := Nat.mul_le_mul hT_le hT_le
      omega
    -- Actually `S_T x ≤ N` directly since `indInt ≤ 1`!
    have hle_N : S_T x ≤ (N : Int) := by
      dsimp only [S_T, fpConvInt]
      have h1 := sumInt_le_sumInt (List.range N) (fun a => indInt T a * indInt T (fpNeg p n (fpSub p n x a))) (fun _ => 1)
        (fun a _ => by unfold indInt; cases T a <;> cases T (fpNeg p n (fpSub p n x a)) <;> decide)
      rw [sumInt_const, List.length_range, Int.mul_one] at h1; exact h1
    have habs_N : Int.natAbs (S_T x) ≤ N := by omega
    refine QRat.le_of_eqv_left (liftG_normSq S_T x) ?_
    change ((Int.natAbs (S_T x) * Int.natAbs (S_T x) : Nat) : Int) * 1 ≤ ((N * N : Nat) : Int) * 1
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.mul_le_mul habs_N habs_N)) (by omega)
  have hPow_le : ∀ (j x : Nat), x < N → (liftG (fpConvPowInt p n S_T j) x).normSq ≤ QRat.ofNat (N ^ (4 * j)) := by
    intro j x hx
    have hnn := fpConvPowInt_nonneg hp1 n S_T hST_nn j x
    have hle1 := fpConvInt_le_sum hp1 n (fpConvPowInt p n S_T j) (fun y _ => fpConvPowInt_nonneg hp1 n S_T hST_nn j y) hx
    rw [sumInt_fpConvPowInt hp1 n S_T j, hST_sum] at hle1
    have hT_le : setCardFp p n T ≤ N := setCardFp_le p n T
    have hpow_le : (setCardFp p n T * setCardFp p n T) ^ j ≤ N ^ (2 * j) := by
      calc (setCardFp p n T * setCardFp p n T) ^ j ≤ (N * N) ^ j := Nat.pow_le_pow_left (Nat.mul_le_mul hT_le hT_le) j
        _ = N ^ (2 * j) := by rw [← Nat.pow_two, ← Nat.pow_mul]
    have habs : Int.natAbs (fpConvPowInt p n S_T j x) ≤ N ^ (2 * j) := by
      rw [← Int.natCast_pow] at hle1; omega
    have hsq : Int.natAbs (fpConvPowInt p n S_T j x) * Int.natAbs (fpConvPowInt p n S_T j x) ≤ N ^ (4 * j) := by
      have h4j : N ^ (2 * j) * N ^ (2 * j) = N ^ (4 * j) := by rw [← Nat.pow_add]; congr 1; omega
      rw [← h4j]; exact Nat.mul_le_mul habs habs
    refine QRat.le_of_eqv_left (liftG_normSq _ x) ?_
    change ((Int.natAbs (fpConvPowInt p n S_T j x) * Int.natAbs (fpConvPowInt p n S_T j x) : Nat) : Int) * 1 ≤
      ((N ^ (4 * j) : Nat) : Int) * 1
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hsq) (by omega)
  -- Step 1: Error bound on `fpDft (liftG S_T) γ - ⟨|T̂(γ)|^2, 0⟩`!
  have hST_err : QRat.ofNat (E * E) * (fpDft R.ω p n (liftG S_T) γ - ⟨(fpDft R.ω p n (indG T) γ).normSq, QRat.zero⟩).normSq ≤
      QRat.ofNat (2 * N ^ 4 + 2 * N ^ 4) := by
    have hconv_eq : fpDft R.ω p n (liftG S_T) γ ≈g
        fpDft R.ω p n (fpConv p n (indG T) (liftG (fun z => indInt T (fpNeg p n z)))) γ := by
      unfold fpDft
      apply gSum_eqv_congr; intro x _
      have h1 := liftG_fpConvInt_eqv p n (indInt T) (fun z => indInt T (fpNeg p n z)) x
      have h2 : fpConv p n (liftG (indInt T)) (liftG (fun z => indInt T (fpNeg p n z))) x ≈g
          fpConv p n (indG T) (liftG (fun z => indInt T (fpNeg p n z))) x := by
        unfold fpConv; apply gSum_eqv_congr; intro y _
        have hind : liftG (indInt T) y ≈g indG T y := by unfold liftG indInt indG; cases T y <;> exact GaussRat.eqv_refl _
        exact GaussRat.eqv_mul_congr hind (GaussRat.eqv_refl _)
      exact GaussRat.eqv_mul_congr (GaussRat.eqv_trans h1 h2) (GaussRat.eqv_refl _)
    have hconv_err := fpDft_conv_approx (n := n) (B1 := QRat.one) (B2 := QRat.one) hp R (indG T)
      (liftG (fun z => indInt T (fpNeg p n z)))
      (by decide : QRat.zero ≤ QRat.one)
      (fun x _ => by unfold indG; cases T x <;> decide)
      (fun x _ => by dsimp only [liftG, indInt]; cases T (fpNeg p n x) <;> decide) γ
    have hneg_err := fpDft_neg_ind_conj_approx (n := n) hp R T γ
    have hT_ns : (fpDft R.ω p n (indG T) γ).normSq ≤ QRat.ofNat (p ^ (2 * n)) := by
      have h1 := fpDft_normSq_le R.unit p n (indG T) (B := QRat.one) (fun x _ => by unfold indG; cases T x <;> decide) γ
      exact QRat.le_of_eqv_right h1 (QRat.mul_one_eqv _)
    -- Split `fpDft S_T - |T̂|^2 = (fpDft (T * -T) - T̂ * (-T)^) + T̂ * ((-T)^ - T̂*)`!
    let A1 := fpDft R.ω p n (fpConv p n (indG T) (liftG (fun z => indInt T (fpNeg p n z)))) γ -
        fpDft R.ω p n (indG T) γ * fpDft R.ω p n (liftG (fun z => indInt T (fpNeg p n z))) γ
    let A2 := fpDft R.ω p n (indG T) γ *
        (fpDft R.ω p n (liftG (fun z => indInt T (fpNeg p n z))) γ - (fpDft R.ω p n (indG T) γ).conj)
    have hsplit : fpDft R.ω p n (liftG S_T) γ - ⟨(fpDft R.ω p n (indG T) γ).normSq, QRat.zero⟩ ≈g A1 + A2 := by
      have h1 := GaussRat.eqv_sub_congr hconv_eq (GaussRat.eqv_symm (GaussRat.mul_conj_eqv (fpDft R.ω p n (indG T) γ)))
      have h2 : A2 ≈g fpDft R.ω p n (indG T) γ * fpDft R.ω p n (liftG (fun z => indInt T (fpNeg p n z))) γ -
          fpDft R.ω p n (indG T) γ * (fpDft R.ω p n (indG T) γ).conj := GaussRat.mul_sub_eqv ..
      have htele : ∀ u v w : GaussRat, (u - v) + (v - w) ≈g u - w := fun u v w => by
        have hq : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := fun a b c => by
          unfold QRat.eqv
          change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
              (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
            (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨hq .., hq ..⟩
      exact GaussRat.eqv_trans h1 (GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl A1) h2) (htele ..)))
    have htri := gauss_normSq_add_le A1 A2
    have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E))
      (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) htri)
    have hA1 : QRat.ofNat (E * E) * A1.normSq ≤ QRat.ofNat (N ^ 4) := by
      have hp4 : p ^ (4 * n) = N ^ 4 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 4]
      rw [hp4] at hconv_err
      exact QRat.le_of_eqv_right hconv_err (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (by decide : QRat.one * QRat.one ≈q QRat.one)) (QRat.mul_one_eqv _))
    have hA2 : QRat.ofNat (E * E) * A2.normSq ≤ QRat.ofNat (N ^ 4) := by
      have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E)))
        (normSq_mul (fpDft R.ω p n (indG T) γ) (fpDft R.ω p n (liftG (fun z => indInt T (fpNeg p n z))) γ - (fpDft R.ω p n (indG T) γ).conj))
      have hcomm : QRat.ofNat (E * E) * ((fpDft R.ω p n (indG T) γ).normSq *
            (fpDft R.ω p n (liftG (fun z => indInt T (fpNeg p n z))) γ - (fpDft R.ω p n (indG T) γ).conj).normSq) ≈q
          (fpDft R.ω p n (indG T) γ).normSq * (QRat.ofNat (E * E) *
            (fpDft R.ω p n (liftG (fun z => indInt T (fpNeg p n z))) γ - (fpDft R.ω p n (indG T) γ).conj).normSq) := by
        let U := (fpDft R.ω p n (indG T) γ).normSq; let V := (fpDft R.ω p n (liftG (fun z => indInt T (fpNeg p n z))) γ - (fpDft R.ω p n (indG T) γ).conj).normSq
        unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * (U.num * V.num)) * ((U.den * (1 * V.den) : Nat) : Int) =
          (U.num * (((E * E : Nat) : Int) * V.num)) * ((1 * (U.den * V.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (fpDft R.ω p n (indG T) γ)) hneg_err
      have h3 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat (p ^ (2 * n))))
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (p ^ (2 * n))) hT_ns)
      refine QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm) (QRat.le_trans (QRat.le_trans h2 h3) ?_)
      have hp4 : p ^ (2 * n) * p ^ (2 * n) = N ^ 4 := by
        dsimp only [N]; rw [← Nat.pow_add, show 2 * n + 2 * n = n * 4 by omega, Nat.pow_mul]
      unfold QRat.ofNat; change (((p ^ (2 * n) : Nat) : Int) * ((p ^ (2 * n) : Nat) : Int)) * 1 ≤ ((N ^ 4 : Nat) : Int) * ((1 * 1 : Nat) : Int)
      rw [← hp4]; simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hdist : QRat.ofNat (E * E) * (QRat.ofNat 2 * (A1.normSq + A2.normSq)) ≈q
        QRat.ofNat 2 * (QRat.ofNat (E * E) * A1.normSq) + QRat.ofNat 2 * (QRat.ofNat (E * E) * A2.normSq) := by
      let U := A1.normSq; let V := A2.normSq
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * (2 * (U.num * (V.den : Int) + V.num * (U.den : Int)))) * (((1 * (1 * U.den)) * (1 * (1 * V.den)) : Nat) : Int) =
        ((2 * (((E * E : Nat) : Int) * U.num)) * ((1 * (1 * V.den) : Nat) : Int) +
          (2 * (((E * E : Nat) : Int) * V.num)) * ((1 * (1 * U.den) : Nat) : Int)) * ((1 * (1 * (U.den * V.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hcomb := QRat.le_trans (QRat.le_of_eqv_right hmulE hdist)
      (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hA1)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hA2))
    refine QRat.le_of_eqv_right hcomb ?_
    unfold QRat.eqv QRat.ofNat
    change ((2 * ((N ^ 4 : Nat) : Int)) * ((1 * 1 : Nat) : Int) + (2 * ((N ^ 4 : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 =
      (((2 * N ^ 4 + 2 * N ^ 4 : Nat) : Int)) * (((1 * 1) * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_add, Int.natCast_mul]; grind
  -- Step 2: Induction on `j`!
  intro j; induction j with
  | zero =>
    have h0 : fpDft R.ω p n (liftG (fpConvPowInt p n S_T 0)) γ ≈g GaussRat.one := by
      change gSum (List.range (p ^ n)) (fun x => liftG (fun y => if y = 0 then (1 : Int) else 0) x * fpChi R.ω p n γ x) ≈g GaussRat.one
      have hN_pos : 0 < N := Nat.one_le_pow n p hp1
      have hgen : ∀ m, 0 < m →
          gSum (List.range m) (fun x => liftG (fun y => if y = 0 then 1 else 0) x * fpChi R.ω p n γ x) ≈g GaussRat.one := by
        intro m; induction m with
        | zero => intro h; omega
        | succ s ih =>
          intro _; cases s with
          | zero =>
            simp only [List.range_succ, List.range_zero, List.nil_append, gSum]
            have hchi0 : fpChi R.ω p n γ 0 = GaussRat.one := by
              unfold fpChi; rw [fpDot_zero_right]; unfold χ; simp [GaussRat.pow]
            rw [hchi0]
            exact GaussRat.eqv_trans (GaussRat.add_zero_eqv _) (by change GaussRat.one * GaussRat.one ≈g GaussRat.one; exact ⟨by decide, by decide⟩)
          | succ t =>
            rw [List.range_succ]
            have ha := gSum_append (List.range (t + 1)) [t + 1] (fun x => liftG (fun y => if y = 0 then 1 else 0) x * fpChi R.ω p n γ x)
            simp only [gSum] at ha
            have hz : liftG (fun y => if y = 0 then 1 else 0) (t + 1) * fpChi R.ω p n γ (t + 1) ≈g GaussRat.zero := by
              unfold liftG; simp only [show t + 1 ≠ 0 by omega, ↓reduceIte]
              exact GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (gauss_mul_zero_eqv _)
            exact GaussRat.eqv_trans ha (GaussRat.eqv_trans (GaussRat.eqv_add_congr (ih (by omega))
              (GaussRat.eqv_trans (GaussRat.add_zero_eqv _) hz)) (GaussRat.add_zero_eqv _))
      exact hgen N hN_pos
    have hdiff0 : (fpDft R.ω p n (liftG (fpConvPowInt p n S_T 0)) γ - ⟨qpow (fpDft R.ω p n (indG T) γ).normSq 0, QRat.zero⟩).normSq ≈q QRat.zero := by
      have h1 : fpDft R.ω p n (liftG (fpConvPowInt p n S_T 0)) γ - ⟨QRat.one, QRat.zero⟩ ≈g GaussRat.zero :=
        GaussRat.eqv_trans (GaussRat.eqv_sub_congr h0 (GaussRat.eqv_refl _)) ⟨by change QRat.one - QRat.one ≈q QRat.zero; decide, by change QRat.zero - QRat.zero ≈q QRat.zero; decide⟩
      exact QRat.eqv_trans (GaussRat.normSq_eqv_congr h1) (by decide)
    have hL0 : QRat.ofNat (E * E) * (fpDft R.ω p n (liftG (fpConvPowInt p n S_T 0)) γ - ⟨qpow (fpDft R.ω p n (indG T) γ).normSq 0, QRat.zero⟩).normSq ≈q QRat.zero :=
      QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hdiff0)
        (by unfold QRat.eqv QRat.ofNat QRat.zero; change (((E * E : Nat) : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
    exact QRat.le_of_eqv_left hL0 (by unfold symmPowDftErr; decide)
  | succ j ih =>
    -- Split `fpDft (S_T * S_T^{*j}) - |T̂|^{2(j+1)} = B1 + B2 + B3`!
    let Pj := fpConvPowInt p n S_T j
    let tj : GaussRat := ⟨qpow (fpDft R.ω p n (indG T) γ).normSq j, QRat.zero⟩
    let t1 : GaussRat := ⟨(fpDft R.ω p n (indG T) γ).normSq, QRat.zero⟩
    let B1 := fpDft R.ω p n (fpConv p n (liftG S_T) (liftG Pj)) γ - fpDft R.ω p n (liftG S_T) γ * fpDft R.ω p n (liftG Pj) γ
    let B2 := fpDft R.ω p n (liftG S_T) γ * (fpDft R.ω p n (liftG Pj) γ - tj)
    let B3 := (fpDft R.ω p n (liftG S_T) γ - t1) * tj
    have hsplit : fpDft R.ω p n (liftG (fpConvPowInt p n S_T (j + 1))) γ -
        ⟨qpow (fpDft R.ω p n (indG T) γ).normSq (j + 1), QRat.zero⟩ ≈g (B1 + B2) + B3 := by
      have hL : fpDft R.ω p n (liftG (fpConvPowInt p n S_T (j + 1))) γ ≈g
          fpDft R.ω p n (fpConv p n (liftG S_T) (liftG Pj)) γ := by
        change gSum (List.range (p ^ n)) (fun x => liftG (fpConvInt p n S_T Pj) x * fpChi R.ω p n γ x) ≈g
          gSum (List.range (p ^ n)) (fun x => fpConv p n (liftG S_T) (liftG Pj) x * fpChi R.ω p n γ x)
        apply gSum_eqv_congr; intro x _
        exact GaussRat.eqv_mul_congr (liftG_fpConvInt_eqv p n S_T Pj x) (GaussRat.eqv_refl _)
      have hR : (⟨qpow (fpDft R.ω p n (indG T) γ).normSq (j + 1), QRat.zero⟩ : GaussRat) ≈g t1 * tj := by
        dsimp only [t1, tj, qpow]
        let a := qpow (fpDft R.ω p n (indG T) γ).normSq j; let b := (fpDft R.ω p n (indG T) γ).normSq
        constructor
        · unfold QRat.eqv QRat.zero
          change (a.num * b.num) * (((b.den * a.den) * (1 * 1) : Nat) : Int) =
            ((b.num * a.num) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((b.den * a.den : Nat) : Int)) * ((a.den * b.den : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        · unfold QRat.eqv QRat.zero
          change 0 * (((b.den * 1) * (1 * a.den) : Nat) : Int) =
            ((b.num * 0) * ((1 * a.den : Nat) : Int) + (0 * a.num) * ((b.den * 1 : Nat) : Int)) * 1; grind
      have htele : ∀ u v w : GaussRat, (u - v) + (v - w) ≈g u - w := fun u v w => by
        have hq : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := fun a b c => by
          unfold QRat.eqv
          change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
              (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
            (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨hq .., hq ..⟩
      have hB2 : B2 ≈g fpDft R.ω p n (liftG S_T) γ * fpDft R.ω p n (liftG Pj) γ - fpDft R.ω p n (liftG S_T) γ * tj :=
        GaussRat.mul_sub_eqv ..
      have hB3 : B3 ≈g fpDft R.ω p n (liftG S_T) γ * tj - t1 * tj :=
        GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ tj)
          (GaussRat.eqv_trans (GaussRat.mul_sub_eqv tj _ _)
            (GaussRat.eqv_sub_congr (GaussRat.mul_comm_eqv _ _) (GaussRat.mul_comm_eqv _ _)))
      have h12 := GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl B1) hB2) (htele ..)
      have h123 := GaussRat.eqv_trans (GaussRat.eqv_add_congr h12 hB3) (htele ..)
      exact GaussRat.eqv_trans (GaussRat.eqv_sub_congr hL hR) (GaussRat.eqv_symm h123)
    -- `|(B1 + B2) + B3|^2 ≤ 4 * (|B1|^2 + |B2|^2 + |B3|^2)`!
    have htri : ((B1 + B2) + B3).normSq ≤ QRat.ofNat 4 * (B1.normSq + (B2.normSq + B3.normSq)) := by
      have h1 := gauss_normSq_add_le (B1 + B2) B3
      have h2 := gauss_normSq_add_le B1 B2
      have h3 := QRat.le_trans h1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (QRat.add_le_add h2 (QRat.le_refl _)))
      refine QRat.le_trans h3 ?_
      have hb3_nn := GaussRat.normSq_nonneg B3
      let x := B1.normSq; let y := B2.normSq; let z := B3.normSq
      have hz_num : 0 ≤ z.num := by unfold QRat.zero QRat.ofInt at hb3_nn; change 0 * (z.den : Int) ≤ z.num * 1 at hb3_nn; omega
      unfold QRat.ofNat
      change (2 * ((2 * (x.num * (y.den : Int) + y.num * (x.den : Int))) * (z.den : Int) +
          z.num * ((1 * (x.den * y.den) : Nat) : Int))) * ((1 * (x.den * (y.den * z.den)) : Nat) : Int) ≤
        (4 * (x.num * ((y.den * z.den : Nat) : Int) + (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int))) *
          ((1 * ((1 * (x.den * y.den)) * z.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]
      have hpos : 0 ≤ z.num * ((x.den : Int) * (y.den : Int)) :=
        Int.mul_nonneg hz_num (Int.mul_nonneg (Int.natCast_nonneg x.den) (Int.natCast_nonneg y.den))
      have hpos2 : 0 ≤ (x.den : Int) * ((y.den : Int) * (z.den : Int)) :=
        Int.mul_nonneg (Int.natCast_nonneg x.den) (Int.mul_nonneg (Int.natCast_nonneg y.den) (Int.natCast_nonneg z.den))
      have := Int.mul_nonneg hpos hpos2; grind
    -- Bound `E^2 |B1|^2`, `E^2 |B2|^2`, `E^2 |B3|^2`:
    have hB1 : QRat.ofNat (E * E) * B1.normSq ≤ QRat.ofNat (N ^ (4 * j + 6)) := by
      have hc := fpDft_conv_approx hp R (liftG S_T) (liftG Pj) (qrat_ofNat_nonneg (N ^ (4 * j)))
        hST_le (hPow_le j) γ
      refine QRat.le_of_eqv_right hc ?_
      have hpe : p ^ (4 * n) * (N * N * N ^ (4 * j)) = N ^ (4 * j + 6) := by
        have h4n : p ^ (4 * n) = N ^ 4 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 4]
        rw [h4n, ← Nat.pow_two, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      unfold QRat.eqv QRat.ofNat
      change (((p ^ (4 * n) : Nat) : Int) * (((N * N : Nat) : Int) * ((N ^ (4 * j) : Nat) : Int))) * 1 =
        ((N ^ (4 * j + 6) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      rw [← hpe]; simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hB2 : QRat.ofNat (E * E) * B2.normSq ≤ QRat.ofNat (N ^ 4 * symmPowDftErr N j) := by
      have hST_dft := fpDft_normSq_le R.unit p n (liftG S_T) hST_le γ
      have hST_dft4 : (fpDft R.ω p n (liftG S_T) γ).normSq ≤ QRat.ofNat (N ^ 4) := by
        refine QRat.le_of_eqv_right hST_dft ?_
        have hpe : p ^ (2 * n) * (N * N) = N ^ 4 := by
          dsimp only [N]; rw [← Nat.pow_add, ← Nat.pow_add, show n + n = 2 * n by omega, show 2 * n + 2 * n = n * 4 by omega, Nat.pow_mul]
        unfold QRat.eqv QRat.ofNat
        change (((p ^ (2 * n) : Nat) : Int) * ((N * N : Nat) : Int)) * 1 = ((N ^ 4 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        rw [← hpe]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) (normSq_mul (fpDft R.ω p n (liftG S_T) γ) (fpDft R.ω p n (liftG Pj) γ - tj))
      have hcomm : QRat.ofNat (E * E) * ((fpDft R.ω p n (liftG S_T) γ).normSq * (fpDft R.ω p n (liftG Pj) γ - tj).normSq) ≈q
          (fpDft R.ω p n (liftG S_T) γ).normSq * (QRat.ofNat (E * E) * (fpDft R.ω p n (liftG Pj) γ - tj).normSq) := by
        let U := (fpDft R.ω p n (liftG S_T) γ).normSq; let V := (fpDft R.ω p n (liftG Pj) γ - tj).normSq
        unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * (U.num * V.num)) * ((U.den * (1 * V.den) : Nat) : Int) =
          (U.num * (((E * E : Nat) : Int) * V.num)) * ((1 * (U.den * V.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (fpDft R.ω p n (liftG S_T) γ)) ih
      have h3 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat (symmPowDftErr N j)))
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (symmPowDftErr N j)) hST_dft4)
      refine QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm) (QRat.le_trans (QRat.le_trans h2 h3) ?_)
      unfold QRat.ofNat
      change (((symmPowDftErr N j : Nat) : Int) * ((N ^ 4 : Nat) : Int)) * 1 ≤
        ((N ^ 4 * symmPowDftErr N j : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hB3 : QRat.ofNat (E * E) * B3.normSq ≤ QRat.ofNat (N ^ (4 * j) * (2 * N ^ 4 + 2 * N ^ 4)) := by
      have hT_ns : (fpDft R.ω p n (indG T) γ).normSq ≤ QRat.ofNat (N ^ 2) := by
        have h1 := fpDft_normSq_le R.unit p n (indG T) (B := QRat.one) (fun x _ => by unfold indG; cases T x <;> decide) γ
        have h2n : p ^ (2 * n) = N ^ 2 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 2]
        rw [h2n] at h1; exact QRat.le_of_eqv_right h1 (QRat.mul_one_eqv _)
      have htj_ns : tj.normSq ≤ QRat.ofNat (N ^ (4 * j)) := by
        have hpj := QRat.le_of_eqv_right (qpow_le_qpow (GaussRat.normSq_nonneg _) hT_ns j) (qpow_ofNat_eqv (N ^ 2) j)
        have h2 : qpow (fpDft R.ω p n (indG T) γ).normSq j * qpow (fpDft R.ω p n (indG T) γ).normSq j ≤
            QRat.ofNat ((N ^ 2) ^ j) * QRat.ofNat ((N ^ 2) ^ j) := by
          have hnn := qpow_nonneg (GaussRat.normSq_nonneg (fpDft R.ω p n (indG T) γ)) j
          exact QRat.le_trans (QRat.mul_le_mul_of_nonneg_left hnn hpj)
            (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
              (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hpj) (QRat.mul_comm_eqv _ _)))
        have hns_tj : tj.normSq ≈q qpow (fpDft R.ω p n (indG T) γ).normSq j * qpow (fpDft R.ω p n (indG T) γ).normSq j := by
          dsimp only [tj]; unfold GaussRat.normSq
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by change QRat.zero * QRat.zero ≈q QRat.zero; decide)) (QRat.add_zero_eqv _)
        refine QRat.le_of_eqv_left hns_tj (QRat.le_of_eqv_right h2 ?_)
        have h4j : (N ^ 2) ^ j * (N ^ 2) ^ j = N ^ (4 * j) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
        unfold QRat.eqv QRat.ofNat
        change ((((N ^ 2) ^ j : Nat) : Int) * (((N ^ 2) ^ j : Nat) : Int)) * 1 = ((N ^ (4 * j) : Nat) : Int) * ((1 * 1 : Nat) : Int)
        rw [← h4j]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) (normSq_mul (fpDft R.ω p n (liftG S_T) γ - t1) tj)
      have hcomm : QRat.ofNat (E * E) * ((fpDft R.ω p n (liftG S_T) γ - t1).normSq * tj.normSq) ≈q
          tj.normSq * (QRat.ofNat (E * E) * (fpDft R.ω p n (liftG S_T) γ - t1).normSq) := by
        let U := (fpDft R.ω p n (liftG S_T) γ - t1).normSq; let V := tj.normSq
        unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * (U.num * V.num)) * ((V.den * (1 * U.den) : Nat) : Int) =
          (V.num * (((E * E : Nat) : Int) * U.num)) * ((1 * (U.den * V.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg tj) hST_err
      have h3 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat (2 * N ^ 4 + 2 * N ^ 4)))
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 * N ^ 4 + 2 * N ^ 4)) htj_ns)
      refine QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm) (QRat.le_trans (QRat.le_trans h2 h3) ?_)
      unfold QRat.ofNat
      change (((2 * N ^ 4 + 2 * N ^ 4 : Nat) : Int) * ((N ^ (4 * j) : Nat) : Int)) * 1 ≤
        ((N ^ (4 * j) * (2 * N ^ 4 + 2 * N ^ 4) : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E))
      (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) htri)
    have hdist : QRat.ofNat (E * E) * (QRat.ofNat 4 * (B1.normSq + (B2.normSq + B3.normSq))) ≈q
        QRat.ofNat 4 * (QRat.ofNat (E * E) * B1.normSq + (QRat.ofNat (E * E) * B2.normSq + QRat.ofNat (E * E) * B3.normSq)) := by
      let x := B1.normSq; let y := B2.normSq; let z := B3.normSq
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * (4 * (x.num * ((y.den * z.den : Nat) : Int) + (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int)))) *
          ((1 * ((1 * x.den) * ((1 * y.den) * (1 * z.den))) : Nat) : Int) =
        (4 * ((((E * E : Nat) : Int) * x.num) * (((1 * y.den) * (1 * z.den) : Nat) : Int) +
          ((((E * E : Nat) : Int) * y.num) * ((1 * z.den : Nat) : Int) + (((E * E : Nat) : Int) * z.num) * ((1 * y.den : Nat) : Int)) * ((1 * x.den : Nat) : Int))) *
          ((1 * (1 * (x.den * (y.den * z.den))) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hcomb := QRat.le_trans (QRat.le_of_eqv_right hmulE hdist)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4)
        (QRat.add_le_add hB1 (QRat.add_le_add hB2 hB3)))
    refine QRat.le_of_eqv_right hcomb ?_
    let a := N ^ (4 * j + 6); let b := N ^ 4 * symmPowDftErr N j; let c := N ^ (4 * j) * (2 * N ^ 4 + 2 * N ^ 4)
    change QRat.ofNat 4 * (QRat.ofNat a + (QRat.ofNat b + QRat.ofNat c)) ≈q QRat.ofNat (4 * (a + b + c))
    unfold QRat.eqv QRat.ofNat
    change (4 * ((a : Int) * ((1 * 1 : Nat) : Int) + ((b : Int) * 1 + (c : Int) * 1) * 1)) * 1 =
      (((4 * (a + b + c) : Nat) : Int)) * ((1 * (1 * (1 * 1)) : Nat) : Int)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind

/-- Explicit `O((log_2(2/α))^4)` codimension bound for ALL-PRIME Sanders (2012) Bogolyubov–Ruzsa,
    COMPLETELY INDEPENDENT OF `p` AND `n`! -/
def sandersCodimBoundFp (R : Nat) : Nat :=
  1536 * (R * (512 * R * (R + 3) ^ 2 + 1) + 2)

/-- Decidable `QRat` order helper for computable `Spec_{1/2}(T)` filtering. -/
def qratLeBool (a b : QRat) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

theorem qratLeBool_eq_true_iff (a b : QRat) : qratLeBool a b = true ↔ a ≤ b := by
  unfold qratLeBool; exact decide_eq_true_iff

/-- Helper: exact ℚ[i] DFT approximation E^2 |Φ̂(γ) - Ideal(γ)|^2 ≤ C_phi for Sanders BR. -/
private theorem sanders_phi_dft_err_fp {p n E m : Nat} (hp : IsPrimeNat p) (Rt : FpRoot p E)
    (A T : Nat → Bool) (f : Nat → Int)
    (hf_g_N : ∀ x < p ^ n, (liftG f x).normSq ≤ QRat.ofNat (p ^ n * p ^ n))
    (hF_g_le : ∀ x < p ^ n, (liftG (fpConvInt p n f (fun z => indInt A (fpNeg p n z))) x).normSq ≤ QRat.ofNat ((p ^ n) ^ 4))
    (hμ_g_le : ∀ x < p ^ n, (liftG (fpConvPowInt p n (fpConvInt p n (indInt T) (fun z => indInt T (fpNeg p n z))) m) x).normSq ≤ QRat.ofNat ((p ^ n) ^ (4 * m))) :
    let N := p ^ n
    let negIndA : Nat → Int := fun z => indInt A (fpNeg p n z)
    let F : Nat → Int := fpConvInt p n f negIndA
    let S_T : Nat → Int := fpConvInt p n (indInt T) (fun z => indInt T (fpNeg p n z))
    let μ : Nat → Int := fpConvPowInt p n S_T m
    let Φ : Nat → Int := fpConvInt p n μ F
    let C_symm := symmPowDftErr N m
    let C_F := 4 * (N ^ 8 + N ^ 4 * N ^ 2)
    let C_phi := 4 * (N ^ (4 * m + 10) + N ^ (4 * m + 2) * C_F + N ^ 8 * C_symm)
    let Ideal (γ : Nat) : GaussRat :=
      ⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩ *
        (fpDft Rt.ω p n (liftG f) γ * (fpDft Rt.ω p n (indG A) γ).conj)
    ∀ γ < N, QRat.ofNat (E * E) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ).normSq ≤ QRat.ofNat C_phi := by
  intro N negIndA F S_T μ Φ C_symm C_F C_phi Ideal
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hN_pos : 0 < N := Nat.one_le_pow n p hp1
  intro γ _
  -- First approximate `fpDft (liftG F) γ` by `f̂(γ) * Â(γ).conj` with error `≤ C_F / E^2`!
  have hF_err : QRat.ofNat (E * E) * (fpDft Rt.ω p n (liftG F) γ - fpDft Rt.ω p n (liftG f) γ * (fpDft Rt.ω p n (indG A) γ).conj).normSq ≤ QRat.ofNat C_F := by
    have hFeq : fpDft Rt.ω p n (liftG F) γ ≈g fpDft Rt.ω p n (fpConv p n (liftG f) (liftG negIndA)) γ := by
      unfold fpDft; apply gSum_eqv_congr; intro x _; exact GaussRat.eqv_mul_congr (liftG_fpConvInt_eqv p n f negIndA x) (GaussRat.eqv_refl _)
    let X1 := fpDft Rt.ω p n (fpConv p n (liftG f) (liftG negIndA)) γ - fpDft Rt.ω p n (liftG f) γ * fpDft Rt.ω p n (liftG negIndA) γ
    let X2 := fpDft Rt.ω p n (liftG f) γ * (fpDft Rt.ω p n (liftG negIndA) γ - (fpDft Rt.ω p n (indG A) γ).conj)
    have hsp : fpDft Rt.ω p n (liftG F) γ - fpDft Rt.ω p n (liftG f) γ * (fpDft Rt.ω p n (indG A) γ).conj ≈g X1 + X2 := by
      have h2 : X2 ≈g fpDft Rt.ω p n (liftG f) γ * fpDft Rt.ω p n (liftG negIndA) γ - fpDft Rt.ω p n (liftG f) γ * (fpDft Rt.ω p n (indG A) γ).conj := GaussRat.mul_sub_eqv ..
      have htele : ∀ u v w : GaussRat, (u - v) + (v - w) ≈g u - w := fun u v w => by
        have hq : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := fun a b c => by
          unfold QRat.eqv
          change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
              (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
            (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨hq .., hq ..⟩
      exact GaussRat.eqv_trans (GaussRat.eqv_sub_congr hFeq (GaussRat.eqv_refl _))
        (GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl X1) h2) (htele ..)))
    have hX1 : QRat.ofNat (E * E) * X1.normSq ≤ QRat.ofNat (N ^ 8) := by
      have hc := fpDft_conv_approx hp Rt (liftG f) (liftG negIndA) (by decide : QRat.zero ≤ QRat.one)
        hf_g_N (fun x _ => by dsimp only [negIndA, liftG]; unfold indInt; cases A (fpNeg p n x) <;> decide) γ
      refine QRat.le_trans hc ?_
      have hpe : p ^ (4 * n) * (N * N) ≤ N ^ 8 := by
        have h4n : p ^ (4 * n) = N ^ 4 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 4]
        rw [h4n, ← Nat.pow_two, ← Nat.pow_add]; exact Nat.pow_le_pow_right hN_pos (by omega)
      unfold QRat.ofNat QRat.one QRat.ofInt
      change (((p ^ (4 * n) : Nat) : Int) * (((N * N : Nat) : Int) * 1)) * 1 ≤ ((N ^ 8 : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      have := Int.ofNat_le.mpr hpe; simp only [Int.natCast_mul, Int.natCast_one] at this ⊢; grind
    have hX2 : QRat.ofNat (E * E) * X2.normSq ≤ QRat.ofNat (N ^ 4 * N ^ 2) := by
      have hfn := fpDft_normSq_le Rt.unit p n (liftG f) hf_g_N γ
      have hfn4 : (fpDft Rt.ω p n (liftG f) γ).normSq ≤ QRat.ofNat (N ^ 4) := by
        refine QRat.le_of_eqv_right hfn ?_
        have hpe : p ^ (2 * n) * (N * N) = N ^ 4 := by
          dsimp only [N]; rw [← Nat.pow_add, ← Nat.pow_add, show n + n = 2 * n by omega, show 2 * n + 2 * n = n * 4 by omega, Nat.pow_mul]
        unfold QRat.eqv QRat.ofNat
        change (((p ^ (2 * n) : Nat) : Int) * ((N * N : Nat) : Int)) * 1 = ((N ^ 4 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        rw [← hpe]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hneg := fpDft_neg_ind_conj_approx (n := n) hp Rt A γ
      have h2n : p ^ (2 * n) = N ^ 2 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 2]
      rw [h2n] at hneg
      have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E)))
        (normSq_mul (fpDft Rt.ω p n (liftG f) γ) (fpDft Rt.ω p n (liftG negIndA) γ - (fpDft Rt.ω p n (indG A) γ).conj))
      have hcomm : QRat.ofNat (E * E) * ((fpDft Rt.ω p n (liftG f) γ).normSq * (fpDft Rt.ω p n (liftG negIndA) γ - (fpDft Rt.ω p n (indG A) γ).conj).normSq) ≈q
          (fpDft Rt.ω p n (liftG f) γ).normSq * (QRat.ofNat (E * E) * (fpDft Rt.ω p n (liftG negIndA) γ - (fpDft Rt.ω p n (indG A) γ).conj).normSq) := by
        let U := (fpDft Rt.ω p n (liftG f) γ).normSq; let W := (fpDft Rt.ω p n (liftG negIndA) γ - (fpDft Rt.ω p n (indG A) γ).conj).normSq
        unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * (U.num * W.num)) * ((U.den * (1 * W.den) : Nat) : Int) =
          (U.num * (((E * E : Nat) : Int) * W.num)) * ((1 * (U.den * W.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (fpDft Rt.ω p n (liftG f) γ)) hneg
      have h3 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat (N ^ 2)))
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (N ^ 2)) hfn4)
      refine QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm) (QRat.le_trans (QRat.le_trans h2 h3) ?_)
      unfold QRat.ofNat
      change (((N ^ 2 : Nat) : Int) * ((N ^ 4 : Nat) : Int)) * 1 ≤ ((N ^ 4 * N ^ 2 : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have htri := gauss_normSq_add_le X1 X2
    have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) htri)
    have hdist : QRat.ofNat (E * E) * (QRat.ofNat 2 * (X1.normSq + X2.normSq)) ≈q
        QRat.ofNat 2 * (QRat.ofNat (E * E) * X1.normSq + QRat.ofNat (E * E) * X2.normSq) := by
      let U := X1.normSq; let W := X2.normSq; unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * (2 * (U.num * (W.den : Int) + W.num * (U.den : Int)))) * ((1 * ((1 * U.den) * (1 * W.den)) : Nat) : Int) =
        (2 * ((((E * E : Nat) : Int) * U.num) * ((1 * W.den : Nat) : Int) + (((E * E : Nat) : Int) * W.num) * ((1 * U.den : Nat) : Int))) * ((1 * (1 * (U.den * W.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hcomb := QRat.le_trans (QRat.le_of_eqv_right hmulE hdist)
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (QRat.add_le_add hX1 hX2))
    refine QRat.le_trans hcomb ?_
    dsimp only [C_F]; unfold QRat.ofNat
    change (2 * (((N ^ 8 : Nat) : Int) * 1 + ((N ^ 4 * N ^ 2 : Nat) : Int) * 1)) * 1 ≤
      (((4 * (N ^ 8 + N ^ 4 * N ^ 2) : Nat) : Int)) * ((1 * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_add, Int.natCast_mul]; grind
  -- Now split `fpDft Φ - Ideal = Y1 + Y2 + Y3`!
  let tm : GaussRat := ⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩
  let fA : GaussRat := fpDft Rt.ω p n (liftG f) γ * (fpDft Rt.ω p n (indG A) γ).conj
  let Y1 := fpDft Rt.ω p n (fpConv p n (liftG μ) (liftG F)) γ - fpDft Rt.ω p n (liftG μ) γ * fpDft Rt.ω p n (liftG F) γ
  let Y2 := fpDft Rt.ω p n (liftG μ) γ * (fpDft Rt.ω p n (liftG F) γ - fA)
  let Y3 := (fpDft Rt.ω p n (liftG μ) γ - tm) * fA
  have hsp : fpDft Rt.ω p n (liftG Φ) γ - Ideal γ ≈g (Y1 + Y2) + Y3 := by
    have hΦeq : fpDft Rt.ω p n (liftG Φ) γ ≈g fpDft Rt.ω p n (fpConv p n (liftG μ) (liftG F)) γ := by
      unfold fpDft; apply gSum_eqv_congr; intro x _; exact GaussRat.eqv_mul_congr (liftG_fpConvInt_eqv p n μ F x) (GaussRat.eqv_refl _)
    have htele : ∀ u v w : GaussRat, (u - v) + (v - w) ≈g u - w := fun u v w => by
      have hq : ∀ a b c : QRat, (a - b) + (b - c) ≈q a - c := fun a b c => by
        unfold QRat.eqv
        change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
            (b.num * (c.den : Int) - c.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int) =
          (a.num * (c.den : Int) - c.num * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨hq .., hq ..⟩
    have hY2 : Y2 ≈g fpDft Rt.ω p n (liftG μ) γ * fpDft Rt.ω p n (liftG F) γ - fpDft Rt.ω p n (liftG μ) γ * fA := GaussRat.mul_sub_eqv ..
    have hY3 : Y3 ≈g fpDft Rt.ω p n (liftG μ) γ * fA - tm * fA :=
      GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ fA)
        (GaussRat.eqv_trans (GaussRat.mul_sub_eqv fA _ _) (GaussRat.eqv_sub_congr (GaussRat.mul_comm_eqv _ _) (GaussRat.mul_comm_eqv _ _)))
    have h12 := GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl Y1) hY2) (htele ..)
    have h123 := GaussRat.eqv_trans (GaussRat.eqv_add_congr h12 hY3) (htele ..)
    exact GaussRat.eqv_trans (GaussRat.eqv_sub_congr hΦeq (GaussRat.eqv_refl _)) (GaussRat.eqv_symm h123)
  have htri : ((Y1 + Y2) + Y3).normSq ≤ QRat.ofNat 4 * (Y1.normSq + (Y2.normSq + Y3.normSq)) := by
    have h1 := gauss_normSq_add_le (Y1 + Y2) Y3
    have h2 := gauss_normSq_add_le Y1 Y2
    have h3 := QRat.le_trans h1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (QRat.add_le_add h2 (QRat.le_refl _)))
    refine QRat.le_trans h3 ?_
    have hy3_nn := GaussRat.normSq_nonneg Y3
    let x := Y1.normSq; let y := Y2.normSq; let z := Y3.normSq
    have hz_num : 0 ≤ z.num := by unfold QRat.zero QRat.ofInt at hy3_nn; change 0 * (z.den : Int) ≤ z.num * 1 at hy3_nn; omega
    unfold QRat.ofNat
    change (2 * ((2 * (x.num * (y.den : Int) + y.num * (x.den : Int))) * (z.den : Int) +
        z.num * ((1 * (x.den * y.den) : Nat) : Int))) * ((1 * (x.den * (y.den * z.den)) : Nat) : Int) ≤
      (4 * (x.num * ((y.den * z.den : Nat) : Int) + (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int))) *
        ((1 * ((1 * (x.den * y.den)) * z.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]
    have hpos := Int.mul_nonneg hz_num (Int.mul_nonneg (Int.natCast_nonneg x.den) (Int.natCast_nonneg y.den))
    have hpos2 := Int.mul_nonneg (Int.natCast_nonneg x.den) (Int.mul_nonneg (Int.natCast_nonneg y.den) (Int.natCast_nonneg z.den))
    have := Int.mul_nonneg hpos hpos2; grind
  have hY1 : QRat.ofNat (E * E) * Y1.normSq ≤ QRat.ofNat (N ^ (4 * m + 10)) := by
    have hc := fpDft_conv_approx hp Rt (liftG μ) (liftG F) (qrat_ofNat_nonneg (N ^ 4)) hμ_g_le hF_g_le γ
    refine QRat.le_trans hc ?_
    have hpe : p ^ (4 * n) * (N ^ (4 * m) * N ^ 4) ≤ N ^ (4 * m + 10) := by
      have h4n : p ^ (4 * n) = N ^ 4 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 4]
      rw [h4n, ← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right hN_pos (by omega)
    unfold QRat.ofNat
    change (((p ^ (4 * n) : Nat) : Int) * (((N ^ (4 * m) : Nat) : Int) * ((N ^ 4 : Nat) : Int))) * 1 ≤
      ((N ^ (4 * m + 10) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
    have := Int.ofNat_le.mpr hpe; simp only [Int.natCast_mul, Int.natCast_one] at this ⊢; grind
  have hY2 : QRat.ofNat (E * E) * Y2.normSq ≤ QRat.ofNat (N ^ (4 * m + 2) * C_F) := by
    have hμd := fpDft_normSq_le Rt.unit p n (liftG μ) hμ_g_le γ
    have hμd2 : (fpDft Rt.ω p n (liftG μ) γ).normSq ≤ QRat.ofNat (N ^ (4 * m + 2)) := by
      refine QRat.le_of_eqv_right hμd ?_
      have hpe : p ^ (2 * n) * N ^ (4 * m) = N ^ (4 * m + 2) := by
        have h2n : p ^ (2 * n) = N ^ 2 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 2]
        rw [h2n, ← Nat.pow_add]; congr 1; omega
      unfold QRat.eqv QRat.ofNat
      change (((p ^ (2 * n) : Nat) : Int) * ((N ^ (4 * m) : Nat) : Int)) * 1 = ((N ^ (4 * m + 2) : Nat) : Int) * ((1 * 1 : Nat) : Int)
      rw [← hpe]; simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) (normSq_mul (fpDft Rt.ω p n (liftG μ) γ) (fpDft Rt.ω p n (liftG F) γ - fA))
    have hcomm : QRat.ofNat (E * E) * ((fpDft Rt.ω p n (liftG μ) γ).normSq * (fpDft Rt.ω p n (liftG F) γ - fA).normSq) ≈q
        (fpDft Rt.ω p n (liftG μ) γ).normSq * (QRat.ofNat (E * E) * (fpDft Rt.ω p n (liftG F) γ - fA).normSq) := by
      let U := (fpDft Rt.ω p n (liftG μ) γ).normSq; let W := (fpDft Rt.ω p n (liftG F) γ - fA).normSq
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * (U.num * W.num)) * ((U.den * (1 * W.den) : Nat) : Int) =
        (U.num * (((E * E : Nat) : Int) * W.num)) * ((1 * (U.den * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (fpDft Rt.ω p n (liftG μ) γ)) hF_err
    have h3 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat C_F))
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg C_F) hμd2)
    refine QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm) (QRat.le_trans (QRat.le_trans h2 h3) ?_)
    unfold QRat.ofNat
    change ((C_F : Int) * ((N ^ (4 * m + 2) : Nat) : Int)) * 1 ≤ ((N ^ (4 * m + 2) * C_F : Nat) : Int) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hY3 : QRat.ofNat (E * E) * Y3.normSq ≤ QRat.ofNat (N ^ 8 * C_symm) := by
    have hμ_err := fpDft_symmPow_approx (n := n) hp Rt T γ m
    have hfA_ns : fA.normSq ≤ QRat.ofNat (N ^ 8) := by
      have hfn := fpDft_normSq_le Rt.unit p n (liftG f) hf_g_N γ
      have hAn := fpDft_normSq_le Rt.unit p n (indG A) (B := QRat.one) (fun x _ => by unfold indG; cases A x <;> decide) γ
      have hconj : (fpDft Rt.ω p n (indG A) γ).conj.normSq ≈q (fpDft Rt.ω p n (indG A) γ).normSq := by
        unfold GaussRat.conj GaussRat.normSq
        have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := fun q => by
          unfold QRat.eqv; change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int); grind
        exact QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)
      have hA2 : (fpDft Rt.ω p n (indG A) γ).conj.normSq ≤ QRat.ofNat (N ^ 2) := by
        have h2n : p ^ (2 * n) = N ^ 2 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 2]
        rw [h2n] at hAn
        exact QRat.le_of_eqv_left hconj (QRat.le_of_eqv_right hAn (QRat.mul_one_eqv _))
      have hf4 : (fpDft Rt.ω p n (liftG f) γ).normSq ≤ QRat.ofNat (N ^ 4) := by
        refine QRat.le_of_eqv_right hfn ?_
        have hpe : p ^ (2 * n) * (N * N) = N ^ 4 := by
          dsimp only [N]; rw [← Nat.pow_add, ← Nat.pow_add, show n + n = 2 * n by omega, show 2 * n + 2 * n = n * 4 by omega, Nat.pow_mul]
        unfold QRat.eqv QRat.ofNat
        change (((p ^ (2 * n) : Nat) : Int) * ((N * N : Nat) : Int)) * 1 = ((N ^ 4 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        rw [← hpe]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (fpDft Rt.ω p n (liftG f) γ)) hA2
      have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat (N ^ 2)))
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (N ^ 2)) hf4)
      refine QRat.le_of_eqv_left (normSq_mul _ _) (QRat.le_trans (QRat.le_trans h1 h2) ?_)
      have hle6 : N ^ 2 * N ^ 4 ≤ N ^ 8 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hN_pos (by omega)
      unfold QRat.ofNat
      change (((N ^ 2 : Nat) : Int) * ((N ^ 4 : Nat) : Int)) * 1 ≤ ((N ^ 8 : Nat) : Int) * ((1 * 1 : Nat) : Int)
      have := Int.ofNat_le.mpr hle6; simp only [Int.natCast_mul, Int.natCast_one] at this ⊢; grind
    have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) (normSq_mul (fpDft Rt.ω p n (liftG μ) γ - tm) fA)
    have hcomm : QRat.ofNat (E * E) * ((fpDft Rt.ω p n (liftG μ) γ - tm).normSq * fA.normSq) ≈q
        fA.normSq * (QRat.ofNat (E * E) * (fpDft Rt.ω p n (liftG μ) γ - tm).normSq) := by
      let U := (fpDft Rt.ω p n (liftG μ) γ - tm).normSq; let W := fA.normSq
      unfold QRat.eqv QRat.ofNat
      change (((E * E : Nat) : Int) * (U.num * W.num)) * ((W.den * (1 * U.den) : Nat) : Int) =
        (W.num * (((E * E : Nat) : Int) * U.num)) * ((1 * (U.den * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg fA) hμ_err
    have h3 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat C_symm))
      (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg C_symm) hfA_ns)
    refine QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm) (QRat.le_trans (QRat.le_trans h2 h3) ?_)
    unfold QRat.ofNat
    change ((C_symm : Int) * ((N ^ 8 : Nat) : Int)) * 1 ≤ ((N ^ 8 * C_symm : Nat) : Int) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsp) htri)
  have hdist : QRat.ofNat (E * E) * (QRat.ofNat 4 * (Y1.normSq + (Y2.normSq + Y3.normSq))) ≈q
      QRat.ofNat 4 * (QRat.ofNat (E * E) * Y1.normSq + (QRat.ofNat (E * E) * Y2.normSq + QRat.ofNat (E * E) * Y3.normSq)) := by
    let x := Y1.normSq; let y := Y2.normSq; let z := Y3.normSq; unfold QRat.eqv QRat.ofNat
    change (((E * E : Nat) : Int) * (4 * (x.num * ((y.den * z.den : Nat) : Int) + (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int)))) *
        ((1 * ((1 * x.den) * ((1 * y.den) * (1 * z.den))) : Nat) : Int) =
      (4 * ((((E * E : Nat) : Int) * x.num) * (((1 * y.den) * (1 * z.den) : Nat) : Int) +
        ((((E * E : Nat) : Int) * y.num) * ((1 * z.den : Nat) : Int) + (((E * E : Nat) : Int) * z.num) * ((1 * y.den : Nat) : Int)) * ((1 * x.den : Nat) : Int))) *
        ((1 * (1 * (x.den * (y.den * z.den))) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hcomb := QRat.le_trans (QRat.le_of_eqv_right hmulE hdist)
    (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4) (QRat.add_le_add hY1 (QRat.add_le_add hY2 hY3)))
  refine QRat.le_of_eqv_right hcomb ?_
  dsimp only [C_phi]; unfold QRat.eqv QRat.ofNat
  let a := N ^ (4 * m + 10); let b := N ^ (4 * m + 2) * C_F; let c := N ^ 8 * C_symm
  change (4 * ((a : Int) * ((1 * 1 : Nat) : Int) + ((b : Int) * 1 + (c : Int) * 1) * 1)) * 1 =
    (((4 * (a + b + c) : Nat) : Int)) * ((1 * (1 * (1 * 1)) : Nat) : Int)
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind

/-- Helper: Spec_{1/2}(T) spectral cancellation + Cauchy–Schwarz + Parseval bound on mainSum. -/
private theorem sanders_main_sum_bound_fp {p n E R m : Nat} (hp : IsPrimeNat p) (Rt : FpRoot p E)
    (A T : Nat → Bool) (hA : 0 < setCardFp p n A) (Λ : List Nat) (f : Nat → Int)
    (hN_R : p ^ n ≤ 2 ^ R * setCardFp p n A)
    (hm_ge : R + 3 ≤ m)
    (h4NE : 4 * (p ^ n) ^ 4 ≤ E)
    (hf_g_le : ∀ x < p ^ n, (liftG f x).normSq ≤ QRat.ofNat (setCardFp p n A * setCardFp p n A))
    (hΛ_span : ∀ γ ∈ (List.range (p ^ n)).filter (fun γ => qratLeBool (QRat.ofNat (setCardFp p n T * setCardFp p n T)) (QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq)), InFpSpan p n Λ γ)
    (v : Nat) (hVv : fpPerp p n Λ v = true) :
    let N := p ^ n
    let sizeA := setCardFp p n A
    let sizeT := setCardFp p n T
    let Ideal (γ : Nat) : GaussRat := ⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩ * (fpDft Rt.ω p n (liftG f) γ * (fpDft Rt.ω p n (indG A) γ).conj)
    let mainSum : GaussRat := gSum (List.range N) (fun γ => (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * Ideal γ)
    QRat.ofNat 32 * mainSum.normSq ≤ QRat.ofNat ((N * (sizeT ^ (2 * m) * (sizeA * sizeA))) ^ 2) := by
  intro N sizeA sizeT Ideal mainSum
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hN_pos : 0 < N := Nat.one_le_pow n p hp1
  have hE1 : 1 ≤ E := by have := Nat.pow_pos hN_pos (n := 4); dsimp only [N] at this; omega
  let SpecT : List Nat := (List.range N).filter (fun γ => qratLeBool (QRat.ofNat (sizeT * sizeT)) (QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq))
  -- On `SpecT`, `1 - (fpChi γ v).conj = 0`! On `γ ∉ SpecT`, `4^m |T̂|^{2m} ≤ |T|^{2m}`!
  let u_cs (γ : Nat) : GaussRat :=
    if γ ∈ SpecT then GaussRat.zero
    else (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * ⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩ * fpDft Rt.ω p n (liftG f) γ
  let v_cs (γ : Nat) : GaussRat := (fpDft Rt.ω p n (indG A) γ).conj
  have hmain_eq : mainSum ≈g gSum (List.range N) (fun γ => u_cs γ * v_cs γ) := by
    dsimp only [mainSum]
    apply gSum_eqv_congr; intro γ _
    by_cases hSp : γ ∈ SpecT
    · have hdot0 : fpDot p n γ v = 0 := fpDot_eq_zero_of_inSpan_perp hp1 (hΛ_span γ hSp) hVv
      have hchi1 : (fpChi Rt.ω p n γ v).conj = GaussRat.one := by
        unfold fpChi; rw [hdot0]; unfold χ; simp [GaussRat.pow]; rfl
      dsimp only [u_cs]; simp only [hSp, ↓reduceIte, hchi1]
      have h0L : (GaussRat.one - GaussRat.one) * Ideal γ ≈g GaussRat.zero :=
        GaussRat.eqv_trans (GaussRat.eqv_mul_congr ⟨by change QRat.one - QRat.one ≈q QRat.zero; decide, by change QRat.zero - QRat.zero ≈q QRat.zero; decide⟩ (GaussRat.eqv_refl _))
          (GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (gauss_mul_zero_eqv _))
      have h0R : GaussRat.zero * v_cs γ ≈g GaussRat.zero :=
        GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (gauss_mul_zero_eqv _)
      exact GaussRat.eqv_trans h0L (GaussRat.eqv_symm h0R)
    · dsimp only [u_cs, v_cs, Ideal]; simp only [hSp, ↓reduceIte]
      let a := GaussRat.one - (fpChi Rt.ω p n γ v).conj
      let b : GaussRat := ⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩
      let c := fpDft Rt.ω p n (liftG f) γ
      let d := (fpDft Rt.ω p n (indG A) γ).conj
      exact GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv a b (c * d)))
        (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (a * b) c d))
  have hcs := gSum_cauchy_schwarz (List.range N) u_cs v_cs
  -- Bound `4^(2m) * (u_cs γ).normSq ≤ 4 * (sizeT^(2m))^2 * |f̂(γ)|^2`!
  have hu_pt : ∀ γ ∈ List.range N,
      QRat.ofNat (4 ^ (2 * m)) * (u_cs γ).normSq ≤
      QRat.ofNat (4 * (sizeT ^ (2 * m)) ^ 2) * (fpDft Rt.ω p n (liftG f) γ).normSq := by
    intro γ hγm
    by_cases hSp : γ ∈ SpecT
    · dsimp only [u_cs]; simp only [hSp, ↓reduceIte]
      have h0 : QRat.ofNat (4 ^ (2 * m)) * GaussRat.zero.normSq ≈q QRat.zero := by
        unfold GaussRat.zero GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
        change (((4 ^ (2 * m) : Nat) : Int) * (0 * 0 * 1 + 0 * 0 * 1)) * 1 = 0 * ((1 * ((1 * 1) * (1 * 1)) : Nat) : Int); grind
      have hnn : QRat.zero ≤ QRat.ofNat (4 * (sizeT ^ (2 * m)) ^ 2) * (fpDft Rt.ω p n (liftG f) γ).normSq := by
        have hz : QRat.zero ≈q QRat.ofNat (4 * (sizeT ^ (2 * m)) ^ 2) * QRat.zero := by
          unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((4 * (sizeT ^ (2 * m)) ^ 2 : Nat) : Int) * 0) * 1; grind
        exact QRat.le_of_eqv_left hz (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (GaussRat.normSq_nonneg _))
      exact QRat.le_of_eqv_left h0 hnn
    · dsimp only [u_cs]; simp only [hSp, ↓reduceIte]
      have hnot : QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq ≤ QRat.ofNat (sizeT * sizeT) := by
        have hf_bool : qratLeBool (QRat.ofNat (sizeT * sizeT)) (QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq) = false := by
          cases hb : qratLeBool (QRat.ofNat (sizeT * sizeT)) (QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq)
          · rfl
          · exact absurd (List.mem_filter.mpr ⟨hγm, hb⟩) hSp
        have hnot_le : ¬ (QRat.ofNat (sizeT * sizeT) ≤ QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq) := by
          intro hle; rw [(qratLeBool_eq_true_iff _ _).mpr hle] at hf_bool; cases hf_bool
        let U := QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq
        change ¬ (((sizeT * sizeT : Nat) : Int) * (U.den : Int) ≤ U.num * 1) at hnot_le
        change U.num * 1 ≤ ((sizeT * sizeT : Nat) : Int) * (U.den : Int); omega
      have hpow2m : QRat.ofNat (4 ^ (2 * m)) * (⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩ : GaussRat).normSq ≤
          QRat.ofNat ((sizeT ^ (2 * m)) ^ 2) := by
        have h2m_q := qpow_le_qpow
          (QRat.le_of_eqv_left (by change QRat.zero ≈q QRat.ofNat 4 * QRat.zero; decide)
            (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4) (GaussRat.normSq_nonneg _)))
          hnot (2 * m)
        have hL : QRat.ofNat (4 ^ (2 * m)) * (⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩ : GaussRat).normSq ≈q
            qpow (QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq) (2 * m) := by
          let t := (fpDft Rt.ω p n (indG T) γ).normSq
          have hns : (⟨qpow t m, QRat.zero⟩ : GaussRat).normSq ≈q qpow t (2 * m) := by
            unfold GaussRat.normSq
            have h1 := QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl (qpow t m * qpow t m)) (by change QRat.zero * QRat.zero ≈q QRat.zero; decide)) (QRat.add_zero_eqv (qpow t m * qpow t m))
            exact QRat.eqv_trans h1 (by rw [show 2 * m = m + m by omega]; exact QRat.eqv_symm (qpow_add_eqv t m m))
          exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_symm (qpow_ofNat_eqv 4 (2 * m))) hns)
            (QRat.eqv_symm (qpow_mul_eqv (QRat.ofNat 4) t (2 * m)))
        have hR : qpow (QRat.ofNat (sizeT * sizeT)) (2 * m) ≈q QRat.ofNat ((sizeT ^ (2 * m)) ^ 2) := by
          have hpe : (sizeT * sizeT) ^ (2 * m) = (sizeT ^ (2 * m)) ^ 2 := by
            rw [Nat.mul_pow, Nat.pow_two]
          exact QRat.eqv_trans (qpow_ofNat_eqv (sizeT * sizeT) (2 * m)) (by rw [hpe]; exact QRat.eqv_refl _)
        exact QRat.le_of_eqv_left hL (QRat.le_of_eqv_right h2m_q hR)
      have h1c : (GaussRat.one - (fpChi Rt.ω p n γ v).conj).normSq ≤ QRat.ofNat 4 := by
        have h1 := gauss_normSq_sub_le GaussRat.one (fpChi Rt.ω p n γ v).conj
        have hcn : (fpChi Rt.ω p n γ v).conj.normSq ≈q QRat.one := by
          unfold GaussRat.conj GaussRat.normSq
          have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := fun q => by
            unfold QRat.eqv; change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int); grind
          exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)) (fpChi_normSq Rt.unit p n γ v)
        have h2 : QRat.ofNat 2 * (GaussRat.one.normSq + (fpChi Rt.ω p n γ v).conj.normSq) ≈q QRat.ofNat 4 :=
          QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (by decide : GaussRat.one.normSq ≈q QRat.one) hcn)) (by decide)
        exact QRat.le_of_eqv_right h1 h2
      let a := GaussRat.one - (fpChi Rt.ω p n γ v).conj
      let b : GaussRat := ⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩
      let c := fpDft Rt.ω p n (liftG f) γ
      have hns_mul := QRat.eqv_trans (normSq_mul (a * b) c) (QRat.eqv_mul_congr (normSq_mul a b) (QRat.eqv_refl _))
      have hstep1 : QRat.ofNat (4 ^ (2 * m)) * (a * b * c).normSq ≈q
          (a.normSq * (QRat.ofNat (4 ^ (2 * m)) * b.normSq)) * c.normSq := by
        refine QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hns_mul) ?_
        let A' := a.normSq; let B' := b.normSq; let C' := c.normSq; unfold QRat.eqv QRat.ofNat
        change (((4 ^ (2 * m) : Nat) : Int) * ((A'.num * B'.num) * C'.num)) * (((A'.den * (1 * B'.den)) * C'.den : Nat) : Int) =
          ((A'.num * (((4 ^ (2 * m) : Nat) : Int) * B'.num)) * C'.num) * ((1 * ((A'.den * B'.den) * C'.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hstep2 : a.normSq * (QRat.ofNat (4 ^ (2 * m)) * b.normSq) ≤ QRat.ofNat (4 * (sizeT ^ (2 * m)) ^ 2) := by
        have p1 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg a) hpow2m
        have p2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat ((sizeT ^ (2 * m)) ^ 2)))
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) h1c)
        refine QRat.le_trans (QRat.le_trans p1 p2) ?_
        unfold QRat.ofNat
        change ((((sizeT ^ (2 * m)) ^ 2 : Nat) : Int) * 4) * 1 ≤ ((4 * (sizeT ^ (2 * m)) ^ 2 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left hstep1
        (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg c) hstep2) (QRat.mul_comm_eqv _ _)))
  have hu_sum : QRat.ofNat (4 ^ (2 * m)) * rSum (List.range N) (fun γ => (u_cs γ).normSq) ≤
      QRat.ofNat (4 * (sizeT ^ (2 * m)) ^ 2) * rSum (List.range N) (fun γ => (fpDft Rt.ω p n (liftG f) γ).normSq) :=
    QRat.le_of_eqv_left (QRat.eqv_symm (rSum_mul_left (List.range N) (QRat.ofNat (4 ^ (2 * m))) (fun γ => (u_cs γ).normSq)))
      (QRat.le_of_eqv_right (rSum_le_rSum (List.range N) hu_pt) (rSum_mul_left (List.range N) _ _))
  -- Parseval upper bounds on `∑ |f̂|^2 ≤ 2 * N^2 * sizeA^2` and `∑ |Â|^2 ≤ 2 * N * sizeA`!
  have hpf : rSum (List.range N) (fun γ => (fpDft Rt.ω p n (liftG f) γ).normSq) ≤ QRat.ofNat (2 * N * N * (sizeA * sizeA)) := by
    have hp_f := (fpDft_parseval_approx hp Rt (liftG f) (qrat_ofNat_nonneg (sizeA * sizeA)) hf_g_le).1
    have hf_l2 : rSum (List.range N) (fun x => (liftG f x).normSq) ≤ QRat.ofNat (N * (sizeA * sizeA)) := by
      have h1 := rSum_le_of_le_const (List.range N) (fun x hx => hf_g_le x (List.mem_range.mp hx))
      rw [List.length_range] at h1
      refine QRat.le_of_eqv_right h1 ?_
      unfold QRat.eqv QRat.ofNat
      change ((N : Int) * ((sizeA * sizeA : Nat) : Int)) * 1 = ((N * (sizeA * sizeA) : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    -- From `E * (LHS - N * ∑|f|^2) ≤ 4 N^3 sizeA^2` and `4 N^3 ≤ E * N^2`, we get `LHS ≤ 2 N^2 sizeA^2`!
    have hE_pos : QRat.zero < QRat.ofNat E := by unfold QRat.zero QRat.ofInt QRat.ofNat; change 0 * 1 < (E : Int) * 1; omega
    apply qrat_le_of_mul_pos_left hE_pos
    have h4N : 4 * p ^ (3 * n) ≤ E * (N * N) := by
      have h3n : p ^ (3 * n) = N * (N * N) := by dsimp only [N]; rw [← Nat.pow_add, ← Nat.pow_add, show n + (n + n) = 3 * n by omega]
      rw [h3n]
      have h4E : 4 * N ≤ E := by
        have h1 : N ≤ N ^ 4 := by have := Nat.pow_le_pow_right hN_pos (by decide : 1 ≤ 4); rwa [Nat.pow_one] at this
        have h4 : 4 * N ≤ 4 * N ^ 4 := Nat.mul_le_mul_left 4 h1
        exact Nat.le_trans h4 h4NE
      calc 4 * (N * (N * N)) = (4 * N) * (N * N) := by ac_rfl
        _ ≤ E * (N * N) := Nat.mul_le_mul_right _ h4E
    let L := rSum (List.range N) (fun γ => (fpDft Rt.ω p n (liftG f) γ).normSq)
    let R0 := rSum (List.range N) (fun x => (liftG f x).normSq)
    -- `E * L = E * (L - N * R0) + E * (N * R0) ≤ 4 N^3 sizeA^2 + E * N^2 * sizeA^2 ≤ E * (2 N^2 sizeA^2)`!
    have hsplit : QRat.ofNat E * L ≈q QRat.ofNat E * (L - QRat.ofNat N * R0) + QRat.ofNat E * (QRat.ofNat N * R0) := by
      have hsub : (L - QRat.ofNat N * R0) + QRat.ofNat N * R0 ≈q L := by
        let U := QRat.ofNat N * R0; unfold QRat.eqv
        change ((L.num * (U.den : Int) - U.num * (L.den : Int)) * (U.den : Int) + U.num * ((L.den * U.den : Nat) : Int)) * (L.den : Int) =
          L.num * (((L.den * U.den) * U.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hsub)) (QRat.mul_add_eqv ..)
    have hbound := QRat.le_of_eqv_left hsplit
      (QRat.add_le_add hp_f (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg E) (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hf_l2)))
    refine QRat.le_trans hbound ?_
    unfold QRat.ofNat
    change ((((4 * p ^ (3 * n) : Nat) : Int) * ((sizeA * sizeA : Nat) : Int)) * ((1 * (1 * 1) : Nat) : Int) +
        ((E : Int) * ((N : Int) * ((N * (sizeA * sizeA) : Nat) : Int))) * ((1 * 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int) ≤
      ((E : Int) * ((2 * N * N * (sizeA * sizeA) : Nat) : Int)) * (((1 * 1) * (1 * (1 * 1)) : Nat) : Int)
    have h4i : ((4 * p ^ (3 * n) : Nat) : Int) ≤ ((E * (N * N) : Nat) : Int) := Int.ofNat_le.mpr h4N
    simp only [Int.natCast_mul, Int.natCast_one] at h4i ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right h4i (Int.natCast_nonneg (sizeA * sizeA)); simp only [Int.natCast_mul] at h1; grind
  have hpA : rSum (List.range N) (fun γ => (v_cs γ).normSq) ≤ QRat.ofNat (2 * N * sizeA) := by
    have hvc : rSum (List.range N) (fun γ => (v_cs γ).normSq) ≈q rSum (List.range N) (fun γ => (fpDft Rt.ω p n (indG A) γ).normSq) :=
      rSum_eqv_congr (List.range N) fun γ _ => by
        dsimp only [v_cs]; unfold GaussRat.conj GaussRat.normSq
        have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := fun q => by
          unfold QRat.eqv; change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int); grind
        exact QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)
    have hp_A := (fpDft_parseval_approx (n := n) hp Rt (indG A) (by decide : QRat.zero ≤ QRat.one) (fun x _ => by unfold indG; cases A x <;> decide)).1
    have hA_l2 : rSum (List.range N) (fun x => (indG A x).normSq) ≈q QRat.ofNat sizeA := by
      have h1 : rSum (List.range N) (fun x => (indG A x).normSq) ≈q rSum (List.range N) (fun x => QRat.ofNat (if A x then 1 else 0)) :=
        rSum_eqv_congr (List.range N) fun x _ => by unfold indG; cases A x <;> decide
      have h2 : ∀ (l : List Nat), rSum l (fun x => QRat.ofNat (if A x then 1 else 0)) ≈q QRat.ofNat (sumNat l (fun x => if A x then 1 else 0)) := by
        intro l; induction l with
        | nil => exact QRat.eqv_refl _
        | cons a t ih =>
          simp only [rSum, sumNat]
          refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) ?_
          unfold QRat.eqv QRat.ofNat
          change (((if A a then 1 else 0 : Nat) : Int) * 1 + (sumNat t (fun x => if A x then 1 else 0) : Int) * 1) * 1 =
            (((if A a then 1 else 0) + sumNat t (fun x => if A x then 1 else 0) : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_add]; grind
      exact QRat.eqv_trans h1 (by rw [show sizeA = setCardFp p n A from rfl, setCardFp_eq_sumNat]; exact h2 (List.range N))
    have hE_pos : QRat.zero < QRat.ofNat E := by unfold QRat.zero QRat.ofInt QRat.ofNat; change 0 * 1 < (E : Int) * 1; omega
    apply qrat_le_of_mul_pos_left hE_pos
    let L := rSum (List.range N) (fun γ => (fpDft Rt.ω p n (indG A) γ).normSq)
    let R0 := rSum (List.range N) (fun x => (indG A x).normSq)
    have hsplit : QRat.ofNat E * L ≈q QRat.ofNat E * (L - QRat.ofNat N * R0) + QRat.ofNat E * (QRat.ofNat N * R0) := by
      have hsub : (L - QRat.ofNat N * R0) + QRat.ofNat N * R0 ≈q L := by
        let U := QRat.ofNat N * R0; unfold QRat.eqv
        change ((L.num * (U.den : Int) - U.num * (L.den : Int)) * (U.den : Int) + U.num * ((L.den * U.den : Nat) : Int)) * (L.den : Int) =
          L.num * (((L.den * U.den) * U.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hsub)) (QRat.mul_add_eqv ..)
    have hbound := QRat.le_of_eqv_left (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hvc) hsplit)
      (QRat.add_le_add hp_A (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hA_l2)) (QRat.le_refl _)))
    refine QRat.le_trans hbound ?_
    have h4N : 4 * p ^ (3 * n) ≤ E * (N * sizeA) := by
      have h3n : p ^ (3 * n) ≤ N ^ 4 := by
        have h1 : p ^ (3 * n) = N ^ 3 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 3]
        rw [h1]; exact Nat.pow_le_pow_right hN_pos (by omega)
      have h1 : 4 * N ^ 4 ≤ E := h4NE
      have hNS : 1 ≤ N * sizeA := Nat.mul_pos hN_pos hA
      calc 4 * p ^ (3 * n) ≤ 4 * N ^ 4 := Nat.mul_le_mul_left 4 h3n
        _ ≤ E := h1
        _ = E * 1 := (Nat.mul_one E).symm
        _ ≤ E * (N * sizeA) := Nat.mul_le_mul_left E hNS
    unfold QRat.ofNat QRat.one QRat.ofInt
    change ((((4 * p ^ (3 * n) : Nat) : Int) * 1) * ((1 * (1 * 1) : Nat) : Int) +
        ((E : Int) * ((N : Int) * (sizeA : Int))) * ((1 * 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int) ≤
      ((E : Int) * ((2 * N * sizeA : Nat) : Int)) * (((1 * 1) * (1 * (1 * 1)) : Nat) : Int)
    have h4i := Int.ofNat_le.mpr h4N; simp only [Int.natCast_mul, Int.natCast_one] at h4i ⊢; grind
  -- Combine `32 * 4^(2m) * |mainSum|^2 ≤ 32 * (4 * (sizeT^(2m))^2 * 2 N^2 sizeA^2) * (2 N sizeA) ≤ 4^(2m) * (N * sizeT^(2m) * sizeA^2)^2`!
  have h4m_pos : QRat.zero < QRat.ofNat (4 ^ (2 * m)) := by
    unfold QRat.zero QRat.ofInt QRat.ofNat; change 0 * 1 < ((4 ^ (2 * m) : Nat) : Int) * 1
    have := Nat.pow_pos (by omega : 0 < 4) (n := 2 * m); omega
  apply qrat_le_of_mul_pos_left h4m_pos
  have hcs1 : QRat.ofNat (4 ^ (2 * m)) * (QRat.ofNat 32 * mainSum.normSq) ≤
      QRat.ofNat 32 * ((QRat.ofNat (4 ^ (2 * m)) * rSum (List.range N) (fun γ => (u_cs γ).normSq)) *
        rSum (List.range N) (fun γ => (v_cs γ).normSq)) := by
    have hsw : QRat.ofNat (4 ^ (2 * m)) * (QRat.ofNat 32 * mainSum.normSq) ≈q
        QRat.ofNat 32 * (QRat.ofNat (4 ^ (2 * m)) * mainSum.normSq) := by
      let M := mainSum.normSq; unfold QRat.eqv QRat.ofNat
      change (((4 ^ (2 * m) : Nat) : Int) * (32 * M.num)) * ((1 * (1 * M.den) : Nat) : Int) =
        (32 * (((4 ^ (2 * m) : Nat) : Int) * M.num)) * ((1 * (1 * M.den) : Nat) : Int); grind
    have hsw2 : QRat.ofNat (4 ^ (2 * m)) * (rSum (List.range N) (fun γ => (u_cs γ).normSq) * rSum (List.range N) (fun γ => (v_cs γ).normSq)) ≈q
        (QRat.ofNat (4 ^ (2 * m)) * rSum (List.range N) (fun γ => (u_cs γ).normSq)) * rSum (List.range N) (fun γ => (v_cs γ).normSq) := by
      let U := rSum (List.range N) (fun γ => (u_cs γ).normSq); let W := rSum (List.range N) (fun γ => (v_cs γ).normSq)
      unfold QRat.eqv QRat.ofNat
      change (((4 ^ (2 * m) : Nat) : Int) * (U.num * W.num)) * (((1 * U.den) * W.den : Nat) : Int) =
        ((((4 ^ (2 * m) : Nat) : Int) * U.num) * W.num) * ((1 * (U.den * W.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hsw (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 32)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _)
        (QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hmain_eq) hcs)) hsw2))
  have hu_all := QRat.le_trans hu_sum (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hpf)
  have hprod : (QRat.ofNat (4 ^ (2 * m)) * rSum (List.range N) (fun γ => (u_cs γ).normSq)) * rSum (List.range N) (fun γ => (v_cs γ).normSq) ≤
      (QRat.ofNat (4 * (sizeT ^ (2 * m)) ^ 2) * QRat.ofNat (2 * N * N * (sizeA * sizeA))) * QRat.ofNat (2 * N * sizeA) := by
    have hnn_u : QRat.zero ≤ QRat.ofNat (4 ^ (2 * m)) * rSum (List.range N) (fun γ => (u_cs γ).normSq) := by
      have hz : QRat.zero ≈q QRat.ofNat (4 ^ (2 * m)) * QRat.zero := by
        unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((4 ^ (2 * m) : Nat) : Int) * 0) * 1; grind
      exact QRat.le_of_eqv_left hz (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (rSum_nonneg _ (fun _ _ => GaussRat.normSq_nonneg _)))
    have h1 := QRat.mul_le_mul_of_nonneg_left hnn_u hpA
    have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat (2 * N * sizeA)))
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (2 * N * sizeA)) hu_all) (QRat.mul_comm_eqv _ _))
    exact QRat.le_trans h1 h2
  refine QRat.le_trans hcs1 (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 32) hprod) ?_)
  -- Compare `512 * N^3 * (sizeT^(2m))^2 * sizeA^3 ≤ 4^(2m) * (N * sizeT^(2m) * sizeA^2)^2`!
  -- Since `m = R + 3`, `4^(2m) = 2^(4R + 12) ≥ 512 * 2^R` and `N ≤ 2^R * sizeA`!
  have h512 : 512 * N ≤ 4 ^ (2 * m) * sizeA := by
    have hpow4 : 4 ^ (2 * m) = 2 ^ (4 * m) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]; congr 1; omega
    have hge : 2 ^ (R + 9) ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 512 * N = 2 ^ 9 * N := rfl
      _ ≤ 2 ^ 9 * (2 ^ R * sizeA) := Nat.mul_le_mul_left _ hN_R
      _ = 2 ^ (R + 9) * sizeA := by rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm 9 R]
      _ ≤ 2 ^ (4 * m) * sizeA := Nat.mul_le_mul_right sizeA hge
      _ = 4 ^ (2 * m) * sizeA := by rw [hpow4]
  have hnat_ineq : 32 * ((4 * (sizeT ^ (2 * m)) ^ 2) * (2 * N * N * (sizeA * sizeA))) * (2 * N * sizeA) ≤
      4 ^ (2 * m) * (N * (sizeT ^ (2 * m) * (sizeA * sizeA))) ^ 2 := by
    calc 32 * ((4 * (sizeT ^ (2 * m)) ^ 2) * (2 * N * N * (sizeA * sizeA))) * (2 * N * sizeA)
        = ((32 * 4 * 2 * 2) * N) * (N * N * (sizeT ^ (2 * m)) ^ 2 * (sizeA * sizeA * sizeA)) := by ac_rfl
      _ = (512 * N) * (N * N * (sizeT ^ (2 * m)) ^ 2 * (sizeA * sizeA * sizeA)) := rfl
      _ ≤ (4 ^ (2 * m) * sizeA) * (N * N * (sizeT ^ (2 * m)) ^ 2 * (sizeA * sizeA * sizeA)) :=
          Nat.mul_le_mul_right _ h512
      _ = 4 ^ (2 * m) * (N * (sizeT ^ (2 * m) * (sizeA * sizeA))) ^ 2 := by
          rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_two N, Nat.pow_two (sizeA * sizeA)]; ac_rfl
  unfold QRat.ofNat
  change (32 * ((((4 * (sizeT ^ (2 * m)) ^ 2 : Nat) : Int) * ((2 * N * N * (sizeA * sizeA) : Nat) : Int)) * ((2 * N * sizeA : Nat) : Int))) * ((1 * 1 : Nat) : Int) ≤
    (((4 ^ (2 * m) : Nat) : Int) * (((N * (sizeT ^ (2 * m) * (sizeA * sizeA))) ^ 2 : Nat) : Int)) * ((1 * ((1 * 1) * 1) : Nat) : Int)
  have := Int.ofNat_le.mpr hnat_ineq; simp only [Int.natCast_mul, Int.natCast_one] at this ⊢; grind

/-- **CROWN THEOREM 2.4 (`R366a`, All-Prime `p ≥ 2` Tom Sanders 2012 Quasipolynomial Bogolyubov–Ruzsa)**:
    For EVERY prime `p ≥ 2`, EVERY `n : Nat`, and EVERY nonempty subset `A ⊆ 𝔽_p^n` (`setCardFp p n A > 0`),
    letting `R = logInvDensityFp p n (setCardFp p n A) = ⌈log_2(p^n / |A|)⌉ + 1`,
    there exists a linear subspace `V = Λ^⊥ ⊆ 2A - 2A` of `𝔽_p^n` of **polylogarithmic codimension**
    `codim(V) = |Λ| ≤ 1536 * (R * (512 * R * (R + 3)^2 + 1) + 2) = O((log_2(2/α))^4)`
    (completely independent of `p` and `n`!), with `p ^ n ≤ p ^ |Λ| * |V|`! -/
theorem sanders_quasipolynomial_bogolyubov_ruzsa_fp {p : Nat} (hp : IsPrimeNat p)
    (n : Nat) (A : Nat → Bool) (hA : 0 < setCardFp p n A) :
    let R := logInvDensityFp p n (setCardFp p n A)
    ∃ Λ : List Nat,
      (∀ γ ∈ Λ, γ < p ^ n) ∧
      Λ.length ≤ sandersCodimBoundFp R ∧
      IsFpSubspace p n (fpPerp p n Λ) ∧
      p ^ n ≤ p ^ Λ.length * setCardFp p n (fpPerp p n Λ) ∧
      ∀ v < p ^ n, fpPerp p n Λ v = true → In2Asub2AFp p n A v := by
  intro R
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let N := p ^ n
  have hN_pos : 0 < N := Nat.one_le_pow n p hp1
  let sizeA := setCardFp p n A
  have hR_pos : 1 ≤ R := logInvDensityFp_pos p n sizeA
  have hN_R : N ≤ 2 ^ R * sizeA := pow_le_two_pow_logInvDensityFp_mul p n sizeA hA
  let r := R
  let m := R + 3
  let k := 512 * r * m ^ 2
  have hr_pos : 1 ≤ r := hR_pos
  have hm_pos : 1 ≤ m := by omega
  have hk_pos : 1 ≤ k := by
    have h1 : 1 ≤ m ^ 2 := Nat.pow_pos hm_pos
    have h2 : 1 ≤ r * m ^ 2 := Nat.mul_pos hr_pos h1
    have h3 : 512 * (r * m ^ 2) = k := by dsimp only [k]; rw [Nat.mul_assoc]
    omega
  -- Define `g = 1_{A - A}`, `f = 1_A * 1_{A - A}`, `negIndA = 1_{-A}`, `F = f * 1_{-A}`!
  let g : Nat → Bool := inDiff2Fp p n A
  let f : Nat → Int := fpConvInt p n (indInt A) (indInt g)
  let negIndA : Nat → Int := fun z => indInt A (fpNeg p n z)
  let F : Nat → Int := fpConvInt p n f negIndA
  have hf_nn : ∀ x < N, 0 ≤ f x := fun x _ =>
    fpConvInt_nonneg p n (indInt A) (indInt g)
      (fun _ _ => by unfold indInt; split <;> omega) (fun _ _ => by unfold indInt; split <;> omega) (hp1 := hp1) x
  have hf_le : ∀ x < N, f x ≤ (sizeA : Int) := by
    intro x _
    dsimp only [f, fpConvInt]
    have h1 := sumInt_le_sumInt (List.range N) (fun y => indInt A y * indInt g (fpSub p n x y)) (indInt A)
      (fun y _ => by unfold indInt; cases A y <;> cases g (fpSub p n x y) <;> decide)
    have h2 : sumInt (List.range N) (indInt A) = (sizeA : Int) := by
      rw [show sizeA = setCardFp p n A from rfl, setCardFp_eq_sumNat, ← sumInt_ofNat]
      apply sumInt_congr; intro y _; unfold indInt; cases A y <;> rfl
    exact Int.le_trans h1 (Int.le_of_eq h2)
  have hf_on_A : ∀ a < N, A a = true → f a = (sizeA : Int) := by
    intro a ha hAa
    dsimp only [f, fpConvInt]
    have h1 : sumInt (List.range N) (fun y => indInt A y * indInt g (fpSub p n a y)) =
        sumInt (List.range N) (indInt A) := by
      apply sumInt_congr; intro y hy
      cases hAy : A y
      · simp [indInt, hAy]
      · have hg1 : g (fpSub p n a y) = true := by
          dsimp only [g]; unfold inDiff2Fp; rw [List.any_eq_true]
          refine ⟨y, hy, ?_⟩
          have harg : fpAdd p n y (fpSub p n a y) = a := by rw [fpAdd_comm hp1, fpSub_add_cancel hp1 ha]
          rw [harg, hAy, hAa]; rfl
        simp [indInt, hAy, hg1]
    rw [h1, show sizeA = setCardFp p n A from rfl, setCardFp_eq_sumNat, ← sumInt_ofNat]
    apply sumInt_congr; intro y _; unfold indInt; cases A y <;> rfl
  have hF_zero : F 0 = ((sizeA * sizeA : Nat) : Int) := by
    dsimp only [F, fpConvInt]
    have h1 : sumInt (List.range N) (fun y => f y * negIndA (fpSub p n 0 y)) =
        sumInt (List.range N) (fun y => (sizeA : Int) * indInt A y) := by
      apply sumInt_congr; intro y hy
      have hy_lt : y < N := List.mem_range.mp hy
      have harg : fpNeg p n (fpSub p n 0 y) = y := by
        unfold fpSub; rw [fpZero_add hp1 (fpNeg_lt hp1 n y), fpNeg_neg hp1 hy_lt]
      dsimp only [negIndA]; rw [harg]
      cases hAy : A y
      · simp [indInt, hAy]
      · rw [hf_on_A y hy_lt hAy]
    rw [h1, sumInt_mul_left]
    have h2 : sumInt (List.range N) (indInt A) = (sizeA : Int) := by
      rw [show sizeA = setCardFp p n A from rfl, setCardFp_eq_sumNat, ← sumInt_ofNat]
      apply sumInt_congr; intro y _; unfold indInt; cases A y <;> rfl
    rw [h2, Int.natCast_mul]
  have hF_pos_in2A2A : ∀ v < N, 0 < F v → In2Asub2AFp p n A v := by
    intro v hv hpos
    have hex_pos : ∀ (l : List Nat) (φ : Nat → Int), 0 < sumInt l φ → ∃ x ∈ l, 0 < φ x := by
      intro l φ; induction l with
      | nil => intro h; simp [sumInt] at h
      | cons x t iht =>
        intro h; rw [sumInt_cons] at h
        by_cases hx : 0 < φ x; exact ⟨x, List.mem_cons_self .., hx⟩
        obtain ⟨y, hy, hfy⟩ := iht (by omega); exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩
    dsimp only [F, fpConvInt] at hpos
    obtain ⟨y, hym, hypos⟩ := hex_pos (List.range N) _ hpos
    have hy : y < N := List.mem_range.mp hym
    let a4 := fpNeg p n (fpSub p n v y)
    have ha4 : a4 < N := fpNeg_lt hp1 n _
    have hAa4 : A a4 = true := by cases h' : A a4; simp [negIndA, indInt, a4, h'] at hypos; rfl
    have hfy_pos : 0 < f y := by simp [negIndA, indInt, a4, hAa4] at hypos; exact hypos
    dsimp only [f, fpConvInt] at hfy_pos
    obtain ⟨a1, ha1m, ha1pos⟩ := hex_pos (List.range N) _ hfy_pos
    have ha1 : a1 < N := List.mem_range.mp ha1m
    have hAa1 : A a1 = true := by cases h' : A a1; simp [indInt, h'] at ha1pos; rfl
    have hgy : g (fpSub p n y a1) = true := by cases h' : g (fpSub p n y a1); simp [indInt, hAa1, h'] at ha1pos; rfl
    dsimp only [g] at hgy; unfold inDiff2Fp at hgy; rw [List.any_eq_true] at hgy
    obtain ⟨a3, ha3m, hpair⟩ := hgy
    have ha3 : a3 < N := List.mem_range.mp ha3m
    have hAa3 : A a3 = true := ((Bool.and_eq_true ..).mp hpair).1
    let a2 := fpAdd p n a3 (fpSub p n y a1)
    have ha2 : a2 < N := fpAdd_lt hp1 n _ _
    have hAa2 : A a2 = true := ((Bool.and_eq_true ..).mp hpair).2
    refine ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, hAa1, hAa2, hAa3, hAa4, ?_⟩
    -- `(a1 + (a3 + (y - a1))) - (a3 + (-(v - y))) = (a3 + y) - (a3 + y - v) = v`!
    have h12 : fpAdd p n a1 a2 = fpAdd p n a3 y := by
      dsimp only [a2]; unfold fpSub
      calc fpAdd p n a1 (fpAdd p n a3 (fpAdd p n y (fpNeg p n a1)))
          = fpAdd p n a3 (fpAdd p n y (fpAdd p n a1 (fpNeg p n a1))) := by
              rw [← fpAdd_assoc hp1, fpAdd_comm hp1 n a1 a3, fpAdd_assoc hp1,
                  fpAdd_comm hp1 n a1 (fpAdd p n y (fpNeg p n a1)), fpAdd_assoc hp1, fpAdd_comm hp1 n (fpNeg p n a1) a1]
        _ = fpAdd p n a3 y := by rw [fpAdd_neg hp1, fpAdd_zero hp1 hy]
    have ha4_eq : a4 = fpSub p n y v := by
      dsimp only [a4]; unfold fpSub; rw [fpNeg_add hp1, fpNeg_neg hp1 hy, fpAdd_comm hp1 n (fpNeg p n v)]
    rw [h12, ha4_eq]; unfold fpSub
    calc fpAdd p n (fpAdd p n a3 y) (fpNeg p n (fpAdd p n a3 (fpAdd p n y (fpNeg p n v))))
        = fpAdd p n (fpAdd p n a3 y) (fpAdd p n (fpNeg p n a3) (fpAdd p n (fpNeg p n y) v)) := by
            rw [fpNeg_add hp1, fpNeg_add hp1, fpNeg_neg hp1 hv]
      _ = fpAdd p n (fpAdd p n a3 (fpNeg p n a3)) (fpAdd p n (fpAdd p n y (fpNeg p n y)) v) := by
            rw [fpAdd_assoc hp1, ← fpAdd_assoc hp1 n y (fpNeg p n a3), fpAdd_comm hp1 n y (fpNeg p n a3),
                fpAdd_assoc hp1 n (fpNeg p n a3) y, ← fpAdd_assoc hp1 n a3 (fpNeg p n a3),
                ← fpAdd_assoc hp1 n y (fpNeg p n y)]
      _ = v := by rw [fpAdd_neg hp1, fpAdd_neg hp1, fpZero_add hp1 hv, fpZero_add hp1 hv]
  -- Step 1: Apply All-Prime Croot–Sisask `L^{2r}` almost-periodicity to `(A, g)`!
  obtain ⟨T, _, hT_size, hT_ap⟩ := croot_sisask_l2r_almost_periods_fp hp n k r A g hA hk_pos hr_pos
  let sizeT := setCardFp p n T
  have hT_pos : 0 < sizeT := by
    have h1 : 0 < setCardFp p n A ^ (k + 1) := Nat.pow_pos hA
    dsimp only [sizeT]
    by_cases h0 : setCardFp p n T = 0
    · rw [h0, Nat.mul_zero] at hT_size; omega
    · omega
  -- Step 2: Choose precision `E` explicitly (independent of `Λ`, huge enough to crush ALL Fourier errors `< 1/8`!)
  let C_symm := symmPowDftErr N m
  let C_F := 4 * (N ^ 8 + N ^ 4 * N ^ 2)
  let C_phi := 4 * (N ^ (4 * m + 10) + N ^ (4 * m + 2) * C_F + N ^ 8 * C_symm)
  let C_inv := 10 * N ^ (4 * m + 10)
  let E : Nat := 128 * (N + 1) * (C_phi + C_inv + N ^ 4 + 1)
  have hE1 : 1 ≤ E := by
    dsimp only [E]; have := Nat.mul_pos (by omega : 0 < 128 * (N + 1)) (by omega : 0 < C_phi + C_inv + N ^ 4 + 1); omega
  rcases exists_fpRoot p hp E hE1 with ⟨Rt⟩
  -- Extract maximal `𝔽_p`-linearly independent `Λ ⊆ Spec_{1/2}(T)` and bound `|Λ|` via All-Prime Chang!
  let SpecT : List Nat := (List.range N).filter (fun γ =>
    qratLeBool (QRat.ofNat (sizeT * sizeT)) (QRat.ofNat 4 * (fpDft Rt.ω p n (indG T) γ).normSq))
  have hSpec_lt : ∀ γ ∈ SpecT, γ < N := fun γ hγ => List.mem_range.mp (List.mem_filter.mp hγ).1
  obtain ⟨Λ, hΛ_sub, hΛ_ind, hΛ_span⟩ := exists_maximal_fpIndep_span hp SpecT hSpec_lt
  have hΛ_lt : ∀ γ ∈ Λ, γ < N := hΛ_ind.1
  -- Show `Λ.length ≤ N` (so `Λ.length + 1 ≤ E`), and `p^n = p^|Λ| * |Λ^⊥|`!
  have hfiber := (fpIndep_fiber_and_transfer hp hΛ_ind).1
  have hΛ_len_le_N : Λ.length ≤ N := by
    have h0_perp : 0 ∈ (List.range N).filter (fpPerp p n Λ) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hN_pos, (fpPerp_is_subspace hp1 n Λ).1⟩
    have hperp_pos : 0 < ((List.range N).filter (fpPerp p n Λ)).length := by
      cases hl : (List.range N).filter (fpPerp p n Λ) with | nil => rw [hl] at h0_perp; cases h0_perp | cons _ _ => simp
    have hpΛ_le : p ^ Λ.length ≤ N := by
      calc p ^ Λ.length = p ^ Λ.length * 1 := (Nat.mul_one _).symm
        _ ≤ p ^ Λ.length * ((List.range N).filter (fpPerp p n Λ)).length := Nat.mul_le_mul_left _ hperp_pos
        _ = N := hfiber
    have hlin : ∀ t, t ≤ 2 ^ t := by
      intro t; induction t with | zero => decide | succ u ih => rw [Nat.pow_succ]; cases u <;> omega
    exact Nat.le_trans (hlin Λ.length) (Nat.le_trans (Nat.pow_le_pow_left hp.1 Λ.length) hpΛ_le)
  have hE_chang : Λ.length + 1 ≤ E := by
    dsimp only [E]
    have h1 : Λ.length + 1 ≤ N + 1 := by omega
    have h2 : N + 1 ≤ 128 * (N + 1) := by omega
    have h3 : 128 * (N + 1) ≤ 128 * (N + 1) * (C_phi + C_inv + N ^ 4 + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hΛ_large : ∀ γ ∈ Λ, QRat.ofNat (sizeT * sizeT) ≤ QRat.ofNat (2 * 2) * (fpDft Rt.ω p n (indG T) γ).normSq :=
    fun γ hγ => (qratLeBool_eq_true_iff _ _).mp (List.mem_filter.mp (hΛ_sub γ hγ)).2
  have hChang := chang_spectral_theorem_fp hp (by omega : 1 ≤ 2) T hT_pos Λ hΛ_ind hE_chang Rt hΛ_large
  have hlogT : logInvDensityFp p n sizeT ≤ R * (k + 1) + 2 := by
    unfold logInvDensityFp
    have hdiv_le : (N + sizeT - 1) / sizeT ≤ 2 ^ (R * (k + 1) + 1) := by
      have hratio : N ≤ 2 ^ (R * (k + 1) + 1) * sizeT := by
        have hmul : N ^ (k + 1) ≤ 2 ^ (R * (k + 1)) * sizeA ^ (k + 1) := by
          have h0 := Nat.pow_le_pow_left hN_R (k + 1)
          rw [Nat.mul_pow, ← Nat.pow_mul 2 R (k + 1)] at h0; exact h0
        have hstep : N ^ k * N ≤ N ^ k * (2 ^ (R * (k + 1) + 1) * sizeT) := by
          calc N ^ k * N = N ^ (k + 1) := (Nat.pow_succ ..).symm
            _ ≤ 2 ^ (R * (k + 1)) * sizeA ^ (k + 1) := hmul
            _ ≤ 2 ^ (R * (k + 1)) * (2 * N ^ k * sizeT) := Nat.mul_le_mul_left _ hT_size
            _ = N ^ k * (2 ^ (R * (k + 1) + 1) * sizeT) := by
                rw [Nat.pow_succ]; simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos hN_pos)
      have hlt : N + sizeT - 1 < (2 ^ (R * (k + 1) + 1) + 1) * sizeT := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hq := (Nat.div_lt_iff_lt_mul hT_pos).mpr hlt; omega
    have hcl := ceilLog2_le_of_le_pow hdiv_le
    dsimp only [N] at hcl; omega
  have hcodim : Λ.length ≤ sandersCodimBoundFp R := by
    unfold sandersCodimBoundFp
    have h1536 : 384 * 2 * 2 = 1536 := rfl
    rw [h1536] at hChang
    exact Nat.le_trans hChang (Nat.mul_le_mul_left 1536 hlogT)
  -- Step 3: Prove `∀ v ∈ Λ^⊥, In2Asub2AFp p n A v` via Part A (Croot–Sisask) + Part B (Fourier tail)!
  refine ⟨Λ, hΛ_lt, hcodim, fpPerp_is_subspace hp1 n Λ, by rw [show setCardFp p n (fpPerp p n Λ) = ((List.range N).filter (fpPerp p n Λ)).length from rfl, hfiber]; exact Nat.le_refl _, ?_⟩
  intro v hv hVv
  let S_T : Nat → Int := fpConvInt p n (indInt T) (fun z => indInt T (fpNeg p n z))
  let μ : Nat → Int := fpConvPowInt p n S_T m
  let Φ : Nat → Int := fpConvInt p n μ F
  have hST_nn : ∀ x < N, 0 ≤ S_T x := fun x _ =>
    fpConvInt_nonneg p n _ _ (fun _ _ => by unfold indInt; split <;> omega) (fun _ _ => by unfold indInt; split <;> omega) (hp1 := hp1) x
  have hμ_nn : ∀ h < N, 0 ≤ μ h := fun h _ => fpConvPowInt_nonneg hp1 n S_T hST_nn m h
  have hμ_sum : sumInt (List.range N) μ = ((sizeT ^ (2 * m) : Nat) : Int) := by
    dsimp only [μ]; rw [sumInt_fpConvPowInt hp1 n S_T m]
    have hS : sumInt (List.range N) S_T = ((sizeT * sizeT : Nat) : Int) := by
      dsimp only [S_T]; rw [sumInt_fpConvInt hp1 n, sumInt_fp_neg hp1 n]
      have hT : sumInt (List.range N) (indInt T) = (sizeT : Int) := by
        rw [show sizeT = setCardFp p n T from rfl, setCardFp_eq_sumNat, ← sumInt_ofNat]
        apply sumInt_congr; intro x _; unfold indInt; cases T x <;> rfl
      rw [hT, Int.natCast_mul]
    rw [hS, ← Int.natCast_pow, ← Nat.pow_two, ← Nat.pow_mul]
  -- Part A (Pure-Int Croot–Sisask almost-periodicity): `4 * |Φ(w) - |T|^{2m} F(w)| ≤ |T|^{2m} |A|^2`!
  have hpartA : ∀ w < N, 4 * Int.natAbs (Φ w - ((sizeT ^ (2 * m) : Nat) : Int) * F w) ≤ sizeT ^ (2 * m) * (sizeA * sizeA) := by
    intro w hw
    have hdiff_eq : Φ w - ((sizeT ^ (2 * m) : Nat) : Int) * F w =
        sumInt (List.range N) (fun h => μ h * (F (fpSub p n w h) - F w)) := by
      dsimp only [Φ, fpConvInt]; rw [← hμ_sum, ← sumInt_mul_right, ← sumInt_sub]
      apply sumInt_congr; intro h _; rw [Int.mul_sub]
    have hper_h : ∀ h < N, μ h ≠ 0 → 4 * Int.natAbs (F (fpSub p n w h) - F w) ≤ sizeA * sizeA := by
      intro h hh hne
      let Aw := (List.range N).filter (fun y => A (fpSub p n y w))
      have hAw_len : Aw.length = sizeA := by
        have h1 : Aw.length = sumNat (List.range N) (fun y => if A (fpSub p n y w) then 1 else 0) := by
          dsimp only [Aw]; generalize List.range N = l
          induction l with | nil => rfl | cons a t iht => cases h' : A (fpSub p n a w) <;> simp [List.filter, h', sumNat, iht] <;> omega
        rw [h1]
        have htr_n : sumNat (List.range (p ^ n)) (fun y => if A (fpSub p n y w) then 1 else 0) =
            sumNat (List.range (p ^ n)) (fun z => if A z then 1 else 0) :=
          sumNat_fp_translate hp1 n (fpNeg p n w) (fun z => if A z then 1 else 0)
        rw [show N = p ^ n from rfl, htr_n, ← setCardFp_eq_sumNat]
      have hF_diff : F (fpSub p n w h) - F w = sumInt Aw (fun y => f (fpSub p n y h) - f y) := by
        have htr : F (fpSub p n w h) = sumInt (List.range N) (fun y => f (fpSub p n y h) * indInt A (fpSub p n y w)) := by
          dsimp only [F, fpConvInt]
          rw [← sumInt_fp_translate hp1 n (fpNeg p n h) (fun x => f x * negIndA (fpSub p n (fpSub p n w h) x))]
          apply sumInt_congr; intro y hy
          have hy_lt : y < N := List.mem_range.mp hy
          have harg : fpNeg p n (fpSub p n (fpSub p n w h) (fpAdd p n y (fpNeg p n h))) = fpSub p n y w := by
            unfold fpSub
            have hinner : fpNeg p n (fpAdd p n y (fpNeg p n h)) = fpAdd p n (fpNeg p n y) h := by
              rw [fpNeg_add hp1, fpNeg_neg hp1 hh]
            calc fpNeg p n (fpAdd p n (fpAdd p n w (fpNeg p n h)) (fpNeg p n (fpAdd p n y (fpNeg p n h))))
                = fpNeg p n (fpAdd p n (fpAdd p n w (fpNeg p n h)) (fpAdd p n (fpNeg p n y) h)) := by rw [hinner]
              _ = fpNeg p n (fpAdd p n w (fpAdd p n (fpNeg p n y) (fpAdd p n (fpNeg p n h) h))) := by
                    rw [fpAdd_assoc hp1, ← fpAdd_assoc hp1 n (fpNeg p n h), fpAdd_comm hp1 n (fpNeg p n h) (fpNeg p n y),
                        fpAdd_assoc hp1 n (fpNeg p n y)]
              _ = fpNeg p n (fpAdd p n w (fpNeg p n y)) := by
                    rw [fpAdd_comm hp1 n (fpNeg p n h) h, fpAdd_neg hp1, fpAdd_zero hp1 (fpNeg_lt hp1 n y)]
              _ = fpAdd p n y (fpNeg p n w) := by rw [fpNeg_add hp1, fpNeg_neg hp1 hy_lt, fpAdd_comm hp1]
          dsimp only [negIndA]; rw [harg]; rfl
        have hFw : F w = sumInt (List.range N) (fun y => f y * indInt A (fpSub p n y w)) := by
          dsimp only [F, fpConvInt]
          apply sumInt_congr; intro y hy
          have harg : fpNeg p n (fpSub p n w y) = fpSub p n y w := by
            unfold fpSub; rw [fpNeg_add hp1, fpNeg_neg hp1 (List.mem_range.mp hy), fpAdd_comm hp1]
          dsimp only [negIndA]; rw [harg]
        rw [htr, hFw, ← sumInt_sub]
        dsimp only [Aw]; generalize List.range N = l
        induction l with
        | nil => rfl
        | cons y t iht => cases hy' : A (fpSub p n y w) <;> simp only [List.filter, hy', sumInt_cons, iht] <;> simp [indInt, hy']
      have hkf_ap := fpConvPow_symm_almost_period_bound hp n m r T (fun x => (k : Int) * f x)
        (2 ^ (2 * r + 1) * N * (2 * r * k) ^ r * sizeA ^ (2 * r)) hr_pos
        (fun t1 ht1 t2 ht2 hT1 hT2 => by
          have h1 := hT_ap t1 ht1 t2 ht2 hT1 hT2
          have heq : sumInt (List.range N) (fun x => ((k : Int) * f (fpAdd p n x (fpSub p n t1 t2)) - (k : Int) * f x) ^ (2 * r)) =
              ((k ^ (2 * r) : Nat) : Int) * sumInt (List.range N) (fun x => (f (fpAdd p n x (fpSub p n t1 t2)) - f x) ^ (2 * r)) := by
            rw [← sumInt_mul_left]; apply sumInt_congr; intro x _; rw [← Int.mul_sub, Int.mul_pow, Int.natCast_pow]
          rw [heq]; exact h1) h hh hne
      have hkf_nat : k ^ (2 * r) * sumNat (List.range N) (fun x => Int.natAbs (f (fpSub p n x h) - f x) ^ (2 * r)) ≤
          m ^ (2 * r) * (2 ^ (2 * r + 1) * N * (2 * r * k) ^ r * sizeA ^ (2 * r)) := by
        have h1 : sumInt (List.range N) (fun x => ((k : Int) * f (fpSub p n x h) - (k : Int) * f x) ^ (2 * r)) =
            ((k ^ (2 * r) * sumNat (List.range N) (fun x => Int.natAbs (f (fpSub p n x h) - f x) ^ (2 * r)) : Nat) : Int) := by
          have h2 : sumInt (List.range N) (fun x => ((k : Int) * f (fpSub p n x h) - (k : Int) * f x) ^ (2 * r)) =
              ((k ^ (2 * r) : Nat) : Int) * sumInt (List.range N) (fun x => (f (fpSub p n x h) - f x) ^ (2 * r)) := by
            rw [← sumInt_mul_left]; apply sumInt_congr; intro x _; rw [← Int.mul_sub, Int.mul_pow, Int.natCast_pow]
          rw [h2, sumInt_even_pow_eq_ofNat, Int.natCast_mul]
        rw [h1] at hkf_ap; exact Int.ofNat_le.mp hkf_ap
      have hholder := pow_sumNat_le_length_mul_sumNat_pow Aw (fun y => Int.natAbs (f (fpSub p n y h) - f y)) (2 * r) (by omega)
      rw [hAw_len] at hholder
      have hsub := sumNat_filter_le (List.range N) (fun y => A (fpSub p n y w)) (fun y => Int.natAbs (f (fpSub p n y h) - f y) ^ (2 * r))
      have habs : Int.natAbs (F (fpSub p n w h) - F w) ≤ sumNat Aw (fun y => Int.natAbs (f (fpSub p n y h) - f y)) := by
        rw [hF_diff]; exact abs_sumInt_le ..
      have hpow_goal : (k * (4 * Int.natAbs (F (fpSub p n w h) - F w))) ^ (2 * r) ≤ (k * (sizeA * sizeA)) ^ (2 * r) := by
        have h2r_sub : sizeA ^ (2 * r - 1) * sizeA = sizeA ^ (2 * r) := by
          rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        have h2r1_le : 2 ^ (2 * r + 1) ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by omega) (by omega)
        calc (k * (4 * Int.natAbs (F (fpSub p n w h) - F w))) ^ (2 * r)
            = 4 ^ (2 * r) * k ^ (2 * r) * Int.natAbs (F (fpSub p n w h) - F w) ^ (2 * r) := by rw [Nat.mul_pow k, Nat.mul_pow 4]; ac_rfl
          _ ≤ 4 ^ (2 * r) * k ^ (2 * r) * (sumNat Aw (fun y => Int.natAbs (f (fpSub p n y h) - f y))) ^ (2 * r) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left habs (2 * r))
          _ ≤ 4 ^ (2 * r) * k ^ (2 * r) * (sizeA ^ (2 * r - 1) * sumNat Aw (fun y => Int.natAbs (f (fpSub p n y h) - f y) ^ (2 * r))) :=
              Nat.mul_le_mul_left _ hholder
          _ ≤ 4 ^ (2 * r) * k ^ (2 * r) * (sizeA ^ (2 * r - 1) * sumNat (List.range N) (fun y => Int.natAbs (f (fpSub p n y h) - f y) ^ (2 * r))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub)
          _ = 4 ^ (2 * r) * sizeA ^ (2 * r - 1) * (k ^ (2 * r) * sumNat (List.range N) (fun y => Int.natAbs (f (fpSub p n y h) - f y) ^ (2 * r))) := by ac_rfl
          _ ≤ 4 ^ (2 * r) * sizeA ^ (2 * r - 1) * (m ^ (2 * r) * (2 ^ (2 * r + 1) * N * (2 * r * k) ^ r * sizeA ^ (2 * r))) :=
              Nat.mul_le_mul_left _ hkf_nat
          _ ≤ 4 ^ (2 * r) * sizeA ^ (2 * r - 1) * (m ^ (2 * r) * (2 ^ (3 * r) * (2 ^ r * sizeA) * (2 * r * k) ^ r * sizeA ^ (2 * r))) := by
              apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
              exact Nat.mul_le_mul h2r1_le hN_R
          _ = (k * (sizeA * sizeA)) ^ (2 * r) := by
              have h4r : 4 ^ (2 * r) = 2 ^ (4 * r) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]; congr 1; omega
              have h512 : (512 : Nat) = 2 ^ 9 := rfl
              have hkr : k ^ (2 * r) = k ^ r * k ^ r := by rw [show 2 * r = r + r by omega, Nat.pow_add]
              have hAr : (sizeA * sizeA) ^ (2 * r) = sizeA ^ (2 * r) * sizeA ^ (2 * r) := by rw [Nat.mul_pow]
              have hmr : m ^ (2 * r) = (m ^ 2) ^ r := Nat.pow_mul m 2 r
              have h2rk : (2 * r * k) ^ r = 2 ^ r * r ^ r * k ^ r := by rw [Nat.mul_pow, Nat.mul_pow]
              have h512r : k ^ r = 2 ^ (9 * r) * r ^ r * (m ^ 2) ^ r := by
                change (512 * r * m ^ 2) ^ r = _; rw [Nat.mul_pow, Nat.mul_pow, h512, ← Nat.pow_mul]
              have h2sum : 2 ^ (4 * r) * 2 ^ (3 * r) * 2 ^ r * 2 ^ r = 2 ^ (9 * r) := by
                rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
              have hrearr : ∀ a b c d e q s t u : Nat, a * b * (c * (d * (e * q) * (e * s * t) * u)) =
                  (a * d * e * e) * s * c * t * (b * q) * u := fun _ _ _ _ _ _ _ _ _ => by ac_rfl
              rw [h4r, hmr, h2rk, hrearr, h2sum, h2r_sub, Nat.mul_pow k (sizeA * sizeA), hkr, hAr, h512r]; ac_rfl
      exact Nat.le_of_mul_le_mul_left (nat_le_of_pow_le_pow (by omega : 1 ≤ 2 * r) hpow_goal) hk_pos
    rw [hdiff_eq]
    have habs_sum := abs_sumInt_le (List.range N) (fun h => μ h * (F (fpSub p n w h) - F w))
    have hmul4 : 4 * sumNat (List.range N) (fun h => Int.natAbs (μ h * (F (fpSub p n w h) - F w))) ≤
        sumNat (List.range N) (fun h => Int.natAbs (μ h) * (sizeA * sizeA)) := by
      rw [← sumNat_mul_left]; apply sumNat_le_sumNat; intro h hm; rw [Int.natAbs_mul]
      by_cases h0 : μ h = 0; simp [h0]
      calc 4 * (Int.natAbs (μ h) * Int.natAbs (F (fpSub p n w h) - F w))
          = Int.natAbs (μ h) * (4 * Int.natAbs (F (fpSub p n w h) - F w)) := by ac_rfl
        _ ≤ Int.natAbs (μ h) * (sizeA * sizeA) := Nat.mul_le_mul_left _ (hper_h h (List.mem_range.mp hm) h0)
    have hsum_μ_nat : sumNat (List.range N) (fun h => Int.natAbs (μ h)) = sizeT ^ (2 * m) := by
      have h1 : (sumNat (List.range N) (fun h => Int.natAbs (μ h)) : Int) = sumInt (List.range N) μ := by
        rw [← sumInt_ofNat]; apply sumInt_congr; intro h hm; have := hμ_nn h (List.mem_range.mp hm); omega
      rw [hμ_sum] at h1; exact Int.ofNat.inj h1
    calc 4 * Int.natAbs (sumInt (List.range N) (fun h => μ h * (F (fpSub p n w h) - F w)))
        ≤ 4 * sumNat (List.range N) (fun h => Int.natAbs (μ h * (F (fpSub p n w h) - F w))) := Nat.mul_le_mul_left 4 habs_sum
      _ ≤ sumNat (List.range N) (fun h => Int.natAbs (μ h) * (sizeA * sizeA)) := hmul4
      _ = sizeT ^ (2 * m) * (sizeA * sizeA) := by rw [sumNat_mul_right, hsum_μ_nat]
  -- Part B (Exact `ℚ[i]` Fourier tail on `v ∈ Λ^⊥`): `4 * |Φ(0) - Φ(v)| ≤ |T|^{2m} * |A|^2`!
  have hpartB : 4 * Int.natAbs (Φ 0 - Φ v) ≤ sizeT ^ (2 * m) * (sizeA * sizeA) := by
    -- Pointwise bounds on `f, F, μ, Φ`:
    have hf_g_le : ∀ x < N, (liftG f x).normSq ≤ QRat.ofNat (sizeA * sizeA) := fun x hx => by
      have hnn := hf_nn x hx; have hle := hf_le x hx
      have habs : Int.natAbs (f x) ≤ sizeA := by omega
      refine QRat.le_of_eqv_left (liftG_normSq f x) ?_
      change ((Int.natAbs (f x) * Int.natAbs (f x) : Nat) : Int) * 1 ≤ ((sizeA * sizeA : Nat) : Int) * 1
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.mul_le_mul habs habs)) (by omega)
    have hf_g_N : ∀ x < N, (liftG f x).normSq ≤ QRat.ofNat (N * N) := fun x hx =>
      QRat.le_trans (hf_g_le x hx) (by
        have hle := setCardFp_le p n A
        change ((sizeA * sizeA : Nat) : Int) * 1 ≤ ((N * N : Nat) : Int) * 1
        exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.mul_le_mul hle hle)) (by omega))
    have hF_g_le : ∀ x < N, (liftG F x).normSq ≤ QRat.ofNat (N ^ 4) := fun x _ => by
      have hnn : 0 ≤ F x := fpConvInt_nonneg p n f negIndA hf_nn (fun _ _ => by dsimp only [negIndA]; unfold indInt; split <;> omega) (hp1 := hp1) x
      have hle : F x ≤ (N * N : Nat) := by
        dsimp only [F, fpConvInt]
        have h1 := sumInt_le_sumInt (List.range N) (fun y => f y * negIndA (fpSub p n x y)) (fun _ => (N : Int))
          (fun y hy => by
            have hfy := hf_le y (List.mem_range.mp hy); have hfy0 := hf_nn y (List.mem_range.mp hy)
            have hAN := setCardFp_le p n A
            dsimp only [negIndA]; unfold indInt; cases A (fpNeg p n (fpSub p n x y)) <;> simp <;> omega)
        rw [sumInt_const, List.length_range, ← Int.natCast_mul] at h1; exact h1
      have habs : Int.natAbs (F x) ≤ N * N := by omega
      have hsq : Int.natAbs (F x) * Int.natAbs (F x) ≤ N ^ 4 := by
        have h4 : (N * N) * (N * N) = N ^ 4 := by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]
        rw [← h4]; exact Nat.mul_le_mul habs habs
      refine QRat.le_of_eqv_left (liftG_normSq F x) ?_
      change ((Int.natAbs (F x) * Int.natAbs (F x) : Nat) : Int) * 1 ≤ ((N ^ 4 : Nat) : Int) * 1
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hsq) (by omega)
    have hμ_g_le : ∀ x < N, (liftG μ x).normSq ≤ QRat.ofNat (N ^ (4 * m)) := fun x hx => by
      have hnn := hμ_nn x hx
      have hle := fpConvInt_le_sum hp1 n μ hμ_nn hx
      rw [hμ_sum] at hle
      have hT_le := setCardFp_le p n T
      have habs : Int.natAbs (μ x) ≤ N ^ (2 * m) := by
        have hpow : ((sizeT ^ (2 * m) : Nat) : Int) ≤ ((N ^ (2 * m) : Nat) : Int) := Int.ofNat_le.mpr (Nat.pow_le_pow_left hT_le (2 * m))
        omega
      have hsq : Int.natAbs (μ x) * Int.natAbs (μ x) ≤ N ^ (4 * m) := by
        have h4 : N ^ (2 * m) * N ^ (2 * m) = N ^ (4 * m) := by rw [← Nat.pow_add]; congr 1; omega
        rw [← h4]; exact Nat.mul_le_mul habs habs
      refine QRat.le_of_eqv_left (liftG_normSq μ x) ?_
      change ((Int.natAbs (μ x) * Int.natAbs (μ x) : Nat) : Int) * 1 ≤ ((N ^ (4 * m) : Nat) : Int) * 1
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hsq) (by omega)
    have hΦ_g_le : ∀ x < N, (liftG Φ x).normSq ≤ QRat.ofNat (N ^ (4 * m + 6)) := fun x _ => by
      have hnn : 0 ≤ Φ x := fpConvInt_nonneg p n μ F hμ_nn
        (fun y _ => fpConvInt_nonneg p n f negIndA hf_nn (fun _ _ => by dsimp only [negIndA]; unfold indInt; split <;> omega) (hp1 := hp1) y) (hp1 := hp1) x
      have hle : Φ x ≤ ((N ^ (2 * m + 3) : Nat) : Int) := by
        dsimp only [Φ, fpConvInt]
        have h1 := sumInt_le_sumInt (List.range N) (fun h => μ h * F (fpSub p n x h))
          (fun h => μ h * ((N * N : Nat) : Int))
          (fun h hm => by
            have hFh : F (fpSub p n x h) ≤ ((N * N : Nat) : Int) := by
              dsimp only [F, fpConvInt]
              have h2 := sumInt_le_sumInt (List.range N) (fun y => f y * negIndA (fpSub p n (fpSub p n x h) y)) (fun _ => (N : Int))
                (fun y hy => by
                  have hfy := hf_le y (List.mem_range.mp hy); have hfy0 := hf_nn y (List.mem_range.mp hy)
                  have hAN := setCardFp_le p n A
                  dsimp only [negIndA]; unfold indInt; cases A (fpNeg p n (fpSub p n (fpSub p n x h) y)) <;> simp <;> omega)
              rw [sumInt_const, List.length_range, ← Int.natCast_mul] at h2; exact h2
            exact Int.mul_le_mul_of_nonneg_left hFh (hμ_nn h (List.mem_range.mp hm)))
        rw [sumInt_mul_right, hμ_sum, ← Int.natCast_mul] at h1
        have hT_le := setCardFp_le p n T
        have hle2 : sizeT ^ (2 * m) * (N * N) ≤ N ^ (2 * m + 3) := by
          have h1' : sizeT ^ (2 * m) * (N * N) ≤ N ^ (2 * m) * (N * N) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hT_le (2 * m))
          have h2' : N ^ (2 * m) * (N * N) = N ^ (2 * m + 2) := by rw [← Nat.pow_two, ← Nat.pow_add]
          exact Nat.le_trans h1' (by rw [h2']; exact Nat.pow_le_pow_right hN_pos (by omega))
        exact Int.le_trans h1 (Int.ofNat_le.mpr hle2)
      have habs : Int.natAbs (Φ x) ≤ N ^ (2 * m + 3) := by omega
      have hsq : Int.natAbs (Φ x) * Int.natAbs (Φ x) ≤ N ^ (4 * m + 6) := by
        have h4 : N ^ (2 * m + 3) * N ^ (2 * m + 3) = N ^ (4 * m + 6) := by rw [← Nat.pow_add]; congr 1; omega
        rw [← h4]; exact Nat.mul_le_mul habs habs
      refine QRat.le_of_eqv_left (liftG_normSq Φ x) ?_
      change ((Int.natAbs (Φ x) * Int.natAbs (Φ x) : Nat) : Int) * 1 ≤ ((N ^ (4 * m + 6) : Nat) : Int) * 1
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hsq) (by omega)
    -- Step B1: Approximate `fpDft (liftG Φ) γ` by `Ideal(γ) := |T̂(γ)|^{2m} * f̂(γ) * Â(γ).conj` with error `≤ C_phi / E^2`!
    let Ideal (γ : Nat) : GaussRat :=
      ⟨qpow (fpDft Rt.ω p n (indG T) γ).normSq m, QRat.zero⟩ *
        (fpDft Rt.ω p n (liftG f) γ * (fpDft Rt.ω p n (indG A) γ).conj)
    have hΦ_dft_err : ∀ γ < N, QRat.ofNat (E * E) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ).normSq ≤ QRat.ofNat C_phi :=
      sanders_phi_dft_err_fp hp Rt A T f hf_g_N hF_g_le hμ_g_le
    -- Step B2: Fourier inversion at `0` and `v`!
    -- `N * (Φ 0 - Φ v) = ∑_γ (1 - χ_γ(v)^*) * Ideal(γ) + InvErr + DftErr`!
    let mainSum : GaussRat := gSum (List.range N) (fun γ => (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * Ideal γ)
    let inv0 := gSum (List.range N) (fun γ => fpDft Rt.ω p n (liftG Φ) γ * (fpChi Rt.ω p n γ 0).conj) - ⟨QRat.ofNat N, QRat.zero⟩ * liftG Φ 0
    let invV := gSum (List.range N) (fun γ => fpDft Rt.ω p n (liftG Φ) γ * (fpChi Rt.ω p n γ v).conj) - ⟨QRat.ofNat N, QRat.zero⟩ * liftG Φ v
    let dftDiff := gSum (List.range N) (fun γ => (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ))
    have hsplit_Phi : ⟨QRat.ofNat N, QRat.zero⟩ * (liftG Φ 0 - liftG Φ v) ≈g mainSum + (dftDiff + (invV - inv0)) := by
      have hchi0 : ∀ γ, (fpChi Rt.ω p n γ 0).conj = GaussRat.one := fun γ => by
        unfold fpChi; rw [fpDot_zero_right]; unfold χ; simp [GaussRat.pow]; rfl
      have hmain_plus : mainSum + dftDiff ≈g
          gSum (List.range N) (fun γ => fpDft Rt.ω p n (liftG Φ) γ * (fpChi Rt.ω p n γ 0).conj) -
          gSum (List.range N) (fun γ => fpDft Rt.ω p n (liftG Φ) γ * (fpChi Rt.ω p n γ v).conj) := by
        have s1 := GaussRat.eqv_symm (gSum_add (List.range N)
          (fun γ => (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * Ideal γ)
          (fun γ => (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ)))
        have s2 : gSum (List.range N) (fun γ =>
              (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * Ideal γ +
              (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ)) ≈g
            gSum (List.range N) (fun γ =>
              fpDft Rt.ω p n (liftG Φ) γ * (fpChi Rt.ω p n γ 0).conj -
              fpDft Rt.ω p n (liftG Φ) γ * (fpChi Rt.ω p n γ v).conj) :=
          gSum_eqv_congr (List.range N) fun γ _ => by
            have h1 := GaussRat.eqv_symm (GaussRat.mul_add_eqv (GaussRat.one - (fpChi Rt.ω p n γ v).conj) (Ideal γ) (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ))
            have h2 : Ideal γ + (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ) ≈g fpDft Rt.ω p n (liftG Φ) γ := by
              have hq : ∀ a b : QRat, a + (b - a) ≈q b := fun a b => by
                unfold QRat.eqv
                change (a.num * ((b.den * a.den : Nat) : Int) + (b.num * (a.den : Int) - a.num * (b.den : Int)) * (a.den : Int)) * (b.den : Int) =
                  b.num * ((a.den * (b.den * a.den) : Nat) : Int)
                simp only [Int.natCast_mul]; grind
              exact ⟨hq .., hq ..⟩
            have h3 := GaussRat.eqv_trans h1 (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) h2)
            have h4 := GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ (fpDft Rt.ω p n (liftG Φ) γ))
              (GaussRat.mul_sub_eqv (fpDft Rt.ω p n (liftG Φ) γ) GaussRat.one (fpChi Rt.ω p n γ v).conj)
            rw [hchi0 γ]; exact GaussRat.eqv_trans h3 h4
        exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 (gSum_sub (List.range N) _ _))
      -- Algebra: `(S0 - SV) + ((SV - N*Φv) - (S0 - N*Φ0)) = N * (Φ0 - Φv)`!
      let S0 := gSum (List.range N) (fun γ => fpDft Rt.ω p n (liftG Φ) γ * (fpChi Rt.ω p n γ 0).conj)
      let SV := gSum (List.range N) (fun γ => fpDft Rt.ω p n (liftG Φ) γ * (fpChi Rt.ω p n γ v).conj)
      let N0 := ⟨QRat.ofNat N, QRat.zero⟩ * liftG Φ 0
      let NV := ⟨QRat.ofNat N, QRat.zero⟩ * liftG Φ v
      have halg : (S0 - SV) + ((SV - NV) - (S0 - N0)) ≈g N0 - NV := by
        have hq : ∀ a b c d : QRat, (a - b) + ((b - d) - (a - c)) ≈q c - d := fun a b c d => by
          unfold QRat.eqv
          change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * (((b.den * d.den) * (a.den * c.den) : Nat) : Int) +
              ((b.num * (d.den : Int) - d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) -
               (a.num * (c.den : Int) - c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int)) * ((a.den * b.den : Nat) : Int)) * ((c.den * d.den : Nat) : Int) =
            (c.num * (d.den : Int) - d.num * (c.den : Int)) * (((a.den * b.den) * ((b.den * d.den) * (a.den * c.den)) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨hq .., hq ..⟩
      have hassoc : mainSum + (dftDiff + (invV - inv0)) ≈g (mainSum + dftDiff) + (invV - inv0) := by
        have hq : ∀ a b c : QRat, a + (b + c) ≈q (a + b) + c := fun a b c => by
          unfold QRat.eqv
          change (a.num * ((b.den * c.den : Nat) : Int) + (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) * (((a.den * b.den) * c.den : Nat) : Int) =
            ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) + c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨hq .., hq ..⟩
      exact GaussRat.eqv_trans (GaussRat.mul_sub_eqv _ _ _)
        (GaussRat.eqv_symm (GaussRat.eqv_trans hassoc (GaussRat.eqv_trans (GaussRat.eqv_add_congr hmain_plus (GaussRat.eqv_refl _)) halg)))
    -- Bound the error piece `errTot := dftDiff + (invV - inv0)` by `|errTot|^2 ≤ 1/64`!
    have herrTot : (dftDiff + (invV - inv0)).normSq ≤ QRat.mk 1 64 (by decide) := by
      have hinv0 := fpDft_inversion_approx hp Rt (liftG Φ) (qrat_ofNat_nonneg (N ^ (4 * m + 6))) hΦ_g_le hN_pos
      have hinvV := fpDft_inversion_approx hp Rt (liftG Φ) (qrat_ofNat_nonneg (N ^ (4 * m + 6))) hΦ_g_le hv
      have hinv_le : ∀ z : GaussRat, QRat.ofNat (E * E) * z.normSq ≤ QRat.ofNat (10 * p ^ (4 * n)) * QRat.ofNat (N ^ (4 * m + 6)) →
          QRat.ofNat (E * E) * z.normSq ≤ QRat.ofNat C_inv := by
        intro z hz; refine QRat.le_of_eqv_right hz ?_
        have hpe : 10 * p ^ (4 * n) * N ^ (4 * m + 6) = C_inv := by
          dsimp only [C_inv]; have h4n : p ^ (4 * n) = N ^ 4 := by dsimp only [N]; rw [← Nat.pow_mul, Nat.mul_comm n 4]
          rw [h4n, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
        unfold QRat.eqv QRat.ofNat
        change (((10 * p ^ (4 * n) : Nat) : Int) * ((N ^ (4 * m + 6) : Nat) : Int)) * 1 = ((C_inv : Nat) : Int) * ((1 * 1 : Nat) : Int)
        rw [← hpe]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hI0 := hinv_le inv0 hinv0
      have hIV := hinv_le invV hinvV
      -- Bound `E^2 * |dftDiff|^2 ≤ 4 * N^2 * C_phi`!
      have hdft_le : QRat.ofNat (E * E) * dftDiff.normSq ≤ QRat.ofNat (4 * N * N * C_phi) := by
        have hcs := normSq_gSum_le_rSum (List.range N) (fun γ => (GaussRat.one - (fpChi Rt.ω p n γ v).conj) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ))
        rw [List.length_range] at hcs
        have hmulE := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hcs
        have hpull : QRat.ofNat (E * E) * (QRat.ofNat N * rSum (List.range N) (fun γ => ((GaussRat.one - (fpChi Rt.ω p n γ v).conj) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ)).normSq)) ≈q
            QRat.ofNat N * rSum (List.range N) (fun γ => QRat.ofNat (E * E) * ((GaussRat.one - (fpChi Rt.ω p n γ v).conj) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ)).normSq) := by
          let S := rSum (List.range N) (fun γ => ((GaussRat.one - (fpChi Rt.ω p n γ v).conj) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ)).normSq)
          have hsw : QRat.ofNat (E * E) * (QRat.ofNat N * S) ≈q QRat.ofNat N * (QRat.ofNat (E * E) * S) := by
            unfold QRat.eqv QRat.ofNat
            change (((E * E : Nat) : Int) * ((N : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int) =
              ((N : Int) * (((E * E : Nat) : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          exact QRat.eqv_trans hsw (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (rSum_mul_left _ _ _)))
        have hpt : ∀ γ ∈ List.range N,
            QRat.ofNat (E * E) * ((GaussRat.one - (fpChi Rt.ω p n γ v).conj) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ)).normSq ≤ QRat.ofNat (4 * C_phi) := by
          intro γ hγ
          have h1c : (GaussRat.one - (fpChi Rt.ω p n γ v).conj).normSq ≤ QRat.ofNat 4 := by
            have h1 := gauss_normSq_sub_le GaussRat.one (fpChi Rt.ω p n γ v).conj
            have hcn : (fpChi Rt.ω p n γ v).conj.normSq ≈q QRat.one := by
              unfold GaussRat.conj GaussRat.normSq
              have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := fun q => by
                unfold QRat.eqv; change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int); grind
              exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)) (fpChi_normSq Rt.unit p n γ v)
            have h2 : QRat.ofNat 2 * (GaussRat.one.normSq + (fpChi Rt.ω p n γ v).conj.normSq) ≈q QRat.ofNat 4 :=
              QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (by decide : GaussRat.one.normSq ≈q QRat.one) hcn)) (by decide)
            exact QRat.le_of_eqv_right h1 h2
          have h1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) (normSq_mul (GaussRat.one - (fpChi Rt.ω p n γ v).conj) (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ))
          have hcomm : QRat.ofNat (E * E) * ((GaussRat.one - (fpChi Rt.ω p n γ v).conj).normSq * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ).normSq) ≈q
              (GaussRat.one - (fpChi Rt.ω p n γ v).conj).normSq * (QRat.ofNat (E * E) * (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ).normSq) := by
            let U := (GaussRat.one - (fpChi Rt.ω p n γ v).conj).normSq; let W := (fpDft Rt.ω p n (liftG Φ) γ - Ideal γ).normSq
            unfold QRat.eqv QRat.ofNat
            change (((E * E : Nat) : Int) * (U.num * W.num)) * ((U.den * (1 * W.den) : Nat) : Int) =
              (U.num * (((E * E : Nat) : Int) * W.num)) * ((1 * (U.den * W.den) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          have h2 := QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg (GaussRat.one - (fpChi Rt.ω p n γ v).conj)) (hΦ_dft_err γ (List.mem_range.mp hγ))
          have h3 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ (QRat.ofNat C_phi))
            (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg C_phi) h1c)
          refine QRat.le_of_eqv_left (QRat.eqv_trans h1 hcomm) (QRat.le_trans (QRat.le_trans h2 h3) ?_)
          unfold QRat.ofNat
          change ((C_phi : Int) * 4) * 1 ≤ ((4 * C_phi : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have hsum := rSum_le_of_le_const (List.range N) hpt; rw [List.length_range] at hsum
        refine QRat.le_trans (QRat.le_of_eqv_right hmulE hpull)
          (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hsum) ?_)
        unfold QRat.ofNat
        change ((N : Int) * ((N : Int) * ((4 * C_phi : Nat) : Int))) * 1 ≤ ((4 * N * N * C_phi : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      -- Combine: `|dftDiff + (invV - inv0)|^2 ≤ 2 |dftDiff|^2 + 4 |invV|^2 + 4 |inv0|^2`!
      have htri1 := gauss_normSq_add_le dftDiff (invV - inv0)
      have htri2 := gauss_normSq_sub_le invV inv0
      have htri_all := QRat.le_trans htri1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (QRat.add_le_add (QRat.le_refl _) htri2))
      have hE2_pos : QRat.zero < QRat.ofNat (E * E) := by
        unfold QRat.zero QRat.ofInt QRat.ofNat; change 0 * 1 < ((E * E : Nat) : Int) * 1
        have := Nat.mul_pos (by omega : 0 < E) (by omega : 0 < E); omega
      apply qrat_le_of_mul_pos_left hE2_pos
      have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) htri_all
      have hdist : QRat.ofNat (E * E) * (QRat.ofNat 2 * (dftDiff.normSq + QRat.ofNat 2 * (invV.normSq + inv0.normSq))) ≈q
          QRat.ofNat 2 * (QRat.ofNat (E * E) * dftDiff.normSq) +
          QRat.ofNat 4 * (QRat.ofNat (E * E) * invV.normSq + QRat.ofNat (E * E) * inv0.normSq) := by
        let x := dftDiff.normSq; let y := invV.normSq; let z := inv0.normSq; unfold QRat.eqv QRat.ofNat
        change (((E * E : Nat) : Int) * (2 * (x.num * ((1 * (y.den * z.den) : Nat) : Int) + (2 * (y.num * (z.den : Int) + z.num * (y.den : Int))) * (x.den : Int)))) *
            (((1 * (1 * x.den)) * (1 * ((1 * y.den) * (1 * z.den))) : Nat) : Int) =
          ((2 * (((E * E : Nat) : Int) * x.num)) * ((1 * ((1 * y.den) * (1 * z.den)) : Nat) : Int) +
            (4 * ((((E * E : Nat) : Int) * y.num) * ((1 * z.den : Nat) : Int) + (((E * E : Nat) : Int) * z.num) * ((1 * y.den : Nat) : Int))) * ((1 * (1 * x.den) : Nat) : Int)) *
            ((1 * (1 * (x.den * (1 * (y.den * z.den)))) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hbound := QRat.le_trans (QRat.le_of_eqv_right hmul hdist)
        (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) hdft_le)
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 4) (QRat.add_le_add hIV hI0)))
      refine QRat.le_trans hbound ?_
      -- Need `64 * (2 * (4 * N * N * C_phi) + 4 * (C_inv + C_inv)) ≤ E * E`!
      have hE_sq : 64 * (2 * (4 * N * N * C_phi) + 4 * (C_inv + C_inv)) ≤ E * E := by
        have h1 : 2 * (4 * N * N * C_phi) + 4 * (C_inv + C_inv) ≤ 8 * (N + 1) * (N + 1) * (C_phi + C_inv + N ^ 4 + 1) := by
          have hNN : N * N ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
          have h1le : 1 ≤ (N + 1) * (N + 1) := Nat.mul_pos (by omega) (by omega)
          have hA1 : 8 * N * N * C_phi ≤ 8 * (N + 1) * (N + 1) * C_phi := by
            calc 8 * N * N * C_phi = 8 * (N * N) * C_phi := by ac_rfl
              _ ≤ 8 * ((N + 1) * (N + 1)) * C_phi := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hNN)
              _ = 8 * (N + 1) * (N + 1) * C_phi := by ac_rfl
          have hA2 : 8 * C_inv ≤ 8 * (N + 1) * (N + 1) * C_inv := by
            calc 8 * C_inv = 8 * 1 * C_inv := by ac_rfl
              _ ≤ 8 * ((N + 1) * (N + 1)) * C_inv := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h1le)
              _ = 8 * (N + 1) * (N + 1) * C_inv := by ac_rfl
          have hA3 : 8 * (N + 1) * (N + 1) * C_phi + 8 * (N + 1) * (N + 1) * C_inv ≤
              8 * (N + 1) * (N + 1) * (C_phi + C_inv + N ^ 4 + 1) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
          have hrew1 : 2 * (4 * N * N * C_phi) = 8 * N * N * C_phi := by
            calc 2 * (4 * N * N * C_phi) = (2 * 4) * N * N * C_phi := by ac_rfl
              _ = 8 * N * N * C_phi := rfl
          have hrew2 : 4 * (C_inv + C_inv) = 8 * C_inv := by omega
          rw [hrew1, hrew2]; exact Nat.le_trans (Nat.add_le_add hA1 hA2) hA3
        have h2 : 64 * (8 * (N + 1) * (N + 1) * (C_phi + C_inv + N ^ 4 + 1)) ≤ E * E := by
          let K := C_phi + C_inv + N ^ 4 + 1
          have hK1 : 1 ≤ K := by dsimp only [K]; omega
          have hKK : K ≤ K * K := Nat.le_mul_of_pos_right K hK1
          calc 64 * (8 * (N + 1) * (N + 1) * K)
              = (64 * 8) * ((N + 1) * (N + 1)) * K := by ac_rfl
            _ = 512 * ((N + 1) * (N + 1)) * K := rfl
            _ ≤ 16384 * ((N + 1) * (N + 1)) * (K * K) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 512 ≤ 16384)) hKK
            _ = (128 * 128) * ((N + 1) * (N + 1)) * (K * K) := rfl
            _ = (128 * (N + 1) * K) * (128 * (N + 1) * K) := by ac_rfl
        exact Nat.le_trans (Nat.mul_le_mul_left 64 h1) h2
      unfold QRat.ofNat
      change ((2 * ((4 * N * N * C_phi : Nat) : Int)) * ((1 * (1 * 1) : Nat) : Int) +
          (4 * ((C_inv : Int) * 1 + (C_inv : Int) * 1)) * ((1 * 1 : Nat) : Int)) * ((1 * 64 : Nat) : Int) ≤
        (((E * E : Nat) : Int) * 1) * (((1 * 1) * (1 * (1 * 1)) : Nat) : Int)
      have := Int.ofNat_le.mpr hE_sq; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this ⊢; grind
    -- Step B3: Bound `|mainSum|^2` via `SpecT` cancellation + `gSum_cauchy_schwarz` + `fpDft_parseval_approx`!
    have h4NE : 4 * N ^ 4 ≤ E := by
      dsimp only [E]
      calc 4 * N ^ 4 ≤ 128 * 1 * (C_phi + C_inv + N ^ 4 + 1) := by omega
        _ ≤ 128 * (N + 1) * (C_phi + C_inv + N ^ 4 + 1) := Nat.mul_le_mul_right _ (by omega)
    have hmain_bound : QRat.ofNat 32 * mainSum.normSq ≤ QRat.ofNat ((N * (sizeT ^ (2 * m) * (sizeA * sizeA))) ^ 2) :=
      sanders_main_sum_bound_fp hp Rt A T hA Λ f hN_R (Nat.le_refl _) h4NE hf_g_le hΛ_span v hVv
    -- Step B4: Combine `hsplit_Phi`, `hmain_bound`, `herrTot` to get `(4 * |Φ 0 - Φ v|)^2 ≤ (sizeT^(2m) * sizeA^2)^2`!
    let M0 := sizeT ^ (2 * m) * (sizeA * sizeA)
    have hM0_pos : 1 ≤ M0 := Nat.mul_pos (Nat.pow_pos hT_pos) (Nat.mul_pos hA hA)
    have hsq_bound : QRat.ofNat (16 * (N * Int.natAbs (Φ 0 - Φ v)) ^ 2) ≤ QRat.ofNat ((N * M0) ^ 2) := by
      have hLHS_ns : (⟨QRat.ofNat N, QRat.zero⟩ * (liftG Φ 0 - liftG Φ v)).normSq ≈q
          QRat.ofNat ((N * Int.natAbs (Φ 0 - Φ v)) ^ 2) := by
        have hsub : liftG Φ 0 - liftG Φ v ≈g liftG (fun _ => Φ 0 - Φ v) 0 := by
          unfold liftG; constructor
          · unfold QRat.eqv QRat.ofInt; change (Φ 0 * 1 - Φ v * 1) * 1 = (Φ 0 - Φ v) * ((1 * 1 : Nat) : Int); grind
          · change QRat.zero - QRat.zero ≈q QRat.zero; decide
        have hN_ns : (⟨QRat.ofNat N, QRat.zero⟩ : GaussRat).normSq ≈q QRat.ofNat (N * N) := by
          unfold GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
          change ((N : Int) * (N : Int) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
            ((N * N : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        refine QRat.eqv_trans (normSq_mul _ _) (QRat.eqv_trans (QRat.eqv_mul_congr hN_ns (QRat.eqv_trans (GaussRat.normSq_eqv_congr hsub) (liftG_normSq _ 0))) ?_)
        have hpe : (N * N) * (Int.natAbs (Φ 0 - Φ v) * Int.natAbs (Φ 0 - Φ v)) = (N * Int.natAbs (Φ 0 - Φ v)) ^ 2 := by
          rw [Nat.mul_pow, Nat.pow_two, Nat.pow_two]
        unfold QRat.eqv QRat.ofNat
        change (((N * N : Nat) : Int) * ((Int.natAbs (Φ 0 - Φ v) * Int.natAbs (Φ 0 - Φ v) : Nat) : Int)) * 1 =
          (((N * Int.natAbs (Φ 0 - Φ v)) ^ 2 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        rw [← hpe]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit_Phi) (gauss_normSq_add_le mainSum (dftDiff + (invV - inv0)))
      have h16 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 16) (QRat.le_of_eqv_left (QRat.eqv_symm hLHS_ns) htri)
      have hdist : QRat.ofNat 16 * (QRat.ofNat 2 * (mainSum.normSq + (dftDiff + (invV - inv0)).normSq)) ≈q
          QRat.ofNat 32 * mainSum.normSq + QRat.ofNat 32 * (dftDiff + (invV - inv0)).normSq := by
        let x := mainSum.normSq; let y := (dftDiff + (invV - inv0)).normSq; unfold QRat.eqv QRat.ofNat
        change (16 * (2 * (x.num * (y.den : Int) + y.num * (x.den : Int)))) * (((1 * x.den) * (1 * y.den) : Nat) : Int) =
          ((32 * x.num) * ((1 * y.den : Nat) : Int) + (32 * y.num) * ((1 * x.den : Nat) : Int)) * ((1 * (1 * (x.den * y.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      -- `32 * |mainSum|^2 ≤ (N * M0)^2`? Wait: we need `32 * |mainSum|^2 + 32 * (1/64) ≤ (N * M0)^2`!
      -- Notice `hmain_bound` ALREADY gives `32 * |mainSum|^2 ≤ (N * M0)^2`, wait: with `+ 1/2` that gives `≤ (N * M0)^2 + 1/2`!
      -- Since LHS `16 * (N * |Φ 0 - Φ v|)^2` and RHS `(N * M0)^2` are BOTH INTEGERS, `LHS ≤ RHS + 1/2 ⟹ LHS ≤ RHS`!!
      have hcomb := QRat.le_trans (QRat.le_of_eqv_right h16 hdist)
        (QRat.add_le_add hmain_bound (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 32) herrTot))
      unfold QRat.ofNat at hcomb ⊢
      change (16 * (((N * Int.natAbs (Φ 0 - Φ v)) ^ 2 : Nat) : Int)) * (((1 * (1 * 64)) : Nat) : Int) ≤
        ((((N * M0) ^ 2 : Nat) : Int) * ((1 * 64 : Nat) : Int) + (32 * 1) * 1) * ((1 * 1 : Nat) : Int) at hcomb
      change ((16 * (N * Int.natAbs (Φ 0 - Φ v)) ^ 2 : Nat) : Int) * 1 ≤ (((N * M0) ^ 2 : Nat) : Int) * 1
      simp only [Int.natCast_mul, Int.natCast_one] at hcomb ⊢; omega
    have hnat_sq : (N * (4 * Int.natAbs (Φ 0 - Φ v))) ^ 2 ≤ (N * M0) ^ 2 := by
      have h1 : 16 * (N * Int.natAbs (Φ 0 - Φ v)) ^ 2 ≤ (N * M0) ^ 2 := by
        change ((16 * (N * Int.natAbs (Φ 0 - Φ v)) ^ 2 : Nat) : Int) * 1 ≤ (((N * M0) ^ 2 : Nat) : Int) * 1 at hsq_bound
        omega
      have h2 : (N * (4 * Int.natAbs (Φ 0 - Φ v))) ^ 2 = 16 * (N * Int.natAbs (Φ 0 - Φ v)) ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; have : (4 : Nat) ^ 2 = 16 := rfl; rw [this]; ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left (nat_le_of_pow_le_pow (by omega : 1 ≤ 2) hnat_sq) hN_pos
  -- Final 3-part triangle inequality: `4 * |T|^{2m} * F(v) ≥ |T|^{2m} * |A|^2 > 0 ⟹ F(v) > 0 ⟹ v ∈ 2A - 2A`!
  have hA0 := hpartA 0 hN_pos; rw [hF_zero] at hA0
  have hAv := hpartA v hv
  have hM_pos : (0 : Int) < ((sizeT ^ (2 * m) * (sizeA * sizeA) : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.mul_pos (Nat.pow_pos hT_pos) (Nat.mul_pos hA hA))
  have hΦ0 : 3 * ((sizeT ^ (2 * m) * (sizeA * sizeA) : Nat) : Int) ≤ 4 * Φ 0 := by
    have h1 : Int.natAbs (4 * (Φ 0 - ((sizeT ^ (2 * m) : Nat) : Int) * ((sizeA * sizeA : Nat) : Int))) ≤ sizeT ^ (2 * m) * (sizeA * sizeA) := by
      rw [Int.natAbs_mul]; exact hA0
    rw [← Int.natCast_mul] at h1; omega
  have hΦv : 2 * ((sizeT ^ (2 * m) * (sizeA * sizeA) : Nat) : Int) ≤ 4 * Φ v := by
    have h1 : Int.natAbs (4 * (Φ 0 - Φ v)) ≤ sizeT ^ (2 * m) * (sizeA * sizeA) := by rw [Int.natAbs_mul]; exact hpartB
    omega
  have hFv_mul : ((sizeT ^ (2 * m) * (sizeA * sizeA) : Nat) : Int) ≤ 4 * (((sizeT ^ (2 * m) : Nat) : Int) * F v) := by
    have h1 : Int.natAbs (4 * (Φ v - ((sizeT ^ (2 * m) : Nat) : Int) * F v)) ≤ sizeT ^ (2 * m) * (sizeA * sizeA) := by
      rw [Int.natAbs_mul]; exact hAv
    omega
  have hFv_pos : 0 < F v := by
    by_cases hle : F v ≤ 0
    · have : 4 * (((sizeT ^ (2 * m) : Nat) : Int) * F v) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hle)
      omega
    · omega
  exact hF_pos_in2A2A v hv hFv_pos

end Wave8Apex.AllPrimeSandersBogolyubov
