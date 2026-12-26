import Wave8Apex.FpVectorSpace

/-!
# All-Prime Khintchine–Rudin & Chang (2002) Spectral Structure Theorem over `𝔽_p^n`

Zero-Mathlib, zero-`Real`, zero-`Complex`, zero-square-root proofs over exact `ℚ[i]`:
1. Pure-`Int` and exact-`QRat` all-`r` Rademacher Khintchine inequalities.
2. Complex `L^{2r}` Jensen inequality and Lagrange Cauchy–Schwarz in `ℚ[i]`.
3. All-Prime `p ≥ 2` Khintchine–Rudin moment inequality on `𝔽_p`-linearly independent character sets
   (`khintchine_rudin_fp_all_r`) via `fpIndep_fiber_and_transfer` and coordinate-swap symmetrization.
4. All-Prime `p ≥ 2` Chang (2002) Spectral Structure Theorem (`chang_spectral_theorem_fp`):
   `|Λ| ≤ 384 * L^2 * logInvDensityFp p n |A|` for EVERY prime `p ≥ 2`, `E ≥ |Λ| + 1`.

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

namespace Wave8Apex.AllPrimeKhintchineChang

open Wave8Apex
open Wave8Apex.RationalFourier
open Wave8Apex.RationalDFT
open Wave8Apex.FpVectorSpace

/-! ### Section 1: Pure-`Nat`/`Int` Combinatorics, Power Mean, & `logInvDensityFp` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos k) ih

theorem two_pow_mul_fact_le_fact_two_mul (n : Nat) : 2 ^ n * fact n ≤ fact (2 * n) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, fact, fact, fact, Nat.pow_succ]
    have h2 : 2 ^ k * 2 * ((k + 1) * fact k) = (2 * (k + 1)) * (2 ^ k * fact k) := by
      simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
    rw [h2]
    have h3 : 2 * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by
      have hpos : 1 ≤ 2 * k + 1 := by omega
      calc 2 * (k + 1) = (2 * k + 2) * 1 := by omega
        _ ≤ (2 * k + 2) * (2 * k + 1) := Nat.mul_le_mul_left _ hpos
    have h4 : (2 * k + 1 + 1) * ((2 * k + 1) * fact (2 * k)) = ((2 * k + 2) * (2 * k + 1)) * fact (2 * k) := by
      rw [← Nat.mul_assoc]
    rw [h4]
    exact Nat.mul_le_mul h3 ih

theorem fact_two_mul_le_pow (r : Nat) : fact (2 * r) ≤ (2 * r) ^ r * (2 ^ r * fact r) := by
  induction r with
  | zero => decide
  | succ k ih =>
    have h1 : fact (2 * (k + 1)) = (2 * k + 2) * ((2 * k + 1) * fact (2 * k)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, fact, fact]
    rw [h1]
    have hstep : (2 * k + 2) * ((2 * k + 1) * fact (2 * k)) ≤
        (2 * (k + 1)) * (2 * (k + 1) * ((2 * k) ^ k * (2 ^ k * fact k))) := by
      have hle : 2 * k + 1 ≤ 2 * (k + 1) := by omega
      have hle2 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [hle2]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hle ih)
    have hpow : (2 * k) ^ k ≤ (2 * (k + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    refine Nat.le_trans hstep ?_
    have hrhs : (2 * (k + 1)) ^ (k + 1) * (2 ^ (k + 1) * fact (k + 1)) =
        (2 * (k + 1)) * (2 * (k + 1) * ((2 * (k + 1)) ^ k * (2 ^ k * fact k))) := by
      rw [Nat.pow_succ, Nat.pow_succ, fact]; grind
    rw [hrhs]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow))

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' => unfold choose; rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold choose; rw [ih, choose_eq_zero_of_lt (by omega : n < n + 1)]

theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; decide
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k' =>
      by_cases hkn : k' = n
      · subst hkn; rw [choose_self, Nat.sub_self, fact, Nat.mul_one, Nat.one_mul]
      · have hle1 : k' ≤ n := by omega
        have hle2 : k' + 1 ≤ n := by omega
        have hsub1 : n + 1 - (k' + 1) = n - k' := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [hsub1, choose, Nat.add_mul]
        have t1 : choose n k' * (fact (k' + 1) * fact (n - k')) = (k' + 1) * fact n := by
          have hf1 : fact (k' + 1) = (k' + 1) * fact k' := rfl
          rw [hf1]
          calc choose n k' * ((k' + 1) * fact k' * fact (n - k'))
              = (k' + 1) * (choose n k' * (fact k' * fact (n - k'))) := by simp [Nat.mul_left_comm, Nat.mul_assoc]
            _ = (k' + 1) * fact n := by rw [ih k' hle1]
        have t2 : choose n (k' + 1) * (fact (k' + 1) * fact (n - k')) = (n - k') * fact n := by
          have hf2 : fact (n - (k' + 1) + 1) = (n - (k' + 1) + 1) * fact (n - (k' + 1)) := rfl
          rw [hsub2, hf2]
          calc choose n (k' + 1) * (fact (k' + 1) * ((n - (k' + 1) + 1) * fact (n - (k' + 1))))
              = (n - (k' + 1) + 1) * (choose n (k' + 1) * (fact (k' + 1) * fact (n - (k' + 1)))) := by
                  simp [Nat.mul_left_comm]
            _ = (n - (k' + 1) + 1) * fact n := by rw [ih (k' + 1) hle2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : k' + 1 + (n - k') = n + 1 := by omega
        rw [hsum, fact]

theorem khintchine_coeff_ineq (r k : Nat) (hkr : k ≤ r) :
    2 ^ r * fact r * choose (2 * r) (2 * k) * fact (2 * k) ≤
    2 ^ k * fact k * fact (2 * r) * choose r k := by
  let a := r - k
  have ha : 2 ^ a * fact a ≤ fact (2 * a) := two_pow_mul_fact_le_fact_two_mul a
  have h2a : 2 * r - 2 * k = 2 * a := by omega
  have h1 : choose (2 * r) (2 * k) * (fact (2 * k) * fact (2 * a)) = fact (2 * r) := by
    rw [← h2a]; exact choose_mul_fact (2 * r) (2 * k) (by omega)
  have h2 : choose r k * (fact k * fact a) = fact r := choose_mul_fact r k hkr
  have hpow : 2 ^ r = 2 ^ k * 2 ^ a := by rw [← Nat.pow_add]; congr 1; omega
  have hmul : (2 ^ r * fact r * choose (2 * r) (2 * k) * fact (2 * k)) * fact a ≤
      (2 ^ k * fact k * fact (2 * r) * choose r k) * fact a := by
    calc (2 ^ r * fact r * choose (2 * r) (2 * k) * fact (2 * k)) * fact a
        = 2 ^ k * fact r * choose (2 * r) (2 * k) * fact (2 * k) * (2 ^ a * fact a) := by
            rw [hpow]; simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
      _ ≤ 2 ^ k * fact r * choose (2 * r) (2 * k) * fact (2 * k) * fact (2 * a) :=
            Nat.mul_le_mul_left _ ha
      _ = 2 ^ k * fact r * (choose (2 * r) (2 * k) * (fact (2 * k) * fact (2 * a))) := by
            simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
      _ = 2 ^ k * fact r * fact (2 * r) := by rw [h1]
      _ = 2 ^ k * (choose r k * (fact k * fact a)) * fact (2 * r) := by rw [← h2]
      _ = (2 ^ k * fact k * fact (2 * r) * choose r k) * fact a := by
            simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul (fact_pos a)

/-- Pure `Nat` list sum. -/
def sumNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: t, f => f a + sumNat t f

/-- Pure `Int` list sum. -/
def sumInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: t, f => f a + sumInt t f

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl
theorem sumNat_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    sumNat (a :: t) f = f a + sumNat t f := rfl

theorem sumNat_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumNat (l1 ++ l2) f = sumNat l1 f + sumNat l2 f := by
  induction l1 with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x = g x) :
    sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumNat_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumNat_le_sumNat {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumNat_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumNat_const {α : Type} (l : List α) (c : Nat) : sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons _ t ih => simp [sumNat, ih, Nat.succ_mul, Nat.add_comm]

theorem sumNat_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumNat l (fun x => c * f x) = c * sumNat l f := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    sumNat l (fun x => f x * c) = sumNat l f * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih, Nat.add_mul]

theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih]; omega

theorem sumNat_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Nat) :
    sumNat l1 (fun a => sumNat l2 (fun b => F a b)) =
    sumNat l2 (fun b => sumNat l1 (fun a => F a b)) := by
  induction l1 with
  | nil =>
    simp only [sumNat_nil]
    induction l2 with | nil => rfl | cons _ t ih => rw [sumNat_cons, Nat.zero_add, ← ih]
  | cons a t ih => simp only [sumNat_cons, ih, sumNat_add]

theorem sumNat_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumNat (l.map g) f = sumNat l (fun x => f (g x)) := by
  induction l with | nil => rfl | cons a t ih => simp [sumNat, ih]

theorem sumNat_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Nat) :
    sumNat l1 f = sumNat l2 f := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [sumNat, ih]
  | swap a b t => simp [sumNat]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem sumNat_filter_le {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumNat (l.filter p) f ≤ sumNat l f := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.filter_cons, sumNat_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, sumNat_cons]; omega

theorem sumNat_filter_add_not {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumNat (l.filter p) f + sumNat (l.filter (fun x => !p x)) f = sumNat l f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a <;> simp [List.filter, hp, sumNat] <;> omega

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl
theorem sumInt_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    sumInt (a :: t) f = f a + sumInt t f := rfl

theorem sumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumInt (l1 ++ l2) f = sumInt l1 f + sumInt l2 f := by
  induction l1 with
  | nil => simp [sumInt]
  | cons a t ih => simp [sumInt, ih, Int.add_assoc]

theorem sumInt_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumInt_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumInt_le_sumInt {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumInt_cons]
    exact Int.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumInt_nonneg {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumInt l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumInt_cons]
    exact Int.add_nonneg (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumInt_const {α : Type} (l : List α) (c : Int) : sumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons _ t ih => simp [sumInt, ih, Int.add_mul, Int.add_comm]

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp [sumInt, ih]; omega

theorem sumInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x - g x) = sumInt l f - sumInt l g := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp [sumInt, ih]; omega

theorem sumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumInt l (fun x => f x * c) = sumInt l f * c := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp [sumInt, ih, Int.add_mul]

theorem sumInt_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Int) :
    sumInt l1 (fun a => sumInt l2 (fun b => F a b)) =
    sumInt l2 (fun b => sumInt l1 (fun a => F a b)) := by
  induction l1 with
  | nil =>
    simp only [sumInt_nil]
    induction l2 with | nil => rfl | cons _ t ih => rw [sumInt_cons, Int.zero_add, ← ih]
  | cons a t ih => simp only [sumInt_cons, ih, sumInt_add]

theorem sumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumInt (l.map g) f = sumInt l (fun x => f (g x)) := by
  induction l with | nil => rfl | cons a t ih => simp [sumInt, ih]

theorem sumInt_perm {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Int) :
    sumInt l1 f = sumInt l2 f := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [sumInt, ih]
  | swap a b t => simp [sumInt]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem sumInt_ofNat {α : Type} (l : List α) (f : α → Nat) :
    sumInt l (fun x => (f x : Int)) = (sumNat l f : Int) := by
  induction l with | nil => rfl | cons a t ih => simp [sumInt, sumNat, ih]

theorem abs_sumInt_le {α : Type} (l : List α) (f : α → Int) :
    Int.natAbs (sumInt l f) ≤ sumNat l (fun x => Int.natAbs (f x)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumInt_cons, sumNat_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

theorem int_even_pow_eq_natAbs (z : Int) (r : Nat) :
    z ^ (2 * r) = ((Int.natAbs z ^ (2 * r) : Nat) : Int) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Int.pow_succ, Int.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    have hsq : z * z = ((Int.natAbs z * Int.natAbs z : Nat) : Int) := by
      cases z with
      | ofNat m => simp
      | negSucc m => simp [Int.negSucc_eq]; grind
    simp only [Int.natCast_mul]
    calc ((Int.natAbs z ^ (2 * k) : Nat) : Int) * z * z
        = ((Int.natAbs z ^ (2 * k) : Nat) : Int) * (z * z) := Int.mul_assoc ..
      _ = ((Int.natAbs z ^ (2 * k) : Nat) : Int) * ((Int.natAbs z : Int) * (Int.natAbs z : Int)) := by
          rw [hsq]; simp [Int.natCast_mul]
      _ = _ := by rw [Int.mul_assoc]

theorem int_even_pow_nonneg (z : Int) (r : Nat) : 0 ≤ z ^ (2 * r) := by
  rw [int_even_pow_eq_natAbs]; exact Int.natCast_nonneg _

theorem sumInt_even_pow_eq_ofNat {α : Type} (l : List α) (f : α → Int) (r : Nat) :
    sumInt l (fun x => f x ^ (2 * r)) = ((sumNat l (fun x => Int.natAbs (f x) ^ (2 * r)) : Nat) : Int) := by
  rw [← sumInt_ofNat]
  exact sumInt_congr l _ _ (fun x _ => int_even_pow_eq_natAbs (f x) r)

theorem nat_le_of_pow_le_pow {a b m : Nat} (hm : 1 ≤ m) (h : a ^ m ≤ b ^ m) : a ≤ b := by
  apply Classical.byContradiction; intro hgt
  have hlt : b < a := by omega
  have hpow : b ^ m < a ^ m := by
    have hgen : ∀ k, 1 ≤ k → b ^ k < a ^ k := by
      intro k; induction k with
      | zero => intro h0; omega
      | succ s ihs =>
        intro _; cases s with
        | zero => simpa using hlt
        | succ t =>
          rw [Nat.pow_succ, Nat.pow_succ]
          have h1 := ihs (by omega)
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt h1))
            (Nat.mul_lt_mul_of_pos_left hlt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1))
    exact hgen m hm
  omega

/-- Pure-`Nat` weighted power-mean / Jensen inequality:
    `(∑_{x ∈ l} f x)^m ≤ l.length^(m - 1) * ∑_{x ∈ l} (f x)^m` for all `m ≥ 1`! -/
theorem pow_sumNat_le_length_mul_sumNat_pow {α : Type} (l : List α) (f : α → Nat) :
    ∀ m : Nat, 1 ≤ m → (sumNat l f) ^ m ≤ l.length ^ (m - 1) * sumNat l (fun x => f x ^ m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ s ihs =>
    cases s with
    | zero => simp
    | succ t =>
      -- Need (∑ f) * (∑ f^(t+1)) ≤ |l| * (∑ f^(t+2))!
      have hcheb_list : sumNat l f * sumNat l (fun x => f x ^ (t + 1)) ≤
          l.length * sumNat l (fun x => f x ^ (t + 2)) := by
        -- Compare 2 * LHS vs 2 * RHS using pairwise sumNat_swap:
        -- 2 * (|l| * ∑ f^(t+2) - (∑ f) * (∑ f^(t+1))) = ∑_{x, y} (f x - f y) * (f x^(t+1) - f y^(t+1)) ≥ 0!
        have hpair : ∀ x y : Nat, x * y ^ (t + 1) + y * x ^ (t + 1) ≤ x ^ (t + 2) + y ^ (t + 2) := by
          intro x y
          by_cases hle : x ≤ y
          · have hp : x ^ (t + 1) ≤ y ^ (t + 1) := Nat.pow_le_pow_left hle (t + 1)
            have h1 := Nat.mul_le_mul_left (y - x) hp
            rw [Nat.sub_mul, Nat.sub_mul] at h1
            have hx1 : x * x ^ (t + 1) ≤ y * x ^ (t + 1) := Nat.mul_le_mul_right _ hle
            have hy1 : x * y ^ (t + 1) ≤ y * y ^ (t + 1) := Nat.mul_le_mul_right _ hle
            have hx2 : x ^ (t + 2) = x * x ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have hy2 : y ^ (t + 2) = y * y ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          · have hle' : y ≤ x := by omega
            have hp : y ^ (t + 1) ≤ x ^ (t + 1) := Nat.pow_le_pow_left hle' (t + 1)
            have h1 := Nat.mul_le_mul_left (x - y) hp
            rw [Nat.sub_mul, Nat.sub_mul] at h1
            have hx1 : y * x ^ (t + 1) ≤ x * x ^ (t + 1) := Nat.mul_le_mul_right _ hle'
            have hy1 : y * y ^ (t + 1) ≤ x * y ^ (t + 1) := Nat.mul_le_mul_right _ hle'
            have hx2 : x ^ (t + 2) = x * x ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have hy2 : y ^ (t + 2) = y * y ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
        have hsum := sumNat_le_sumNat l (fun x => sumNat l (fun y => f x * f y ^ (t + 1) + f y * f x ^ (t + 1)))
          (fun x => sumNat l (fun y => f x ^ (t + 2) + f y ^ (t + 2)))
          (fun x _ => sumNat_le_sumNat l _ _ (fun y _ => hpair (f x) (f y)))
        have hL : sumNat l (fun x => sumNat l (fun y => f x * f y ^ (t + 1) + f y * f x ^ (t + 1))) =
            2 * (sumNat l f * sumNat l (fun x => f x ^ (t + 1))) := by
          have s1 : sumNat l (fun x => sumNat l (fun y => f x * f y ^ (t + 1) + f y * f x ^ (t + 1))) =
              sumNat l (fun x => sumNat l (fun y => f x * f y ^ (t + 1))) +
              sumNat l (fun x => sumNat l (fun y => f y * f x ^ (t + 1))) := by
            rw [← sumNat_add]; apply sumNat_congr; intro x _; exact sumNat_add ..
          have s2 : sumNat l (fun x => sumNat l (fun y => f x * f y ^ (t + 1))) =
              sumNat l f * sumNat l (fun y => f y ^ (t + 1)) := by
            have := sumNat_congr l (fun x => sumNat l (fun y => f x * f y ^ (t + 1)))
              (fun x => f x * sumNat l (fun y => f y ^ (t + 1))) (fun x _ => sumNat_mul_left l (f x) _)
            rw [this, sumNat_mul_right]
          have s3 : sumNat l (fun x => sumNat l (fun y => f y * f x ^ (t + 1))) =
              sumNat l f * sumNat l (fun y => f y ^ (t + 1)) := by
            rw [sumNat_swap]; exact s2
          rw [s1, s2, s3]; omega
        have hR : sumNat l (fun x => sumNat l (fun y => f x ^ (t + 2) + f y ^ (t + 2))) =
            2 * (l.length * sumNat l (fun x => f x ^ (t + 2))) := by
          have s1 : sumNat l (fun x => sumNat l (fun y => f x ^ (t + 2) + f y ^ (t + 2))) =
              sumNat l (fun x => sumNat l (fun _ => f x ^ (t + 2))) +
              sumNat l (fun _ => sumNat l (fun y => f y ^ (t + 2))) := by
            rw [← sumNat_add]; apply sumNat_congr; intro x _; exact sumNat_add ..
          rw [s1]
          have s2 : sumNat l (fun x => sumNat l (fun _ => f x ^ (t + 2))) =
              l.length * sumNat l (fun x => f x ^ (t + 2)) := by
            have := sumNat_congr l (fun x => sumNat l (fun _ => f x ^ (t + 2)))
              (fun x => l.length * f x ^ (t + 2)) (fun x _ => sumNat_const l _)
            rw [this, sumNat_mul_left]
          rw [s2, sumNat_const]; omega
        rw [hL, hR] at hsum; omega
      calc (sumNat l f) ^ (t + 2) = sumNat l f * (sumNat l f) ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ sumNat l f * (l.length ^ t * sumNat l (fun x => f x ^ (t + 1))) :=
            Nat.mul_le_mul_left _ (ihs (by omega))
        _ = l.length ^ t * (sumNat l f * sumNat l (fun x => f x ^ (t + 1))) := by ac_rfl
        _ ≤ l.length ^ t * (l.length * sumNat l (fun x => f x ^ (t + 2))) :=
            Nat.mul_le_mul_left _ hcheb_list
        _ = l.length ^ (t + 1) * sumNat l (fun x => f x ^ (t + 2)) := by
            rw [Nat.pow_succ, Nat.mul_assoc]

/-- Ceiling base-2 logarithm `⌈log_2(m)⌉` via structural recursion. -/
def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if m ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((m + 1) / 2)

def ceilLog2 (m : Nat) : Nat := ceilLog2Aux m m

theorem le_two_pow_ceilLog2Aux : ∀ fuel m, m ≤ fuel → m ≤ 2 ^ ceilLog2Aux fuel m := by
  intro fuel; induction fuel with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0; decide
  | succ f ihf =>
    intro m hm
    unfold ceilLog2Aux
    by_cases h1 : m ≤ 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      have hrec := ihf ((m + 1) / 2) (by omega)
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]; omega

theorem le_two_pow_ceilLog2 (m : Nat) : m ≤ 2 ^ ceilLog2 m :=
  le_two_pow_ceilLog2Aux m m (Nat.le_refl m)

theorem ceilLog2Aux_le_of_le_pow : ∀ fuel m k, m ≤ 2 ^ k → ceilLog2Aux fuel m ≤ k := by
  intro fuel; induction fuel with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ f ihf =>
    intro m k hmk
    unfold ceilLog2Aux
    by_cases h1 : m ≤ 1
    · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
    · simp only [h1, ↓reduceIte]
      cases k with
      | zero => simp at hmk; omega
      | succ k' =>
        rw [Nat.pow_succ] at hmk
        have hrec := ihf ((m + 1) / 2) k' (by omega)
        omega

theorem ceilLog2_le_of_le_pow {m k : Nat} (h : m ≤ 2 ^ k) : ceilLog2 m ≤ k :=
  ceilLog2Aux_le_of_le_pow m m k h

/-- Exact discrete inverse-density log on `𝔽_p^n`: `R = ⌈log_2(p^n / s)⌉ + 1 ≥ 1`. -/
def logInvDensityFp (p n s : Nat) : Nat :=
  ceilLog2 ((p ^ n + s - 1) / s) + 1

theorem logInvDensityFp_pos (p n s : Nat) : 1 ≤ logInvDensityFp p n s := by
  unfold logInvDensityFp; omega

theorem pow_le_two_pow_logInvDensityFp_mul (p n s : Nat) (hs : 0 < s) :
    p ^ n ≤ 2 ^ logInvDensityFp p n s * s := by
  unfold logInvDensityFp
  have h1 := le_two_pow_ceilLog2 ((p ^ n + s - 1) / s)
  have h2 : p ^ n ≤ ((p ^ n + s - 1) / s) * s := by
    have hdiv := Nat.div_add_mod (p ^ n + s - 1) s
    have hmod := Nat.mod_lt (p ^ n + s - 1) hs
    rw [Nat.mul_comm] at hdiv; omega
  have h3 : ((p ^ n + s - 1) / s) * s ≤ 2 ^ ceilLog2 ((p ^ n + s - 1) / s) * s :=
    Nat.mul_le_mul_right s h1
  have h4 : 2 ^ ceilLog2 ((p ^ n + s - 1) / s) ≤ 2 ^ (ceilLog2 ((p ^ n + s - 1) / s) + 1) := by
    rw [Nat.pow_succ]; omega
  exact Nat.le_trans h2 (Nat.le_trans h3 (Nat.mul_le_mul_right s h4))

/-- Cardinality of a boolean subset `A` of `𝔽_p^n`. -/
def setCardFp (p n : Nat) (A : Nat → Bool) : Nat :=
  ((List.range (p ^ n)).filter A).length

theorem setCardFp_le (p n : Nat) (A : Nat → Bool) : setCardFp p n A ≤ p ^ n := by
  unfold setCardFp
  have h := List.length_filter_le A (List.range (p ^ n))
  rwa [List.length_range] at h

theorem setCardFp_eq_sumNat (p n : Nat) (A : Nat → Bool) :
    setCardFp p n A = sumNat (List.range (p ^ n)) (fun x => if A x then 1 else 0) := by
  unfold setCardFp
  generalize List.range (p ^ n) = l
  induction l with
  | nil => rfl
  | cons a t ih => cases ha : A a <;> simp [List.filter, ha, sumNat, ih] <;> omega

/-! ### Section 2: Exact Pure-`Int` & `QRat` All-`r` Rademacher Khintchine -/

theorem int_binomial (a b : Int) (m : Nat) :
    (a + b) ^ m = sumInt (List.range (m + 1)) (fun k => ((choose m k : Nat) : Int) * a ^ k * b ^ (m - k)) := by
  induction m with
  | zero => simp [List.range_succ, sumInt, choose]
  | succ m ih =>
    rw [Int.pow_succ, ih, Int.mul_add]
    have hA : sumInt (List.range (m + 1)) (fun k => ((choose m k : Nat) : Int) * a ^ k * b ^ (m - k)) * a =
        sumInt (List.range (m + 1)) (fun k => ((choose m k : Nat) : Int) * a ^ (k + 1) * b ^ (m - k)) := by
      rw [← sumInt_mul_right]; apply sumInt_congr; intro k _
      rw [Int.pow_succ a k]; simp [Int.mul_left_comm, Int.mul_comm, Int.mul_assoc]
    have hB : sumInt (List.range (m + 1)) (fun k => ((choose m k : Nat) : Int) * a ^ k * b ^ (m - k)) * b =
        sumInt (List.range (m + 1)) (fun k => ((choose m k : Nat) : Int) * a ^ k * b ^ (m + 1 - k)) := by
      rw [← sumInt_mul_right]; apply sumInt_congr; intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, Int.pow_succ b (m - k)]; simp [Int.mul_left_comm, Int.mul_comm, Int.mul_assoc]
    rw [hA, hB]
    have hsplitRHS : sumInt (List.range (m + 2)) (fun k => ((choose (m + 1) k : Nat) : Int) * a ^ k * b ^ (m + 1 - k)) =
        b ^ (m + 1) +
        sumInt (List.range m) (fun k => ((choose (m + 1) (k + 1) : Nat) : Int) * a ^ (k + 1) * b ^ (m - k)) +
        a ^ (m + 1) := by
      rw [List.range_succ (n := m + 1), sumInt_append, sumInt_cons, sumInt_nil, Int.add_zero]
      rw [List.range_succ_eq_map, sumInt_cons, sumInt_map]
      have h0 : choose (m + 1) 0 = 1 := rfl
      have htop : choose (m + 1) (m + 1) = 1 := choose_self (m + 1)
      rw [h0, htop]
      simp only [Nat.sub_zero, Int.pow_zero, Int.mul_one, Int.one_mul, Nat.sub_self, Int.natCast_one]
      have hmid : sumInt (List.range m) (fun k => ((choose (m + 1) (k + 1) : Nat) : Int) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) =
          sumInt (List.range m) (fun k => ((choose (m + 1) (k + 1) : Nat) : Int) * a ^ (k + 1) * b ^ (m - k)) := by
        apply sumInt_congr; intro k _
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub]
      rw [hmid]
    rw [hsplitRHS]
    have hsplitA : sumInt (List.range (m + 1)) (fun k => ((choose m k : Nat) : Int) * a ^ (k + 1) * b ^ (m - k)) =
        sumInt (List.range m) (fun k => ((choose m k : Nat) : Int) * a ^ (k + 1) * b ^ (m - k)) + a ^ (m + 1) := by
      rw [List.range_succ (n := m), sumInt_append, sumInt_cons, sumInt_nil, Int.add_zero, choose_self, Nat.sub_self]; simp
    have hsplitB : sumInt (List.range (m + 1)) (fun k => ((choose m k : Nat) : Int) * a ^ k * b ^ (m + 1 - k)) =
        b ^ (m + 1) + sumInt (List.range m) (fun k => ((choose m (k + 1) : Nat) : Int) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) := by
      rw [List.range_succ_eq_map (n := m), sumInt_cons, sumInt_map]; simp [choose]
    rw [hsplitA, hsplitB]
    have hmidEq : sumInt (List.range m) (fun k => ((choose m k : Nat) : Int) * a ^ (k + 1) * b ^ (m - k)) +
        sumInt (List.range m) (fun k => ((choose m (k + 1) : Nat) : Int) * a ^ (k + 1) * b ^ (m + 1 - (k + 1))) =
        sumInt (List.range m) (fun k => ((choose (m + 1) (k + 1) : Nat) : Int) * a ^ (k + 1) * b ^ (m - k)) := by
      rw [← sumInt_add]; apply sumInt_congr; intro k _
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, choose, Int.natCast_add, Int.add_mul, Int.add_mul]
    omega

theorem even_binomial_symm (a b : Int) (r : Nat) :
    (a + b) ^ (2 * r) + (a - b) ^ (2 * r) =
    2 * sumInt (List.range (r + 1)) (fun k => ((choose (2 * r) (2 * k) : Nat) : Int) * a ^ (2 * k) * b ^ (2 * (r - k))) := by
  have hminus : a - b = a + (-b) := by omega
  rw [hminus, int_binomial a b (2 * r), int_binomial a (-b) (2 * r), ← sumInt_add]
  have hnegpow : ∀ m : Nat, (-b) ^ m = if m % 2 = 0 then b ^ m else -(b ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Int.pow_succ, ih, Int.pow_succ]
      have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have h1' : (m + 1) % 2 ≠ 0 := by omega
        simp [h0, h1', Int.mul_neg]
      · have h0' : (m + 1) % 2 = 0 := by omega
        have h1' : m % 2 ≠ 0 := by omega
        simp [h0', h1', Int.neg_mul_neg]
  have hpair : ∀ m : Nat, ∀ F : Nat → Int, (∀ k, F (2 * k + 1) = 0) →
      sumInt (List.range (2 * m + 1)) F = sumInt (List.range (m + 1)) (fun k => F (2 * k)) := by
    intro m F hodd; induction m with
    | zero => simp [List.range_succ, sumInt]
    | succ m ih =>
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, List.range_succ, List.range_succ, sumInt_append, sumInt_append,
          sumInt_cons, sumInt_nil, sumInt_cons, sumInt_nil, ih,
          List.range_succ (n := m + 1), sumInt_append, sumInt_cons, sumInt_nil, hodd m]
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2]; omega
  rw [hpair r]
  · rw [← sumInt_mul_left]; apply sumInt_congr; intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have hsub : 2 * r - 2 * k = 2 * (r - k) := by omega
    rw [hsub, hnegpow (2 * (r - k))]
    have hev : (2 * (r - k)) % 2 = 0 := by omega
    simp [hev]; omega
  · intro k
    by_cases hle : 2 * k + 1 ≤ 2 * r
    · rw [hnegpow (2 * r - (2 * k + 1))]
      have hodd : (2 * r - (2 * k + 1)) % 2 ≠ 0 := by omega
      simp [hodd, Int.mul_neg]; omega
    · rw [choose_eq_zero_of_lt (by omega : 2 * r < 2 * k + 1)]; simp

def rademacherSum : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, u => (if u % 2 = 0 then c else -c) + rademacherSum cs (u / 2)

theorem sumInt_two_pow_even_odd (n : Nat) (F : Nat → Int) :
    sumInt (List.range (2 ^ (n + 1))) F =
    sumInt (List.range (2 ^ n)) (fun v => F (2 * v) + F (2 * v + 1)) := by
  have hgen : ∀ m : Nat, sumInt (List.range (2 * m)) F =
      sumInt (List.range m) (fun v => F (2 * v) + F (2 * v + 1)) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1, List.range_succ, List.range_succ, sumInt_append, sumInt_append,
          sumInt_cons, sumInt_nil, sumInt_cons, sumInt_nil, ih,
          List.range_succ (n := m), sumInt_append, sumInt_cons, sumInt_nil]
      omega
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2]; exact hgen (2 ^ n)

/-- Pure-`Int` all-`r` Rademacher Khintchine Inequality. -/
theorem rademacher_khintchine_all_r (cs : List Int) :
    ∀ r : Nat,
      ((2 ^ r * fact r : Nat) : Int) *
        sumInt (List.range (2 ^ cs.length)) (fun u => rademacherSum cs u ^ (2 * r)) ≤
      ((2 ^ cs.length * fact (2 * r) : Nat) : Int) *
        (sumInt cs (fun c => c ^ 2)) ^ r := by
  induction cs with
  | nil =>
    intro r; cases r with
    | zero => simp [List.range_succ, sumInt, rademacherSum, fact]
    | succ r' =>
      have h0 : (0 : Int) ^ (2 * (r' + 1)) = 0 := by
        have h2 : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
        rw [h2, Int.pow_succ]; simp
      have h0r : (0 : Int) ^ (r' + 1) = 0 := by rw [Int.pow_succ]; simp
      simp [List.range_succ, sumInt, rademacherSum, h0, h0r]
  | cons c cs ih =>
    intro r
    rw [List.length_cons, sumInt_two_pow_even_odd]
    have hstep : sumInt (List.range (2 ^ cs.length))
        (fun v => rademacherSum (c :: cs) (2 * v) ^ (2 * r) + rademacherSum (c :: cs) (2 * v + 1) ^ (2 * r)) =
        2 * sumInt (List.range (r + 1)) (fun k =>
          ((choose (2 * r) (2 * k) : Nat) : Int) * (c ^ 2) ^ (r - k) *
            sumInt (List.range (2 ^ cs.length)) (fun v => rademacherSum cs v ^ (2 * k))) := by
      have hinner : ∀ v ∈ List.range (2 ^ cs.length),
          rademacherSum (c :: cs) (2 * v) ^ (2 * r) + rademacherSum (c :: cs) (2 * v + 1) ^ (2 * r) =
          2 * sumInt (List.range (r + 1)) (fun k =>
            ((choose (2 * r) (2 * k) : Nat) : Int) * (c ^ 2) ^ (r - k) * rademacherSum cs v ^ (2 * k)) := by
        intro v _
        have hev : (2 * v) % 2 = 0 := by omega
        have hodd : (2 * v + 1) % 2 ≠ 0 := by omega
        have hd1 : (2 * v) / 2 = v := by omega
        have hd2 : (2 * v + 1) / 2 = v := by omega
        simp only [rademacherSum, hev, hodd, hd1, hd2, ↓reduceIte]
        have hcomm1 : c + rademacherSum cs v = rademacherSum cs v + c := by omega
        have hcomm2 : -c + rademacherSum cs v = rademacherSum cs v - c := by omega
        rw [hcomm1, hcomm2, even_binomial_symm]
        congr 1; apply sumInt_congr; intro k _
        have hpow : c ^ (2 * (r - k)) = (c ^ 2) ^ (r - k) := by rw [Int.pow_mul]
        rw [hpow]; simp [Int.mul_comm, Int.mul_assoc]
      rw [sumInt_congr _ _ _ hinner, sumInt_mul_left, sumInt_swap]
      congr 1; apply sumInt_congr; intro k _; exact sumInt_mul_left ..
    rw [hstep]
    let C := sumInt cs (fun x => x ^ 2)
    have hCnn : 0 ≤ C := sumInt_nonneg cs _ (fun x _ => by rw [show x ^ 2 = x * x by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]]; exact int_sq_nonneg x)
    have hS : sumInt (c :: cs) (fun x => x ^ 2) = C + c ^ 2 := by rw [sumInt_cons, Int.add_comm]
    rw [hS, int_binomial C (c ^ 2) r]
    rw [← Int.mul_assoc, Int.mul_comm (((2 ^ r * fact r : Nat) : Int)) 2, Int.mul_assoc]
    rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_mul_left]
    apply sumInt_le_sumInt; intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have hih := ih k
    have hcoeff : ((2 ^ r * fact r * choose (2 * r) (2 * k) * fact (2 * k) : Nat) : Int) ≤
        ((2 ^ k * fact k * fact (2 * r) * choose r k : Nat) : Int) :=
      Int.ofNat_le.mpr (khintchine_coeff_ineq r k hkr)
    have hpos : (0 : Int) < ((2 ^ k * fact k : Nat) : Int) :=
      Int.ofNat_lt.mpr (Nat.mul_pos (Nat.two_pow_pos k) (fact_pos k))
    have hc2nn : 0 ≤ (c ^ 2) ^ (r - k) := by rw [← Int.pow_mul]; exact int_even_pow_nonneg c (r - k)
    have hCpow : 0 ≤ C ^ k := by
      clear hih hcoeff hpos hc2nn hkr hk hstep ih
      induction k with | zero => simp | succ k' ihk => rw [Int.pow_succ]; exact Int.mul_nonneg ihk hCnn
    have hLHS_mul : ((2 ^ k * fact k : Nat) : Int) *
        (2 * (((2 ^ r * fact r : Nat) : Int) *
          (((choose (2 * r) (2 * k) : Nat) : Int) * (c ^ 2) ^ (r - k) *
            sumInt (List.range (2 ^ cs.length)) (fun v => rademacherSum cs v ^ (2 * k))))) ≤
        ((2 ^ k * fact k : Nat) : Int) *
        (((2 ^ (cs.length + 1) * fact (2 * r) : Nat) : Int) *
          (((choose r k : Nat) : Int) * C ^ k * (c ^ 2) ^ (r - k))) := by
      have hrearr1 : ((2 ^ k * fact k : Nat) : Int) *
          (2 * (((2 ^ r * fact r : Nat) : Int) *
            (((choose (2 * r) (2 * k) : Nat) : Int) * (c ^ 2) ^ (r - k) *
              sumInt (List.range (2 ^ cs.length)) (fun v => rademacherSum cs v ^ (2 * k))))) =
          (2 * ((2 ^ r * fact r * choose (2 * r) (2 * k) : Nat) : Int) * (c ^ 2) ^ (r - k)) *
            (((2 ^ k * fact k : Nat) : Int) * sumInt (List.range (2 ^ cs.length)) (fun v => rademacherSum cs v ^ (2 * k))) := by
        simp [Int.natCast_mul, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc]
      have hfac1 : 0 ≤ 2 * ((2 ^ r * fact r * choose (2 * r) (2 * k) : Nat) : Int) * (c ^ 2) ^ (r - k) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) hc2nn
      rw [hrearr1]
      calc (2 * ((2 ^ r * fact r * choose (2 * r) (2 * k) : Nat) : Int) * (c ^ 2) ^ (r - k)) *
              (((2 ^ k * fact k : Nat) : Int) * sumInt (List.range (2 ^ cs.length)) (fun v => rademacherSum cs v ^ (2 * k)))
          ≤ (2 * ((2 ^ r * fact r * choose (2 * r) (2 * k) : Nat) : Int) * (c ^ 2) ^ (r - k)) *
              (((2 ^ cs.length * fact (2 * k) : Nat) : Int) * C ^ k) :=
            Int.mul_le_mul_of_nonneg_left hih hfac1
        _ = (2 * ((2 ^ cs.length : Nat) : Int) * (c ^ 2) ^ (r - k) * C ^ k) *
              ((2 ^ r * fact r * choose (2 * r) (2 * k) * fact (2 * k) : Nat) : Int) := by
            simp [Int.natCast_mul, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc]
        _ ≤ (2 * ((2 ^ cs.length : Nat) : Int) * (c ^ 2) ^ (r - k) * C ^ k) *
              ((2 ^ k * fact k * fact (2 * r) * choose r k : Nat) : Int) := by
            apply Int.mul_le_mul_of_nonneg_left hcoeff
            exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) hc2nn) hCpow
        _ = ((2 ^ k * fact k : Nat) : Int) *
              (((2 ^ (cs.length + 1) * fact (2 * r) : Nat) : Int) *
                (((choose r k : Nat) : Int) * C ^ k * (c ^ 2) ^ (r - k))) := by
            have h2p : 2 ^ (cs.length + 1) = 2 * 2 ^ cs.length := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [h2p]; simp [Int.natCast_mul, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc]
    exact Int.le_of_mul_le_mul_left hLHS_mul hpos

/-- Simplified pure-`Int` Rademacher Khintchine: `∑_{u < 2^d} R(u)^{2r} ≤ 2^d (2r)^r (∑ c_j^2)^r`. -/
theorem rademacher_khintchine_simple_int (cs : List Int) (r : Nat) :
    sumInt (List.range (2 ^ cs.length)) (fun u => rademacherSum cs u ^ (2 * r)) ≤
    ((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (sumInt cs (fun c => c ^ 2)) ^ r := by
  have hkh := rademacher_khintchine_all_r cs r
  have hfact := fact_two_mul_le_pow r
  have hCnn : 0 ≤ sumInt cs (fun c => c ^ 2) :=
    sumInt_nonneg cs _ (fun x _ => by rw [show x ^ 2 = x * x by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]]; exact int_sq_nonneg x)
  have hCpow : 0 ≤ (sumInt cs (fun c => c ^ 2)) ^ r := by
    clear hkh hfact
    induction r with | zero => simp | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hCnn
  have hpos : (0 : Int) < ((2 ^ r * fact r : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.mul_pos (Nat.two_pow_pos r) (fact_pos r))
  have hbig : ((2 ^ r * fact r : Nat) : Int) * sumInt (List.range (2 ^ cs.length)) (fun u => rademacherSum cs u ^ (2 * r)) ≤
      ((2 ^ r * fact r : Nat) : Int) * (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (sumInt cs (fun c => c ^ 2)) ^ r) := by
    refine Int.le_trans hkh ?_
    have hc : ((2 ^ cs.length * fact (2 * r) : Nat) : Int) ≤ ((2 ^ r * fact r * (2 ^ cs.length * (2 * r) ^ r) : Nat) : Int) := by
      apply Int.ofNat_le.mpr
      calc 2 ^ cs.length * fact (2 * r)
          ≤ 2 ^ cs.length * ((2 * r) ^ r * (2 ^ r * fact r)) := Nat.mul_le_mul_left _ hfact
        _ = 2 ^ r * fact r * (2 ^ cs.length * (2 * r) ^ r) := by ac_rfl
    have := Int.mul_le_mul_of_nonneg_right hc hCpow
    simpa [Int.natCast_mul, Int.mul_assoc] using this
  exact Int.le_of_mul_le_mul_left hbig hpos

/-! ### Section 3: Exact `QRat` Powers, Power-Mean, Rademacher Khintchine, & `ℚ[i]` Cauchy–Schwarz -/

theorem qrat_add_nonneg {a b : QRat} (ha : QRat.zero ≤ a) (hb : QRat.zero ≤ b) :
    QRat.zero ≤ a + b :=
  QRat.le_of_eqv_left (by change QRat.zero ≈q QRat.zero + QRat.zero; decide) (QRat.add_le_add ha hb)

theorem gauss_mul_zero_eqv (z : GaussRat) : z * GaussRat.zero ≈g GaussRat.zero := by
  constructor
  · unfold GaussRat.zero QRat.zero QRat.ofInt QRat.eqv
    change (z.re.num * 0 * ((z.im.den * 1 : Nat) : Int) - z.im.num * 0 * ((z.re.den * 1 : Nat) : Int)) * 1 =
      0 * (((z.re.den * 1) * (z.im.den * 1) : Nat) : Int); grind
  · unfold GaussRat.zero QRat.zero QRat.ofInt QRat.eqv
    change (z.re.num * 0 * ((z.im.den * 1 : Nat) : Int) + z.im.num * 0 * ((z.re.den * 1 : Nat) : Int)) * 1 =
      0 * (((z.re.den * 1) * (z.im.den * 1) : Nat) : Int); grind

theorem gauss_normSq_add_le (a b : GaussRat) :
    (a + b).normSq ≤ QRat.ofNat 2 * (a.normSq + b.normSq) := by
  have h1 := normSq_gSum_le_rSum [a, b] id
  have hL : gSum [a, b] id ≈g a + b := by
    simp only [gSum, id]; exact GaussRat.eqv_add_congr (GaussRat.eqv_refl a) (GaussRat.add_zero_eqv b)
  have hR : QRat.ofNat [a, b].length * rSum [a, b] (fun x => (id x).normSq) ≈q QRat.ofNat 2 * (a.normSq + b.normSq) := by
    simp only [List.length_cons, List.length_nil, rSum, id]
    exact QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _))
  exact QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm hL)) (QRat.le_of_eqv_right h1 hR)

theorem gauss_normSq_sub_le (a b : GaussRat) :
    (a - b).normSq ≤ QRat.ofNat 2 * (a.normSq + b.normSq) := by
  let nb : GaussRat := ⟨-b.re, -b.im⟩
  have hsub : a - b ≈g a + nb := by
    have hq : ∀ p q : QRat, p - q ≈q p + (-q) := fun p q => by
      unfold QRat.eqv
      change (p.num * (q.den : Int) - q.num * (p.den : Int)) * ((p.den * q.den : Nat) : Int) =
        (p.num * (q.den : Int) + (-q.num) * (p.den : Int)) * ((p.den * q.den : Nat) : Int); grind
    exact ⟨hq .., hq ..⟩
  have hnb : nb.normSq ≈q b.normSq := by
    unfold nb GaussRat.normSq
    have hsq : ∀ q : QRat, (-q) * (-q) ≈q q * q := fun q => by
      unfold QRat.eqv; change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int); grind
    exact QRat.eqv_add_congr (hsq _) (hsq _)
  exact QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsub)
    (QRat.le_of_eqv_right (gauss_normSq_add_le a nb)
      (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (QRat.eqv_refl _) hnb)))

/-- Natural-number power on `QRat`. -/
def qpow (q : QRat) : Nat → QRat
  | 0 => QRat.one
  | k + 1 => qpow q k * q

theorem qpow_zero (q : QRat) : qpow q 0 = QRat.one := rfl
theorem qpow_succ (q : QRat) (k : Nat) : qpow q (k + 1) = qpow q k * q := rfl

theorem qpow_eqv_congr {a b : QRat} (h : a ≈q b) : ∀ k : Nat, qpow a k ≈q qpow b k
  | 0 => QRat.eqv_refl _
  | k + 1 => QRat.eqv_mul_congr (qpow_eqv_congr h k) h

theorem qpow_nonneg {q : QRat} (hq : QRat.zero ≤ q) : ∀ k : Nat, QRat.zero ≤ qpow q k
  | 0 => by change QRat.zero ≤ QRat.one; decide
  | k + 1 => by
    have h0 : QRat.zero ≈q qpow q k * QRat.zero := by
      unfold QRat.eqv QRat.zero; change 0 * (((qpow q k).den * 1 : Nat) : Int) = ((qpow q k).num * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qpow_nonneg hq k) hq)

theorem qpow_mul_eqv (a b : QRat) : ∀ k : Nat, qpow (a * b) k ≈q qpow a k * qpow b k
  | 0 => by change QRat.one ≈q QRat.one * QRat.one; decide
  | k + 1 => by
    have ih := qpow_mul_eqv a b k
    have s1 := QRat.eqv_mul_congr ih (QRat.eqv_refl (a * b))
    have s2 : (qpow a k * qpow b k) * (a * b) ≈q (qpow a k * a) * (qpow b k * b) := by
      let A := qpow a k; let B := qpow b k
      unfold QRat.eqv
      change ((A.num * B.num) * (a.num * b.num)) * (((A.den * a.den) * (B.den * b.den) : Nat) : Int) =
        ((A.num * a.num) * (B.num * b.num)) * (((A.den * B.den) * (a.den * b.den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans s1 s2

theorem qpow_ofInt_eqv (z : Int) : ∀ k : Nat, qpow (QRat.ofInt z) k ≈q QRat.ofInt (z ^ k)
  | 0 => by rw [Int.pow_zero]; change QRat.one ≈q QRat.ofInt 1; decide
  | k + 1 => by
    have ih := qpow_ofInt_eqv z k
    have s1 := QRat.eqv_mul_congr ih (QRat.eqv_refl (QRat.ofInt z))
    have s2 : QRat.ofInt (z ^ k) * QRat.ofInt z ≈q QRat.ofInt (z ^ (k + 1)) := by
      unfold QRat.eqv QRat.ofInt; rw [Int.pow_succ]; change (z ^ k * z) * 1 = (z ^ k * z) * ((1 * 1 : Nat) : Int); grind
    exact QRat.eqv_trans s1 s2

theorem qpow_ofNat_eqv (m : Nat) : ∀ k : Nat, qpow (QRat.ofNat m) k ≈q QRat.ofNat (m ^ k)
  | 0 => by change QRat.one ≈q QRat.ofNat 1; decide
  | k + 1 => by
    have ih := qpow_ofNat_eqv m k
    have s1 := QRat.eqv_mul_congr ih (QRat.eqv_refl (QRat.ofNat m))
    have s2 : QRat.ofNat (m ^ k) * QRat.ofNat m ≈q QRat.ofNat (m ^ (k + 1)) := by
      unfold QRat.eqv QRat.ofNat; rw [Nat.pow_succ]
      change (((m ^ k : Nat) : Int) * (m : Int)) * 1 = (((m ^ k * m : Nat) : Int)) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans s1 s2

theorem qpow_add_eqv (q : QRat) (a b : Nat) : qpow q (a + b) ≈q qpow q a * qpow q b := by
  induction b with
  | zero =>
    rw [Nat.add_zero, qpow_zero]
    exact QRat.eqv_symm (QRat.mul_one_eqv _)
  | succ k ih =>
    rw [← Nat.add_assoc, qpow_succ, qpow_succ]
    have s1 := QRat.eqv_mul_congr ih (QRat.eqv_refl q)
    have s2 : (qpow q a * qpow q k) * q ≈q qpow q a * (qpow q k * q) := by
      let A := qpow q a; let B := qpow q k
      unfold QRat.eqv
      change ((A.num * B.num) * q.num) * ((A.den * (B.den * q.den) : Nat) : Int) =
        (A.num * (B.num * q.num)) * (((A.den * B.den) * q.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_trans s1 s2

theorem qpow_le_qpow {a b : QRat} (ha : QRat.zero ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, qpow a k ≤ qpow b k
  | 0 => QRat.le_refl _
  | k + 1 => by
    have hb : QRat.zero ≤ b := QRat.le_trans ha hab
    have h1 := QRat.mul_le_mul_of_nonneg_left (qpow_nonneg ha k) hab
    have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hb (qpow_le_qpow ha hab k)) (QRat.mul_comm_eqv _ _))
    exact QRat.le_trans h1 h2

theorem qrat_le_of_mul_pos_left {c a b : QRat} (hc : QRat.zero < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hc_pos : 0 < c.num := by
    unfold QRat.zero QRat.ofInt at hc; change (0 : Int) * (c.den : Int) < c.num * 1 at hc; omega
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤ (c.num * b.num) * ((c.den * a.den : Nat) : Int) at h
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  have hcd_pos : (0 : Int) < c.num * (c.den : Int) := Int.mul_pos hc_pos (Int.ofNat_lt.mpr c.den_pos)
  have h1 : (c.num * (c.den : Int)) * (a.num * (b.den : Int)) ≤ (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by
    simp only [Int.natCast_mul] at h; grind
  exact Int.le_of_mul_le_mul_left h1 hcd_pos

theorem qrat_le_of_qpow_le {a b : QRat} (ha : QRat.zero ≤ a) (hb : QRat.zero ≤ b)
    {m : Nat} (hm : 1 ≤ m) (h : qpow a m ≤ qpow b m) : a ≤ b := by
  -- Clear denominators `a.den * b.den` to reduce to `nat_le_of_pow_le_pow`!
  have ha_num : 0 ≤ a.num := by unfold QRat.zero QRat.ofInt at ha; change 0 * (a.den : Int) ≤ a.num * 1 at ha; omega
  have hb_num : 0 ≤ b.num := by unfold QRat.zero QRat.ofInt at hb; change 0 * (b.den : Int) ≤ b.num * 1 at hb; omega
  let A : Nat := a.num.toNat * b.den
  let B : Nat := b.num.toNat * a.den
  have hA_eq : QRat.ofNat A ≈q a * QRat.ofNat (a.den * b.den) := by
    unfold QRat.eqv QRat.ofNat
    have hna : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg ha_num
    change ((A : Int)) * ((a.den * 1 : Nat) : Int) = (a.num * ((a.den * b.den : Nat) : Int)) * 1
    dsimp only [A]; simp only [Int.natCast_mul, hna]; grind
  have hB_eq : QRat.ofNat B ≈q b * QRat.ofNat (a.den * b.den) := by
    unfold QRat.eqv QRat.ofNat
    have hnb : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg hb_num
    change ((B : Int)) * ((b.den * 1 : Nat) : Int) = (b.num * ((a.den * b.den : Nat) : Int)) * 1
    dsimp only [B]; simp only [Int.natCast_mul, hnb]; grind
  have hAm := QRat.eqv_trans (QRat.eqv_symm (qpow_ofNat_eqv A m)) (QRat.eqv_trans (qpow_eqv_congr hA_eq m) (qpow_mul_eqv a _ m))
  have hBm := QRat.eqv_trans (QRat.eqv_symm (qpow_ofNat_eqv B m)) (QRat.eqv_trans (qpow_eqv_congr hB_eq m) (qpow_mul_eqv b _ m))
  have hmul : qpow a m * qpow (QRat.ofNat (a.den * b.den)) m ≤ qpow b m * qpow (QRat.ofNat (a.den * b.den)) m :=
    QRat.le_of_eqv_left (QRat.mul_comm_eqv (qpow a m) (qpow (QRat.ofNat (a.den * b.den)) m))
      (QRat.le_of_eqv_right
        (QRat.mul_le_mul_of_nonneg_left (qpow_nonneg (qrat_ofNat_nonneg (a.den * b.den)) m) h)
        (QRat.mul_comm_eqv (qpow (QRat.ofNat (a.den * b.den)) m) (qpow b m)))
  have hnat_q : QRat.ofNat (A ^ m) ≤ QRat.ofNat (B ^ m) :=
    QRat.le_of_eqv_left hAm (QRat.le_of_eqv_right hmul (QRat.eqv_symm hBm))
  have hnat_pow : A ^ m ≤ B ^ m := by
    unfold QRat.ofNat at hnat_q; change ((A ^ m : Nat) : Int) * 1 ≤ ((B ^ m : Nat) : Int) * 1 at hnat_q; omega
  have hAB : A ≤ B := nat_le_of_pow_le_pow hm hnat_pow
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  have hna : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg ha_num
  have hnb : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg hb_num
  have hAB_i : ((A : Nat) : Int) ≤ ((B : Nat) : Int) := Int.ofNat_le.mpr hAB
  dsimp only [A, B] at hAB_i; simp only [Int.natCast_mul, hna, hnb] at hAB_i; exact hAB_i

theorem qpow_add_le {a b : QRat} (ha : QRat.zero ≤ a) (hb : QRat.zero ≤ b) (m : Nat) :
    qpow (a + b) m ≤ QRat.ofNat (2 ^ m) * (qpow a m + qpow b m) := by
  -- Simple max trick: `a + b ≤ 2 * max(a, b)`, so `(a + b)^m ≤ 2^m * max(a^m, b^m) ≤ 2^m * (a^m + b^m)`!
  by_cases hab : a ≤ b
  · have h2b : a + b ≤ QRat.ofNat 2 * b := by
      have h1 := QRat.add_le_add hab (QRat.le_refl b)
      have h2 : b + b ≈q QRat.ofNat 2 * b := by
        unfold QRat.eqv QRat.ofNat
        change (b.num * (b.den : Int) + b.num * (b.den : Int)) * ((1 * b.den : Nat) : Int) =
          (2 * b.num) * ((b.den * b.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.le_of_eqv_right h1 h2
    have hp := qpow_le_qpow (qrat_add_nonneg ha hb) h2b m
    have heq := QRat.eqv_trans (qpow_mul_eqv (QRat.ofNat 2) b m)
      (QRat.eqv_mul_congr (qpow_ofNat_eqv 2 m) (QRat.eqv_refl _))
    have hle := QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
      (QRat.add_le_add (qpow_nonneg ha m) (QRat.le_refl (qpow b m)))
    exact QRat.le_trans (QRat.le_of_eqv_right hp heq) (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hle)
  · have hba : b ≤ a := by
      change ¬ (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) at hab
      change b.num * (a.den : Int) ≤ a.num * (b.den : Int); omega
    have h2a : a + b ≤ QRat.ofNat 2 * a := by
      have h1 := QRat.add_le_add (QRat.le_refl a) hba
      have h2 : a + a ≈q QRat.ofNat 2 * a := by
        unfold QRat.eqv QRat.ofNat
        change (a.num * (a.den : Int) + a.num * (a.den : Int)) * ((1 * a.den : Nat) : Int) =
          (2 * a.num) * ((a.den * a.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.le_of_eqv_right h1 h2
    have hp := qpow_le_qpow (qrat_add_nonneg ha hb) h2a m
    have heq := QRat.eqv_trans (qpow_mul_eqv (QRat.ofNat 2) a m)
      (QRat.eqv_mul_congr (qpow_ofNat_eqv 2 m) (QRat.eqv_refl _))
    have hle := QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
      (QRat.add_le_add (QRat.le_refl (qpow a m)) (qpow_nonneg hb m))
    exact QRat.le_trans (QRat.le_of_eqv_right hp heq) (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hle)

/-- Common denominator of a list of `QRat`s (strictly positive, divisible by every `q.den`). -/
def listCommonDen : List QRat → Nat
  | [] => 1
  | q :: qs => q.den * listCommonDen qs

theorem listCommonDen_pos (qs : List QRat) : 0 < listCommonDen qs := by
  induction qs with
  | nil => exact Nat.zero_lt_one
  | cons q t ih => unfold listCommonDen; exact Nat.mul_pos q.den_pos ih

theorem dvd_listCommonDen {q : QRat} {qs : List QRat} (hq : q ∈ qs) : q.den ∣ listCommonDen qs := by
  induction qs with
  | nil => cases hq
  | cons a t ih =>
    unfold listCommonDen
    rcases List.mem_cons.mp hq with rfl | ht
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih ht) (Nat.dvd_mul_left _ _)

theorem qrat_mul_commonDen_eqv {q : QRat} {D : Nat} (hdvd : q.den ∣ D) :
    q * QRat.ofNat D ≈q QRat.ofInt (q.num * ((D / q.den : Nat) : Int)) := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : q.den * k / q.den = k := Nat.mul_div_cancel_left k q.den_pos
  rw [hk]; unfold QRat.eqv QRat.ofNat QRat.ofInt
  change (q.num * ((q.den * k : Nat) : Int)) * 1 = (q.num * (k : Int)) * ((q.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one]; grind

/-- Exact `QRat` power-mean / Jensen inequality:
    `(∑_{x ∈ l} f x)^m ≤ |l|^(m - 1) * ∑_{x ∈ l} (f x)^m` for nonneg `f : α → QRat` and `m ≥ 1`! -/
theorem qpow_rSum_le {α : Type} (l : List α) (f : α → QRat)
    (hf : ∀ x ∈ l, QRat.zero ≤ f x) {m : Nat} (hm : 1 ≤ m) :
    qpow (rSum l f) m ≤ QRat.ofNat (l.length ^ (m - 1)) * rSum l (fun x => qpow (f x) m) := by
  let D := listCommonDen (l.map f)
  have hD_pos : 0 < D := listCommonDen_pos _
  let g : α → Nat := fun x => (f x).num.toNat * (D / (f x).den)
  have hg_eq : ∀ x ∈ l, f x * QRat.ofNat D ≈q QRat.ofNat (g x) := by
    intro x hx
    have hnn := hf x hx
    have hnum : 0 ≤ (f x).num := by
      unfold QRat.zero QRat.ofInt at hnn; change 0 * ((f x).den : Int) ≤ (f x).num * 1 at hnn; omega
    have h1 := qrat_mul_commonDen_eqv (dvd_listCommonDen (List.mem_map_of_mem (f := f) hx))
    refine QRat.eqv_trans h1 ?_
    unfold QRat.eqv QRat.ofInt QRat.ofNat
    have hto : (((f x).num.toNat : Nat) : Int) = (f x).num := Int.toNat_of_nonneg hnum
    change ((f x).num * ((D / (f x).den : Nat) : Int)) * 1 = ((g x : Nat) : Int) * 1
    dsimp only [g]; simp only [Int.natCast_mul, hto]
  have hsum_D : rSum l f * QRat.ofNat D ≈q QRat.ofNat (sumNat l g) := by
    have s1 := QRat.eqv_trans (QRat.mul_comm_eqv _ _)
      (QRat.eqv_trans (QRat.eqv_symm (rSum_mul_left l (QRat.ofNat D) f))
        (rSum_eqv_congr l fun x hx => QRat.eqv_trans (QRat.mul_comm_eqv _ _) (hg_eq x hx)))
    have hnat : ∀ (xs : List α), rSum xs (fun x => QRat.ofNat (g x)) ≈q QRat.ofNat (sumNat xs g) := by
      intro xs; induction xs with
      | nil => exact QRat.eqv_refl _
      | cons a t ih =>
        simp only [rSum, sumNat]
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) ?_
        unfold QRat.eqv QRat.ofNat
        change ((g a : Int) * 1 + (sumNat t g : Int) * 1) * 1 = ((g a + sumNat t g : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_add]; grind
    exact QRat.eqv_trans s1 (hnat l)
  have hpow_sum_D : rSum l (fun x => qpow (f x) m) * QRat.ofNat (D ^ m) ≈q QRat.ofNat (sumNat l (fun x => g x ^ m)) := by
    have s1 : rSum l (fun x => qpow (f x) m) * QRat.ofNat (D ^ m) ≈q
        rSum l (fun x => QRat.ofNat (g x ^ m)) := by
      refine QRat.eqv_trans (QRat.mul_comm_eqv _ _)
        (QRat.eqv_trans (QRat.eqv_symm (rSum_mul_left l (QRat.ofNat (D ^ m)) _))
          (rSum_eqv_congr l fun x hx => ?_))
      have h1 := QRat.eqv_trans (QRat.mul_comm_eqv (QRat.ofNat (D ^ m)) (qpow (f x) m))
        (QRat.eqv_mul_congr (QRat.eqv_refl (qpow (f x) m)) (QRat.eqv_symm (qpow_ofNat_eqv D m)))
      exact QRat.eqv_trans h1
        (QRat.eqv_trans (QRat.eqv_symm (qpow_mul_eqv (f x) (QRat.ofNat D) m))
          (QRat.eqv_trans (qpow_eqv_congr (hg_eq x hx) m) (qpow_ofNat_eqv (g x) m)))
    have hnat : ∀ (xs : List α), rSum xs (fun x => QRat.ofNat (g x ^ m)) ≈q QRat.ofNat (sumNat xs (fun x => g x ^ m)) := by
      intro xs; induction xs with
      | nil => exact QRat.eqv_refl _
      | cons a t ih =>
        simp only [rSum, sumNat]
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) ?_
        unfold QRat.eqv QRat.ofNat
        change ((g a ^ m : Nat) * (1 : Int) + (sumNat t (fun x => g x ^ m) : Int) * 1) * 1 =
          (((g a ^ m + sumNat t (fun x => g x ^ m) : Nat) : Int)) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_add]; grind
    exact QRat.eqv_trans s1 (hnat l)
  have hnat_ineq := pow_sumNat_le_length_mul_sumNat_pow l g m hm
  have hq_nat : QRat.ofNat ((sumNat l g) ^ m) ≤ QRat.ofNat (l.length ^ (m - 1)) * QRat.ofNat (sumNat l (fun x => g x ^ m)) := by
    unfold QRat.ofNat
    change (((sumNat l g) ^ m : Nat) : Int) * ((1 * 1 : Nat) : Int) ≤
      (((l.length ^ (m - 1) : Nat) : Int) * ((sumNat l (fun x => g x ^ m) : Nat) : Int)) * 1
    have := Int.ofNat_le.mpr hnat_ineq; simp only [Int.natCast_mul] at this; omega
  have hL : QRat.ofNat (D ^ m) * qpow (rSum l f) m ≈q QRat.ofNat ((sumNat l g) ^ m) :=
    QRat.eqv_trans (QRat.mul_comm_eqv _ _)
      (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (qpow_ofNat_eqv D m)))
        (QRat.eqv_trans (QRat.eqv_symm (qpow_mul_eqv (rSum l f) (QRat.ofNat D) m))
          (QRat.eqv_trans (qpow_eqv_congr hsum_D m) (qpow_ofNat_eqv _ m))))
  have hR : QRat.ofNat (D ^ m) * (QRat.ofNat (l.length ^ (m - 1)) * rSum l (fun x => qpow (f x) m)) ≈q
      QRat.ofNat (l.length ^ (m - 1)) * QRat.ofNat (sumNat l (fun x => g x ^ m)) := by
    have hsw : QRat.ofNat (D ^ m) * (QRat.ofNat (l.length ^ (m - 1)) * rSum l (fun x => qpow (f x) m)) ≈q
        QRat.ofNat (l.length ^ (m - 1)) * (rSum l (fun x => qpow (f x) m) * QRat.ofNat (D ^ m)) := by
      let S := rSum l (fun x => qpow (f x) m); unfold QRat.eqv QRat.ofNat
      change (((D ^ m : Nat) : Int) * (((l.length ^ (m - 1) : Nat) : Int) * S.num)) * ((1 * (S.den * 1) : Nat) : Int) =
        (((l.length ^ (m - 1) : Nat) : Int) * (S.num * ((D ^ m : Nat) : Int))) * ((1 * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans hsw (QRat.eqv_mul_congr (QRat.eqv_refl _) hpow_sum_D)
  have hDm_pos : QRat.zero < QRat.ofNat (D ^ m) := by
    unfold QRat.zero QRat.ofInt QRat.ofNat
    change (0 : Int) * 1 < ((D ^ m : Nat) : Int) * 1
    have := Nat.pow_pos hD_pos (n := m); omega
  exact qrat_le_of_mul_pos_left hDm_pos (QRat.le_of_eqv_left hL (QRat.le_of_eqv_right hq_nat (QRat.eqv_symm hR)))

/-- Complex `L^{2r}` Jensen on `GaussRat`: `|∑_{x ∈ l} w x|^{2r} ≤ |l|^{2r - 1} ∑_{x ∈ l} |w x|^{2r}` (`r ≥ 1`)! -/
theorem normSq_gSum_pow_le {α : Type} (l : List α) (w : α → GaussRat) {r : Nat} (hr : 1 ≤ r) :
    qpow (gSum l w).normSq r ≤ QRat.ofNat (l.length ^ (2 * r - 1)) * rSum l (fun x => qpow (w x).normSq r) := by
  have hcs := normSq_gSum_le_rSum l w
  have hp1 := qpow_le_qpow (GaussRat.normSq_nonneg _) hcs r
  have hp2 := QRat.le_of_eqv_right hp1
    (QRat.eqv_trans (qpow_mul_eqv (QRat.ofNat l.length) _ r)
      (QRat.eqv_mul_congr (qpow_ofNat_eqv l.length r) (QRat.eqv_refl _)))
  have hj := qpow_rSum_le l (fun x => (w x).normSq) (fun x _ => GaussRat.normSq_nonneg (w x)) hr
  have hcomb := QRat.le_trans hp2 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hj)
  refine QRat.le_of_eqv_right hcomb ?_
  let S := rSum l (fun x => qpow (w x).normSq r)
  unfold QRat.eqv QRat.ofNat
  have hpow_eq : l.length ^ r * l.length ^ (r - 1) = l.length ^ (2 * r - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  change (((l.length ^ r : Nat) : Int) * (((l.length ^ (r - 1) : Nat) : Int) * S.num)) * ((1 * S.den : Nat) : Int) =
    (((l.length ^ (2 * r - 1) : Nat) : Int) * S.num) * ((1 * (1 * S.den) : Nat) : Int)
  rw [← hpow_eq]; simp only [Int.natCast_mul, Int.natCast_one]; grind

/-- Exact `ℚ[i]` Lagrange Cauchy–Schwarz (ZERO square roots!):
    `|∑_{x ∈ l} u x * v x|^2 ≤ (∑_{x ∈ l} |u x|^2) * (∑_{x ∈ l} |v x|^2)`! -/
theorem gSum_cauchy_schwarz {α : Type} (l : List α) (u v : α → GaussRat) :
    (gSum l (fun x => u x * v x)).normSq ≤
      rSum l (fun x => (u x).normSq) * rSum l (fun x => (v x).normSq) := by
  -- Lagrange identity: 2*(∑|u|^2)(∑|v|^2) - 2*|∑ u v|^2 = ∑_{x, y} |u x * (v y).conj - u y * (v x).conj|^2 ≥ 0!
  have hlag_pt : ∀ x y : α,
      (u x * (v y).conj - u y * (v x).conj).normSq ≈q
      ((u x).normSq * (v y).normSq + (u y).normSq * (v x).normSq) -
      QRat.ofNat 2 * ((u x * v x) * (u y * v y).conj).re := by
    intro x y
    let ux := u x; let uy := u y; let vx := v x; let vy := v y
    -- Prove directly by unfolding to QRat!
    have h1 : (ux * vy.conj - uy * vx.conj).normSq ≈q
        (ux * vy.conj).normSq + (uy * vx.conj).normSq - QRat.ofNat 2 * ((ux * vy.conj) * (uy * vx.conj).conj).re := by
      have hgen : ∀ a b : GaussRat, (a - b).normSq ≈q a.normSq + b.normSq - QRat.ofNat 2 * (a * b.conj).re := by
        intro a b
        have hsq : ∀ p q : QRat, (p - q) * (p - q) ≈q p * p + q * q - QRat.ofNat 2 * (p * q) := by
          intro p q; unfold QRat.eqv QRat.ofNat
          change ((p.num * (q.den : Int) - q.num * (p.den : Int)) * (p.num * (q.den : Int) - q.num * (p.den : Int))) *
              (((p.den * p.den) * (q.den * q.den) * (1 * (p.den * q.den)) : Nat) : Int) =
            (((p.num * p.num * ((q.den * q.den : Nat) : Int) + q.num * q.num * ((p.den * p.den : Nat) : Int)) * ((1 * (p.den * q.den) : Nat) : Int) -
              (2 * (p.num * q.num)) * (((p.den * p.den) * (q.den * q.den) : Nat) : Int))) * (((p.den * q.den) * (p.den * q.den) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have hre := hsq a.re b.re
        have him := hsq a.im b.im
        have hcross : (a * b.conj).re ≈q a.re * b.re + a.im * b.im := by
          unfold GaussRat.conj QRat.eqv
          change (a.re.num * b.re.num * ((a.im.den * b.im.den : Nat) : Int) - a.im.num * (-b.im.num) * ((a.re.den * b.re.den : Nat) : Int)) *
              (((a.re.den * b.re.den) * (a.im.den * b.im.den) : Nat) : Int) =
            (a.re.num * b.re.num * ((a.im.den * b.im.den : Nat) : Int) + a.im.num * b.im.num * ((a.re.den * b.re.den : Nat) : Int)) *
              (((a.re.den * b.re.den) * (a.im.den * b.im.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        have hcomb := QRat.eqv_add_congr hre him
        have hrearr : ∀ p1 q1 r1 p2 q2 r2 : QRat,
            (p1 + q1 - QRat.ofNat 2 * r1) + (p2 + q2 - QRat.ofNat 2 * r2) ≈q
            (p1 + p2) + (q1 + q2) - QRat.ofNat 2 * (r1 + r2) := by
          intro p1 q1 r1 p2 q2 r2
          -- Just chain sub/add rearrangements via QRat!
          have ha : ∀ a b c d : QRat, (a - b) + (c - d) ≈q (a + c) - (b + d) := by
            intro a b c d; unfold QRat.eqv
            change ((a.num * (b.den : Int) - b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int) +
                (c.num * (d.den : Int) - d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)) *
                (((a.den * c.den) * (b.den * d.den) : Nat) : Int) =
              ((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) -
                (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)) *
                (((a.den * b.den) * (c.den * d.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          have hb : ∀ a b c d : QRat, (a + b) + (c + d) ≈q (a + c) + (b + d) := by
            intro a b c d; unfold QRat.eqv
            change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * ((c.den * d.den : Nat) : Int) +
                (c.num * (d.den : Int) + d.num * (c.den : Int)) * ((a.den * b.den : Nat) : Int)) *
                (((a.den * c.den) * (b.den * d.den) : Nat) : Int) =
              ((a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) +
                (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)) *
                (((a.den * b.den) * (c.den * d.den) : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact QRat.eqv_trans (ha _ _ _ _) (QRat.eqv_sub_congr (hb _ _ _ _) (QRat.eqv_symm (QRat.mul_add_eqv (QRat.ofNat 2) r1 r2)))
        exact QRat.eqv_trans hcomb (QRat.eqv_trans (hrearr _ _ _ _ _ _)
          (QRat.eqv_sub_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hcross))))
      exact hgen (ux * vy.conj) (uy * vx.conj)
    have hconj_ns : ∀ z : GaussRat, z.conj.normSq ≈q z.normSq := fun z => by
      unfold GaussRat.conj GaussRat.normSq
      have hn : (-z.im) * (-z.im) ≈q z.im * z.im := by
        unfold QRat.eqv; change ((-z.im.num) * (-z.im.num)) * ((z.im.den * z.im.den : Nat) : Int) =
          (z.im.num * z.im.num) * ((z.im.den * z.im.den : Nat) : Int); simp only [Int.natCast_mul]; grind
      exact QRat.eqv_add_congr (QRat.eqv_refl _) hn
    have hn1 := QRat.eqv_trans (normSq_mul ux vy.conj) (QRat.eqv_mul_congr (QRat.eqv_refl _) (hconj_ns vy))
    have hn2 := QRat.eqv_trans (normSq_mul uy vx.conj) (QRat.eqv_mul_congr (QRat.eqv_refl _) (hconj_ns vx))
    have hcr : (ux * vy.conj) * (uy * vx.conj).conj ≈g (ux * vx) * (uy * vy).conj := by
      -- (ux * vy*) * (uy* * vx) = (ux * vx) * (uy* * vy*) = (ux * vx) * (uy * vy)*!
      have hc_mul : ∀ a b : GaussRat, (a * b).conj ≈g a.conj * b.conj := by
        intro a b; unfold GaussRat.conj; constructor
        · unfold QRat.eqv
          change (a.re.num * b.re.num * ((a.im.den * b.im.den : Nat) : Int) - a.im.num * b.im.num * ((a.re.den * b.re.den : Nat) : Int)) *
              (((a.re.den * b.re.den) * (a.im.den * b.im.den) : Nat) : Int) =
            (a.re.num * b.re.num * ((a.im.den * b.im.den : Nat) : Int) - (-a.im.num) * (-b.im.num) * ((a.re.den * b.re.den : Nat) : Int)) *
              (((a.re.den * b.re.den) * (a.im.den * b.im.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        · unfold QRat.eqv
          change (-(a.re.num * b.im.num * ((a.im.den * b.re.den : Nat) : Int) + a.im.num * b.re.num * ((a.re.den * b.im.den : Nat) : Int))) *
              (((a.re.den * b.im.den) * (a.im.den * b.re.den) : Nat) : Int) =
            (a.re.num * (-b.im.num) * ((a.im.den * b.re.den : Nat) : Int) + (-a.im.num) * b.re.num * ((a.re.den * b.im.den : Nat) : Int)) *
              (((a.re.den * b.im.den) * (a.im.den * b.re.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
      have hcc : ∀ z : GaussRat, z.conj.conj ≈g z := fun z => by
        unfold GaussRat.conj; constructor
        · exact QRat.eqv_refl _
        · unfold QRat.eqv; change (- -z.im.num) * (z.im.den : Int) = z.im.num * (z.im.den : Int); grind
      have s1 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (ux * vy.conj))
        (GaussRat.eqv_trans (hc_mul uy vx.conj) (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) (hcc vx)))
      have s2 := GaussRat.eqv_mul_congr (GaussRat.eqv_refl (ux * vx)) (GaussRat.eqv_symm (hc_mul uy vy))
      -- (ux * vy*) * (uy* * vx) ≈g (ux * vx) * (uy* * vy*) by comm/assoc!
      have s3 : (ux * vy.conj) * (uy.conj * vx) ≈g (ux * vx) * (uy.conj * vy.conj) := by
        let a := ux; let b := vy.conj; let c := uy.conj; let d := vx
        exact GaussRat.eqv_trans (GaussRat.mul_assoc_eqv a b (c * d))
          (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl a)
            (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl b) (GaussRat.mul_comm_eqv c d))
              (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv b d c))
                (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv b d) (GaussRat.eqv_refl c))
                  (GaussRat.eqv_trans (GaussRat.mul_assoc_eqv d b c)
                    (GaussRat.eqv_mul_congr (GaussRat.eqv_refl d) (GaussRat.mul_comm_eqv b c)))))))
            (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv a d (c * b))))
      exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s3 s2)
    exact QRat.eqv_trans h1 (QRat.eqv_sub_congr (QRat.eqv_add_congr hn1 hn2)
      (QRat.eqv_mul_congr (QRat.eqv_refl _) hcr.1))
  -- Sum hlag_pt over x, y ∈ l:
  have hsum_nn : QRat.zero ≤ rSum l (fun x => rSum l (fun y => (u x * (v y).conj - u y * (v x).conj).normSq)) :=
    rSum_nonneg l (fun x _ => rSum_nonneg l (fun y _ => GaussRat.normSq_nonneg _))
  have hsum_eq : rSum l (fun x => rSum l (fun y => (u x * (v y).conj - u y * (v x).conj).normSq)) ≈q
      QRat.ofNat 2 * (rSum l (fun x => (u x).normSq) * rSum l (fun x => (v x).normSq)) -
      QRat.ofNat 2 * (gSum l (fun x => u x * v x)).normSq := by
    have s1 := rSum_eqv_congr l fun x _ => rSum_eqv_congr l fun y _ => hlag_pt x y
    have s2 : (rSum l fun x => rSum l fun y =>
          (u x).normSq * (v y).normSq + (u y).normSq * (v x).normSq - QRat.ofNat 2 * (u x * v x * (u y * v y).conj).re) ≈q
        (rSum l fun x => rSum l fun y => (u x).normSq * (v y).normSq + (u y).normSq * (v x).normSq) -
        (rSum l fun x => rSum l fun y => QRat.ofNat 2 * (u x * v x * (u y * v y).conj).re) :=
      QRat.eqv_trans
        (rSum_eqv_congr l fun x _ => rSum_sub l (fun y => (u x).normSq * (v y).normSq + (u y).normSq * (v x).normSq)
          (fun y => QRat.ofNat 2 * (u x * v x * (u y * v y).conj).re))
        (rSum_sub l (fun x => rSum l fun y => (u x).normSq * (v y).normSq + (u y).normSq * (v x).normSq)
          (fun x => rSum l fun y => QRat.ofNat 2 * (u x * v x * (u y * v y).conj).re))
    have hA : rSum l (fun x => rSum l (fun y => (u x).normSq * (v y).normSq + (u y).normSq * (v x).normSq)) ≈q
        QRat.ofNat 2 * (rSum l (fun x => (u x).normSq) * rSum l (fun x => (v x).normSq)) := by
      have p1 : (rSum l fun x => rSum l fun y => (u x).normSq * (v y).normSq + (u y).normSq * (v x).normSq) ≈q
          (rSum l fun x => rSum l fun y => (u x).normSq * (v y).normSq) +
          (rSum l fun x => rSum l fun y => (u y).normSq * (v x).normSq) :=
        QRat.eqv_trans
          (rSum_eqv_congr l fun x _ => rSum_add l (fun y => (u x).normSq * (v y).normSq) (fun y => (u y).normSq * (v x).normSq))
          (rSum_add l (fun x => rSum l fun y => (u x).normSq * (v y).normSq) (fun x => rSum l fun y => (u y).normSq * (v x).normSq))
      have p2 : rSum l (fun x => rSum l (fun y => (u x).normSq * (v y).normSq)) ≈q
          rSum l (fun x => (u x).normSq) * rSum l (fun x => (v x).normSq) :=
        QRat.eqv_trans (rSum_eqv_congr l fun x _ => rSum_mul_left l (u x).normSq (fun y => (v y).normSq))
          (QRat.eqv_trans (rSum_eqv_congr l fun x _ => QRat.mul_comm_eqv _ _)
            (QRat.eqv_trans (rSum_mul_left l _ _) (QRat.mul_comm_eqv _ _)))
      have p3 : rSum l (fun x => rSum l (fun y => (u y).normSq * (v x).normSq)) ≈q
          rSum l (fun x => (u x).normSq) * rSum l (fun x => (v x).normSq) :=
        QRat.eqv_trans (rSum_swap l l _) p2
      have h2x : ∀ q : QRat, q + q ≈q QRat.ofNat 2 * q := fun q => by
        unfold QRat.eqv QRat.ofNat
        change (q.num * (q.den : Int) + q.num * (q.den : Int)) * ((1 * q.den : Nat) : Int) =
          (2 * q.num) * ((q.den * q.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact QRat.eqv_trans p1 (QRat.eqv_trans (QRat.eqv_add_congr p2 p3) (h2x _))
    have hB : rSum l (fun x => rSum l (fun y => QRat.ofNat 2 * ((u x * v x) * (u y * v y).conj).re)) ≈q
        QRat.ofNat 2 * (gSum l (fun x => u x * v x)).normSq := by
      have p1 : (rSum l fun x => rSum l fun y => QRat.ofNat 2 * (u x * v x * (u y * v y).conj).re) ≈q
          QRat.ofNat 2 * rSum l (fun x => rSum l fun y => (u x * v x * (u y * v y).conj).re) :=
        QRat.eqv_trans
          (rSum_eqv_congr l fun x _ => rSum_mul_left l (QRat.ofNat 2) (fun y => (u x * v x * (u y * v y).conj).re))
          (rSum_mul_left l (QRat.ofNat 2) (fun x => rSum l fun y => (u x * v x * (u y * v y).conj).re))
      exact QRat.eqv_trans p1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (normSq_gSum_expand l (fun x => u x * v x))))
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_sub_congr hA hB))
  have hge0 := QRat.le_of_eqv_right hsum_nn hsum_eq
  let P := (gSum l (fun x => u x * v x)).normSq
  let Q := rSum l (fun x => (u x).normSq) * rSum l (fun x => (v x).normSq)
  unfold QRat.zero QRat.ofInt QRat.ofNat at hge0
  change 0 * (((1 * Q.den) * (1 * P.den) : Nat) : Int) ≤
    ((2 * Q.num) * ((1 * P.den : Nat) : Int) - (2 * P.num) * ((1 * Q.den : Nat) : Int)) * 1 at hge0
  change P.num * (Q.den : Int) ≤ Q.num * (P.den : Int)
  simp only [Int.natCast_mul, Int.natCast_one] at hge0; grind

/-- Exact `QRat` Rademacher sum `∑_j (-1)^{bit_j(u)} q_j`. -/
def rademacherSumQRat : List QRat → Nat → QRat
  | [], _ => QRat.zero
  | q :: qs, u => (if u % 2 = 0 then q else -q) + rademacherSumQRat qs (u / 2)

/-- **Exact `QRat` All-`r` Rademacher Khintchine Inequality (`rademacher_khintchine_qrat`)**:
    `∑_{u < 2^d} (rademacherSumQRat cs u)^(2r) ≤ 2^d * (2r)^r * (∑ c_j^2)^r`! -/
theorem rademacher_khintchine_qrat (cs : List QRat) (r : Nat) :
    rSum (List.range (2 ^ cs.length)) (fun u => qpow (rademacherSumQRat cs u) (2 * r)) ≤
    QRat.ofNat (2 ^ cs.length * (2 * r) ^ r) * qpow (rSum cs (fun q => q * q)) r := by
  let D := listCommonDen cs
  have hD_pos : 0 < D := listCommonDen_pos cs
  let csInt : List Int := cs.map (fun q => q.num * ((D / q.den : Nat) : Int))
  have hlen : csInt.length = cs.length := List.length_map ..
  have hrad_D : ∀ (qs : List QRat) (u : Nat), (∀ q ∈ qs, q.den ∣ D) →
      rademacherSumQRat qs u * QRat.ofNat D ≈q
      QRat.ofInt (rademacherSum (qs.map (fun q => q.num * ((D / q.den : Nat) : Int))) u) := by
    intro qs; induction qs with
    | nil =>
      intro u _; unfold rademacherSumQRat rademacherSum QRat.eqv QRat.zero QRat.ofNat QRat.ofInt
      change (0 * (D : Int)) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
    | cons q t iht =>
      intro u hdvd
      simp only [rademacherSumQRat, List.map_cons, rademacherSum]
      have hdist : ∀ a b c : QRat, (a + b) * c ≈q a * c + b * c := fun a b c =>
        QRat.eqv_trans (QRat.mul_comm_eqv _ _)
          (QRat.eqv_trans (QRat.mul_add_eqv c a b) (QRat.eqv_add_congr (QRat.mul_comm_eqv _ _) (QRat.mul_comm_eqv _ _)))
      have hq := qrat_mul_commonDen_eqv (hdvd q (List.mem_cons_self ..))
      have hhead : (if u % 2 = 0 then q else -q) * QRat.ofNat D ≈q
          QRat.ofInt (if u % 2 = 0 then q.num * ((D / q.den : Nat) : Int) else -(q.num * ((D / q.den : Nat) : Int))) := by
        by_cases hev : u % 2 = 0
        · simp only [hev, ↓reduceIte]; exact hq
        · simp only [hev, ↓reduceIte]
          have hneg : (-q) * QRat.ofNat D ≈q -(q * QRat.ofNat D) := by
            unfold QRat.eqv QRat.ofNat
            change ((-q.num) * (D : Int)) * ((q.den * 1 : Nat) : Int) = (-(q.num * (D : Int))) * ((q.den * 1 : Nat) : Int); grind
          exact QRat.eqv_trans hneg (QRat.eqv_trans (QRat.eqv_neg_congr hq) (by
            unfold QRat.eqv QRat.ofInt; change (-(q.num * ((D / q.den : Nat) : Int))) * 1 = (-(q.num * ((D / q.den : Nat) : Int))) * 1; rfl))
      have htail := iht (u / 2) (fun x hx => hdvd x (List.mem_cons_of_mem q hx))
      have hadd_i : ∀ x y : Int, QRat.ofInt x + QRat.ofInt y ≈q QRat.ofInt (x + y) := fun x y => by
        unfold QRat.eqv QRat.ofInt; change (x * 1 + y * 1) * 1 = (x + y) * ((1 * 1 : Nat) : Int); grind
      exact QRat.eqv_trans (hdist _ _ _) (QRat.eqv_trans (QRat.eqv_add_congr hhead htail) (hadd_i _ _))
  have hsq_D : rSum cs (fun q => q * q) * QRat.ofNat (D * D) ≈q QRat.ofInt (sumInt csInt (fun c => c ^ 2)) := by
    have hgen : ∀ (qs : List QRat), (∀ q ∈ qs, q.den ∣ D) →
        rSum qs (fun q => q * q) * QRat.ofNat (D * D) ≈q
        QRat.ofInt (sumInt (qs.map (fun q => q.num * ((D / q.den : Nat) : Int))) (fun c => c ^ 2)) := by
      intro qs; induction qs with
      | nil =>
        intro _; unfold rSum sumInt QRat.eqv QRat.zero QRat.ofNat QRat.ofInt
        change (0 * ((D * D : Nat) : Int)) * 1 = 0 * ((1 * 1 : Nat) : Int); grind
      | cons q t iht =>
        intro hdvd
        simp only [rSum, List.map_cons, sumInt]
        have hdist : ∀ a b c : QRat, (a + b) * c ≈q a * c + b * c := fun a b c =>
          QRat.eqv_trans (QRat.mul_comm_eqv _ _)
            (QRat.eqv_trans (QRat.mul_add_eqv c a b) (QRat.eqv_add_congr (QRat.mul_comm_eqv _ _) (QRat.mul_comm_eqv _ _)))
        have hq := qrat_mul_commonDen_eqv (hdvd q (List.mem_cons_self ..))
        have hq2 : (q * q) * QRat.ofNat (D * D) ≈q QRat.ofInt ((q.num * ((D / q.den : Nat) : Int)) ^ 2) := by
          have hs1 : (q * q) * QRat.ofNat (D * D) ≈q (q * QRat.ofNat D) * (q * QRat.ofNat D) := by
            unfold QRat.eqv QRat.ofNat
            change ((q.num * q.num) * ((D * D : Nat) : Int)) * (((q.den * 1) * (q.den * 1) : Nat) : Int) =
              ((q.num * (D : Int)) * (q.num * (D : Int))) * (((q.den * q.den) * 1 : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
          refine QRat.eqv_trans hs1 (QRat.eqv_trans (QRat.eqv_mul_congr hq hq) ?_)
          unfold QRat.eqv QRat.ofInt
          rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
          change ((q.num * ((D / q.den : Nat) : Int)) * (q.num * ((D / q.den : Nat) : Int))) * 1 =
            ((q.num * ((D / q.den : Nat) : Int)) * (q.num * ((D / q.den : Nat) : Int))) * ((1 * 1 : Nat) : Int); grind
        have htail := iht (fun x hx => hdvd x (List.mem_cons_of_mem q hx))
        have hadd_i : ∀ x y : Int, QRat.ofInt x + QRat.ofInt y ≈q QRat.ofInt (x + y) := fun x y => by
          unfold QRat.eqv QRat.ofInt; change (x * 1 + y * 1) * 1 = (x + y) * ((1 * 1 : Nat) : Int); grind
        exact QRat.eqv_trans (hdist _ _ _) (QRat.eqv_trans (QRat.eqv_add_congr hq2 htail) (hadd_i _ _))
    exact hgen cs (fun q hq => dvd_listCommonDen hq)
  -- Lift LHS and RHS multiplied by D^(2r) to pure-Int rademacher_khintchine_simple_int!
  have hLHS : QRat.ofNat (D ^ (2 * r)) * rSum (List.range (2 ^ cs.length)) (fun u => qpow (rademacherSumQRat cs u) (2 * r)) ≈q
      QRat.ofInt (sumInt (List.range (2 ^ cs.length)) (fun u => rademacherSum csInt u ^ (2 * r))) := by
    have s1 := QRat.eqv_symm (rSum_mul_left (List.range (2 ^ cs.length)) (QRat.ofNat (D ^ (2 * r)))
      (fun u => qpow (rademacherSumQRat cs u) (2 * r)))
    have s2 := rSum_eqv_congr (List.range (2 ^ cs.length)) fun u _ => by
      have hu := hrad_D cs u (fun q hq => dvd_listCommonDen hq)
      exact QRat.eqv_trans (QRat.mul_comm_eqv _ _)
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (qpow_ofNat_eqv D (2 * r))))
          (QRat.eqv_trans (QRat.eqv_symm (qpow_mul_eqv (rademacherSumQRat cs u) (QRat.ofNat D) (2 * r)))
            (QRat.eqv_trans (qpow_eqv_congr hu (2 * r)) (qpow_ofInt_eqv _ (2 * r)))))
    have hsi : ∀ (l : List Nat) (f : Nat → Int), rSum l (fun x => QRat.ofInt (f x)) ≈q QRat.ofInt (sumInt l f) := by
      intro l f; induction l with
      | nil => exact QRat.eqv_refl _
      | cons a t ih =>
        simp only [rSum, sumInt]
        refine QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) ih) ?_
        unfold QRat.eqv QRat.ofInt; change (f a * 1 + sumInt t f * 1) * 1 = (f a + sumInt t f) * ((1 * 1 : Nat) : Int); grind
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (hsi _ _))
  have hRHS : QRat.ofNat (D ^ (2 * r)) * (QRat.ofNat (2 ^ cs.length * (2 * r) ^ r) * qpow (rSum cs (fun q => q * q)) r) ≈q
      QRat.ofInt (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (sumInt csInt (fun c => c ^ 2)) ^ r) := by
    have hD2r : D ^ (2 * r) = (D * D) ^ r := by rw [← Nat.pow_two, ← Nat.pow_mul]
    have hs1 : QRat.ofNat (D ^ (2 * r)) * (QRat.ofNat (2 ^ cs.length * (2 * r) ^ r) * qpow (rSum cs (fun q => q * q)) r) ≈q
        QRat.ofNat (2 ^ cs.length * (2 * r) ^ r) * (qpow (rSum cs (fun q => q * q)) r * QRat.ofNat ((D * D) ^ r)) := by
      let S := qpow (rSum cs (fun q => q * q)) r; rw [hD2r]; unfold QRat.eqv QRat.ofNat
      change ((((D * D) ^ r : Nat) : Int) * (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * S.num)) * ((1 * (S.den * 1) : Nat) : Int) =
        (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (S.num * (((D * D) ^ r : Nat) : Int))) * ((1 * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hs2 : qpow (rSum cs (fun q => q * q)) r * QRat.ofNat ((D * D) ^ r) ≈q
        QRat.ofInt ((sumInt csInt (fun c => c ^ 2)) ^ r) :=
      QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm (qpow_ofNat_eqv (D * D) r)))
        (QRat.eqv_trans (QRat.eqv_symm (qpow_mul_eqv _ (QRat.ofNat (D * D)) r))
          (QRat.eqv_trans (qpow_eqv_congr hsq_D r) (qpow_ofInt_eqv _ r)))
    refine QRat.eqv_trans hs1 (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hs2) ?_)
    unfold QRat.eqv QRat.ofNat QRat.ofInt
    change (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (sumInt csInt (fun c => c ^ 2)) ^ r) * 1 =
      (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (sumInt csInt (fun c => c ^ 2)) ^ r) * ((1 * 1 : Nat) : Int); grind
  have hkh := rademacher_khintchine_simple_int csInt r
  rw [hlen] at hkh
  have hq_int : QRat.ofInt (sumInt (List.range (2 ^ cs.length)) (fun u => rademacherSum csInt u ^ (2 * r))) ≤
      QRat.ofInt (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (sumInt csInt (fun c => c ^ 2)) ^ r) := by
    change (sumInt (List.range (2 ^ cs.length)) (fun u => rademacherSum csInt u ^ (2 * r))) * 1 ≤
      (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (sumInt csInt (fun c => c ^ 2)) ^ r) * 1
    omega
  have hD2r_pos : QRat.zero < QRat.ofNat (D ^ (2 * r)) := by
    unfold QRat.zero QRat.ofInt QRat.ofNat
    change (0 : Int) * 1 < ((D ^ (2 * r) : Nat) : Int) * 1
    have := Nat.pow_pos hD_pos (n := 2 * r); omega
  exact qrat_le_of_mul_pos_left hD2r_pos (QRat.le_of_eqv_left hLHS (QRat.le_of_eqv_right hq_int (QRat.eqv_symm hRHS)))

/-! ### Section 4: All-Prime `p ≥ 2` Khintchine–Rudin on `𝔽_p`-Independent Characters -/

/-- Exact signed difference sum on `𝔽_p^d × 𝔽_p^d` with sign mask `s < 2 ^ d`. -/
def fpSymmSum (ω : GaussRat) (p : Nat) : List GaussRat → Nat → Nat → Nat → GaussRat
  | [], _, _, _ => GaussRat.zero
  | c :: cs, s, u, v =>
    let diff := c * (χ ω p (u % p) - χ ω p (v % p))
    (if s % 2 = 0 then diff else GaussRat.zero - diff) + fpSymmSum ω p cs (s / 2) (u / p) (v / p)

/-- Exact base-`p` character linear form `Z(u) = ∑_{j < d} c_j * χ(u_j)` on `𝔽_p^d`. -/
def fpCharForm (ω : GaussRat) (p : Nat) : List GaussRat → Nat → GaussRat
  | [], _ => GaussRat.zero
  | c :: cs, u => c * χ ω p (u % p) + fpCharForm ω p cs (u / p)

theorem fpCharForm_eq_gSum (ω : GaussRat) (p : Nat) :
    ∀ (cs : List GaussRat) (u : Nat),
      fpCharForm ω p cs u ≈g
      gSum (List.range cs.length) (fun j => cs.getD j GaussRat.zero * χ ω p (fpCoord p u j)) := by
  intro cs; induction cs with
  | nil => intro _; exact GaussRat.eqv_refl _
  | cons c t iht =>
    intro u
    have hrg : ∀ m, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
      intro m; induction m with
      | zero => rfl
      | succ k ihk =>
        calc List.range (k + 2) = List.range (k + 1) ++ [k + 1] := List.range_succ
          _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ihk]
          _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
          _ = 0 :: (List.range k ++ [k]).map (· + 1) := by rw [List.map_append]; rfl
          _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]
    simp only [fpCharForm, List.length_cons, hrg, gSum, List.getD_cons_zero]
    have h0 : fpCoord p u 0 = u % p := by unfold fpCoord; simp
    rw [h0]
    refine GaussRat.eqv_add_congr (GaussRat.eqv_refl _) ?_
    refine GaussRat.eqv_trans (iht (u / p)) ?_
    have hmap : ∀ (l : List Nat) (g : Nat → Nat) (F : Nat → GaussRat),
        gSum (l.map g) F = gSum l (fun x => F (g x)) := by
      intro l g F; induction l with | nil => rfl | cons a ts ih => simp [gSum, ih]
    rw [hmap]
    apply gSum_eqv_congr; intro j _
    simp only [List.getD_cons_succ]
    have hc : fpCoord p (u / p) j = fpCoord p u (j + 1) := by
      unfold fpCoord; rw [Nat.pow_succ, Nat.mul_comm (p ^ j) p, ← Nat.div_div_eq_div_mul]
    rw [hc]; exact GaussRat.eqv_refl _

theorem fpSymmSum_zero (ω : GaussRat) (p : Nat) :
    ∀ (cs : List GaussRat) (u v : Nat),
      fpSymmSum ω p cs 0 u v ≈g fpCharForm ω p cs u - fpCharForm ω p cs v := by
  intro cs; induction cs with
  | nil => intro _ _; exact ⟨by change QRat.zero ≈q QRat.zero - QRat.zero; decide, by change QRat.zero ≈q QRat.zero - QRat.zero; decide⟩
  | cons c t iht =>
    intro u v
    simp only [fpSymmSum, fpCharForm, show (0 : Nat) % 2 = 0 from rfl, ↓reduceIte, show (0 : Nat) / 2 = 0 from rfl]
    have hsub_add : ∀ a b c d : GaussRat, (a - b) + (c - d) ≈g (a + c) - (b + d) := by
      intro a b c d
      have hq : ∀ p1 q1 r1 s1 : QRat, (p1 - q1) + (r1 - s1) ≈q (p1 + r1) - (q1 + s1) := by
        intro p1 q1 r1 s1; unfold QRat.eqv
        change ((p1.num * (q1.den : Int) - q1.num * (p1.den : Int)) * ((r1.den * s1.den : Nat) : Int) +
            (r1.num * (s1.den : Int) - s1.num * (r1.den : Int)) * ((p1.den * q1.den : Nat) : Int)) *
            (((p1.den * r1.den) * (q1.den * s1.den) : Nat) : Int) =
          ((p1.num * (r1.den : Int) + r1.num * (p1.den : Int)) * ((q1.den * s1.den : Nat) : Int) -
            (q1.num * (s1.den : Int) + s1.num * (q1.den : Int)) * ((p1.den * r1.den : Nat) : Int)) *
            (((p1.den * q1.den) * (r1.den * s1.den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      exact ⟨hq .., hq ..⟩
    exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.mul_sub_eqv c _ _) (iht (u / p) (v / p))) (hsub_add ..)

/-- Base-`p` digit split for `rSum` over `List.range (p ^ (d + 1))`. -/
theorem rSum_pow_succ_split {p : Nat} (hp : 1 ≤ p) (d : Nat) (F : Nat → QRat) :
    rSum (List.range (p ^ (d + 1))) F ≈q
    rSum (List.range p) (fun a => rSum (List.range (p ^ d)) (fun u' => F (a + p * u'))) := by
  let pairs := (List.range p).flatMap (fun a => (List.range (p ^ d)).map (fun u' => (a, u')))
  let Φ : Nat × Nat → Nat := fun au => au.1 + p * au.2
  have hnd_pairs : pairs.Nodup := by
    dsimp only [pairs]
    have hgen : ∀ l : List Nat, l.Nodup → (l.flatMap (fun a => (List.range (p ^ d)).map (fun u' => (a, u')))).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a ts ih =>
        intro hnd; rw [List.nodup_cons] at hnd; simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd.2, ?_⟩
        · have hnd_r : (List.range (p ^ d)).Nodup := List.nodup_range
          clear ih hnd; generalize List.range (p ^ d) = xs at hnd_r ⊢
          induction xs with
          | nil => exact List.nodup_nil
          | cons b bs ihb =>
            rw [List.nodup_cons] at hnd_r; simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ihb hnd_r.2⟩
            rw [List.mem_map] at hm; rcases hm with ⟨y, hy, he⟩; exact hnd_r.1 ((Prod.mk.inj he).2 ▸ hy)
        · intro p1 hp1 p2 hp2 heq; subst heq
          simp only [List.mem_map] at hp1; simp only [List.mem_flatMap, List.mem_map] at hp2
          rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨a2, ha2, _, _, he⟩; exact hnd.1 ((Prod.mk.inj he).1 ▸ ha2)
    exact hgen _ List.nodup_range
  have hnd_map : (pairs.map Φ).Nodup := by
    have hinj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, Φ p1 = Φ p2 → p1 = p2 := by
      intro ⟨a1, u1⟩ h1 ⟨a2, u2⟩ h2 heq
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range] at h1 h2
      rcases h1 with ⟨_, ha1, _, _, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
      rcases h2 with ⟨_, ha2, _, _, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
      dsimp only [Φ] at heq
      have hmod := congrArg (· % p) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod
      subst hmod
      have hdiv := congrArg (· / p) heq
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt ha1, Nat.zero_add, Nat.zero_add] at hdiv
      rw [hdiv]
    have hmap_nd : ∀ (xs : List (Nat × Nat)), xs.Nodup → (∀ p1 ∈ xs, ∀ p2 ∈ xs, Φ p1 = Φ p2 → p1 = p2) →
        (xs.map Φ).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; exact List.nodup_nil
      | cons x ts iht =>
        intro hnd hj; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, iht hnd.2 (fun p1 h1 p2 h2 => hj p1 (List.mem_cons_of_mem x h1) p2 (List.mem_cons_of_mem x h2))⟩
        rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hfy⟩
        exact hnd.1 ((hj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hfy.symm) ▸ hy)
    exact hmap_nd pairs hnd_pairs hinj
  have hperm : (pairs.map Φ).Perm (List.range (p ^ (d + 1))) :=
    (List.perm_ext_iff_of_nodup hnd_map List.nodup_range).mpr fun x => by
      constructor
      · intro hx; rw [List.mem_map] at hx; rcases hx with ⟨⟨a, u'⟩, hm, rfl⟩
        simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range] at hm
        rcases hm with ⟨a0, ha, u0, hu', he⟩; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        rw [List.mem_range, Nat.pow_succ, Nat.mul_comm]
        have hle : p * (u0 + 1) ≤ p * p ^ d := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle; dsimp only [Φ]; omega
      · intro hx; rw [List.mem_range] at hx; rw [List.mem_map]
        refine ⟨(x % p, x / p), ?_, ?_⟩
        · simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨x % p, Nat.mod_lt x (by omega), x / p, ?_, rfl⟩
          rw [Nat.pow_succ] at hx; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
        · dsimp only [Φ]; rw [Nat.add_comm]; exact Nat.div_add_mod x p
  have hr1 := rSum_perm_eqv hperm.symm F
  rw [rSum_map] at hr1
  have hflat : ∀ l : List Nat,
      rSum (l.flatMap (fun a => (List.range (p ^ d)).map (fun u' => (a, u')))) (fun au => F (Φ au)) ≈q
      rSum l (fun a => rSum (List.range (p ^ d)) (fun u' => F (a + p * u'))) := by
    intro l; induction l with
    | nil => exact QRat.eqv_refl _
    | cons a ts ih =>
      simp only [List.flatMap_cons, rSum]
      have ha := rSum_append ((List.range (p ^ d)).map (fun u' => (a, u')))
        (ts.flatMap (fun a => (List.range (p ^ d)).map (fun u' => (a, u')))) (fun au => F (Φ au))
      rw [rSum_map] at ha
      exact QRat.eqv_trans ha (QRat.eqv_add_congr (QRat.eqv_refl _) ih)
  exact QRat.eqv_trans hr1 (hflat (List.range p))

/-- Coordinate-swap invariance: for EVERY sign mask `s < 2^d`, the `(2r)`-th moment of
    `fpSymmSum ω p cs s u v` over `(u, v) ∈ [0, p^d)²` equals that at `s = 0`! -/
theorem rSum_fpSymmSum_invariance (ω : GaussRat) {p : Nat} (hp : 1 ≤ p) :
    ∀ (cs : List GaussRat) (Ψ : GaussRat → QRat), (∀ a b, a ≈g b → Ψ a ≈q Ψ b) → ∀ (s : Nat),
      rSum (List.range (p ^ cs.length)) (fun u => rSum (List.range (p ^ cs.length)) (fun v => Ψ (fpSymmSum ω p cs s u v))) ≈q
      rSum (List.range (p ^ cs.length)) (fun u => rSum (List.range (p ^ cs.length)) (fun v => Ψ (fpSymmSum ω p cs 0 u v))) := by
  intro cs; induction cs with
  | nil => intro _ _ _; exact QRat.eqv_refl _
  | cons c t iht =>
    intro Ψ hΨ s
    have hsplit : ∀ (s0 : Nat),
        rSum (List.range (p ^ (c :: t).length)) (fun u => rSum (List.range (p ^ (c :: t).length)) (fun v => Ψ (fpSymmSum ω p (c :: t) s0 u v))) ≈q
        rSum (List.range p) (fun a => rSum (List.range p) (fun b =>
          rSum (List.range (p ^ t.length)) (fun u' => rSum (List.range (p ^ t.length)) (fun v' =>
            Ψ ((if s0 % 2 = 0 then c * (χ ω p a - χ ω p b) else GaussRat.zero - c * (χ ω p a - χ ω p b)) +
               fpSymmSum ω p t (s0 / 2) u' v'))))) := by
      intro s0
      rw [List.length_cons]
      have s1 := rSum_pow_succ_split hp t.length (fun u => rSum (List.range (p ^ (t.length + 1))) (fun v => Ψ (fpSymmSum ω p (c :: t) s0 u v)))
      have s2 := rSum_eqv_congr (List.range p) fun a ha => by
        rw [List.mem_range] at ha
        have p1 := rSum_eqv_congr (List.range (p ^ t.length)) fun u' _ =>
          rSum_pow_succ_split hp t.length (fun v => Ψ (fpSymmSum ω p (c :: t) s0 (a + p * u') v))
        have p2 := QRat.eqv_trans p1 (rSum_swap (List.range (p ^ t.length)) (List.range p) _)
        refine QRat.eqv_trans p2 (rSum_eqv_congr (List.range p) fun b hb => by
          rw [List.mem_range] at hb
          exact rSum_eqv_congr (List.range (p ^ t.length)) fun u' _ =>
            rSum_eqv_congr (List.range (p ^ t.length)) fun v' _ => by
              have hma : (a + p * u') % p = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
              have hmb : (b + p * v') % p = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
              have hda : (a + p * u') / p = u' := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
              have hdb : (b + p * v') / p = v' := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
              simp only [fpSymmSum, hma, hmb, hda, hdb]; exact QRat.eqv_refl _)
      exact QRat.eqv_trans s1 s2
    refine QRat.eqv_trans (hsplit s) (QRat.eqv_trans ?_ (QRat.eqv_symm (hsplit 0)))
    by_cases hev : s % 2 = 0
    · apply rSum_eqv_congr; intro a _
      apply rSum_eqv_congr; intro b _
      simp only [hev, ↓reduceIte, show (0 : Nat) % 2 = 0 from rfl, show (0 : Nat) / 2 = 0 from rfl]
      exact iht (fun z => Ψ (c * (χ ω p a - χ ω p b) + z))
        (fun z1 z2 hz => hΨ _ _ (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) hz)) (s / 2)
    · refine QRat.eqv_trans (rSum_swap (List.range p) (List.range p) _) ?_
      apply rSum_eqv_congr; intro b _
      apply rSum_eqv_congr; intro a _
      simp only [hev, ↓reduceIte, show (0 : Nat) % 2 = 0 from rfl, show (0 : Nat) / 2 = 0 from rfl]
      have hneg : GaussRat.zero - c * (χ ω p a - χ ω p b) ≈g c * (χ ω p b - χ ω p a) := by
        have h1 : ∀ z : GaussRat, GaussRat.zero - z ≈g ⟨-z.re, -z.im⟩ := fun z => by
          constructor
          · unfold GaussRat.zero QRat.zero QRat.ofInt QRat.eqv; change (0 * (z.re.den : Int) - z.re.num * 1) * (z.re.den : Int) = (-z.re.num) * ((1 * z.re.den : Nat) : Int); grind
          · unfold GaussRat.zero QRat.zero QRat.ofInt QRat.eqv; change (0 * (z.im.den : Int) - z.im.num * 1) * (z.im.den : Int) = (-z.im.num) * ((1 * z.im.den : Nat) : Int); grind
        have h2 : ∀ x y : GaussRat, ⟨-(x - y).re, -(x - y).im⟩ ≈g y - x := fun x y => by
          have hq : ∀ p1 q1 : QRat, -(p1 - q1) ≈q q1 - p1 := fun p1 q1 => by
            unfold QRat.eqv; change (-(p1.num * (q1.den : Int) - q1.num * (p1.den : Int))) * ((q1.den * p1.den : Nat) : Int) =
              (q1.num * (p1.den : Int) - p1.num * (q1.den : Int)) * ((p1.den * q1.den : Nat) : Int)
            simp only [Int.natCast_mul]; grind
          exact ⟨hq .., hq ..⟩
        have h3 := GaussRat.eqv_trans (GaussRat.eqv_sub_congr (GaussRat.eqv_refl GaussRat.zero) (GaussRat.mul_sub_eqv c (χ ω p a) (χ ω p b)))
          (GaussRat.eqv_trans (h1 _) (h2 _ _))
        exact GaussRat.eqv_trans h3 (GaussRat.eqv_symm (GaussRat.mul_sub_eqv c (χ ω p b) (χ ω p a)))
      have hcongr : (rSum (List.range (p ^ t.length)) fun u' =>
            rSum (List.range (p ^ t.length)) fun v' =>
              Ψ ((GaussRat.zero - c * (χ ω p a - χ ω p b)) + fpSymmSum ω p t (s / 2) u' v')) ≈q
          (rSum (List.range (p ^ t.length)) fun u' =>
            rSum (List.range (p ^ t.length)) fun v' =>
              Ψ ((c * (χ ω p b - χ ω p a)) + fpSymmSum ω p t (s / 2) u' v')) :=
        rSum_eqv_congr (List.range (p ^ t.length)) fun u' _ =>
          rSum_eqv_congr (List.range (p ^ t.length)) fun v' _ =>
            hΨ _ _ (GaussRat.eqv_add_congr hneg (GaussRat.eqv_refl _))
      exact QRat.eqv_trans hcongr
        (iht (fun z => Ψ (c * (χ ω p b - χ ω p a) + z))
          (fun z1 z2 hz => hΨ _ _ (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) hz)) (s / 2))

/-- Exact real/imaginary projection of `fpSymmSum` as `rademacherSumQRat`! -/
def fpSymmTerms (ω : GaussRat) (p : Nat) : List GaussRat → Nat → Nat → List GaussRat
  | [], _, _ => []
  | c :: cs, u, v => c * (χ ω p (u % p) - χ ω p (v % p)) :: fpSymmTerms ω p cs (u / p) (v / p)

theorem fpSymmTerms_length (ω : GaussRat) (p : Nat) :
    ∀ (cs : List GaussRat) (u v : Nat), (fpSymmTerms ω p cs u v).length = cs.length
  | [], _, _ => rfl
  | _ :: t, u, v => by simp [fpSymmTerms, fpSymmTerms_length ω p t (u / p) (v / p)]

theorem fpSymmSum_re_im_eqv (ω : GaussRat) (p : Nat) :
    ∀ (cs : List GaussRat) (s u v : Nat),
      (fpSymmSum ω p cs s u v).re ≈q rademacherSumQRat ((fpSymmTerms ω p cs u v).map GaussRat.re) s ∧
      (fpSymmSum ω p cs s u v).im ≈q rademacherSumQRat ((fpSymmTerms ω p cs u v).map GaussRat.im) s := by
  intro cs; induction cs with
  | nil => intro _ _ _; exact ⟨QRat.eqv_refl _, QRat.eqv_refl _⟩
  | cons c t iht =>
    intro s u v
    simp only [fpSymmSum, fpSymmTerms, List.map_cons, rademacherSumQRat]
    have h0sub : ∀ q : QRat, QRat.zero - q ≈q -q := fun q => by
      unfold QRat.zero QRat.ofInt QRat.eqv
      change (0 * (q.den : Int) - q.num * 1) * (q.den : Int) = (-q.num) * ((1 * q.den : Nat) : Int); grind
    have hrec := iht (s / 2) (u / p) (v / p)
    by_cases hev : s % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact ⟨QRat.eqv_add_congr (QRat.eqv_refl _) hrec.1, QRat.eqv_add_congr (QRat.eqv_refl _) hrec.2⟩
    · simp only [hev, ↓reduceIte]
      exact ⟨QRat.eqv_add_congr (h0sub _) hrec.1, QRat.eqv_add_congr (h0sub _) hrec.2⟩

/-- Pointwise Rademacher moment bound on `fpSymmSum` for fixed `(u, v)`! -/
theorem rSum_fpSymmSum_rademacher_bound {ω : GaussRat} (hunit : ω.normSq ≈q QRat.one)
    (p : Nat) (cs : List GaussRat) (r u v : Nat) :
    rSum (List.range (2 ^ cs.length)) (fun s => qpow (fpSymmSum ω p cs s u v).normSq r) ≤
    QRat.ofNat (2 * 2 ^ cs.length * (16 * r) ^ r) * qpow (rSum cs (fun c => c.normSq)) r := by
  let ts := fpSymmTerms ω p cs u v
  let reL := ts.map GaussRat.re
  let imL := ts.map GaussRat.im
  have hre_len : reL.length = cs.length := by simp [reL, ts, fpSymmTerms_length]
  have him_len : imL.length = cs.length := by simp [imL, ts, fpSymmTerms_length]
  -- Split |Z|^{2r} = (re^2 + im^2)^r ≤ 2^r * (re^{2r} + im^{2r})!
  have hpt : ∀ s ∈ List.range (2 ^ cs.length),
      qpow (fpSymmSum ω p cs s u v).normSq r ≤
      QRat.ofNat (2 ^ r) * (qpow (rademacherSumQRat reL s) (2 * r) + qpow (rademacherSumQRat imL s) (2 * r)) := by
    intro s _
    have hri := fpSymmSum_re_im_eqv ω p cs s u v
    have hns : (fpSymmSum ω p cs s u v).normSq ≈q
        rademacherSumQRat reL s * rademacherSumQRat reL s +
        rademacherSumQRat imL s * rademacherSumQRat imL s :=
      QRat.eqv_add_congr (QRat.eqv_mul_congr hri.1 hri.1) (QRat.eqv_mul_congr hri.2 hri.2)
    have h2r : ∀ q : QRat, qpow (q * q) r ≈q qpow q (2 * r) := by
      intro q; induction r with
      | zero => exact QRat.eqv_refl _
      | succ k ihk =>
        rw [qpow_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, qpow_succ, qpow_succ]
        have s1 := QRat.eqv_mul_congr ihk (QRat.eqv_refl (q * q))
        have s2 : qpow q (2 * k) * (q * q) ≈q (qpow q (2 * k) * q) * q := by
          let A := qpow q (2 * k); unfold QRat.eqv
          change (A.num * (q.num * q.num)) * (((A.den * q.den) * q.den : Nat) : Int) =
            ((A.num * q.num) * q.num) * ((A.den * (q.den * q.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_trans s1 s2
    have hsp := qpow_add_le (QRat.sq_nonneg (rademacherSumQRat reL s)) (QRat.sq_nonneg (rademacherSumQRat imL s)) r
    exact QRat.le_of_eqv_left (qpow_eqv_congr hns r)
      (QRat.le_of_eqv_right hsp (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (h2r _) (h2r _))))
  have hsum1 := QRat.le_of_eqv_right (rSum_le_rSum (List.range (2 ^ cs.length)) hpt)
    (QRat.eqv_trans (rSum_mul_left _ _ _) (QRat.eqv_mul_congr (QRat.eqv_refl _) (rSum_add _ _ _)))
  have hkh_re := rademacher_khintchine_qrat reL r; rw [hre_len] at hkh_re
  have hkh_im := rademacher_khintchine_qrat imL r; rw [him_len] at hkh_im
  -- Bound ∑ re_j^2 ≤ 4 ∑ |c_j|^2 and ∑ im_j^2 ≤ 4 ∑ |c_j|^2!
  have hnorm_sum : ∀ (qs : List GaussRat) (u0 v0 : Nat),
      rSum ((fpSymmTerms ω p qs u0 v0).map GaussRat.re) (fun q => q * q) ≤ QRat.ofNat 4 * rSum qs (fun c => c.normSq) ∧
      rSum ((fpSymmTerms ω p qs u0 v0).map GaussRat.im) (fun q => q * q) ≤ QRat.ofNat 4 * rSum qs (fun c => c.normSq) := by
    intro qs; induction qs with
    | nil =>
      intro _ _; simp only [fpSymmTerms, List.map_nil, rSum]
      have hz : QRat.zero ≈q QRat.ofNat 4 * QRat.zero := by decide
      exact ⟨QRat.le_of_eqv_right (QRat.le_refl _) hz, QRat.le_of_eqv_right (QRat.le_refl _) hz⟩
    | cons c qs' ihq =>
      intro u0 v0; simp only [fpSymmTerms, List.map_cons, rSum]
      have hterm : (c * (χ ω p (u0 % p) - χ ω p (v0 % p))).normSq ≤ QRat.ofNat 4 * c.normSq := by
        have hd : (χ ω p (u0 % p) - χ ω p (v0 % p)).normSq ≤ QRat.ofNat 4 := by
          have h1 := gauss_normSq_sub_le (χ ω p (u0 % p)) (χ ω p (v0 % p))
          have hu1 := χ_normSq hunit p (u0 % p); have hv1 := χ_normSq hunit p (v0 % p)
          have h2 : QRat.ofNat 2 * ((χ ω p (u0 % p)).normSq + (χ ω p (v0 % p)).normSq) ≈q QRat.ofNat 4 :=
            QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr hu1 hv1)) (by decide)
          exact QRat.le_of_eqv_right h1 h2
        exact QRat.le_of_eqv_left (normSq_mul c _)
          (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (GaussRat.normSq_nonneg c) hd) (QRat.mul_comm_eqv _ _))
      have hre_le : (c * (χ ω p (u0 % p) - χ ω p (v0 % p))).re * (c * (χ ω p (u0 % p) - χ ω p (v0 % p))).re ≤
          QRat.ofNat 4 * c.normSq :=
        QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))) hterm
      have him_le : (c * (χ ω p (u0 % p) - χ ω p (v0 % p))).im * (c * (χ ω p (u0 % p) - χ ω p (v0 % p))).im ≤
          QRat.ofNat 4 * c.normSq :=
        QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
          (QRat.add_le_add (QRat.sq_nonneg _) (QRat.le_refl _))) hterm
      have hrec := ihq (u0 / p) (v0 / p)
      exact ⟨QRat.le_of_eqv_right (QRat.add_le_add hre_le hrec.1) (QRat.eqv_symm (QRat.mul_add_eqv _ _ _)),
             QRat.le_of_eqv_right (QRat.add_le_add him_le hrec.2) (QRat.eqv_symm (QRat.mul_add_eqv _ _ _))⟩
  have hns_nn : QRat.zero ≤ rSum cs (fun c => c.normSq) := rSum_nonneg cs (fun c _ => GaussRat.normSq_nonneg c)
  have hre_pow : qpow (rSum reL (fun q => q * q)) r ≤ QRat.ofNat (4 ^ r) * qpow (rSum cs (fun c => c.normSq)) r :=
    QRat.le_of_eqv_right (qpow_le_qpow (rSum_nonneg reL (fun q _ => QRat.sq_nonneg q)) (hnorm_sum cs u v).1 r)
      (QRat.eqv_trans (qpow_mul_eqv (QRat.ofNat 4) _ r) (QRat.eqv_mul_congr (qpow_ofNat_eqv 4 r) (QRat.eqv_refl _)))
  have him_pow : qpow (rSum imL (fun q => q * q)) r ≤ QRat.ofNat (4 ^ r) * qpow (rSum cs (fun c => c.normSq)) r :=
    QRat.le_of_eqv_right (qpow_le_qpow (rSum_nonneg imL (fun q _ => QRat.sq_nonneg q)) (hnorm_sum cs u v).2 r)
      (QRat.eqv_trans (qpow_mul_eqv (QRat.ofNat 4) _ r) (QRat.eqv_mul_congr (qpow_ofNat_eqv 4 r) (QRat.eqv_refl _)))
  have hcomb := QRat.le_trans hsum1
    (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _)
      (QRat.add_le_add
        (QRat.le_trans hkh_re (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hre_pow))
        (QRat.le_trans hkh_im (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) him_pow))))
  refine QRat.le_of_eqv_right hcomb ?_
  let S := qpow (rSum cs (fun c => c.normSq)) r
  unfold QRat.eqv QRat.ofNat
  have hpow16 : 2 ^ r * ((2 ^ cs.length * (2 * r) ^ r) * 4 ^ r) * 2 = 2 * 2 ^ cs.length * (16 * r) ^ r := by
    have h1 : (16 * r) ^ r = 2 ^ r * (2 * r) ^ r * 4 ^ r := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]; congr 1; omega
    rw [h1]; ac_rfl
  change (((2 ^ r : Nat) : Int) * ((((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (((4 ^ r : Nat) : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int) +
      (((2 ^ cs.length * (2 * r) ^ r : Nat) : Int) * (((4 ^ r : Nat) : Int) * S.num)) * ((1 * (1 * S.den) : Nat) : Int))) * ((1 * S.den : Nat) : Int) =
    (((2 * 2 ^ cs.length * (16 * r) ^ r : Nat) : Int) * S.num) * ((1 * ((1 * (1 * S.den)) * (1 * (1 * S.den))) : Nat) : Int)
  rw [← hpow16]; simp only [Int.natCast_mul, Int.natCast_one]; grind

/-- Mean of `fpCharForm` over `𝔽_p^d` is bounded by `d * p^{2d} / E^2 * ∑ |c_j|^2`! -/
theorem fpCharForm_mean_bound {p E : Nat} (hp : IsPrimeNat p) (R : FpRoot p E) :
    ∀ cs : List GaussRat,
      QRat.ofNat (E * E) * (gSum (List.range (p ^ cs.length)) (fpCharForm R.ω p cs)).normSq ≤
      QRat.ofNat (cs.length * p ^ (2 * cs.length)) * rSum cs (fun c => c.normSq) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hp2 : 2 ≤ p := hp.1
  -- Compute gSum (List.range (p^d)) (fpCharForm R.ω p cs) ≈g (∑_{t < p} χ(t)) * ⟨p^(d-1), 0⟩ * (∑_{c ∈ cs} c) (for d ≥ 1)!
  have hsum_eq : ∀ cs : List GaussRat,
      gSum (List.range (p ^ cs.length)) (fpCharForm R.ω p cs) ≈g
      (gSum (List.range p) (fun t => χ R.ω p t)) *
        (⟨QRat.ofNat (p ^ (cs.length - 1)), QRat.zero⟩ * gSum cs id) := by
    intro cs; induction cs with
    | nil =>
      simp only [List.length_nil, Nat.pow_zero, List.range_succ, List.range_zero, List.nil_append,
        gSum, fpCharForm]
      have h0 : (gSum (List.range p) (fun t => χ R.ω p t)) * (⟨QRat.ofNat (p ^ 0), QRat.zero⟩ * GaussRat.zero) ≈g GaussRat.zero :=
        GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) (gauss_mul_zero_eqv _)) (gauss_mul_zero_eqv _)
      exact GaussRat.eqv_trans (GaussRat.add_zero_eqv _) (GaussRat.eqv_symm h0)
    | cons c t iht =>
      rw [List.length_cons]
      have hg_split : ∀ (F : Nat → GaussRat),
          gSum (List.range (p ^ (t.length + 1))) F ≈g
          gSum (List.range p) (fun a => gSum (List.range (p ^ t.length)) (fun u' => F (a + p * u'))) := by
        intro F
        have him : ∀ l (h : Nat → GaussRat), (gSum l h).im ≈q rSum l (fun z => (h z).im) := by
          intro l h; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
        refine ⟨QRat.eqv_trans (gSum_re_eqv _ _) (QRat.eqv_trans (rSum_pow_succ_split hp1 t.length (fun u => (F u).re))
          (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => QRat.eqv_symm (gSum_re_eqv _ _)) (QRat.eqv_symm (gSum_re_eqv _ _)))),
          QRat.eqv_trans (him _ _) (QRat.eqv_trans (rSum_pow_succ_split hp1 t.length (fun u => (F u).im))
          (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => QRat.eqv_symm (him _ _)) (QRat.eqv_symm (him _ _))))⟩
      have s1 := hg_split (fpCharForm R.ω p (c :: t))
      have s2 : gSum (List.range p) (fun a => gSum (List.range (p ^ t.length)) (fun u' => fpCharForm R.ω p (c :: t) (a + p * u'))) ≈g
          gSum (List.range p) (fun a => ⟨QRat.ofNat (p ^ t.length), QRat.zero⟩ * (c * χ R.ω p a) +
            (gSum (List.range p) (fun t => χ R.ω p t)) * (⟨QRat.ofNat (p ^ (t.length - 1)), QRat.zero⟩ * gSum t id)) :=
        gSum_eqv_congr (List.range p) fun a ha => by
          rw [List.mem_range] at ha
          have hpt : gSum (List.range (p ^ t.length)) (fun u' => fpCharForm R.ω p (c :: t) (a + p * u')) ≈g
              gSum (List.range (p ^ t.length)) (fun u' => c * χ R.ω p a + fpCharForm R.ω p t u') :=
            gSum_eqv_congr (List.range (p ^ t.length)) fun u' _ => by
              have hma : (a + p * u') % p = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
              have hda : (a + p * u') / p = u' := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
              simp only [fpCharForm, hma, hda]; exact GaussRat.eqv_refl _
          have hconst : gSum (List.range (p ^ t.length)) (fun _ => c * χ R.ω p a) ≈g
              ⟨QRat.ofNat (p ^ t.length), QRat.zero⟩ * (c * χ R.ω p a) := by
            have hgen : ∀ (l : List Nat) (z : GaussRat), gSum l (fun _ => z) ≈g ⟨QRat.ofNat l.length, QRat.zero⟩ * z := by
              intro l z; induction l with
              | nil =>
                simp only [gSum, List.length_nil]
                exact GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (gauss_mul_zero_eqv _))
              | cons _ ts ih =>
                simp only [gSum, List.length_cons]
                refine GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl z) ih) ?_
                have h1z : z ≈g ⟨QRat.ofNat 1, QRat.zero⟩ * z := GaussRat.eqv_symm (GaussRat.one_mul_eqv z)
                have hadd_r : (⟨QRat.ofNat 1, QRat.zero⟩ : GaussRat) + ⟨QRat.ofNat ts.length, QRat.zero⟩ ≈g
                    ⟨QRat.ofNat (ts.length + 1), QRat.zero⟩ := by
                  constructor
                  · unfold QRat.eqv QRat.ofNat; change (1 * 1 + (ts.length : Int) * 1) * 1 = ((ts.length + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int); omega
                  · change QRat.zero + QRat.zero ≈q QRat.zero; decide
                exact GaussRat.eqv_trans (GaussRat.eqv_add_congr h1z (GaussRat.eqv_refl _))
                  (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.add_mul_eqv _ _ z))
                    (GaussRat.eqv_mul_congr hadd_r (GaussRat.eqv_refl z)))
            have := hgen (List.range (p ^ t.length)) (c * χ R.ω p a); rwa [List.length_range] at this
          exact GaussRat.eqv_trans hpt (GaussRat.eqv_trans (gSum_add _ _ _) (GaussRat.eqv_add_congr hconst iht))
      have s3 := GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 (gSum_add _ _ _))
      -- First term: ∑_{a<p} p^|t| * c * χ(a) = (∑ χ(a)) * (p^|t| * c)
      -- Second term: p * (∑ χ(a)) * (p^(|t|-1) * ∑ t) = (∑ χ(a)) * (p^|t| * ∑ t)
      let Sp := gSum (List.range p) (fun a => χ R.ω p a)
      have hterm1 : gSum (List.range p) (fun a => ⟨QRat.ofNat (p ^ t.length), QRat.zero⟩ * (c * χ R.ω p a)) ≈g
          Sp * (⟨QRat.ofNat (p ^ t.length), QRat.zero⟩ * c) := by
        let Pt : GaussRat := ⟨QRat.ofNat (p ^ t.length), QRat.zero⟩
        have p1 := gSum_eqv_congr (List.range p) fun a _ =>
          GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv Pt c (χ R.ω p a)))
            (GaussRat.mul_comm_eqv (Pt * c) (χ R.ω p a))
        exact GaussRat.eqv_trans p1 (gSum_mul_right (List.range p) (fun a => χ R.ω p a) (Pt * c))
      have hterm2 : gSum (List.range p) (fun _ => Sp * (⟨QRat.ofNat (p ^ (t.length - 1)), QRat.zero⟩ * gSum t id)) ≈g
          Sp * (⟨QRat.ofNat (p ^ t.length), QRat.zero⟩ * gSum t id) := by
        cases ht : t with
        | nil =>
          simp only [List.length_nil, gSum]
          have h0_in : Sp * (⟨QRat.ofNat (p ^ 0), QRat.zero⟩ * GaussRat.zero) ≈g GaussRat.zero :=
            GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) (gauss_mul_zero_eqv _)) (gauss_mul_zero_eqv _)
          have hsum0 : gSum (List.range p) (fun _ => GaussRat.zero) ≈g GaussRat.zero := by
            generalize List.range p = l; induction l with | nil => exact GaussRat.eqv_refl _ | cons _ ts ih => exact GaussRat.eqv_trans (GaussRat.zero_add_eqv _) ih
          exact GaussRat.eqv_trans (gSum_eqv_congr _ fun _ _ => h0_in) (GaussRat.eqv_trans hsum0 (GaussRat.eqv_symm h0_in))
        | cons b bs =>
          have hconst : ∀ (l : List Nat) (z : GaussRat), gSum l (fun _ => z) ≈g ⟨QRat.ofNat l.length, QRat.zero⟩ * z := by
            intro l z; induction l with
            | nil => simp only [gSum, List.length_nil]; exact GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (gauss_mul_zero_eqv _))
            | cons _ ts ih =>
              simp only [gSum, List.length_cons]
              have h1z : z ≈g ⟨QRat.ofNat 1, QRat.zero⟩ * z := GaussRat.eqv_symm (GaussRat.one_mul_eqv z)
              have hadd_r : (⟨QRat.ofNat 1, QRat.zero⟩ : GaussRat) + ⟨QRat.ofNat ts.length, QRat.zero⟩ ≈g ⟨QRat.ofNat (ts.length + 1), QRat.zero⟩ := by
                constructor
                · unfold QRat.eqv QRat.ofNat; change (1 * 1 + (ts.length : Int) * 1) * 1 = ((ts.length + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int); omega
                · change QRat.zero + QRat.zero ≈q QRat.zero; decide
              exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl z) ih)
                (GaussRat.eqv_trans (GaussRat.eqv_add_congr h1z (GaussRat.eqv_refl _))
                  (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.add_mul_eqv _ _ z))
                    (GaussRat.eqv_mul_congr hadd_r (GaussRat.eqv_refl z))))
          have hc := hconst (List.range p) (Sp * (⟨QRat.ofNat (p ^ ((b :: bs).length - 1)), QRat.zero⟩ * gSum (b :: bs) id))
          rw [List.length_range] at hc
          have hpow_p : (⟨QRat.ofNat p, QRat.zero⟩ : GaussRat) * ⟨QRat.ofNat (p ^ ((b :: bs).length - 1)), QRat.zero⟩ ≈g
              ⟨QRat.ofNat (p ^ (b :: bs).length), QRat.zero⟩ := by
            have hpeq : p * p ^ ((b :: bs).length - 1) = p ^ (b :: bs).length := by
              simp only [List.length_cons, Nat.add_sub_cancel]; rw [Nat.pow_succ, Nat.mul_comm]
            constructor
            · unfold QRat.eqv QRat.ofNat QRat.zero
              change (((p : Int) * ((p ^ ((b :: bs).length - 1) : Nat) : Int)) * ((1 * 1 : Nat) : Int) - (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
                ((p ^ (b :: bs).length : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
              rw [← hpeq]; simp only [Int.natCast_mul, Int.natCast_one]; grind
            · unfold QRat.eqv QRat.ofNat QRat.zero
              change (((p : Int) * 0) * ((1 * 1 : Nat) : Int) + (0 * ((p ^ ((b :: bs).length - 1) : Nat) : Int)) * ((1 * 1 : Nat) : Int)) * 1 =
                0 * (((1 * 1) * (1 * 1) : Nat) : Int); grind
          refine GaussRat.eqv_trans hc ?_
          let P1 : GaussRat := ⟨QRat.ofNat p, QRat.zero⟩
          let P2 : GaussRat := ⟨QRat.ofNat (p ^ ((b :: bs).length - 1)), QRat.zero⟩
          let S2 := gSum (b :: bs) id
          exact GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv P1 Sp (P2 * S2)))
            (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv P1 Sp) (GaussRat.eqv_refl _))
              (GaussRat.eqv_trans (GaussRat.mul_assoc_eqv Sp P1 (P2 * S2))
                (GaussRat.eqv_mul_congr (GaussRat.eqv_refl Sp)
                  (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv P1 P2 S2))
                    (GaussRat.eqv_mul_congr hpow_p (GaussRat.eqv_refl S2))))))
      simp only [Nat.add_sub_cancel, gSum, id]
      exact GaussRat.eqv_trans s3
        (GaussRat.eqv_trans (GaussRat.eqv_add_congr hterm1 hterm2)
          (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_add_eqv Sp _ _))
            (GaussRat.eqv_mul_congr (GaussRat.eqv_refl Sp) (GaussRat.eqv_symm (GaussRat.mul_add_eqv _ c (gSum t id))))))
  intro cs
  let Sp := gSum (List.range p) (fun t => χ R.ω p t)
  have hSp_close : QRat.ofNat (E * E) * Sp.normSq ≤ QRat.one := by
    have h1 := R.orth_sum_close 1 (Nat.le_refl 1) hp2
    have hrew : gSum (List.range p) (fun j => χ R.ω p (1 * j)) = Sp := by
      dsimp only [Sp]; congr 1; funext j; rw [Nat.one_mul]
    rwa [hrew] at h1
  have hcs_g := normSq_gSum_le_rSum cs id
  have hp_ns : (⟨QRat.ofNat (p ^ (cs.length - 1)), QRat.zero⟩ : GaussRat).normSq ≈q QRat.ofNat (p ^ (2 * (cs.length - 1))) := by
    unfold GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
    have hpe : p ^ (cs.length - 1) * p ^ (cs.length - 1) = p ^ (2 * (cs.length - 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    change (((p ^ (cs.length - 1) : Nat) : Int) * ((p ^ (cs.length - 1) : Nat) : Int) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
      ((p ^ (2 * (cs.length - 1)) : Nat) : Int) * (((1 * 1) * (1 * 1) : Nat) : Int)
    rw [← hpe]; simp only [Int.natCast_mul, Int.natCast_one]; grind
  have hns_eq := QRat.eqv_trans (GaussRat.normSq_eqv_congr (hsum_eq cs))
    (QRat.eqv_trans (normSq_mul Sp _)
      (QRat.eqv_mul_congr (QRat.eqv_refl Sp.normSq)
        (QRat.eqv_trans (normSq_mul _ _) (QRat.eqv_mul_congr hp_ns (QRat.eqv_refl _)))))
  have hmulE := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat (E * E))) hns_eq
  have hcomm : QRat.ofNat (E * E) * (Sp.normSq * (QRat.ofNat (p ^ (2 * (cs.length - 1))) * (gSum cs id).normSq)) ≈q
      (QRat.ofNat (E * E) * Sp.normSq) * (QRat.ofNat (p ^ (2 * (cs.length - 1))) * (gSum cs id).normSq) := by
    let A := QRat.ofNat (E * E); let B := Sp.normSq; let C := QRat.ofNat (p ^ (2 * (cs.length - 1))) * (gSum cs id).normSq
    unfold QRat.eqv
    change (A.num * (B.num * C.num)) * (((A.den * B.den) * C.den : Nat) : Int) =
      ((A.num * B.num) * C.num) * ((A.den * (B.den * C.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have hC_nn : QRat.zero ≤ QRat.ofNat (p ^ (2 * (cs.length - 1))) * (gSum cs id).normSq := by
    have h0 : QRat.zero ≈q QRat.ofNat (p ^ (2 * (cs.length - 1))) * QRat.zero := by
      unfold QRat.eqv QRat.zero QRat.ofNat; change 0 * ((1 * 1 : Nat) : Int) = (((p ^ (2 * (cs.length - 1)) : Nat) : Int) * 0) * 1; grind
    exact QRat.le_of_eqv_left h0 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (GaussRat.normSq_nonneg _))
  have hstep1 : (QRat.ofNat (E * E) * Sp.normSq) * (QRat.ofNat (p ^ (2 * (cs.length - 1))) * (gSum cs id).normSq) ≤
      QRat.ofNat (p ^ (2 * (cs.length - 1))) * (gSum cs id).normSq :=
    QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hC_nn hSp_close) (QRat.mul_one_eqv _))
  have hstep2 := QRat.le_trans hstep1 (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hcs_g)
  refine QRat.le_of_eqv_left (QRat.eqv_trans hmulE hcomm) (QRat.le_trans hstep2 ?_)
  have hpe : p ^ (2 * (cs.length - 1)) * cs.length ≤ cs.length * p ^ (2 * cs.length) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left cs.length (Nat.pow_le_pow_right hp1 (by omega))
  let S := rSum cs (fun c => c.normSq)
  have hS_nn : 0 ≤ S.num := by
    have := rSum_nonneg cs (fun c _ => GaussRat.normSq_nonneg c)
    unfold QRat.zero QRat.ofInt at this; change 0 * (S.den : Int) ≤ S.num * 1 at this; omega
  unfold QRat.ofNat
  change (((p ^ (2 * (cs.length - 1)) : Nat) : Int) * (((cs.length : Nat) : Int) * S.num)) * ((1 * S.den : Nat) : Int) ≤
    (((cs.length * p ^ (2 * cs.length) : Nat) : Int) * S.num) * ((1 * (1 * S.den) : Nat) : Int)
  have hpe_i : ((p ^ (2 * (cs.length - 1)) * cs.length : Nat) : Int) ≤ ((cs.length * p ^ (2 * cs.length) : Nat) : Int) :=
    Int.ofNat_le.mpr hpe
  simp only [Int.natCast_mul, Int.natCast_one] at hpe_i ⊢
  have h1 := Int.mul_le_mul_of_nonneg_right hpe_i (Int.mul_nonneg hS_nn (Int.natCast_nonneg S.den))
  grind

/-- **Theorem 2.1 (All-Prime `p ≥ 2` Khintchine–Rudin Moment Inequality on `𝔽_p^n`)**:
    For EVERY prime `p ≥ 2`, `n`, `r ≥ 1`, `𝔽_p`-linearly independent `Λ ⊆ 𝔽_p^n`,
    `E ≥ Λ.length + 1`, `R : FpRoot p E`, and `cs : List GaussRat` with `cs.length = Λ.length`:
    `∑_{x < p^n} |∑_{j < |Λ|} c_j χ_{Λ_j}(x)|^{2r} ≤ 3 * p^n * (64 * r)^r * (∑_j |c_j|^2)^r`! -/
theorem khintchine_rudin_fp_all_r {p n E r : Nat} (hp : IsPrimeNat p) (hr : 1 ≤ r)
    {Λ : List Nat} (hind : IsFpIndep p n Λ) (hE : Λ.length + 1 ≤ E) (R : FpRoot p E)
    (cs : List GaussRat) (hclen : cs.length = Λ.length) :
    rSum (List.range (p ^ n))
      (fun x => qpow (gSum (List.range Λ.length) (fun j => cs.getD j GaussRat.zero * fpChi R.ω p n (Λ.getD j 0) x)).normSq r) ≤
    QRat.ofNat (3 * p ^ n * (64 * r) ^ r) * qpow (rSum cs (fun c => c.normSq)) r := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let d := Λ.length
  let N := p ^ n
  let P := p ^ d
  have hP_pos : 0 < P := Nat.one_le_pow d p hp1
  let Z (u : Nat) : GaussRat := fpCharForm R.ω p cs u
  let S2 := rSum cs (fun c => c.normSq)
  have hS2_nn : QRat.zero ≤ S2 := rSum_nonneg cs (fun c _ => GaussRat.normSq_nonneg c)
  -- Step 1: Transfer from 𝔽_p^n to 𝔽_p^d via `fpIndep_fiber_and_transfer`!
  have htrans := (fpIndep_fiber_and_transfer hp hind).2 (fun u => qpow (Z u).normSq r)
  have hF_eq : ∀ x ∈ List.range N,
      qpow (gSum (List.range d) (fun j => cs.getD j GaussRat.zero * fpChi R.ω p n (Λ.getD j 0) x)).normSq r ≈q
      qpow (Z (fpEvalTuple p n Λ x)).normSq r := by
    intro x _
    apply qpow_eqv_congr; apply GaussRat.normSq_eqv_congr
    have h1 := fpCharForm_eq_gSum R.ω p cs (fpEvalTuple p n Λ x)
    refine GaussRat.eqv_trans ?_ (GaussRat.eqv_symm h1)
    rw [hclen]
    apply gSum_eqv_congr; intro j hj; rw [List.mem_range] at hj
    have hc : fpCoord p (fpEvalTuple p n Λ x) j = fpDot p n (Λ.getD j 0) x := by
      unfold fpEvalTuple; rw [fpCoord_fpFromCoords hp1 Λ.length _ j hj]
      exact Nat.mod_eq_of_lt (fpDot_lt hp1 n (Λ.getD j 0) x)
    unfold fpChi; rw [hc]; exact GaussRat.eqv_refl _
  -- Step 2: Symmetrization bound on `P * ∑_{u < P} |Z u|^{2r}`!
  let μ := gSum (List.range P) Z
  have hsymm_u : ∀ u ∈ List.range P,
      QRat.ofNat (P ^ (2 * r)) * qpow (Z u).normSq r ≤
      QRat.ofNat (4 ^ r * P ^ (2 * r - 1)) * rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r) +
      QRat.ofNat (4 ^ r) * qpow μ.normSq r := by
    intro u _
    have hid : ⟨QRat.ofNat P, QRat.zero⟩ * Z u ≈g gSum (List.range P) (fun v => Z u - Z v) + μ := by
      have hconst : gSum (List.range P) (fun _ => Z u) ≈g ⟨QRat.ofNat P, QRat.zero⟩ * Z u := by
        have hgen : ∀ (l : List Nat) (z : GaussRat), gSum l (fun _ => z) ≈g ⟨QRat.ofNat l.length, QRat.zero⟩ * z := by
          intro l z; induction l with
          | nil => simp only [gSum, List.length_nil]; exact GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (gauss_mul_zero_eqv _))
          | cons _ ts ih =>
            simp only [gSum, List.length_cons]
            have h1z : z ≈g ⟨QRat.ofNat 1, QRat.zero⟩ * z := GaussRat.eqv_symm (GaussRat.one_mul_eqv z)
            have hadd_r : (⟨QRat.ofNat 1, QRat.zero⟩ : GaussRat) + ⟨QRat.ofNat ts.length, QRat.zero⟩ ≈g ⟨QRat.ofNat (ts.length + 1), QRat.zero⟩ := by
              constructor
              · unfold QRat.eqv QRat.ofNat; change (1 * 1 + (ts.length : Int) * 1) * 1 = ((ts.length + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int); omega
              · change QRat.zero + QRat.zero ≈q QRat.zero; decide
            exact GaussRat.eqv_trans (GaussRat.eqv_add_congr (GaussRat.eqv_refl z) ih)
              (GaussRat.eqv_trans (GaussRat.eqv_add_congr h1z (GaussRat.eqv_refl _))
                (GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.add_mul_eqv _ _ z))
                  (GaussRat.eqv_mul_congr hadd_r (GaussRat.eqv_refl z))))
        have := hgen (List.range P) (Z u); rwa [List.length_range] at this
      have hsub := gSum_sub (List.range P) (fun _ => Z u) Z
      have hre : ∀ a b : GaussRat, (a - b) + b ≈g a := fun a b => by
        have hq : ∀ p1 q1 : QRat, (p1 - q1) + q1 ≈q p1 := fun p1 q1 => by
          unfold QRat.eqv
          change ((p1.num * (q1.den : Int) - q1.num * (p1.den : Int)) * (q1.den : Int) + q1.num * ((p1.den * q1.den : Nat) : Int)) * (p1.den : Int) =
            p1.num * (((p1.den * q1.den) * q1.den : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨hq .., hq ..⟩
      exact GaussRat.eqv_trans (GaussRat.eqv_symm hconst)
        (GaussRat.eqv_trans (GaussRat.eqv_symm (hre _ μ)) (GaussRat.eqv_add_congr (GaussRat.eqv_symm hsub) (GaussRat.eqv_refl μ)))
    -- |(P * Z u)|^{2r} = P^{2r} |Z u|^{2r} ≤ (2 |∑(Z u - Z v)|^2 + 2 |μ|^2)^r ≤ 4^r (|∑(Z u - Z v)|^{2r} + |μ|^{2r})!
    have hadd_ns : (gSum (List.range P) (fun v => Z u - Z v) + μ).normSq ≤
        QRat.ofNat 2 * (gSum (List.range P) (fun v => Z u - Z v)).normSq + QRat.ofNat 2 * μ.normSq := by
      have h2 := gauss_normSq_add_le (gSum (List.range P) (fun v => Z u - Z v)) μ
      exact QRat.le_of_eqv_right h2 (QRat.mul_add_eqv (QRat.ofNat 2) _ _)
    have hpow := qpow_le_qpow (GaussRat.normSq_nonneg _) hadd_ns r
    have hsp := qpow_add_le
      (QRat.le_of_eqv_left (by change QRat.zero ≈q QRat.ofNat 2 * QRat.zero; decide)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (GaussRat.normSq_nonneg (gSum (List.range P) (fun v => Z u - Z v)))))
      (QRat.le_of_eqv_left (by change QRat.zero ≈q QRat.ofNat 2 * QRat.zero; decide)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg 2) (GaussRat.normSq_nonneg μ))) r
    have hLHS_eq : QRat.ofNat (P ^ (2 * r)) * qpow (Z u).normSq r ≈q
        qpow (gSum (List.range P) (fun v => Z u - Z v) + μ).normSq r := by
      have hP2 : (⟨QRat.ofNat P, QRat.zero⟩ : GaussRat).normSq ≈q QRat.ofNat (P * P) := by
        unfold GaussRat.normSq QRat.eqv QRat.ofNat QRat.zero
        change ((P : Int) * (P : Int) * ((1 * 1 : Nat) : Int) + (0 * 0) * ((1 * 1 : Nat) : Int)) * 1 =
          (((P * P : Nat) : Int)) * (((1 * 1) * (1 * 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hP2r : qpow (QRat.ofNat (P * P)) r ≈q QRat.ofNat (P ^ (2 * r)) := by
        have hpe : (P * P) ^ r = P ^ (2 * r) := by rw [← Nat.pow_two, ← Nat.pow_mul]
        rw [← hpe]; exact qpow_ofNat_eqv (P * P) r
      exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_symm hP2r) (QRat.eqv_refl _))
        (QRat.eqv_trans (QRat.eqv_symm (qpow_mul_eqv (QRat.ofNat (P * P)) (Z u).normSq r))
          (qpow_eqv_congr (QRat.eqv_trans (QRat.eqv_symm (QRat.eqv_mul_congr hP2 (QRat.eqv_refl _)))
            (QRat.eqv_trans (QRat.eqv_symm (normSq_mul _ _)) (GaussRat.normSq_eqv_congr hid))) r))
    have h4r : QRat.ofNat (2 ^ r) * (qpow (QRat.ofNat 2 * (gSum (List.range P) (fun v => Z u - Z v)).normSq) r +
        qpow (QRat.ofNat 2 * μ.normSq) r) ≈q
        QRat.ofNat (4 ^ r) * qpow (gSum (List.range P) (fun v => Z u - Z v)).normSq r +
        QRat.ofNat (4 ^ r) * qpow μ.normSq r := by
      have hm1 := QRat.eqv_trans (qpow_mul_eqv (QRat.ofNat 2) (gSum (List.range P) (fun v => Z u - Z v)).normSq r)
        (QRat.eqv_mul_congr (qpow_ofNat_eqv 2 r) (QRat.eqv_refl _))
      have hm2 := QRat.eqv_trans (qpow_mul_eqv (QRat.ofNat 2) μ.normSq r)
        (QRat.eqv_mul_congr (qpow_ofNat_eqv 2 r) (QRat.eqv_refl _))
      have hmul4 : ∀ q : QRat, QRat.ofNat (2 ^ r) * (QRat.ofNat (2 ^ r) * q) ≈q QRat.ofNat (4 ^ r) * q := fun q => by
        have h4 : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← Nat.mul_pow]
        unfold QRat.eqv QRat.ofNat
        change (((2 ^ r : Nat) : Int) * (((2 ^ r : Nat) : Int) * q.num)) * ((1 * q.den : Nat) : Int) =
          (((4 ^ r : Nat) : Int) * q.num) * ((1 * (1 * q.den) : Nat) : Int)
        rw [← h4]; simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr hm1 hm2))
        (QRat.eqv_trans (QRat.mul_add_eqv _ _ _) (QRat.eqv_add_congr (hmul4 _) (hmul4 _)))
    have hjen := normSq_gSum_pow_le (List.range P) (fun v => Z u - Z v) hr
    rw [List.length_range] at hjen
    have hterm1 : QRat.ofNat (4 ^ r) * qpow (gSum (List.range P) (fun v => Z u - Z v)).normSq r ≤
        QRat.ofNat (4 ^ r * P ^ (2 * r - 1)) * rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (4 ^ r)) hjen
      refine QRat.le_of_eqv_right h1 ?_
      let S := rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r)
      unfold QRat.eqv QRat.ofNat
      change (((4 ^ r : Nat) : Int) * (((P ^ (2 * r - 1) : Nat) : Int) * S.num)) * ((1 * S.den : Nat) : Int) =
        (((4 ^ r * P ^ (2 * r - 1) : Nat) : Int) * S.num) * ((1 * (1 * S.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hLHS_eq
      (QRat.le_trans (QRat.le_of_eqv_right (QRat.le_trans hpow hsp) h4r)
        (QRat.add_le_add hterm1 (QRat.le_refl _)))
  -- Step 3: Bound `∑_{u, v < P} |Z u - Z v|^{2r}` by `2 * P^2 * (16 * r)^r * S2^r` using Rademacher transfer!
  have hdiff_bound : rSum (List.range P) (fun u => rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r)) ≤
      QRat.ofNat (2 * P * P * (16 * r) ^ r) * qpow S2 r := by
    have h2d_eq : QRat.ofNat (2 ^ d) * rSum (List.range P) (fun u => rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r)) ≈q
        rSum (List.range P) (fun u => rSum (List.range P) (fun v =>
          rSum (List.range (2 ^ d)) (fun s => qpow (fpSymmSum R.ω p cs s u v).normSq r))) := by
      have s1 : QRat.ofNat (2 ^ d) * rSum (List.range P) (fun u => rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r)) ≈q
          rSum (List.range (2 ^ d)) (fun s => rSum (List.range P) (fun u => rSum (List.range P) (fun v => qpow (fpSymmSum R.ω p cs s u v).normSq r))) := by
        have hcon := QRat.eqv_symm (rSum_const (List.range (2 ^ d)) (rSum (List.range P) (fun u => rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r))))
        rw [List.length_range] at hcon
        refine QRat.eqv_trans hcon (rSum_eqv_congr (List.range (2 ^ d)) fun s _ => ?_)
        have h0 := rSum_eqv_congr (List.range P) fun u _ =>
          rSum_eqv_congr (List.range P) fun v _ =>
            qpow_eqv_congr (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm (fpSymmSum_zero R.ω p cs u v))) r
        have hinv := rSum_fpSymmSum_invariance R.ω hp1 cs (fun z => qpow z.normSq r)
          (fun _ _ hz => qpow_eqv_congr (GaussRat.normSq_eqv_congr hz) r) s
        rw [hclen] at hinv
        exact QRat.eqv_trans h0 (QRat.eqv_symm hinv)
      have s2 := rSum_swap (List.range (2 ^ d)) (List.range P)
        (fun s u => rSum (List.range P) (fun v => qpow (fpSymmSum R.ω p cs s u v).normSq r))
      have s3 := rSum_eqv_congr (List.range P) fun u _ =>
        rSum_swap (List.range (2 ^ d)) (List.range P) (fun s v => qpow (fpSymmSum R.ω p cs s u v).normSq r)
      exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
    have hinner := rSum_le_of_le_const (List.range P) (fun u _ => by
      have h1 := rSum_le_of_le_const (List.range P) (fun v _ => by
        have h2 := rSum_fpSymmSum_rademacher_bound R.unit p cs r u v
        rw [hclen] at h2; exact h2)
      rwa [List.length_range] at h1)
    rw [List.length_range] at hinner
    have h2d_pos : QRat.zero < QRat.ofNat (2 ^ d) := by
      unfold QRat.zero QRat.ofInt QRat.ofNat
      change (0 : Int) * 1 < ((2 ^ d : Nat) : Int) * 1
      have := Nat.two_pow_pos d; omega
    apply qrat_le_of_mul_pos_left h2d_pos
    refine QRat.le_of_eqv_left h2d_eq (QRat.le_of_eqv_right hinner ?_)
    let Q := qpow S2 r; unfold QRat.eqv QRat.ofNat
    change ((P : Int) * ((P : Int) * (((2 * 2 ^ d * (16 * r) ^ r : Nat) : Int) * Q.num))) * ((1 * (1 * Q.den) : Nat) : Int) =
      (((2 ^ d : Nat) : Int) * (((2 * P * P * (16 * r) ^ r : Nat) : Int) * Q.num)) * ((1 * (1 * (1 * Q.den)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  -- Step 4: Bound `qpow μ.normSq r ≤ (P * P)^r * S2^r` using `fpCharForm_mean_bound` and `E ≥ d + 1`!
  have hμ_bound : qpow μ.normSq r ≤ QRat.ofNat (P ^ (2 * r)) * qpow S2 r := by
    have hm := fpCharForm_mean_bound hp R cs
    rw [hclen] at hm
    have hμ_sq : μ.normSq ≤ QRat.ofNat (P * P) * S2 := by
      have hE2_pos : QRat.zero < QRat.ofNat (E * E) := by
        unfold QRat.zero QRat.ofInt QRat.ofNat
        change (0 : Int) * 1 < ((E * E : Nat) : Int) * 1
        have : 0 < E * E := Nat.mul_pos (by omega) (by omega); omega
      apply qrat_le_of_mul_pos_left hE2_pos
      refine QRat.le_trans hm ?_
      have hd_le : d * p ^ (2 * d) ≤ E * E * (P * P) := by
        have hpp : p ^ (2 * d) = P * P := by dsimp only [P]; rw [← Nat.pow_add, show d + d = 2 * d by omega]
        rw [hpp]
        have hdE : d ≤ E * E := by
          have : d ≤ E := by omega
          exact Nat.le_trans this (Nat.le_mul_of_pos_right E (by omega))
        exact Nat.mul_le_mul_right (P * P) hdE
      have hS2_num : 0 ≤ S2.num := by
        unfold QRat.zero QRat.ofInt at hS2_nn; change 0 * (S2.den : Int) ≤ S2.num * 1 at hS2_nn; omega
      unfold QRat.ofNat
      change (((d * p ^ (2 * d) : Nat) : Int) * S2.num) * ((1 * (1 * S2.den) : Nat) : Int) ≤
        (((E * E : Nat) : Int) * (((P * P : Nat) : Int) * S2.num)) * ((1 * S2.den : Nat) : Int)
      have hdi : ((d * p ^ (2 * d) : Nat) : Int) ≤ ((E * E * (P * P) : Nat) : Int) := Int.ofNat_le.mpr hd_le
      simp only [Int.natCast_mul, Int.natCast_one] at hdi ⊢
      have := Int.mul_le_mul_of_nonneg_right hdi (Int.mul_nonneg hS2_num (Int.natCast_nonneg S2.den)); grind
    have hp_m := qpow_le_qpow (GaussRat.normSq_nonneg μ) hμ_sq r
    have hpp_r : qpow (QRat.ofNat (P * P) * S2) r ≈q QRat.ofNat (P ^ (2 * r)) * qpow S2 r := by
      have hpe : (P * P) ^ r = P ^ (2 * r) := by rw [← Nat.pow_two, ← Nat.pow_mul]
      exact QRat.eqv_trans (qpow_mul_eqv (QRat.ofNat (P * P)) S2 r)
        (QRat.eqv_mul_congr (by rw [← hpe]; exact qpow_ofNat_eqv (P * P) r) (QRat.eqv_refl _))
    exact QRat.le_of_eqv_right hp_m hpp_r
  -- Step 5: Sum `hsymm_u` over `u < P` and cancel `P^(2r - 1)` to get `∑_{u < P} |Z u|^{2r} ≤ 3 * P * (64 * r)^r * S2^r`!
  have hZ_sum : rSum (List.range P) (fun u => qpow (Z u).normSq r) ≤
      QRat.ofNat (3 * P * (64 * r) ^ r) * qpow S2 r := by
    have hsum_u := rSum_le_rSum (List.range P) hsymm_u
    have hL := rSum_mul_left (List.range P) (QRat.ofNat (P ^ (2 * r))) (fun u => qpow (Z u).normSq r)
    have hR : (rSum (List.range P) fun u =>
          QRat.ofNat (4 ^ r * P ^ (2 * r - 1)) * rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r) +
          QRat.ofNat (4 ^ r) * qpow μ.normSq r) ≈q
        QRat.ofNat (4 ^ r * P ^ (2 * r - 1)) * rSum (List.range P) (fun u => rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r)) +
        QRat.ofNat P * (QRat.ofNat (4 ^ r) * qpow μ.normSq r) :=
      QRat.eqv_trans (rSum_add (List.range P)
          (fun u => QRat.ofNat (4 ^ r * P ^ (2 * r - 1)) * rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r))
          (fun _ => QRat.ofNat (4 ^ r) * qpow μ.normSq r))
        (QRat.eqv_add_congr (rSum_mul_left (List.range P) (QRat.ofNat (4 ^ r * P ^ (2 * r - 1)))
            (fun u => rSum (List.range P) (fun v => qpow (Z u - Z v).normSq r)))
          (by have hc := rSum_const (List.range P) (QRat.ofNat (4 ^ r) * qpow μ.normSq r); rwa [List.length_range] at hc))
    have hcomb := QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm hL) (QRat.le_of_eqv_right hsum_u hR))
      (QRat.add_le_add
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) hdiff_bound)
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg P)
          (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (4 ^ r)) hμ_bound)))
    have hP2r_pos : QRat.zero < QRat.ofNat (P ^ (2 * r)) := by
      unfold QRat.zero QRat.ofInt QRat.ofNat
      change (0 : Int) * 1 < ((P ^ (2 * r) : Nat) : Int) * 1
      have := Nat.pow_pos hP_pos (n := 2 * r); omega
    apply qrat_le_of_mul_pos_left hP2r_pos
    refine QRat.le_trans hcomb ?_
    -- Compare coefficients: `4^r P^(2r-1) * 2 P^2 (16r)^r + P * 4^r * P^(2r) ≤ P^(2r) * 3 P (64r)^r`!
    have h64 : 4 ^ r * (16 * r) ^ r = (64 * r) ^ r := by rw [← Nat.mul_pow]; congr 1; omega
    have h4_le_64 : 4 ^ r ≤ (64 * r) ^ r := Nat.pow_le_pow_left (by omega) r
    have hP_split : P ^ (2 * r - 1) * P = P ^ (2 * r) := by rw [← Nat.pow_succ]; congr 1; omega
    have hcoeff : 4 ^ r * P ^ (2 * r - 1) * (2 * P * P * (16 * r) ^ r) + P * (4 ^ r * P ^ (2 * r)) ≤
        P ^ (2 * r) * (3 * P * (64 * r) ^ r) := by
      have hA : 4 ^ r * P ^ (2 * r - 1) * (2 * P * P * (16 * r) ^ r) =
          P ^ (2 * r) * (2 * P * (64 * r) ^ r) := by
        calc 4 ^ r * P ^ (2 * r - 1) * (2 * P * P * (16 * r) ^ r)
            = (P ^ (2 * r - 1) * P) * (2 * P * (4 ^ r * (16 * r) ^ r)) := by ac_rfl
          _ = P ^ (2 * r) * (2 * P * (64 * r) ^ r) := by rw [hP_split, h64]
      have hB : P * (4 ^ r * P ^ (2 * r)) ≤ P ^ (2 * r) * (P * (64 * r) ^ r) := by
        calc P * (4 ^ r * P ^ (2 * r)) = P ^ (2 * r) * (P * 4 ^ r) := by ac_rfl
          _ ≤ P ^ (2 * r) * (P * (64 * r) ^ r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left P h4_le_64)
      have hsum : P ^ (2 * r) * (2 * P * (64 * r) ^ r) + P ^ (2 * r) * (P * (64 * r) ^ r) =
          P ^ (2 * r) * (3 * P * (64 * r) ^ r) := by grind
      omega
    let Q := qpow S2 r
    have hQ_num : 0 ≤ Q.num := by
      have := qpow_nonneg hS2_nn r
      unfold QRat.zero QRat.ofInt at this; change 0 * (Q.den : Int) ≤ Q.num * 1 at this; omega
    unfold QRat.ofNat
    change ((((4 ^ r * P ^ (2 * r - 1) : Nat) : Int) * (((2 * P * P * (16 * r) ^ r : Nat) : Int) * Q.num)) * ((1 * (1 * (1 * Q.den)) : Nat) : Int) +
        ((P : Int) * (((4 ^ r : Nat) : Int) * (((P ^ (2 * r) : Nat) : Int) * Q.num))) * ((1 * (1 * Q.den) : Nat) : Int)) * ((1 * (1 * Q.den) : Nat) : Int) ≤
      (((P ^ (2 * r) : Nat) : Int) * (((3 * P * (64 * r) ^ r : Nat) : Int) * Q.num)) * (((1 * (1 * Q.den)) * (1 * (1 * (1 * Q.den))) : Nat) : Int)
    have hci : ((4 ^ r * P ^ (2 * r - 1) * (2 * P * P * (16 * r) ^ r) + P * (4 ^ r * P ^ (2 * r)) : Nat) : Int) ≤
        ((P ^ (2 * r) * (3 * P * (64 * r) ^ r) : Nat) : Int) := Int.ofNat_le.mpr hcoeff
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hci ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right hci (Int.mul_nonneg hQ_num (Int.mul_nonneg (Int.natCast_nonneg Q.den) (Int.natCast_nonneg Q.den)))
    grind
  -- Step 6: Finish via `htrans` and cancel `P = p^d > 0`!
  have hP_qpos : QRat.zero < QRat.ofNat P := by
    unfold QRat.zero QRat.ofInt QRat.ofNat; change (0 : Int) * 1 < (P : Int) * 1; omega
  apply qrat_le_of_mul_pos_left hP_qpos
  have hL_eq := QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat P)) (rSum_eqv_congr (List.range N) hF_eq)) htrans
  refine QRat.le_of_eqv_left hL_eq (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg N) hZ_sum) ?_)
  let Q := qpow S2 r; unfold QRat.ofNat
  change ((N : Int) * (((3 * P * (64 * r) ^ r : Nat) : Int) * Q.num)) * ((1 * (1 * Q.den) : Nat) : Int) ≤
    ((P : Int) * (((3 * N * (64 * r) ^ r : Nat) : Int) * Q.num)) * ((1 * (1 * Q.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one]; grind

/-! ### Section 5: All-Prime `p ≥ 2` Chang (2002) Spectral Structure Theorem -/

/-- Complex indicator `indG A x = 1` if `A x = true` else `0`. -/
def indG (A : Nat → Bool) (x : Nat) : GaussRat :=
  if A x then GaussRat.one else GaussRat.zero

/-- **Theorem 2.2 (All-Prime `p ≥ 2` Chang 2002 Spectral Structure Theorem)**:
    For EVERY prime `p ≥ 2`, `n`, `L ≥ 1`, nonempty `A ⊆ 𝔽_p^n`, ANY `𝔽_p`-linearly independent
    `Λ ⊆ 𝔽_p^n`, ANY `E ≥ Λ.length + 1`, and ANY `R : FpRoot p E`:
    if every `γ ∈ Λ` has large Fourier coefficient `|A|^2 ≤ L^2 * |fpDft R.ω p n (indG A) γ|^2`,
    then `Λ.length ≤ 384 * L^2 * logInvDensityFp p n (setCardFp p n A)`! -/
theorem chang_spectral_theorem_fp {p n E L : Nat} (hp : IsPrimeNat p) (hL : 1 ≤ L)
    (A : Nat → Bool) (hA : 0 < setCardFp p n A)
    (Λ : List Nat) (hind : IsFpIndep p n Λ) (hE : Λ.length + 1 ≤ E) (R : FpRoot p E)
    (hlarge : ∀ γ ∈ Λ, QRat.ofNat (setCardFp p n A * setCardFp p n A) ≤
      QRat.ofNat (L * L) * (fpDft R.ω p n (indG A) γ).normSq) :
    Λ.length ≤ 384 * L * L * logInvDensityFp p n (setCardFp p n A) := by
  by_cases hd0 : Λ.length = 0
  · omega
  let d := Λ.length
  let N := p ^ n
  let sizeA := setCardFp p n A
  let r := logInvDensityFp p n sizeA
  have hr_pos : 1 ≤ r := logInvDensityFp_pos p n sizeA
  have hN_le : N ≤ 2 ^ r * sizeA := pow_le_two_pow_logInvDensityFp_mul p n sizeA hA
  let cs : List GaussRat := Λ.map (fun γ => (fpDft R.ω p n (indG A) γ).conj)
  have hclen : cs.length = d := List.length_map ..
  let F (x : Nat) : GaussRat :=
    gSum (List.range d) (fun j => cs.getD j GaussRat.zero * fpChi R.ω p n (Λ.getD j 0) x)
  let S : QRat := rSum cs (fun c => c.normSq)
  have hS_eq : S ≈q rSum Λ (fun γ => (fpDft R.ω p n (indG A) γ).normSq) := by
    dsimp only [S, cs]; rw [rSum_map]
    apply rSum_eqv_congr; intro γ _
    unfold GaussRat.conj GaussRat.normSq
    have hn : ∀ q : QRat, (-q) * (-q) ≈q q * q := fun q => by
      unfold QRat.eqv; change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    exact QRat.eqv_add_congr (QRat.eqv_refl _) (hn _)
  have hS_nn : QRat.zero ≤ S := rSum_nonneg cs (fun c _ => GaussRat.normSq_nonneg c)
  -- Lower bound on S: `d * sizeA^2 ≤ L^2 * S`, hence `0 < S`!
  have hS_lb : QRat.ofNat (d * (sizeA * sizeA)) ≤ QRat.ofNat (L * L) * S := by
    have h1 : QRat.ofNat (d * (sizeA * sizeA)) ≈q rSum Λ (fun _ => QRat.ofNat (sizeA * sizeA)) := by
      have hc := rSum_const Λ (QRat.ofNat (sizeA * sizeA))
      refine QRat.eqv_trans ?_ (QRat.eqv_symm hc)
      unfold QRat.eqv QRat.ofNat; change (((d * (sizeA * sizeA) : Nat) : Int)) * ((1 * 1 : Nat) : Int) =
        ((d : Int) * ((sizeA * sizeA : Nat) : Int)) * 1; simp only [Int.natCast_mul]; grind
    have h2 := rSum_le_rSum Λ (fun γ hγ => hlarge γ hγ)
    exact QRat.le_of_eqv_left h1
      (QRat.le_of_eqv_right h2 (QRat.eqv_trans (rSum_mul_left Λ (QRat.ofNat (L * L)) _)
        (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hS_eq))))
  have hS_pos : QRat.zero < S := by
    have hL2_pos : QRat.zero < QRat.ofNat (L * L) := by
      unfold QRat.zero QRat.ofInt QRat.ofNat; change 0 * 1 < ((L * L : Nat) : Int) * 1
      have := Nat.mul_pos (by omega : 0 < L) (by omega : 0 < L); omega
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hdA_pos : QRat.zero < QRat.ofNat (d * (sizeA * sizeA)) := by
      have hpos : 0 < d * (sizeA * sizeA) := Nat.mul_pos hd_pos (Nat.mul_pos hA hA)
      change (0 : Int) * 1 < ((d * (sizeA * sizeA) : Nat) : Int) * 1
      have hlt : (0 : Int) < ((d * (sizeA * sizeA) : Nat) : Int) := Int.ofNat_lt.mpr hpos
      omega
    have hlt := QRat.lt_of_lt_of_le hdA_pos hS_lb
    -- Since L^2 * S > 0 and L^2 > 0, S.num > 0!
    change (0 : Int) * ((1 * S.den : Nat) : Int) < (((L * L : Nat) : Int) * S.num) * 1 at hlt
    change (0 : Int) * (S.den : Int) < S.num * 1
    have hL2 : (0 : Int) < ((L * L : Nat) : Int) := by have := Nat.mul_pos (by omega : 0 < L) (by omega : 0 < L); omega
    have hSn : (0 : Int) < S.num := by
      apply Classical.byContradiction; intro hle
      have : ((L * L : Nat) : Int) * S.num ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
    omega
  -- Exact inner product identity: `∑_{x ∈ A_list} F x ≈g ⟨S, 0⟩`!
  let A_list := (List.range N).filter A
  have hAlen : A_list.length = sizeA := rfl
  have hinner : gSum A_list F ≈g ⟨S, QRat.zero⟩ := by
    have hfilt : gSum A_list F ≈g gSum (List.range N) (fun x => indG A x * F x) := by
      dsimp only [A_list]
      generalize List.range N = l
      induction l with
      | nil => exact GaussRat.eqv_refl _
      | cons a t ih =>
        simp only [List.filter_cons, gSum]
        cases ha : A a
        · simp only [indG, ha]
          have h0 : GaussRat.zero * F a ≈g GaussRat.zero :=
            GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (gauss_mul_zero_eqv _)
          exact GaussRat.eqv_trans ih (GaussRat.eqv_symm (GaussRat.eqv_trans (GaussRat.eqv_add_congr h0 (GaussRat.eqv_refl _)) (GaussRat.zero_add_eqv _)))
        · simp only [indG, ha]
          exact GaussRat.eqv_add_congr (GaussRat.eqv_symm (GaussRat.one_mul_eqv _)) ih
    have hswap : gSum (List.range N) (fun x => indG A x * F x) ≈g
        gSum (List.range d) (fun j => cs.getD j GaussRat.zero * fpDft R.ω p n (indG A) (Λ.getD j 0)) := by
      have s1 := gSum_eqv_congr (List.range N) fun x _ =>
        GaussRat.eqv_symm (gSum_mul_left (List.range d) (indG A x) (fun j => cs.getD j GaussRat.zero * fpChi R.ω p n (Λ.getD j 0) x))
      have hsw : ∀ (l1 l2 : List Nat) (G : Nat → Nat → GaussRat),
          gSum l1 (fun a => gSum l2 (fun b => G a b)) ≈g gSum l2 (fun b => gSum l1 (fun a => G a b)) := by
        intro l1 l2 G
        have him : ∀ l (h : Nat → GaussRat), (gSum l h).im ≈q rSum l (fun z => (h z).im) := by
          intro l h; induction l with | nil => exact QRat.eqv_refl _ | cons u ts ih => simp [gSum, rSum]; exact QRat.eqv_add_congr (QRat.eqv_refl _) ih
        refine ⟨QRat.eqv_trans (gSum_re_eqv _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => gSum_re_eqv _ _)
          (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (gSum_re_eqv _ _)) (QRat.eqv_symm (gSum_re_eqv _ _))))),
          QRat.eqv_trans (him _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun a _ => him _ _)
          (QRat.eqv_trans (rSum_swap _ _ _) (QRat.eqv_trans (rSum_eqv_congr _ fun b _ => QRat.eqv_symm (him _ _)) (QRat.eqv_symm (him _ _)))))⟩
      have s2 := hsw (List.range N) (List.range d) (fun x j => indG A x * (cs.getD j GaussRat.zero * fpChi R.ω p n (Λ.getD j 0) x))
      have s3 := gSum_eqv_congr (List.range d) fun j _ =>
        GaussRat.eqv_trans (gSum_eqv_congr (List.range N) fun x _ =>
          GaussRat.eqv_trans (GaussRat.eqv_symm (GaussRat.mul_assoc_eqv (indG A x) (cs.getD j GaussRat.zero) _))
            (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.mul_comm_eqv (indG A x) (cs.getD j GaussRat.zero)) (GaussRat.eqv_refl _))
              (GaussRat.mul_assoc_eqv (cs.getD j GaussRat.zero) (indG A x) _)))
          (gSum_mul_left (List.range N) (cs.getD j GaussRat.zero) (fun x => indG A x * fpChi R.ω p n (Λ.getD j 0) x))
      exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans s2 s3)
    have hdiag : gSum (List.range d) (fun j => cs.getD j GaussRat.zero * fpDft R.ω p n (indG A) (Λ.getD j 0)) ≈g
        ⟨rSum Λ (fun γ => (fpDft R.ω p n (indG A) γ).normSq), QRat.zero⟩ := by
      have hgen : ∀ (xs : List Nat),
          gSum (List.range xs.length) (fun j => (xs.map (fun γ => (fpDft R.ω p n (indG A) γ).conj)).getD j GaussRat.zero *
            fpDft R.ω p n (indG A) (xs.getD j 0)) ≈g
          ⟨rSum xs (fun γ => (fpDft R.ω p n (indG A) γ).normSq), QRat.zero⟩ := by
        intro xs; induction xs with
        | nil => exact GaussRat.eqv_refl _
        | cons γ ts ih =>
          have hrg : ∀ m, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
            intro m; induction m with
            | zero => rfl
            | succ k ihk =>
              calc List.range (k + 2) = List.range (k + 1) ++ [k + 1] := List.range_succ
                _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ihk]
                _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
                _ = 0 :: (List.range k ++ [k]).map (· + 1) := by rw [List.map_append]; rfl
                _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]
          have hmap : ∀ (l : List Nat) (g : Nat → Nat) (H : Nat → GaussRat), gSum (l.map g) H = gSum l (fun x => H (g x)) := by
            intro l g H; induction l with | nil => rfl | cons a rs ihr => simp [gSum, ihr]
          simp only [List.length_cons, hrg, gSum, List.map_cons, List.getD_cons_zero, hmap, List.getD_cons_succ, rSum]
          have hhead : (fpDft R.ω p n (indG A) γ).conj * fpDft R.ω p n (indG A) γ ≈g ⟨(fpDft R.ω p n (indG A) γ).normSq, QRat.zero⟩ :=
            GaussRat.eqv_trans (GaussRat.mul_comm_eqv _ _) (GaussRat.mul_conj_eqv _)
          have hadd_q : ∀ p1 q1 : QRat, (⟨p1, QRat.zero⟩ : GaussRat) + ⟨q1, QRat.zero⟩ ≈g ⟨p1 + q1, QRat.zero⟩ := fun _ _ =>
            ⟨QRat.eqv_refl _, by change QRat.zero + QRat.zero ≈q QRat.zero; decide⟩
          exact GaussRat.eqv_trans (GaussRat.eqv_add_congr hhead ih) (hadd_q _ _)
      exact hgen Λ
    exact GaussRat.eqv_trans hfilt (GaussRat.eqv_trans hswap (GaussRat.eqv_trans hdiag ⟨QRat.eqv_symm hS_eq, QRat.eqv_refl _⟩))
  have hS2r_eq : qpow S (2 * r) ≈q qpow (gSum A_list F).normSq r := by
    have hns : (⟨S, QRat.zero⟩ : GaussRat).normSq ≈q S * S := by
      unfold GaussRat.normSq
      exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (by change QRat.zero * QRat.zero ≈q QRat.zero; decide)) (QRat.add_zero_eqv _)
    have h2r : qpow (S * S) r ≈q qpow S (2 * r) := by
      clear hinner hS_lb hS_pos hlarge hN_le
      induction r with
      | zero => exact QRat.eqv_refl _
      | succ k ihk =>
        rw [qpow_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, qpow_succ, qpow_succ]
        have s1 := QRat.eqv_mul_congr ihk (QRat.eqv_refl (S * S))
        have s2 : qpow S (2 * k) * (S * S) ≈q (qpow S (2 * k) * S) * S := by
          let A := qpow S (2 * k); unfold QRat.eqv
          change (A.num * (S.num * S.num)) * (((A.den * S.den) * S.den : Nat) : Int) =
            ((A.num * S.num) * S.num) * ((A.den * (S.den * S.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        exact QRat.eqv_trans s1 s2
    exact QRat.eqv_trans (QRat.eqv_symm h2r)
      (qpow_eqv_congr (QRat.eqv_trans (QRat.eqv_symm hns) (GaussRat.normSq_eqv_congr (GaussRat.eqv_symm hinner))) r)
  have hjen := normSq_gSum_pow_le A_list F hr_pos
  rw [hAlen] at hjen
  have hsub_A : rSum A_list (fun x => qpow (F x).normSq r) ≤ rSum (List.range N) (fun x => qpow (F x).normSq r) := by
    dsimp only [A_list]; generalize List.range N = l
    induction l with
    | nil => exact QRat.le_refl _
    | cons a t ih =>
      simp only [List.filter_cons, rSum]
      cases A a
      · exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _))
          (QRat.add_le_add (qpow_nonneg (GaussRat.normSq_nonneg _) r) ih)) (QRat.le_refl _)
      · exact QRat.add_le_add (QRat.le_refl _) ih
  have hkr := khintchine_rudin_fp_all_r hp hr_pos hind hE R cs hclen
  have hS2r_le : qpow S (2 * r) ≤ QRat.ofNat (sizeA ^ (2 * r - 1)) * (QRat.ofNat (3 * N * (64 * r) ^ r) * qpow S r) :=
    QRat.le_of_eqv_left hS2r_eq
      (QRat.le_trans hjen
        (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg _) (QRat.le_trans hsub_A hkr)))
  -- Cancel `qpow S r > 0`!
  have hSr_pos : QRat.zero < qpow S r := by
    have hgen : ∀ k, QRat.zero < qpow S k := by
      intro k; induction k with
      | zero => change QRat.zero < QRat.one; decide
      | succ m ihm =>
        have h1 : 0 < (qpow S m).num := by change (0 : Int) * ((qpow S m).den : Int) < (qpow S m).num * 1 at ihm; omega
        have h2 : 0 < S.num := by change (0 : Int) * (S.den : Int) < S.num * 1 at hS_pos; omega
        change (0 : Int) * (((qpow S m).den * S.den : Nat) : Int) < ((qpow S m).num * S.num) * 1
        have := Int.mul_pos h1 h2; omega
    exact hgen r
  have hSr_le : qpow S r ≤ QRat.ofNat ((384 * r * (sizeA * sizeA)) ^ r) := by
    apply qrat_le_of_mul_pos_left hSr_pos
    have hsplit : qpow S r * qpow S r ≈q qpow S (2 * r) := by
      rw [show 2 * r = r + r by omega]; exact QRat.eqv_symm (qpow_add_eqv S r r)
    refine QRat.le_of_eqv_left hsplit (QRat.le_trans hS2r_le ?_)
    -- Show `sizeA^(2r-1) * (3 * N * (64*r)^r) ≤ (384 * r * sizeA^2)^r`!
    have hcoeff : sizeA ^ (2 * r - 1) * (3 * N * (64 * r) ^ r) ≤ (384 * r * (sizeA * sizeA)) ^ r := by
      have h3r : 3 ≤ 3 ^ r := by
        have h1 : 3 ^ 1 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr_pos
        simpa using h1
      have hAsplit : sizeA ^ (2 * r - 1) * sizeA = (sizeA * sizeA) ^ r := by
        rw [← Nat.pow_succ, Nat.succ_eq_add_one, show 2 * r - 1 + 1 = 2 * r by omega, ← Nat.pow_two, ← Nat.pow_mul]
      calc sizeA ^ (2 * r - 1) * (3 * N * (64 * r) ^ r)
          ≤ sizeA ^ (2 * r - 1) * (3 * (2 ^ r * sizeA) * (64 * r) ^ r) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hN_le))
        _ = (sizeA ^ (2 * r - 1) * sizeA) * (3 * (2 ^ r * (64 * r) ^ r)) := by ac_rfl
        _ ≤ (sizeA * sizeA) ^ r * (3 ^ r * (2 ^ r * (64 * r) ^ r)) := by
            rw [hAsplit]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3r)
        _ = (384 * r * (sizeA * sizeA)) ^ r := by
            rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]; congr 1; ac_rfl
    let Q := qpow S r
    have hQ_num : 0 ≤ Q.num := by
      have := qpow_nonneg hS_nn r; unfold QRat.zero QRat.ofInt at this; change 0 * (Q.den : Int) ≤ Q.num * 1 at this; omega
    unfold QRat.ofNat
    change (((sizeA ^ (2 * r - 1) : Nat) : Int) * (((3 * N * (64 * r) ^ r : Nat) : Int) * Q.num)) * ((Q.den * 1 : Nat) : Int) ≤
      (Q.num * (((384 * r * (sizeA * sizeA)) ^ r : Nat) : Int)) * ((1 * (1 * Q.den) : Nat) : Int)
    have hci : ((sizeA ^ (2 * r - 1) * (3 * N * (64 * r) ^ r) : Nat) : Int) ≤ (((384 * r * (sizeA * sizeA)) ^ r : Nat) : Int) :=
      Int.ofNat_le.mpr hcoeff
    simp only [Int.natCast_mul, Int.natCast_one] at hci ⊢
    have h1 := Int.mul_le_mul_of_nonneg_right hci (Int.mul_nonneg hQ_num (Int.natCast_nonneg Q.den)); grind
  -- Take `r`-th root (`qrat_le_of_qpow_le`): `S ≤ 384 * r * sizeA^2`!
  have hS_ub : S ≤ QRat.ofNat (384 * r * (sizeA * sizeA)) :=
    qrat_le_of_qpow_le hS_nn (qrat_ofNat_nonneg _) hr_pos
      (QRat.le_of_eqv_right hSr_le (QRat.eqv_symm (qpow_ofNat_eqv _ r)))
  -- Combine `d * sizeA^2 ≤ L^2 * S ≤ L^2 * 384 * r * sizeA^2` and cancel `sizeA^2 > 0`!
  have hcomb := QRat.le_trans hS_lb (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (L * L)) hS_ub)
  unfold QRat.ofNat at hcomb
  change ((d * (sizeA * sizeA) : Nat) : Int) * ((1 * 1 : Nat) : Int) ≤
    (((L * L : Nat) : Int) * ((384 * r * (sizeA * sizeA) : Nat) : Int)) * 1 at hcomb
  have hnat : d * (sizeA * sizeA) ≤ (384 * L * L * r) * (sizeA * sizeA) := by
    have h1 : d * (sizeA * sizeA) ≤ L * L * (384 * r * (sizeA * sizeA)) := by
      have : ((d * (sizeA * sizeA) : Nat) : Int) ≤ ((L * L * (384 * r * (sizeA * sizeA)) : Nat) : Int) := by
        simp only [Int.natCast_mul] at hcomb ⊢; omega
      exact Int.ofNat_le.mp this
    have heq : L * L * (384 * r * (sizeA * sizeA)) = (384 * L * L * r) * (sizeA * sizeA) := by ac_rfl
    omega
  exact Nat.le_of_mul_le_mul_right hnat (Nat.mul_pos hA hA)

end Wave8Apex.AllPrimeKhintchineChang
