/-
  Self-contained Lean 4 formalization of Gary Detlefs's Fibonacci
  characterizations of OEIS A033199 and OEIS A084865 (May 26 2014):

    - A033199 (primes of the form x² + 6y²):
        For every prime p without exception,
          p = x² + 6y² ↔ p mod 6 = 1 ∧ Fib(p) mod 6 = 1.
        (For p = 2, 3, both sides are false.)

    - A084865 (primes of the form 2x² + 3y²):
        For every prime p > 3,
          p = 2x² + 3y² ↔ (p mod 6) * (Fib(p) mod 6) = 25.
        The primes p = 2 = 2·1² + 3·0² and p = 3 = 2·0² + 3·1² are terms of
        A084865 but are exceptions to the Fibonacci product condition
        (giving products 2 and 6 instead of 25).

  Unconditional vs. hypothesis-dependent split:
    - Proved UNCONDITIONALLY from scratch:
        1. Pisano period 24 of Fib(n) mod 6 (`fib_mod6_period24`, `fib_mod6_eq_mod24`).
        2. Exact mod-24 residue-class characterizations of the two Fibonacci
           conditions (`detlefsA033199_iff_mod24`, `detlefsA084865_iff_mod24`).
        3. The necessity directions of Cox's discriminant -24 criteria and
           of both Detlefs characterizations (`formX2Plus6Y2_imp_mod24`,
           `form2X2Plus3Y2_imp_mod24`, `detlefs_A033199_necessity`,
           `detlefs_A084865_necessity`).
        4. The edge cases p = 2, 3 for both sequences (`A033199_edge_cases`,
           `A084865_exceptions`).
    - Passed as EXPLICIT NAMED HYPOTHESES (never as custom axioms):
        * `CoxX2Plus6Y2Sufficiency`:
            ∀ p, IsPrime p → p > 3 → (p % 24 = 1 ∨ p % 24 = 7) → IsFormX2Plus6Y2 p
        * `Cox2X2Plus3Y2Sufficiency`:
            ∀ p, IsPrime p → p > 3 → (p % 24 = 5 ∨ p % 24 = 11) → IsForm2X2Plus3Y2 p
        (Cox, *Primes of the Form x² + ny²*, discriminant -24).
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Standard Fibonacci sequence: F(0) = 0, F(1) = 1, F(n + 2) = F(n + 1) + F(n). -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Representation by the quadratic form x² + 6y² (OEIS A033199 for primes). -/
def IsFormX2Plus6Y2 (n : Nat) : Prop :=
  ∃ x y : Nat, n = x * x + 6 * y * y

/-- Representation by the quadratic form 2x² + 3y² (OEIS A084865 for primes). -/
def IsForm2X2Plus3Y2 (n : Nat) : Prop :=
  ∃ x y : Nat, n = 2 * x * x + 3 * y * y

/-- Detlefs's Fibonacci condition for A033199: p mod 6 = 1 ∧ Fib(p) mod 6 = 1. -/
def detlefsA033199 (n : Nat) : Prop :=
  n % 6 = 1 ∧ fib n % 6 = 1

/-- Detlefs's Fibonacci condition for A084865: (p mod 6) * (Fib(p) mod 6) = 25. -/
def detlefsA084865 (n : Nat) : Prop :=
  (n % 6) * (fib n % 6) = 25

/-- Cox's classical sufficiency criterion for x² + 6y² (discriminant -24),
    passed as an explicit named hypothesis rather than an axiom. -/
def CoxX2Plus6Y2Sufficiency : Prop :=
  ∀ p : Nat, IsPrime p → p > 3 → (p % 24 = 1 ∨ p % 24 = 7) → IsFormX2Plus6Y2 p

/-- Cox's classical sufficiency criterion for 2x² + 3y² (discriminant -24),
    passed as an explicit named hypothesis rather than an axiom. -/
def Cox2X2Plus3Y2Sufficiency : Prop :=
  ∀ p : Nat, IsPrime p → p > 3 → (p % 24 = 5 ∨ p % 24 = 11) → IsForm2X2Plus3Y2 p

/-! ### Part 1 (Unconditional): Pisano period 24 of Fib(n) mod 6 -/

private def stepFibMod6 (p : Nat × Nat) : Nat × Nat :=
  (p.2, (p.1 + p.2) % 6)

private def iterStep : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | k + 1, p => iterStep k (stepFibMod6 p)

private def fibPairMod6 (n : Nat) : Nat × Nat :=
  (fib n % 6, fib (n + 1) % 6)

private theorem fibPairMod6_succ (n : Nat) :
    fibPairMod6 (n + 1) = stepFibMod6 (fibPairMod6 n) := by
  unfold fibPairMod6 stepFibMod6
  have hfib : fib (n + 2) = fib (n + 1) + fib n := rfl
  rw [hfib, Nat.add_mod, Nat.add_comm (fib (n + 1) % 6)]

private theorem fibPairMod6_add (n k : Nat) :
    fibPairMod6 (n + k) = iterStep k (fibPairMod6 n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by omega]
    rw [ih (n + 1), fibPairMod6_succ]
    rfl

private theorem iterStep_24_fin :
    ∀ a b : Fin 6, iterStep 24 (a.val, b.val) = (a.val, b.val) := by
  decide

private theorem iterStep_24_id (a b : Nat) (ha : a < 6) (hb : b < 6) :
    iterStep 24 (a, b) = (a, b) :=
  iterStep_24_fin ⟨a, ha⟩ ⟨b, hb⟩

/-- Pisano periodicity: Fib(n + 24) ≡ Fib(n) (mod 6) for all n. -/
theorem fib_mod6_period24 (n : Nat) :
    fib (n + 24) % 6 = fib n % 6 := by
  have h := fibPairMod6_add n 24
  have hid := iterStep_24_id (fib n % 6) (fib (n + 1) % 6)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hp : fibPairMod6 (n + 24) = fibPairMod6 n := by
    rw [h]
    exact hid
  exact congrArg Prod.fst hp

/-- Fib(n) mod 6 depends only on n mod 24. -/
theorem fib_mod6_eq_mod24 (n : Nat) :
    fib n % 6 = fib (n % 24) % 6 := by
  by_cases h : n < 24
  · rw [Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
    rw [fib_mod6_period24, show (m + 24) % 24 = m % 24 by omega]
    exact fib_mod6_eq_mod24 m
termination_by n
decreasing_by omega

/-! ### Part 2 (Unconditional): Exact mod-24 tables for both Fibonacci conditions -/

private theorem fib_mod6_tables_fin :
    ∀ r : Fin 24,
      (fib r.val % 6 = 1 ↔
        r.val = 1 ∨ r.val = 2 ∨ r.val = 7 ∨ r.val = 10 ∨ r.val = 17 ∨ r.val = 23) ∧
      (fib r.val % 6 = 5 ↔
        r.val = 5 ∨ r.val = 11 ∨ r.val = 13 ∨ r.val = 14 ∨ r.val = 19 ∨ r.val = 22) ∧
      ((r.val % 6 = 1 ∧ fib r.val % 6 = 1) ↔ r.val = 1 ∨ r.val = 7) ∧
      ((r.val % 6) * (fib r.val % 6) = 25 ↔ r.val = 5 ∨ r.val = 11) := by
  decide

/-- Exact residue classes where Fib(n) mod 6 = 1. -/
theorem fib_mod6_eq_one_iff (n : Nat) :
    fib n % 6 = 1 ↔
      n % 24 = 1 ∨ n % 24 = 2 ∨ n % 24 = 7 ∨ n % 24 = 10 ∨ n % 24 = 17 ∨ n % 24 = 23 := by
  rw [fib_mod6_eq_mod24 n]
  exact (fib_mod6_tables_fin ⟨n % 24, Nat.mod_lt n (by decide)⟩).1

/-- Exact residue classes where Fib(n) mod 6 = 5. -/
theorem fib_mod6_eq_five_iff (n : Nat) :
    fib n % 6 = 5 ↔
      n % 24 = 5 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 14 ∨ n % 24 = 19 ∨ n % 24 = 22 := by
  rw [fib_mod6_eq_mod24 n]
  exact (fib_mod6_tables_fin ⟨n % 24, Nat.mod_lt n (by decide)⟩).2.1

/-- For every natural number n, (n mod 6 = 1 ∧ Fib(n) mod 6 = 1) ↔ n ≡ 1 or 7 (mod 24). -/
theorem detlefsA033199_iff_mod24 (n : Nat) :
    detlefsA033199 n ↔ n % 24 = 1 ∨ n % 24 = 7 := by
  unfold detlefsA033199
  have h6 : n % 6 = (n % 24) % 6 := by omega
  rw [h6, fib_mod6_eq_mod24 n]
  exact (fib_mod6_tables_fin ⟨n % 24, Nat.mod_lt n (by decide)⟩).2.2.1

/-- For every natural number n, (n mod 6) * (Fib(n) mod 6) = 25 ↔ n ≡ 5 or 11 (mod 24). -/
theorem detlefsA084865_iff_mod24 (n : Nat) :
    detlefsA084865 n ↔ n % 24 = 5 ∨ n % 24 = 11 := by
  unfold detlefsA084865
  have h6 : n % 6 = (n % 24) % 6 := by omega
  rw [h6, fib_mod6_eq_mod24 n]
  exact (fib_mod6_tables_fin ⟨n % 24, Nat.mod_lt n (by decide)⟩).2.2.2

/-! ### Part 3 (Unconditional): Necessity of mod-24 conditions and edge cases p = 2, 3 -/

private theorem prime_gt_three_coprime_6 (p : Nat) (hp : IsPrime p) (hgt : p > 3) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 := by
  constructor
  · intro h2
    rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
  · intro h3
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

private theorem form1_mod24_fin :
    ∀ x y : Fin 24,
      let r := (x.val * x.val + 6 * y.val * y.val) % 24
      r % 2 ≠ 0 → r % 3 ≠ 0 → r = 1 ∨ r = 7 := by
  decide

private theorem form2_mod24_fin :
    ∀ x y : Fin 24,
      let r := (2 * x.val * x.val + 3 * y.val * y.val) % 24
      r % 2 ≠ 0 → r % 3 ≠ 0 → r = 5 ∨ r = 11 := by
  decide

/-- Unconditional necessity of Cox's criterion for x² + 6y²:
    every prime p > 3 of the form x² + 6y² satisfies p ≡ 1 or 7 (mod 24). -/
theorem formX2Plus6Y2_imp_mod24 (p : Nat) (hp : IsPrime p) (hgt : p > 3)
    (hform : IsFormX2Plus6Y2 p) :
    p % 24 = 1 ∨ p % 24 = 7 := by
  rcases hform with ⟨x, y, rfl⟩
  have ⟨h2, h3⟩ := prime_gt_three_coprime_6 _ hp hgt
  have hmod : (x * x + 6 * y * y) % 24 =
      ((x % 24) * (x % 24) + 6 * (y % 24) * (y % 24)) % 24 := by
    rw [Nat.add_mod, Nat.mul_mod x x 24]
    rw [Nat.mul_mod (6 * y) y 24, Nat.mul_mod 6 y 24]
    rw [Nat.add_mod ((x % 24) * (x % 24))]
    rw [Nat.mul_mod (x % 24) (x % 24) 24, Nat.mod_mod]
    rw [Nat.mul_mod (6 * (y % 24)) (y % 24) 24, Nat.mul_mod 6 (y % 24) 24, Nat.mod_mod]
  have hfin := form1_mod24_fin ⟨x % 24, Nat.mod_lt x (by decide)⟩ ⟨y % 24, Nat.mod_lt y (by decide)⟩
  dsimp only at hfin
  rw [← hmod] at hfin
  exact hfin (by omega) (by omega)

/-- Unconditional necessity of Cox's criterion for 2x² + 3y²:
    every prime p > 3 of the form 2x² + 3y² satisfies p ≡ 5 or 11 (mod 24). -/
theorem form2X2Plus3Y2_imp_mod24 (p : Nat) (hp : IsPrime p) (hgt : p > 3)
    (hform : IsForm2X2Plus3Y2 p) :
    p % 24 = 5 ∨ p % 24 = 11 := by
  rcases hform with ⟨x, y, rfl⟩
  have ⟨h2, h3⟩ := prime_gt_three_coprime_6 _ hp hgt
  have hmod : (2 * x * x + 3 * y * y) % 24 =
      (2 * (x % 24) * (x % 24) + 3 * (y % 24) * (y % 24)) % 24 := by
    rw [Nat.add_mod, Nat.mul_mod (2 * x) x 24, Nat.mul_mod 2 x 24]
    rw [Nat.mul_mod (3 * y) y 24, Nat.mul_mod 3 y 24]
    rw [Nat.add_mod (2 * (x % 24) * (x % 24))]
    rw [Nat.mul_mod (2 * (x % 24)) (x % 24) 24, Nat.mul_mod 2 (x % 24) 24, Nat.mod_mod]
    rw [Nat.mul_mod (3 * (y % 24)) (y % 24) 24, Nat.mul_mod 3 (y % 24) 24, Nat.mod_mod]
  have hfin := form2_mod24_fin ⟨x % 24, Nat.mod_lt x (by decide)⟩ ⟨y % 24, Nat.mod_lt y (by decide)⟩
  dsimp only at hfin
  rw [← hmod] at hfin
  exact hfin (by omega) (by omega)

/-- Edge cases p = 2, 3 for A033199: both sides are false. -/
theorem A033199_edge_cases :
    ¬ IsFormX2Plus6Y2 2 ∧ ¬ detlefsA033199 2 ∧
    ¬ IsFormX2Plus6Y2 3 ∧ ¬ detlefsA033199 3 := by
  refine ⟨?_, by unfold detlefsA033199; decide, ?_, by unfold detlefsA033199; decide⟩
  · rintro ⟨x, y, h⟩
    cases y with
    | zero =>
      cases x with
      | zero => omega
      | succ x =>
        cases x with
        | zero => omega
        | succ x =>
          have h4 : (x + 1 + 1) * (x + 1 + 1) ≥ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
          omega
    | succ y =>
      have h6 : 6 * (y + 1) * (y + 1) ≥ 6 * 1 := Nat.mul_le_mul (by omega) (by omega)
      omega
  · rintro ⟨x, y, h⟩
    cases y with
    | zero =>
      cases x with
      | zero => omega
      | succ x =>
        cases x with
        | zero => omega
        | succ x =>
          have h4 : (x + 1 + 1) * (x + 1 + 1) ≥ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
          omega
    | succ y =>
      have h6 : 6 * (y + 1) * (y + 1) ≥ 6 * 1 := Nat.mul_le_mul (by omega) (by omega)
      omega

/-- Exceptions p = 2, 3 for A084865: both are represented by 2x² + 3y²
    (2 = 2·1² + 3·0², 3 = 2·0² + 3·1²), but their Fibonacci products are 2 and 6 ≠ 25. -/
theorem A084865_exceptions :
    IsForm2X2Plus3Y2 2 ∧ (2 % 6) * (fib 2 % 6) = 2 ∧ ¬ detlefsA084865 2 ∧
    IsForm2X2Plus3Y2 3 ∧ (3 % 6) * (fib 3 % 6) = 6 ∧ ¬ detlefsA084865 3 := by
  refine ⟨⟨1, 0, by decide⟩, by decide, by unfold detlefsA084865; decide,
          ⟨0, 1, by decide⟩, by decide, by unfold detlefsA084865; decide⟩

/-- Unconditional necessity for A033199 (all primes p). -/
theorem detlefs_A033199_necessity (p : Nat) (hp : IsPrime p)
    (hform : IsFormX2Plus6Y2 p) : detlefsA033199 p := by
  by_cases hgt : p > 3
  · exact (detlefsA033199_iff_mod24 p).mpr (formX2Plus6Y2_imp_mod24 p hp hgt hform)
  · have hcases : p = 2 ∨ p = 3 := by have := hp.1; omega
    rcases hcases with rfl | rfl
    · exact absurd hform A033199_edge_cases.1
    · exact absurd hform A033199_edge_cases.2.2.1

/-- Unconditional necessity for A084865 (all primes p > 3). -/
theorem detlefs_A084865_necessity (p : Nat) (hp : IsPrime p) (hgt : p > 3)
    (hform : IsForm2X2Plus3Y2 p) : detlefsA084865 p :=
  (detlefsA084865_iff_mod24 p).mpr (form2X2Plus3Y2_imp_mod24 p hp hgt hform)

/-! ### Part 4 (Conditional on Cox's sufficiency hypotheses): Full Equivalences -/

/-- Main Theorem for OEIS A033199 (conditional on `hCox : CoxX2Plus6Y2Sufficiency`):
    for every prime p without exception,
      p = x² + 6y² ↔ p mod 6 = 1 ∧ Fib(p) mod 6 = 1. -/
theorem detlefs_A033199 (hCox : CoxX2Plus6Y2Sufficiency) (p : Nat) (hp : IsPrime p) :
    IsFormX2Plus6Y2 p ↔ detlefsA033199 p := by
  constructor
  · exact detlefs_A033199_necessity p hp
  · intro hdet
    by_cases hgt : p > 3
    · exact hCox p hp hgt ((detlefsA033199_iff_mod24 p).mp hdet)
    · have hcases : p = 2 ∨ p = 3 := by have := hp.1; omega
      rcases hcases with rfl | rfl
      · exact absurd hdet A033199_edge_cases.2.1
      · exact absurd hdet A033199_edge_cases.2.2.2

/-- Main Theorem for OEIS A084865 (conditional on `hCox : Cox2X2Plus3Y2Sufficiency`):
    for every prime p > 3,
      p = 2x² + 3y² ↔ (p mod 6) * (Fib(p) mod 6) = 25. -/
theorem detlefs_A084865 (hCox : Cox2X2Plus3Y2Sufficiency)
    (p : Nat) (hp : IsPrime p) (hgt : p > 3) :
    IsForm2X2Plus3Y2 p ↔ detlefsA084865 p := by
  constructor
  · exact detlefs_A084865_necessity p hp hgt
  · intro hdet
    exact hCox p hp hgt ((detlefsA084865_iff_mod24 p).mp hdet)

#print axioms fib_mod6_period24
#print axioms detlefsA033199_iff_mod24
#print axioms detlefsA084865_iff_mod24
#print axioms detlefs_A033199_necessity
#print axioms detlefs_A084865_necessity
#print axioms A033199_edge_cases
#print axioms A084865_exceptions
#print axioms detlefs_A033199
#print axioms detlefs_A084865
