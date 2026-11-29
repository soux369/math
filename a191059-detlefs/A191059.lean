/-
  Self-contained Lean 4 formalization of Gary Detlefs's Fibonacci
  characterization of OEIS A191059 (May 26 2014):

    A191059 = { p prime | (p | 6) = -1 },
    where (n | 6) = (n | 2) * (n | 3) is the Kronecker symbol.

    For every natural number n (not only primes):
      (n | 6) = -1
        ↔ (n mod 6) * (F(n) mod 6) = 5
        ↔ n mod 24 ∈ {13, 17, 19, 23},
    where F is the Fibonacci sequence (F(0) = 0, F(1) = 1).

    Proof outline:
      - (n | 2) depends only on n mod 8, hence on n mod 24.
      - (n | 3) depends only on n mod 3, hence on n mod 24.
      - F(n) mod 6 has Pisano period 24.
      - Checking all 24 residue classes mod 24 establishes the exact
        three-way equivalence.
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Standard Fibonacci sequence: F(0) = 0, F(1) = 1, F(n + 2) = F(n + 1) + F(n). -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Elementary Kronecker symbol (n | 2). -/
def kronecker2 (n : Nat) : Int :=
  match n % 8 with
  | 1 | 7 => 1
  | 3 | 5 => -1
  | _ => 0

/-- Elementary Kronecker symbol (n | 3). -/
def kronecker3 (n : Nat) : Int :=
  match n % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- Elementary Kronecker symbol (n | 6) = (n | 2) * (n | 3). -/
def kronecker6 (n : Nat) : Int :=
  kronecker2 n * kronecker3 n

/-- Detlefs's Fibonacci product condition: (n mod 6) * (F(n) mod 6) = 5. -/
def detlefsFib6 (n : Nat) : Prop :=
  (n % 6) * (fib n % 6) = 5

/-- Explicit mod-24 residue-class condition: n mod 24 ∈ {13, 17, 19, 23}. -/
def mod24Set (n : Nat) : Prop :=
  n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23

/-- OEIS A191059: primes p with Kronecker symbol (p | 6) = -1. -/
def inA191059 (p : Nat) : Prop :=
  IsPrime p ∧ kronecker6 p = -1

/-! ### Pisano period 24 of F(n) mod 6 -/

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

/-- Pisano periodicity of F(n) mod 6 with period 24. -/
theorem fib_mod6_period24 (n : Nat) :
    fib (n + 24) % 6 = fib n % 6 := by
  have h := fibPairMod6_add n 24
  have hid := iterStep_24_id (fib n % 6) (fib (n + 1) % 6)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hp : fibPairMod6 (n + 24) = fibPairMod6 n := by
    rw [h]
    exact hid
  exact congrArg Prod.fst hp

/-- F(n) mod 6 depends only on n mod 24. -/
theorem fib_mod6_eq_mod24 (n : Nat) :
    fib n % 6 = fib (n % 24) % 6 := by
  by_cases h : n < 24
  · rw [Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
    rw [fib_mod6_period24, show (m + 24) % 24 = m % 24 by omega]
    exact fib_mod6_eq_mod24 m
termination_by n
decreasing_by omega

/-! ### Reduction of (n | 6) and (n mod 6) * (F(n) mod 6) to n mod 24 -/

theorem kronecker2_eq_mod24 (n : Nat) : kronecker2 n = kronecker2 (n % 24) := by
  unfold kronecker2
  have h : (n % 24) % 8 = n % 8 := by omega
  rw [h]

theorem kronecker3_eq_mod24 (n : Nat) : kronecker3 n = kronecker3 (n % 24) := by
  unfold kronecker3
  have h : (n % 24) % 3 = n % 3 := by omega
  rw [h]

theorem kronecker6_eq_mod24 (n : Nat) : kronecker6 n = kronecker6 (n % 24) := by
  unfold kronecker6
  rw [kronecker2_eq_mod24, kronecker3_eq_mod24]

theorem detlefsFib6_eq_mod24 (n : Nat) :
    (n % 6) * (fib n % 6) = ((n % 24) % 6) * (fib (n % 24) % 6) := by
  have h6 : (n % 24) % 6 = n % 6 := by omega
  rw [h6, fib_mod6_eq_mod24]

/-! ### Exhaustive verification over all 24 residue classes modulo 24 -/

private theorem mod24_equiv_fin :
    ∀ r : Fin 24,
      (kronecker6 r.val = -1 ↔ (r.val % 6) * (fib r.val % 6) = 5) ∧
      ((r.val % 6) * (fib r.val % 6) = 5 ↔
        r.val = 13 ∨ r.val = 17 ∨ r.val = 19 ∨ r.val = 23) := by
  decide

/-! ### Main Theorems -/

/-- Main Theorem (for all natural numbers n):
    (n | 6) = -1 ↔ (n mod 6) * (F(n) mod 6) = 5 ↔ n mod 24 ∈ {13, 17, 19, 23}. -/
theorem detlefs_A191059_nat (n : Nat) :
    (kronecker6 n = -1 ↔ detlefsFib6 n) ∧
    (detlefsFib6 n ↔ mod24Set n) ∧
    (kronecker6 n = -1 ↔ mod24Set n) := by
  unfold detlefsFib6 mod24Set
  rw [kronecker6_eq_mod24 n, detlefsFib6_eq_mod24 n]
  have hfin := mod24_equiv_fin ⟨n % 24, Nat.mod_lt n (by decide)⟩
  rcases hfin with ⟨h1, h2⟩
  exact ⟨h1, h2, Iff.trans h1 h2⟩

/-- Prime form of Detlefs's characterization for OEIS A191059. -/
theorem detlefs_iff_A191059 (p : Nat) (_hp : IsPrime p) :
    kronecker6 p = -1 ↔ detlefsFib6 p :=
  (detlefs_A191059_nat p).1

/-- Set-membership form of the main theorem for OEIS A191059. -/
theorem inA191059_iff_prime_and_detlefs (p : Nat) :
    inA191059 p ↔ IsPrime p ∧ detlefsFib6 p := by
  unfold inA191059
  constructor
  · rintro ⟨hp, hk⟩
    exact ⟨hp, (detlefs_A191059_nat p).1.mp hk⟩
  · rintro ⟨hp, hd⟩
    exact ⟨hp, (detlefs_A191059_nat p).1.mpr hd⟩

#print axioms detlefs_A191059_nat
#print axioms detlefs_iff_A191059
#print axioms inA191059_iff_prime_and_detlefs
#print axioms fib_mod6_period24