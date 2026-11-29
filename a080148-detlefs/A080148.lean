/-
  Self-contained Lean 4 formalization of Gary Detlefs's binomial
  characterization of OEIS A080148 (Dec 06 2011):

    A080148 = { k | prime(k) ≡ 3 (mod 4) }.

    Core theorem (in fact true for every natural number n, and in particular
    for every prime p without exception):
      binomial(n, 3) is odd ↔ n ≡ 3 (mod 4).

    For p = 2 both sides fail: binomial(2, 3) = 0 and 2 % 4 = 2 ≠ 3.
    Consequently, for any enumeration `prime : Nat → Nat` of the primes,
    the index sets `{ k | binomial(prime k, 3) % 2 = 1 }` and
    `{ k | prime k % 4 = 3 }` coincide identically.
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Standard binomial coefficient via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-! ### Closed forms for choose n 1, choose n 2, and choose n 3 -/

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change choose n 0 + choose n 1 = n + 1
    rw [choose_zero, ih]
    omega

theorem two_mul_choose_two (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (choose n 1 + choose n 2) = (n + 1) * n
    rw [Nat.mul_add, choose_one, ih]
    cases n with
    | zero => decide
    | succ m =>
      change 2 * (m + 1) + (m + 1) * m = (m + 1 + 1) * (m + 1)
      rw [Nat.mul_comm (m + 1) m, ← Nat.add_mul]
      rw [show 2 + m = m + 1 + 1 by omega]

theorem six_mul_choose_three (n : Nat) :
    6 * choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 6 * (choose n 2 + choose n 3) = (n + 1) * n * (n - 1)
    rw [Nat.mul_add, show 6 * choose n 2 = 3 * (2 * choose n 2) by omega]
    rw [two_mul_choose_two, ih]
    cases n with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ k =>
        change 3 * ((k + 2) * (k + 1)) + (k + 2) * (k + 1) * k = (k + 3) * (k + 2) * (k + 1)
        calc 3 * ((k + 2) * (k + 1)) + (k + 2) * (k + 1) * k
            = 3 * ((k + 2) * (k + 1)) + k * ((k + 2) * (k + 1)) := by
              rw [Nat.mul_comm ((k + 2) * (k + 1)) k]
          _ = (3 + k) * ((k + 2) * (k + 1)) := by rw [← Nat.add_mul]
          _ = (k + 3) * (k + 2) * (k + 1) := by
              rw [show 3 + k = k + 3 by omega, Nat.mul_assoc]

theorem choose_three_eq (n : Nat) :
    choose n 3 = n * (n - 1) * (n - 2) / 6 := by
  have h := six_mul_choose_three n
  omega

/-! ### Parity characterization: binomial(n, 3) is odd ↔ n ≡ 3 (mod 4) -/

private theorem prod_three_mod12_fin :
    ∀ r : Fin 12, (r.val * (r.val + 11) * (r.val + 10)) % 12 = 6 ↔ r.val % 4 = 3 := by
  decide

private theorem prod_three_mod12_eq (n : Nat) (hn : n ≥ 2) :
    (n * (n - 1) * (n - 2)) % 12 =
      ((n % 12) * ((n % 12) + 11) * ((n % 12) + 10)) % 12 := by
  have h1 : (n - 1) % 12 = ((n % 12) + 11) % 12 := by omega
  have h2 : (n - 2) % 12 = ((n % 12) + 10) % 12 := by omega
  calc (n * (n - 1) * (n - 2)) % 12
      = (((n % 12) * ((n - 1) % 12)) % 12 * ((n - 2) % 12)) % 12 := by
        rw [Nat.mul_mod, Nat.mul_mod n (n - 1) 12]
    _ = (((n % 12) * (((n % 12) + 11) % 12)) % 12 * (((n % 12) + 10) % 12)) % 12 := by
        rw [h1, h2]
    _ = (((n % 12) % 12 * (((n % 12) + 11) % 12)) % 12 * (((n % 12) + 10) % 12)) % 12 := by
        rw [Nat.mod_mod]
    _ = ((n % 12) * ((n % 12) + 11) * ((n % 12) + 10)) % 12 := by
        rw [← Nat.mul_mod (n % 12) ((n % 12) + 11) 12]
        rw [← Nat.mul_mod ((n % 12) * ((n % 12) + 11)) ((n % 12) + 10) 12]

/-- General parity theorem: for every natural number n,
    binomial(n, 3) is odd iff n ≡ 3 (mod 4). -/
theorem choose_three_odd_iff (n : Nat) :
    choose n 3 % 2 = 1 ↔ n % 4 = 3 := by
  by_cases hn : n < 2
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  · have hge : n ≥ 2 := by omega
    have h6 := six_mul_choose_three n
    have hpar : choose n 3 % 2 = 1 ↔ (n * (n - 1) * (n - 2)) % 12 = 6 := by omega
    rw [hpar, prod_three_mod12_eq n hge]
    have hfin := prod_three_mod12_fin ⟨n % 12, Nat.mod_lt n (by decide)⟩
    have hmod4 : (n % 12) % 4 = n % 4 := by omega
    rw [hmod4] at hfin
    exact hfin

/-! ### Main Theorems for OEIS A080148 -/

/-- Main Theorem: For every prime p, binomial(p, 3) is odd ↔ p ≡ 3 (mod 4). -/
theorem detlefs_A080148_prime (p : Nat) (_hp : IsPrime p) :
    choose p 3 % 2 = 1 ↔ p % 4 = 3 :=
  choose_three_odd_iff p

/-- Edge case p = 2: both sides are false (binomial(2, 3) = 0 and 2 % 4 ≠ 3). -/
theorem prime_two_edge_case :
    choose 2 3 = 0 ∧ choose 2 3 % 2 ≠ 1 ∧ 2 % 4 ≠ 3 := by
  decide

/-- Index-set equality: for any prime enumeration `prime : Nat → Nat`,
    Detlefs's index condition agrees pointwise with A080148. -/
theorem detlefs_A080148_index_iff (prime : Nat → Nat) (hprime : ∀ k, IsPrime (prime k)) (k : Nat) :
    choose (prime k) 3 % 2 = 1 ↔ prime k % 4 = 3 :=
  detlefs_A080148_prime (prime k) (hprime k)

#print axioms choose_three_odd_iff
#print axioms detlefs_A080148_prime
#print axioms detlefs_A080148_index_iff
#print axioms prime_two_edge_case
#print axioms choose_three_eq
