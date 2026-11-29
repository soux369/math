/-
  Self-contained Lean 4 formalization of Gary Detlefs's mod-210
  characterization of OEIS A045468 (Dec 29 2011):

    A045468 = { p prime | p mod 5 ∈ {1, 4} }.

    For every prime p without exception:
      p mod 5 ∈ {1, 4} ↔ p^6 mod 210 = 1.

    Proof outline (Chinese Remainder Theorem across 210 = 2 * 3 * 5 * 7):
      - For q ∈ {2, 3, 7}: n^6 ≡ 1 (mod q) ↔ q ∤ n.
      - For q = 5:         n^6 ≡ 1 (mod 5) ↔ n mod 5 ∈ {1, 4}.
      - The prime divisors 2, 3, 5, 7 of 210 fail both sides
        (2^6, 3^6, 5^6, 7^6 ≡ 64, 99, 85, 49 mod 210).
      - Every prime p > 7 is coprime to 2, 3, 7, and satisfies
        p^6 mod 210 = 1 if p mod 5 ∈ {1, 4}, or 169 if p mod 5 ∈ {2, 3}.
      - Exactly 24 residue classes r mod 210 satisfy r^6 ≡ 1 (mod 210).
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Residue condition modulo 5 defining OEIS A045468: p mod 5 ∈ {1, 4}. -/
def mod5OneOrFour (p : Nat) : Prop :=
  p % 5 = 1 ∨ p % 5 = 4

/-- OEIS A045468: primes p with p mod 5 ∈ {1, 4}. -/
def inA045468 (p : Nat) : Prop :=
  IsPrime p ∧ mod5OneOrFour p

/-- Detlefs's mod-210 characterization: p^6 mod 210 = 1. -/
def detlefsMod210 (p : Nat) : Prop :=
  (p ^ 6) % 210 = 1

/-! ### Helper lemmas on modular arithmetic and CRT across 210 = 2 · 3 · 5 · 7 -/

private theorem pow_mod_eq (a k m : Nat) : (a ^ k) % m = ((a % m) ^ k) % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod ((a % m) ^ k) (a % m) m, Nat.mod_mod]

/-- Chinese Remainder Theorem for residue 1 modulo 210 = 2 · 3 · 5 · 7. -/
theorem mod210_eq_one_iff (n : Nat) :
    n % 210 = 1 ↔ n % 2 = 1 ∧ n % 3 = 1 ∧ n % 5 = 1 ∧ n % 7 = 1 := by
  omega

/-- Chinese Remainder Theorem for residue 169 modulo 210 = 2 · 3 · 5 · 7. -/
theorem mod210_eq_169_iff (n : Nat) :
    n % 210 = 169 ↔ n % 2 = 1 ∧ n % 3 = 1 ∧ n % 5 = 4 ∧ n % 7 = 1 := by
  omega

/-! ### Sixth-power residue tables modulo 2, 3, 5, and 7 -/

theorem pow6_mod2_iff (n : Nat) : (n ^ 6) % 2 = 1 ↔ n % 2 ≠ 0 := by
  rw [pow_mod_eq n 6 2]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with r | r <;> rw [r] <;> decide

theorem pow6_mod3_iff (n : Nat) : (n ^ 6) % 3 = 1 ↔ n % 3 ≠ 0 := by
  rw [pow_mod_eq n 6 3]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with r | r | r <;> rw [r] <;> decide

theorem pow6_mod5_eq_one_iff (n : Nat) :
    (n ^ 6) % 5 = 1 ↔ n % 5 = 1 ∨ n % 5 = 4 := by
  rw [pow_mod_eq n 6 5]
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with r | r | r | r | r <;> rw [r] <;> decide

theorem pow6_mod5_eq_four_iff (n : Nat) :
    (n ^ 6) % 5 = 4 ↔ n % 5 = 2 ∨ n % 5 = 3 := by
  rw [pow_mod_eq n 6 5]
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with r | r | r | r | r <;> rw [r] <;> decide

theorem pow6_mod7_iff (n : Nat) : (n ^ 6) % 7 = 1 ↔ n % 7 ≠ 0 := by
  rw [pow_mod_eq n 6 7]
  have h : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
           n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases h with r | r | r | r | r | r | r <;> rw [r] <;> decide

/-- Combined CRT characterization of n^6 ≡ 1 (mod 210) for all n : Nat. -/
theorem pow6_mod210_eq_one_iff (n : Nat) :
    (n ^ 6) % 210 = 1 ↔ n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ mod5OneOrFour n ∧ n % 7 ≠ 0 := by
  unfold mod5OneOrFour
  rw [mod210_eq_one_iff, pow6_mod2_iff, pow6_mod3_iff, pow6_mod5_eq_one_iff, pow6_mod7_iff]

/-! ### Small prime divisors of 210 and primes p > 7 -/

private theorem prime_eq_of_mod_eq_zero {p q : Nat} (hp : IsPrime p) (hq : q ≥ 2)
    (hmod : p % q = 0) : p = q := by
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.2 q hdvd with h1 | hqeq
  · omega
  · exact hqeq.symm

/-- Explicit values of p^6 mod 210 for the prime divisors p ∈ {2, 3, 5, 7} of 210. -/
theorem small_primes_pow6_mod210 :
    (2 ^ 6) % 210 = 64 ∧ (3 ^ 6) % 210 = 99 ∧
    (5 ^ 6) % 210 = 85 ∧ (7 ^ 6) % 210 = 49 := by
  decide

/-- Every prime p > 7 is coprime to 2, 3, 5, and 7. -/
theorem prime_gt_seven_coprime_2357 (p : Nat) (hp : IsPrime p) (hgt : p > 7) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := prime_eq_of_mod_eq_zero hp (by omega) h; omega
  · intro h; have := prime_eq_of_mod_eq_zero hp (by omega) h; omega
  · intro h; have := prime_eq_of_mod_eq_zero hp (by omega) h; omega
  · intro h; have := prime_eq_of_mod_eq_zero hp (by omega) h; omega

/-- For every prime p > 7, p^6 mod 210 is 1 if p mod 5 ∈ {1, 4} and 169 if p mod 5 ∈ {2, 3}. -/
theorem prime_gt_seven_pow6_mod210 (p : Nat) (hp : IsPrime p) (hgt : p > 7) :
    (mod5OneOrFour p → (p ^ 6) % 210 = 1) ∧
    ((p % 5 = 2 ∨ p % 5 = 3) → (p ^ 6) % 210 = 169) := by
  have ⟨h2, h3, _, h7⟩ := prime_gt_seven_coprime_2357 p hp hgt
  constructor
  · intro h5
    exact (pow6_mod210_eq_one_iff p).mpr ⟨h2, h3, h5, h7⟩
  · intro h5
    rw [mod210_eq_169_iff, pow6_mod2_iff, pow6_mod3_iff, pow6_mod5_eq_four_iff, pow6_mod7_iff]
    exact ⟨h2, h3, h5, h7⟩

/-- Dichotomy for primes p > 7: p^6 mod 210 ∈ {1, 169}. -/
theorem prime_gt_seven_pow6_mod210_dichotomy (p : Nat) (hp : IsPrime p) (hgt : p > 7) :
    (p ^ 6) % 210 = 1 ∨ (p ^ 6) % 210 = 169 := by
  have ⟨_, _, h5nz, _⟩ := prime_gt_seven_coprime_2357 p hp hgt
  have hcases : mod5OneOrFour p ∨ (p % 5 = 2 ∨ p % 5 = 3) := by
    unfold mod5OneOrFour
    omega
  have ⟨h1, h169⟩ := prime_gt_seven_pow6_mod210 p hp hgt
  rcases hcases with h | h
  · exact Or.inl (h1 h)
  · exact Or.inr (h169 h)

/-! ### Main Theorems and residue-class count -/

/-- Main Theorem: For every prime p without exception, p mod 5 ∈ {1, 4} ↔ p^6 mod 210 = 1. -/
theorem detlefs_iff_A045468 (p : Nat) (hp : IsPrime p) :
    mod5OneOrFour p ↔ detlefsMod210 p := by
  unfold detlefsMod210
  rw [pow6_mod210_eq_one_iff]
  constructor
  · intro h5
    refine ⟨?_, ?_, h5, ?_⟩
    · intro h2
      have hp2 : p = 2 := prime_eq_of_mod_eq_zero hp (by omega) h2
      subst hp2; unfold mod5OneOrFour at h5; omega
    · intro h3
      have hp3 : p = 3 := prime_eq_of_mod_eq_zero hp (by omega) h3
      subst hp3; unfold mod5OneOrFour at h5; omega
    · intro h7
      have hp7 : p = 7 := prime_eq_of_mod_eq_zero hp (by omega) h7
      subst hp7; unfold mod5OneOrFour at h5; omega
  · rintro ⟨_, _, h5, _⟩
    exact h5

/-- Set-membership form of the main theorem for OEIS A045468. -/
theorem inA045468_iff_prime_and_detlefs (p : Nat) :
    inA045468 p ↔ IsPrime p ∧ detlefsMod210 p := by
  unfold inA045468
  constructor
  · rintro ⟨hp, h5⟩
    exact ⟨hp, (detlefs_iff_A045468 p hp).mp h5⟩
  · rintro ⟨hp, hd⟩
    exact ⟨hp, (detlefs_iff_A045468 p hp).mpr hd⟩

/-- Exactly 24 residue classes r modulo 210 satisfy r^6 ≡ 1 (mod 210). -/
theorem count_pow6_mod210_eq_one :
    ((List.range 210).filter (fun r => (r ^ 6) % 210 == 1)).length = 24 := by
  decide

#print axioms detlefs_iff_A045468
#print axioms inA045468_iff_prime_and_detlefs
#print axioms prime_gt_seven_pow6_mod210
#print axioms prime_gt_seven_pow6_mod210_dichotomy
#print axioms small_primes_pow6_mod210
#print axioms count_pow6_mod210_eq_one