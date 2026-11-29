/-
  Self-contained Lean 4 formalization of the disproof of Gary Detlefs's
  conjecture on OEIS A014062 (Aug 06 2013, corrected by Marcus May 29 2015):

    A014062(n) = binomial(n², n).
    Detlefs conjectured that for all n ≥ 1,
      binomial(n², n) ≡ n (mod n³)
    only if n is 1, an odd prime, the square of an odd prime, or the cube
    of an odd prime.

    This is FALSE: n = 16843⁴ = 80478114820849201 satisfies
      binomial(n², n) ≡ n (mod n³),
    yet v_16843(n) = 4 excludes n from Detlefs's list.

  Unconditional vs. hypothesis-dependent split:
    - Proved UNCONDITIONALLY from scratch:
        1. Absorption identity: for all n ≥ 1,
             binomial(n², n) = n * binomial(n² - 1, n - 1),
           and hence the exact congruence equivalence
             binomial(n², n) ≡ n (mod n³) ↔ binomial(n² - 1, n - 1) ≡ 1 (mod n²)
           (`detlefsCongr_iff_absorption`, `detlefsCongr_pow4_iff_absorption`).
        2. Primality of 16843 (`prime_16843`), oddness (`odd_16843`), and
           the exact value 16843⁴ = 80478114820849201 (`counterexample_value`).
        3. Exclusion from Detlefs's list: 16843⁴ is neither 1, nor an odd prime,
           nor the square of an odd prime, nor the cube of an odd prime
           (`counterexample_not_in_detlefs_list`).
    - Passed as EXPLICIT NAMED HYPOTHESES (never as custom axioms):
        * `WolstenholmeReduction`:
            For every odd prime p,
              binomial(p⁸ - 1, p⁴ - 1) ≡ 1 (mod p⁸)
                ↔ ∑_{m=1}^{(p-1)/2} (m(p - m))⁻¹ ≡ 0 (mod p²)
            (the square-zero linearization in ℤ/p⁸ℤ from the README).
        * `Wolstenholme16843`:
            The decisive modular sum at the Wolstenholme prime p = 16843:
              ∑_{m=1}^{8421} (m(16843 - m))⁻¹ ≡ 0 (mod 16843²).
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Standard binomial coefficient via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- OEIS A014062: a(n) = binomial(n², n). -/
def a014062 (n : Nat) : Nat :=
  choose (n * n) n

/-- Detlefs's congruence condition: binomial(n², n) ≡ n (mod n³). -/
def detlefsCongr (n : Nat) : Prop :=
  a014062 n % (n ^ 3) = n % (n ^ 3)

/-- Detlefs's conjectured list: 1, odd primes, squares of odd primes, cubes of odd primes. -/
def InDetlefsList (n : Nat) : Prop :=
  n = 1 ∨ ∃ p : Nat, IsPrime p ∧ p % 2 = 1 ∧ (n = p ∨ n = p ^ 2 ∨ n = p ^ 3)

/-- Detlefs's conjecture (to be disproved). -/
def DetlefsA014062Conjecture : Prop :=
  ∀ n : Nat, n ≥ 1 → detlefsCongr n → InDetlefsList n

/-- Modular inverse predicate modulo `M`: `(a * inv) % M = 1`. -/
def IsModInv (M a inv : Nat) : Prop :=
  (a * inv) % M = 1

/-- Sum ∑_{m=1}^k f(m). -/
def sumOneTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumOneTo f k + f (k + 1)

/-- The Wolstenholme half-sum criterion modulo p²:
    ∑_{m=1}^{(p-1)/2} (m * (p - m))⁻¹ ≡ 0 (mod p²). -/
def WolstenholmeHalfSumZero (p : Nat) : Prop :=
  ∃ inv : Nat → Nat,
    (∀ m : Nat, 1 ≤ m → m ≤ (p - 1) / 2 → IsModInv (p ^ 2) (m * (p - m)) (inv m)) ∧
    sumOneTo inv ((p - 1) / 2) % (p ^ 2) = 0

/-- Explicit named hypothesis for the p-adic linearization reduction in ℤ/p⁸ℤ
    (passed as a hypothesis, never as an axiom). -/
def WolstenholmeReduction : Prop :=
  ∀ p : Nat, IsPrime p → p % 2 = 1 →
    (choose (p ^ 8 - 1) (p ^ 4 - 1) % (p ^ 8) = 1 ↔ WolstenholmeHalfSumZero p)

/-- Explicit named hypothesis for the decisive modular sum at p = 16843
    (passed as a hypothesis, never as an axiom). -/
def Wolstenholme16843 : Prop :=
  WolstenholmeHalfSumZero 16843

/-! ### Part 1 (Unconditional): Absorption identity and congruence equivalence -/

private theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

private theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      unfold choose
      rw [ih (by omega), ih (by omega)]

/-- Absorption identity: (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k. -/
theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      rw [choose_eq_zero_of_lt (by omega : 1 < k + 2),
          choose_eq_zero_of_lt (by omega : 0 < k + 1)]
      simp
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, choose m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          change choose m 0 + choose m 1 = m + 1
          rw [choose_zero, ihm]; omega
      rw [h1, choose_zero]
      omega
    | succ k =>
      change (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
             (n + 2) * (choose n k + choose n (k + 1))
      have ih1 := ih k
      have ih2 := ih (k + 1)
      rw [Nat.mul_add, ih2]
      have hsplit : (k + 2) * choose (n + 1) (k + 1) =
                    (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [hsplit, ih1]
      change (n + 1) * choose n k + (choose n k + choose n (k + 1)) + (n + 1) * choose n (k + 1) =
             (n + 2) * (choose n k + choose n (k + 1))
      rw [Nat.mul_add, show n + 2 = (n + 1) + 1 by omega]
      rw [Nat.add_mul (n + 1) 1, Nat.add_mul (n + 1) 1, Nat.one_mul, Nat.one_mul]
      omega

/-- Unconditional absorption identity for A014062:
    for every n ≥ 1, binomial(n², n) = n * binomial(n² - 1, n - 1). -/
theorem a014062_eq_mul_choose (n : Nat) (hn : n ≥ 1) :
    a014062 n = n * choose (n * n - 1) (n - 1) := by
  unfold a014062
  have hnn : n * n ≥ 1 := by
    have := Nat.mul_le_mul hn hn
    omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, n * n = M + 1 := ⟨n * n - 1, by omega⟩
  have habs := succ_mul_choose_succ M m
  have hMsub : n * n - 1 = M := by omega
  have hmsub : n - 1 = m := by omega
  rw [← hm, ← hM, ← hMsub, ← hmsub] at habs
  have hmul : n * choose (n * n) n = n * (n * choose (n * n - 1) (n - 1)) := by
    rw [← Nat.mul_assoc]
    exact habs
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- Unconditional equivalence: for every n ≥ 1,
    binomial(n², n) ≡ n (mod n³) ↔ binomial(n² - 1, n - 1) ≡ 1 (mod n²). -/
theorem detlefsCongr_iff_absorption (n : Nat) (hn : n ≥ 1) :
    detlefsCongr n ↔ choose (n * n - 1) (n - 1) % (n ^ 2) = 1 % (n ^ 2) := by
  unfold detlefsCongr
  rw [a014062_eq_mul_choose n hn]
  have hpow3 : n ^ 3 = n * n ^ 2 := by
    rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ, Nat.mul_comm]
  rw [hpow3, Nat.mul_mod_mul_left]
  have h1 : n % (n * n ^ 2) = n * (1 % (n ^ 2)) := by
    have := Nat.mul_mod_mul_left n 1 (n ^ 2)
    rw [Nat.mul_one] at this
    exact this
  rw [h1]
  constructor
  · exact Nat.eq_of_mul_eq_mul_left (by omega)
  · intro h; rw [h]

/-- Specialization of the absorption equivalence to n = p⁴ (for any p ≥ 2):
    a(p⁴) ≡ p⁴ (mod p¹²) ↔ binomial(p⁸ - 1, p⁴ - 1) ≡ 1 (mod p⁸). -/
theorem detlefsCongr_pow4_iff_absorption (p : Nat) (hp : p ≥ 2) :
    detlefsCongr (p ^ 4) ↔ choose (p ^ 8 - 1) (p ^ 4 - 1) % (p ^ 8) = 1 := by
  have hp4_pos : p ^ 4 ≥ 1 := Nat.one_le_pow 4 p (by omega)
  rw [detlefsCongr_iff_absorption (p ^ 4) hp4_pos]
  have hsq : p ^ 4 * p ^ 4 = p ^ 8 := by rw [← Nat.pow_add]
  have hsq2 : (p ^ 4) ^ 2 = p ^ 8 := by rw [← Nat.pow_mul]
  have hp8_gt1 : 1 < p ^ 8 := by
    have h2 : 2 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp 8
    have h256 : 2 ^ 8 = 256 := by decide
    omega
  rw [hsq, hsq2, Nat.mod_eq_of_lt hp8_gt1]

/-! ### Part 2 (Unconditional): Primality of 16843 and exclusion of 16843⁴ from Detlefs's list -/

private theorem no_small_divisor_16843 :
    ∀ d : Fin 130, d.val ≥ 2 → 16843 % d.val ≠ 0 := by
  decide

/-- Unconditional proof that 16843 is prime (exhaustive trial division up to ⌊√16843⌋ = 129). -/
theorem prime_16843 : IsPrime 16843 := by
  refine ⟨by decide, ?_⟩
  intro d hdvd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = 16843
    · exact Or.inr hdp
    · exfalso
      rcases hdvd with ⟨q, hq⟩
      have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hq
      have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq
      have hd2 : d ≥ 2 := by omega
      have hq2 : q ≥ 2 := by
        by_cases hq1 : q = 1
        · subst hq1; simp at hq; exact absurd hq.symm hdp
        · omega
      by_cases hd130 : d < 130
      · exact no_small_divisor_16843 ⟨d, hd130⟩ hd2 (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩)
      · by_cases hq130 : q < 130
        · exact no_small_divisor_16843 ⟨q, hq130⟩ hq2
            (Nat.mod_eq_zero_of_dvd ⟨d, by rw [Nat.mul_comm]; exact hq⟩)
        · have hge : d * q ≥ 130 * 130 := Nat.mul_le_mul (by omega) (by omega)
          omega

theorem odd_16843 : 16843 % 2 = 1 := by decide

/-- Exact decimal value of the counterexample n = 16843⁴. -/
theorem counterexample_value : 16843 ^ 4 = 80478114820849201 := by decide

private theorem dvd_gcd_mul {p m a b : Nat} (ha : p ∣ a * m) (hb : p ∣ b * m) :
    p ∣ Nat.gcd a b * m := by
  by_cases ha0 : a = 0
  · subst ha0
    simpa [Nat.gcd_zero_left] using hb
  · rw [Nat.gcd_rec]
    have hrem : p ∣ (b % a) * m := by
      rcases ha with ⟨ka, hka⟩
      rcases hb with ⟨kb, hkb⟩
      have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
      have hmul : b * m = a * m * (b / a) + (b % a) * m := by
        calc b * m = (a * (b / a) + b % a) * m := by rw [← hdiv]
          _ = a * (b / a) * m + (b % a) * m := by rw [Nat.add_mul]
          _ = a * m * (b / a) + (b % a) * m := by
            rw [Nat.mul_assoc, Nat.mul_comm (b / a) m, ← Nat.mul_assoc]
      rw [hka, hkb] at hmul
      refine ⟨kb - ka * (b / a), ?_⟩
      have hle : p * ka * (b / a) ≤ p * kb := by omega
      have hsub : p * (kb - ka * (b / a)) = p * kb - p * ka * (b / a) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_assoc]
      omega
    have hlt : b % a < a := Nat.mod_lt b (by omega)
    exact dvd_gcd_mul hrem ha
termination_by a
decreasing_by exact hlt

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hdvd with h1 | hp_eq
  · right
    have hpm : p ∣ p * b := ⟨b, rfl⟩
    have hg := dvd_gcd_mul hpm h
    rw [h1, Nat.one_mul] at hg
    exact hg
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

private theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) :
    p ∣ a := by
  induction k with
  | zero =>
    have : p ≤ 1 := Nat.le_of_dvd (by decide) h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

/-- Unconditional proof that 16843⁴ is NOT in Detlefs's conjectured list
    (v_16843(16843⁴) = 4, whereas every element of the list has valuation 0, 1, 2, or 3). -/
theorem counterexample_not_in_detlefs_list : ¬ InDetlefsList (16843 ^ 4) := by
  unfold InDetlefsList
  rintro (h1 | ⟨q, hq_prime, _, hq_cases⟩)
  · revert h1; decide
  · have hq_dvd_pow4 : q ∣ 16843 ^ 4 := by
      rcases hq_cases with h | h | h
      · exact ⟨1, by rw [Nat.mul_one]; exact h⟩
      · exact ⟨q, by rw [← Nat.pow_two]; exact h⟩
      · exact ⟨q ^ 2, by rw [Nat.mul_comm, ← Nat.pow_succ]; exact h⟩
    have hq_dvd_16843 : q ∣ 16843 := prime_dvd_pow hq_prime hq_dvd_pow4
    have hq_eq : q = 16843 := by
      rcases prime_16843.2 q hq_dvd_16843 with h1 | heq
      · have := hq_prime.1; omega
      · exact heq
    subst hq_eq
    rcases hq_cases with h | h | h <;> (revert h; decide)

/-! ### Part 3 (Conditional on explicit named hypotheses): Disproof of Detlefs's conjecture -/

/-- Equivalence for prime fourth powers (conditional on `hRed : WolstenholmeReduction`):
    for every odd prime p, a(p⁴) ≡ p⁴ (mod p¹²) ↔ p satisfies the Wolstenholme half-sum criterion. -/
theorem a014062_pow4_iff_wolstenholme (hRed : WolstenholmeReduction)
    (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) :
    detlefsCongr (p ^ 4) ↔ WolstenholmeHalfSumZero p := by
  rw [detlefsCongr_pow4_iff_absorption p hp.1]
  exact hRed p hp hodd

/-- Counterexample witness at n = 16843⁴ = 80478114820849201
    (conditional on `hRed : WolstenholmeReduction` and `hW : Wolstenholme16843`). -/
theorem counterexample_16843_pow4 (hRed : WolstenholmeReduction) (hW : Wolstenholme16843) :
    16843 ^ 4 = 80478114820849201 ∧
    detlefsCongr (16843 ^ 4) ∧
    ¬ InDetlefsList (16843 ^ 4) := by
  refine ⟨counterexample_value, ?_, counterexample_not_in_detlefs_list⟩
  exact (a014062_pow4_iff_wolstenholme hRed 16843 prime_16843 odd_16843).mpr hW

/-- Main Disproof Theorem: Detlefs's A014062 conjecture is false
    (conditional on `hRed : WolstenholmeReduction` and `hW : Wolstenholme16843`). -/
theorem detlefs_A014062_disproof (hRed : WolstenholmeReduction) (hW : Wolstenholme16843) :
    ¬ DetlefsA014062Conjecture := by
  intro hConj
  have ⟨_, hcongr, hnot⟩ := counterexample_16843_pow4 hRed hW
  exact hnot (hConj (16843 ^ 4) (by decide) hcongr)

#print axioms detlefsCongr_iff_absorption
#print axioms detlefsCongr_pow4_iff_absorption
#print axioms prime_16843
#print axioms counterexample_value
#print axioms counterexample_not_in_detlefs_list
#print axioms a014062_pow4_iff_wolstenholme
#print axioms counterexample_16843_pow4
#print axioms detlefs_A014062_disproof
