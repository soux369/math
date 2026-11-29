/-
  Self-contained Lean 4 formalization of Gary Detlefs's two binomial
  claims on OEIS A036234 (Aug 05 2013):

    A036234(k) = π(k) + 1 (the number of primes ≤ k, with 1 counted).

    Proved here:
      (Lucas)   For every prime p and every k : Nat,
                  binomial(k * p, p) ≡ k (mod p).
      (Claim 1) For any 1-based strictly increasing enumeration `prime` of all
                primes and any k : Nat,
                  a(k) = π(k) + 1
                       = min { i ≥ 1 | binomial(k * prime(i), prime(i)) mod prime(i) = k }.
      (Claim 2) For every k ≥ 2, letting q be the largest prime ≤ k,
                  binomial(k * q, q) mod q = 0 ↔ k is prime.

  Note on Bertrand's postulate:
    Claim 2 uses Bertrand's postulate (`∀ q ≥ 2, ∃ r, IsPrime r ∧ q < r ∧ r < 2 * q`).
    Rather than introducing a custom `axiom` or `sorry`, Bertrand's postulate is
    passed as an explicit named hypothesis (`hBertrand : BertrandPostulate`) to
    `detlefs_A036234_claim2`.
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Standard binomial coefficient via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Explicit statement of Bertrand's postulate (passed as a hypothesis, not an axiom). -/
def BertrandPostulate : Prop :=
  ∀ q : Nat, q ≥ 2 → ∃ r : Nat, IsPrime r ∧ q < r ∧ r < 2 * q

/-- Specification of a 1-based strictly increasing enumeration of all primes. -/
def IsPrimeEnum1 (prime : Nat → Nat) : Prop :=
  (∀ i : Nat, i ≥ 1 → IsPrime (prime i)) ∧
  (∀ i j : Nat, 1 ≤ i → i < j → prime i < prime j) ∧
  (∀ p : Nat, IsPrime p → ∃ i : Nat, i ≥ 1 ∧ prime i = p)

/-- `m` equals `π(k)` with respect to the 1-based prime enumeration `prime`. -/
def IsPrimePi (prime : Nat → Nat) (k m : Nat) : Prop :=
  (∀ i : Nat, 1 ≤ i → i ≤ m → prime i ≤ k) ∧
  (∀ i : Nat, i > m → prime i > k)

/-- `q` is the largest prime ≤ `k`. -/
def IsLargestPrimeLe (k q : Nat) : Prop :=
  IsPrime q ∧ q ≤ k ∧ ∀ r : Nat, IsPrime r → r ≤ k → r ≤ q

/-- `m` is the least positive index satisfying predicate `P`. -/
def IsMinPosIndex (P : Nat → Prop) (m : Nat) : Prop :=
  m ≥ 1 ∧ P m ∧ ∀ i : Nat, 1 ≤ i → i < m → ¬ P i

/-! ### Elementary Euclid's lemma via Euclidean algorithm -/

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

/-! ### Basic binomial identities and p ∣ choose p j for 0 < j < p -/

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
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

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold choose
    rw [ih, choose_eq_zero_of_lt (by omega)]

/-- Absorption identity: (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k. -/
theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      have h1 : choose 1 (k + 2) = 0 := choose_eq_zero_of_lt (by omega)
      have h2 : choose 0 (k + 1) = 0 := choose_eq_zero_of_lt (by omega)
      rw [h1, h2]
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

/-- For prime p and 0 < j < p, p divides choose p j. -/
theorem prime_dvd_choose {p j : Nat} (hp : IsPrime p) (hj0 : 0 < j) (hjp : j < p) :
    p ∣ choose p j := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have habs := succ_mul_choose_succ p' j'
  have hdvd : (p' + 1) ∣ (j' + 1) * choose (p' + 1) (j' + 1) :=
    ⟨choose p' j', habs⟩
  rcases prime_dvd_mul hp hdvd with h1 | h2
  · exfalso
    rcases h1 with ⟨c, hc⟩
    cases c with
    | zero => omega
    | succ c =>
      have : (p' + 1) * (c + 1) ≥ p' + 1 := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      omega
  · exact h2

/-! ### Vandermonde's identity and Lucas congruence binomial(kp, p) ≡ k (mod p) -/

/-- Sum ∑_{j=0}^{r} f(j). -/
private def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | r + 1 => sumUpTo f r + f (r + 1)

private theorem sumUpTo_dvd {p : Nat} (f : Nat → Nat) (r : Nat)
    (h : ∀ j, j ≤ r → p ∣ f j) : p ∣ sumUpTo f r := by
  induction r with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ r ih =>
    unfold sumUpTo
    exact Nat.dvd_add (ih (fun j hj => h j (by omega))) (h (r + 1) (Nat.le_refl _))

/-- Vandermonde's identity: choose (n + m) r = ∑_{j=0}^r choose n j * choose m (r - j). -/
theorem vandermonde (n m r : Nat) :
    choose (n + m) r = sumUpTo (fun j => choose n j * choose m (r - j)) r := by
  induction n generalizing r with
  | zero =>
    have hz : 0 + m = m := by omega
    rw [hz]
    induction r with
    | zero => simp [sumUpTo, choose_zero]
    | succ r _ =>
      have hrest : ∀ k, sumUpTo (fun j => choose 0 j * choose m (r + 1 - j)) k = choose m (r + 1) := by
        intro k
        induction k with
        | zero => simp [sumUpTo, choose_zero]
        | succ k ihk =>
          unfold sumUpTo
          rw [ihk]
          have h0 : choose 0 (k + 1) = 0 := rfl
          rw [h0]
          simp
      exact (hrest (r + 1)).symm
  | succ n ih =>
    cases r with
    | zero =>
      simp [sumUpTo, choose_zero]
    | succ r =>
      have hadd : n + 1 + m = (n + m) + 1 := by omega
      rw [hadd]
      change choose (n + m) r + choose (n + m) (r + 1) =
             sumUpTo (fun j => choose (n + 1) j * choose m (r + 1 - j)) (r + 1)
      rw [ih r, ih (r + 1)]
      have hshift : ∀ k, k ≤ r →
          sumUpTo (fun j => choose (n + 1) j * choose m (r + 1 - j)) (k + 1) =
          sumUpTo (fun j => choose n j * choose m (r - j)) k +
          sumUpTo (fun j => choose n j * choose m (r + 1 - j)) (k + 1) := by
        intro k hk
        induction k with
        | zero =>
          simp only [sumUpTo, choose_zero, Nat.one_mul, Nat.sub_zero]
          have h01 : (0 : Nat) + 1 = 1 := rfl
          have hsub1 : r + 1 - 1 = r := by omega
          have h1 : choose (n + 1) 1 = choose n 0 + choose n 1 := rfl
          rw [h01, hsub1, h1, choose_zero, Nat.add_mul, Nat.one_mul]
          omega
        | succ k ihk =>
          have hprev := ihk (by omega)
          change sumUpTo (fun j => choose (n + 1) j * choose m (r + 1 - j)) (k + 1) +
                   choose (n + 1) (k + 2) * choose m (r + 1 - (k + 2)) =
                 (sumUpTo (fun j => choose n j * choose m (r - j)) k +
                   choose n (k + 1) * choose m (r - (k + 1))) +
                 (sumUpTo (fun j => choose n j * choose m (r + 1 - j)) (k + 1) +
                   choose n (k + 2) * choose m (r + 1 - (k + 2)))
          rw [hprev]
          have hpas : choose (n + 1) (k + 2) = choose n (k + 1) + choose n (k + 2) := rfl
          have hsub : r + 1 - (k + 2) = r - (k + 1) := by omega
          rw [hpas, Nat.add_mul, hsub]
          omega
      exact (hshift r (Nat.le_refl r)).symm

/-- Step lemma: for prime p, choose (n + p) p ≡ choose n p + 1 (mod p). -/
theorem choose_add_prime_mod (n p : Nat) (hp : IsPrime p) :
    choose (n + p) p % p = (choose n p + 1) % p := by
  rw [vandermonde n p p]
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.1; omega⟩
  unfold sumUpTo
  have hlast : choose n (p' + 1) * choose (p' + 1) (p' + 1 - (p' + 1)) = choose n (p' + 1) := by
    have h0 : p' + 1 - (p' + 1) = 0 := Nat.sub_self (p' + 1)
    rw [h0, choose_zero, Nat.mul_one]
  rw [hlast]
  have hmid : (p' + 1) ∣ sumUpTo (fun j => choose n j * choose (p' + 1) (p' + 1 - j)) p' - 1 := by
    cases p' with
    | zero =>
      have := hp.1
      omega
    | succ p'' =>
      have hsplit : ∀ k, sumUpTo (fun j => choose n j * choose (p'' + 2) (p'' + 2 - j)) (k + 1) =
          1 + sumUpTo (fun j => choose n (j + 1) * choose (p'' + 2) (p'' + 2 - (j + 1))) k := by
        intro k
        induction k with
        | zero =>
          simp only [sumUpTo, choose_zero, Nat.one_mul, Nat.sub_zero, choose_self]
        | succ k ihk =>
          change sumUpTo (fun j => choose n j * choose (p'' + 2) (p'' + 2 - j)) (k + 1) +
                   choose n (k + 2) * choose (p'' + 2) (p'' + 2 - (k + 2)) =
                 1 + (sumUpTo (fun j => choose n (j + 1) * choose (p'' + 2) (p'' + 2 - (j + 1))) k +
                   choose n (k + 2) * choose (p'' + 2) (p'' + 2 - (k + 2)))
          rw [ihk]
          omega
      rw [hsplit p'']
      have hsub : 1 + sumUpTo (fun j => choose n (j + 1) * choose (p'' + 2) (p'' + 2 - (j + 1))) p'' - 1 =
                  sumUpTo (fun j => choose n (j + 1) * choose (p'' + 2) (p'' + 2 - (j + 1))) p'' := by
        omega
      rw [hsub]
      apply sumUpTo_dvd
      intro j hj
      have hcdvd : (p'' + 2) ∣ choose (p'' + 2) (p'' + 2 - (j + 1)) :=
        prime_dvd_choose hp (by omega) (by omega)
      exact Nat.dvd_mul_left_of_dvd hcdvd (choose n (j + 1))
  have hge1 : sumUpTo (fun j => choose n j * choose (p' + 1) (p' + 1 - j)) p' ≥ 1 := by
    have hle : ∀ f k, f 0 ≤ sumUpTo f k := by
      intro f k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ihk => unfold sumUpTo; omega
    have h0 := hle (fun j => choose n j * choose (p' + 1) (p' + 1 - j)) p'
    simp only [choose_zero, Nat.one_mul, Nat.sub_zero, choose_self] at h0
    exact h0
  rcases hmid with ⟨c, hc⟩
  have hsum : sumUpTo (fun j => choose n j * choose (p' + 1) (p' + 1 - j)) p' =
              (p' + 1) * c + 1 := by omega
  rw [hsum]
  have heq : (p' + 1) * c + 1 + choose n (p' + 1) =
             (choose n (p' + 1) + 1) + (p' + 1) * c := by omega
  rw [heq, Nat.add_mul_mod_self_left]

/-- Lucas congruence: for every prime p and every k : Nat,
    binomial(k * p, p) ≡ k (mod p). -/
theorem lucas_choose_mul_prime (k p : Nat) (hp : IsPrime p) :
    choose (k * p) p % p = k % p := by
  induction k with
  | zero =>
    have h0 : choose (0 * p) p = 0 := by
      simp only [Nat.zero_mul]
      exact choose_eq_zero_of_lt (by have := hp.1; omega)
    rw [h0]
  | succ k ih =>
    have hadd : (k + 1) * p = k * p + p := by rw [Nat.add_mul, Nat.one_mul]
    rw [hadd, choose_add_prime_mod (k * p) p hp]
    rw [Nat.add_mod, ih, ← Nat.add_mod]

/-! ### Main Theorems: Claims 1 and 2 for OEIS A036234 -/

/-- Exact criterion for Detlefs's Claim 1 predicate: for prime p,
    binomial(k * p, p) mod p = k ↔ p > k. -/
theorem detlefs_A036234_pred_iff (k p : Nat) (hp : IsPrime p) :
    choose (k * p) p % p = k ↔ p > k := by
  rw [lucas_choose_mul_prime k p hp]
  constructor
  · intro h
    have hlt : k % p < p := Nat.mod_lt k (by have := hp.1; omega)
    omega
  · intro hgt
    exact Nat.mod_eq_of_lt hgt

/-- Claim 1: For any 1-based strictly increasing enumeration `prime` of all primes,
    if `m = π(k)`, then `a(k) = m + 1` is the minimum positive index `i` such that
    `binomial(k * prime(i), prime(i)) mod prime(i) = k`. -/
theorem detlefs_A036234_claim1 (prime : Nat → Nat) (hprime : IsPrimeEnum1 prime)
    (k m : Nat) (hpi : IsPrimePi prime k m) :
    IsMinPosIndex (fun i => choose (k * prime i) (prime i) % prime i = k) (m + 1) := by
  refine ⟨by omega, ?_, ?_⟩
  · dsimp only
    have hp : IsPrime (prime (m + 1)) := hprime.1 (m + 1) (by omega)
    rw [detlefs_A036234_pred_iff k (prime (m + 1)) hp]
    exact hpi.2 (m + 1) (by omega)
  · intro i hi1 him
    dsimp only
    have hp : IsPrime (prime i) := hprime.1 i hi1
    rw [detlefs_A036234_pred_iff k (prime i) hp]
    have hle : prime i ≤ k := hpi.1 i hi1 (by omega)
    omega

/-- Claim 2 (conditional on explicit hypothesis `hBertrand : BertrandPostulate`):
    For every k ≥ 2 and the largest prime q ≤ k,
      binomial(k * q, q) mod q = 0 ↔ k is prime. -/
theorem detlefs_A036234_claim2 (hBertrand : BertrandPostulate)
    (k q : Nat) (hk : k ≥ 2) (hq : IsLargestPrimeLe k q) :
    choose (k * q) q % q = 0 ↔ IsPrime k := by
  rw [lucas_choose_mul_prime k q hq.1]
  constructor
  · intro hmod
    have hdvd : q ∣ k := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨c, hc⟩
    cases c with
    | zero => omega
    | succ c =>
      cases c with
      | zero =>
        have hk_eq : k = q := by omega
        rw [hk_eq]
        exact hq.1
      | succ c =>
        exfalso
        have h2q : 2 * q ≤ k := by
          rw [hc]
          have hmul : q * (c + 1 + 1) = q * c + 2 * q := by
            rw [show c + 1 + 1 = c + 2 by omega, Nat.mul_add, Nat.mul_comm q 2]
          omega
        rcases hBertrand q hq.1.1 with ⟨r, hr_prime, hqr, hr2q⟩
        have hr_le_k : r ≤ k := by omega
        have hr_le_q : r ≤ q := hq.2.2 r hr_prime hr_le_k
        omega
  · intro hk_prime
    have hle : k ≤ q := hq.2.2 k hk_prime (Nat.le_refl k)
    have hkq : k = q := by have := hq.2.1; omega
    rw [hkq, Nat.mod_self]

#print axioms lucas_choose_mul_prime
#print axioms detlefs_A036234_pred_iff
#print axioms detlefs_A036234_claim1
#print axioms detlefs_A036234_claim2
