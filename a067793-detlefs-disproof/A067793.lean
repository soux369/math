/-
  Self-contained Lean 4 formalization of the disproof and corrected
  characterizations for Gary Detlefs's claim on OEIS A067793 (Nov 16 2011):

    A067793 = { nonprime n ≥ 1 | φ(n) > 2n/3 }.
    Detlefs claimed these are the composite n with
      S(n) = ∑_{k=1}^n k^2 = n(n+1)(2n+1)/6 ≡ 0 (mod n).

    Proved here:
      (1) For all n ≥ 1: S(n) ≡ 0 (mod n) ↔ gcd(n, 6) = 1.
      (2) Disproof at n = 385 = 5 * 7 * 11:
            S(385) = 19,096,385 ≡ 0 (mod 385),
            yet φ(385) = 240 with 3 * 240 = 720 ≤ 770 = 2 * 385,
            so 385 ∉ A067793.
      (3) Strict inclusion A067793 ⊊ { n ≥ 1 | S(n) ≡ 0 (mod n) }:
            if 2 ∣ n or 3 ∣ n, then 3 * φ(n) ≤ 2 * n;
            hence φ(n) > 2n/3 implies gcd(n, 6) = 1 and S(n) ≡ 0 (mod n).
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Sum of squares S(n) = ∑_{k=1}^n k^2. -/
def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

/-- Elementary Euler's totient function: count of k ∈ {0, ..., n - 1} coprime to n. -/
def phi (n : Nat) : Nat :=
  ((List.range n).filter (fun k => Nat.gcd k n == 1)).length

/-- OEIS A067793: nonprime positive integers with φ(n) > 2n/3 (i.e., 3 * φ(n) > 2 * n). -/
def inA067793 (n : Nat) : Prop :=
  n ≥ 1 ∧ ¬ IsPrime n ∧ 3 * phi n > 2 * n

/-! ### Part (1): S(n) = n(n+1)(2n+1)/6 and S(n) ≡ 0 (mod n) ↔ gcd(n, 6) = 1 -/

/-- Closed form: 6 * S(n) = n * (n + 1) * (2 * n + 1). -/
theorem six_mul_sumSq (n : Nat) :
    6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 6 * (sumSq n + (n + 1) * (n + 1)) = (n + 1) * (n + 2) * (2 * (n + 1) + 1)
    rw [Nat.mul_add, ih]
    calc n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1))
        = (n + 1) * (n * (2 * n + 1)) + (n + 1) * (6 * (n + 1)) := by
          rw [Nat.mul_comm n (n + 1), Nat.mul_assoc (n + 1) n (2 * n + 1)]
          rw [← Nat.mul_assoc 6 (n + 1) (n + 1), Nat.mul_comm 6 (n + 1),
              Nat.mul_assoc (n + 1) 6 (n + 1), Nat.mul_comm (n + 1) 6]
      _ = (n + 1) * (n * (2 * n + 1) + 6 * (n + 1)) := by rw [← Nat.mul_add]
      _ = (n + 1) * ((n + 2) * (2 * (n + 1) + 1)) := by
          congr 1
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
      _ = (n + 1) * (n + 2) * (2 * (n + 1) + 1) := by rw [← Nat.mul_assoc]

/-- Exact division form: S(n) = n * (n + 1) * (2 * n + 1) / 6. -/
theorem sumSq_eq (n : Nat) :
    sumSq n = n * (n + 1) * (2 * n + 1) / 6 := by
  have h := six_mul_sumSq n
  omega

private theorem mod6_prod_iff_fin :
    ∀ r : Fin 6, ((r.val + 1) * (2 * r.val + 1)) % 6 = 0 ↔ r.val = 1 ∨ r.val = 5 := by
  decide

private theorem gcd6_eq_one_iff_mod6 (n : Nat) :
    Nat.gcd n 6 = 1 ↔ n % 6 = 1 ∨ n % 6 = 5 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with r | r | r | r | r | r <;> rw [r] <;> decide

private theorem prod_mod6_eq (n : Nat) :
    ((n + 1) * (2 * n + 1)) % 6 = (((n % 6) + 1) * (2 * (n % 6) + 1)) % 6 := by
  rw [Nat.mul_mod, Nat.mul_mod ((n % 6) + 1)]
  have h1 : (n + 1) % 6 = ((n % 6) + 1) % 6 := by omega
  have h2 : (2 * n + 1) % 6 = (2 * (n % 6) + 1) % 6 := by omega
  rw [h1, h2]

/-- Part (1): For every n ≥ 1, S(n) ≡ 0 (mod n) ↔ gcd(n, 6) = 1. -/
theorem sumSq_mod_eq_zero_iff (n : Nat) (hn : n ≥ 1) :
    sumSq n % n = 0 ↔ Nat.gcd n 6 = 1 := by
  rw [gcd6_eq_one_iff_mod6]
  have h6 := six_mul_sumSq n
  have hdvd : sumSq n % n = 0 ↔ ((n + 1) * (2 * n + 1)) % 6 = 0 := by
    constructor
    · intro hmod
      obtain ⟨q, hq⟩ : ∃ q, sumSq n = n * q := ⟨sumSq n / n, by
        have := Nat.div_add_mod (sumSq n) n; omega⟩
      have heq : n * (6 * q) = n * ((n + 1) * (2 * n + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm n 6, Nat.mul_assoc, ← hq, h6, Nat.mul_assoc]
      have hcancel : 6 * q = (n + 1) * (2 * n + 1) :=
        Nat.eq_of_mul_eq_mul_left (by omega) heq
      omega
    · intro hmod6
      obtain ⟨q, hq⟩ : ∃ q, (n + 1) * (2 * n + 1) = 6 * q := ⟨((n + 1) * (2 * n + 1)) / 6, by omega⟩
      have heq : 6 * sumSq n = 6 * (n * q) := by
        rw [h6, Nat.mul_assoc, hq, ← Nat.mul_assoc, Nat.mul_comm n 6, Nat.mul_assoc]
      have hsum : sumSq n = n * q := by omega
      rw [hsum, Nat.mul_mod_right]
  rw [hdvd, prod_mod6_eq]
  exact mod6_prod_iff_fin ⟨n % 6, Nat.mod_lt n (by decide)⟩

/-! ### Counting helpers for elementary Euler's totient φ(n) -/

/-- Count of k < m that are coprime to n. -/
private def coprimeCount (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => coprimeCount n m + if Nat.gcd m n == 1 then 1 else 0

private theorem coprimeCount_eq_filter_range (n m : Nat) :
    coprimeCount n m = ((List.range m).filter (fun k => Nat.gcd k n == 1)).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    change coprimeCount n m + (if Nat.gcd m n == 1 then 1 else 0) =
           coprimeCount n m + (List.filter (fun k => Nat.gcd k n == 1) [m]).length
    simp only [List.filter]
    cases (Nat.gcd m n == 1) <;> simp

private theorem phi_eq_coprimeCount (n : Nat) : phi n = coprimeCount n n :=
  (coprimeCount_eq_filter_range n n).symm

/-- Structurally recursive divide-and-conquer count over [lo, lo + len) for len ≤ 2^d. -/
private def coprimeCountTree (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, len => if len = 1 then (if Nat.gcd lo n == 1 then 1 else 0) else 0
  | d + 1, lo, len =>
    if len = 0 then 0
    else if len = 1 then (if Nat.gcd lo n == 1 then 1 else 0)
    else
      let half := len / 2
      coprimeCountTree n d lo half + coprimeCountTree n d (lo + half) (len - half)

private theorem coprimeCountTree_spec (n d lo len : Nat) (hlen : len ≤ 2 ^ d) :
    coprimeCount n (lo + len) = coprimeCount n lo + coprimeCountTree n d lo len := by
  induction d generalizing lo len with
  | zero =>
    have hcases : len = 0 ∨ len = 1 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    rcases hcases with rfl | rfl
    · simp [coprimeCountTree]
    · change coprimeCount n lo + (if Nat.gcd lo n == 1 then 1 else 0) = _
      simp [coprimeCountTree]
  | succ d ih =>
    unfold coprimeCountTree
    by_cases h0 : len = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1
        change coprimeCount n lo + (if Nat.gcd lo n == 1 then 1 else 0) = _
        simp
      · simp only [h1, ↓reduceIte]
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hhalf1 : len / 2 ≤ 2 ^ d := by omega
        have hhalf2 : len - len / 2 ≤ 2 ^ d := by omega
        have ih1 := ih lo (len / 2) hhalf1
        have ih2 := ih (lo + len / 2) (len - len / 2) hhalf2
        have hsum : lo + len / 2 + (len - len / 2) = lo + len := by omega
        rw [hsum] at ih2
        omega

private theorem phi_eq_coprimeCountTree (n d : Nat) (h : n ≤ 2 ^ d) :
    phi n = coprimeCountTree n d 0 n := by
  rw [phi_eq_coprimeCount]
  have hspec := coprimeCountTree_spec n d 0 n h
  have h0 : coprimeCount n 0 = 0 := rfl
  rw [h0] at hspec
  simp only [Nat.add_comm 0] at hspec
  omega

/-! ### Part (2): Counterexample n = 385 and disproof of Detlefs's equality claim -/

theorem counterexample_385_sumSq :
    sumSq 385 = 19096385 ∧ sumSq 385 % 385 = 0 := by
  rw [sumSq_eq]
  decide

theorem counterexample_385_phi :
    phi 385 = 240 ∧ ¬ (3 * phi 385 > 2 * 385) := by
  rw [phi_eq_coprimeCountTree 385 9 (by decide)]
  decide

theorem counterexample_385_not_prime : ¬ IsPrime 385 := by
  intro ⟨_, hdiv⟩
  have h5 : 5 ∣ 385 := ⟨77, rfl⟩
  rcases hdiv 5 h5 with h1 | h2 <;> omega

/-- n = 385 is composite with S(385) ≡ 0 (mod 385), yet 385 ∉ A067793. -/
theorem counterexample_385 :
    385 ≥ 2 ∧ ¬ IsPrime 385 ∧ sumSq 385 % 385 = 0 ∧ ¬ inA067793 385 := by
  refine ⟨by decide, counterexample_385_not_prime, counterexample_385_sumSq.2, ?_⟩
  intro ⟨_, _, hphi⟩
  exact counterexample_385_phi.2 hphi

/-- Disproof of Detlefs's claim that A067793 equals { composite n | S(n) ≡ 0 (mod n) }. -/
theorem detlefs_A067793_false :
    ¬ (∀ n : Nat, n ≥ 2 → ¬ IsPrime n → (inA067793 n ↔ sumSq n % n = 0)) := by
  intro h
  have h385 := h 385 (by decide) counterexample_385_not_prime
  exact counterexample_385.2.2.2 (h385.mpr counterexample_385_sumSq.2)

/-! ### Part (3): Inclusion direction — φ(n) > 2n/3 implies gcd(n, 6) = 1 -/

private theorem gcd_mul_ne_one {d a b : Nat} (hd : d ≥ 2) :
    (Nat.gcd (d * a) (d * b) == 1) = false := by
  have h1 : d ∣ Nat.gcd (d * a) (d * b) := Nat.dvd_gcd ⟨a, rfl⟩ ⟨b, rfl⟩
  cases h : (Nat.gcd (d * a) (d * b) == 1) with
  | false => rfl
  | true =>
    have heq : Nat.gcd (d * a) (d * b) = 1 := beq_iff_eq.mp h
    rw [heq] at h1
    rcases h1 with ⟨c, hc⟩
    cases c with
    | zero => omega
    | succ c =>
      have : d * (c + 1) ≥ d := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      omega

private theorem coprimeCount_two_mul_le (m j : Nat) :
    coprimeCount (2 * m) (2 * j) ≤ j := by
  induction j with
  | zero => simp [coprimeCount]
  | succ j ih =>
    have hstep : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [hstep]
    change coprimeCount (2 * m) (2 * j) +
      (if Nat.gcd (2 * j) (2 * m) == 1 then 1 else 0) +
      (if Nat.gcd (2 * j + 1) (2 * m) == 1 then 1 else 0) ≤ j + 1
    have h0 : (Nat.gcd (2 * j) (2 * m) == 1) = false := gcd_mul_ne_one (by decide)
    rw [h0]
    cases (Nat.gcd (2 * j + 1) (2 * m) == 1) <;> simp <;> omega

private theorem coprimeCount_three_mul_le (m j : Nat) :
    coprimeCount (3 * m) (3 * j) ≤ 2 * j := by
  induction j with
  | zero => simp [coprimeCount]
  | succ j ih =>
    have hstep : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by omega
    rw [hstep]
    change coprimeCount (3 * m) (3 * j) +
      (if Nat.gcd (3 * j) (3 * m) == 1 then 1 else 0) +
      (if Nat.gcd (3 * j + 1) (3 * m) == 1 then 1 else 0) +
      (if Nat.gcd (3 * j + 2) (3 * m) == 1 then 1 else 0) ≤ 2 * (j + 1)
    have h0 : (Nat.gcd (3 * j) (3 * m) == 1) = false := gcd_mul_ne_one (by decide)
    rw [h0]
    cases (Nat.gcd (3 * j + 1) (3 * m) == 1) <;>
      cases (Nat.gcd (3 * j + 2) (3 * m) == 1) <;> simp <;> omega

/-- If 2 ∣ n, then 2 * φ(n) ≤ n (hence 3 * φ(n) ≤ 2 * n). -/
theorem two_mul_phi_le_of_dvd_two (n : Nat) (h2 : 2 ∣ n) :
    2 * phi n ≤ n := by
  rcases h2 with ⟨m, rfl⟩
  rw [phi_eq_coprimeCount]
  have h := coprimeCount_two_mul_le m m
  omega

/-- If 3 ∣ n, then 3 * φ(n) ≤ 2 * n. -/
theorem three_mul_phi_le_of_dvd_three (n : Nat) (h3 : 3 ∣ n) :
    3 * phi n ≤ 2 * n := by
  rcases h3 with ⟨m, rfl⟩
  rw [phi_eq_coprimeCount]
  have h := coprimeCount_three_mul_le m m
  omega

/-- Part (3): φ(n) > 2n/3 implies gcd(n, 6) = 1. -/
theorem gcd_six_eq_one_of_phi_gt (n : Nat) (hphi : 3 * phi n > 2 * n) :
    Nat.gcd n 6 = 1 := by
  rw [gcd6_eq_one_iff_mod6]
  have hn2 : n % 2 ≠ 0 := by
    intro hmod
    have hle := two_mul_phi_le_of_dvd_two n (Nat.dvd_of_mod_eq_zero hmod)
    omega
  have hn3 : n % 3 ≠ 0 := by
    intro hmod
    have hle := three_mul_phi_le_of_dvd_three n (Nat.dvd_of_mod_eq_zero hmod)
    omega
  omega

/-- Inclusion A067793 ⊆ { n ≥ 1 | S(n) ≡ 0 (mod n) }. -/
theorem inA067793_imp_sumSq_mod_eq_zero (n : Nat) (h : inA067793 n) :
    sumSq n % n = 0 :=
  (sumSq_mod_eq_zero_iff n h.1).mpr (gcd_six_eq_one_of_phi_gt n h.2.2)

#print axioms sumSq_mod_eq_zero_iff
#print axioms counterexample_385
#print axioms detlefs_A067793_false
#print axioms gcd_six_eq_one_of_phi_gt
#print axioms inA067793_imp_sumSq_mod_eq_zero
