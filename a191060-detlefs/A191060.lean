/-
  Self-contained Lean 4 formalization of Gary Detlefs's period-2
  characterization of OEIS A191060 (May 18 2014):

    A191060 = { p prime | p is a quadratic nonresidue modulo 11 }
            = { p prime | p mod 11 ∈ {2, 6, 7, 8, 10} }.

    For every prime p without exception:
      p is a quadratic nonresidue modulo 11
        ↔ the sequence a_p(n) = p^(5n) mod 11 has minimal period 2,
          repeating [1, 10].

    The equivalence holds robustly under all three readings of Detlefs's
    wording:
      1. minimal pure period 2 (and repeating [1, 10]),
      2. eventual minimal period 2,
      3. 1-based indexing n ↦ p^(5(n+1)) mod 11 having minimal period 2
         (repeating [10, 1]).
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- `p` is a quadratic nonresidue modulo 11: `11 ∤ p` and `x^2 ≡ p (mod 11)` has no solution. -/
def IsQuadNonResMod11 (p : Nat) : Prop :=
  p % 11 ≠ 0 ∧ ∀ x : Nat, (x ^ 2) % 11 ≠ p % 11

/-- Explicit residue-class description of quadratic nonresidues modulo 11. -/
def mod11NonResSet (p : Nat) : Prop :=
  p % 11 = 2 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 10

/-- Explicit residue-class description of nonzero quadratic residues modulo 11. -/
def mod11NonzeroResSet (p : Nat) : Prop :=
  p % 11 = 1 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9

/-- OEIS A191060: primes that are quadratic nonresidues modulo 11. -/
def inA191060 (p : Nat) : Prop :=
  IsPrime p ∧ IsQuadNonResMod11 p

/-- Detlefs's sequence: a_p(n) = p^(5n) mod 11 (0-based). -/
def seqA (p n : Nat) : Nat :=
  (p ^ (5 * n)) % 11

/-- 1-based version of Detlefs's sequence: n ↦ p^(5(n+1)) mod 11. -/
def seqAOneBased (p n : Nat) : Nat :=
  seqA p (n + 1)

/-- Pure period `d ≥ 1` of a sequence `f : Nat → Nat`. -/
def HasPeriod (f : Nat → Nat) (d : Nat) : Prop :=
  d ≥ 1 ∧ ∀ n : Nat, f (n + d) = f n

/-- Minimal pure period `d` of a sequence `f : Nat → Nat`. -/
def HasMinPeriod (f : Nat → Nat) (d : Nat) : Prop :=
  HasPeriod f d ∧ ∀ k : Nat, 1 ≤ k → k < d → ¬ HasPeriod f k

/-- Eventual period `d ≥ 1` of a sequence `f : Nat → Nat`. -/
def HasEventualPeriod (f : Nat → Nat) (d : Nat) : Prop :=
  d ≥ 1 ∧ ∃ N : Nat, ∀ n : Nat, n ≥ N → f (n + d) = f n

/-- Minimal eventual period `d` of a sequence `f : Nat → Nat`. -/
def HasEventualMinPeriod (f : Nat → Nat) (d : Nat) : Prop :=
  HasEventualPeriod f d ∧ ∀ k : Nat, 1 ≤ k → k < d → ¬ HasEventualPeriod f k

/-- The sequence repeats `[1, 10]` starting at index 0. -/
def RepeatsOneTen (f : Nat → Nat) : Prop :=
  ∀ n : Nat, f n = if n % 2 = 0 then 1 else 10

/-- The sequence repeats `[10, 1]` starting at index 0 (1-based reading). -/
def RepeatsTenOne (f : Nat → Nat) : Prop :=
  ∀ n : Nat, f n = if n % 2 = 0 then 10 else 1

/-- Detlefs's characterization: `p^(5n) mod 11` has minimal period 2, repeating `[1, 10]`. -/
def detlefsA191060 (p : Nat) : Prop :=
  HasMinPeriod (seqA p) 2 ∧ RepeatsOneTen (seqA p)

/-! ### Helper lemmas on modular arithmetic -/

private theorem pow_mod_eq (a k m : Nat) : (a ^ k) % m = ((a % m) ^ k) % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod ((a % m) ^ k) (a % m) m, Nat.mod_mod]

private theorem sq_mod11_eq (x : Nat) : (x ^ 2) % 11 = ((x % 11) ^ 2) % 11 :=
  pow_mod_eq x 2 11

private theorem sq_mod11_mem (x : Nat) :
    (x ^ 2) % 11 = 0 ∨ (x ^ 2) % 11 = 1 ∨ (x ^ 2) % 11 = 3 ∨
    (x ^ 2) % 11 = 4 ∨ (x ^ 2) % 11 = 5 ∨ (x ^ 2) % 11 = 9 := by
  rw [sq_mod11_eq]
  have h : x % 11 = 0 ∨ x % 11 = 1 ∨ x % 11 = 2 ∨ x % 11 = 3 ∨ x % 11 = 4 ∨
           x % 11 = 5 ∨ x % 11 = 6 ∨ x % 11 = 7 ∨ x % 11 = 8 ∨ x % 11 = 9 ∨
           x % 11 = 10 := by omega
  rcases h with r | r | r | r | r | r | r | r | r | r | r <;> rw [r] <;> decide

/-! ### Bridge 1: Quadratic nonresidues modulo 11 ↔ {2, 6, 7, 8, 10} -/

/-- Exact characterization of quadratic nonresidues modulo 11. -/
theorem isQuadNonResMod11_iff_mod11 (p : Nat) :
    IsQuadNonResMod11 p ↔ mod11NonResSet p := by
  unfold IsQuadNonResMod11 mod11NonResSet
  constructor
  · intro ⟨h0, hno⟩
    have hlt : p % 11 < 11 := Nat.mod_lt p (by decide)
    have h1 := hno 1
    have h2 := hno 2
    have h3 := hno 3
    have h4 := hno 4
    have h5 := hno 5
    omega
  · intro hmem
    refine ⟨?_, ?_⟩
    · rcases hmem with h | h | h | h | h <;> omega
    · intro x hx
      have hsq := sq_mod11_mem x
      rcases hmem with hp | hp | hp | hp | hp <;>
        rcases hsq with hs | hs | hs | hs | hs | hs <;> omega

/-! ### Bridge 2: Recurrence and Euler's criterion for c = (p mod 11)^5 mod 11 -/

/-- Base value: a_p(0) = 1. -/
theorem seqA_zero (p : Nat) : seqA p 0 = 1 := by
  simp [seqA]

/-- Recurrence: a_p(n + 1) = (a_p(n) * ((p % 11)^5 % 11)) % 11. -/
theorem seqA_succ (p n : Nat) :
    seqA p (n + 1) = (seqA p n * (((p % 11) ^ 5) % 11)) % 11 := by
  unfold seqA
  rw [show 5 * (n + 1) = 5 * n + 5 by omega, Nat.pow_add, Nat.mul_mod]
  rw [pow_mod_eq p 5 11]

/-- Exhaustive table of r^5 mod 11 (Euler's criterion modulo 11). -/
theorem pow5_mod11_eq_ten_iff (p : Nat) :
    ((p % 11) ^ 5) % 11 = 10 ↔ mod11NonResSet p := by
  unfold mod11NonResSet
  have h : p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨
           p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 9 ∨
           p % 11 = 10 := by omega
  rcases h with r | r | r | r | r | r | r | r | r | r | r <;> rw [r] <;> decide

theorem pow5_mod11_eq_one_iff (p : Nat) :
    ((p % 11) ^ 5) % 11 = 1 ↔ mod11NonzeroResSet p := by
  unfold mod11NonzeroResSet
  have h : p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨
           p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 9 ∨
           p % 11 = 10 := by omega
  rcases h with r | r | r | r | r | r | r | r | r | r | r <;> rw [r] <;> decide

theorem pow5_mod11_eq_zero_iff (p : Nat) :
    ((p % 11) ^ 5) % 11 = 0 ↔ p % 11 = 0 := by
  have h : p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨
           p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 9 ∨
           p % 11 = 10 := by omega
  rcases h with r | r | r | r | r | r | r | r | r | r | r <;> rw [r] <;> decide

/-! ### Exact closed-form trichotomy for a_p(n) -/

/-- Case 1 (nonresidue mod 11): a_p(n) alternates 1, 10, 1, 10, ... -/
theorem seqA_of_nonres (p : Nat) (hp : mod11NonResSet p) :
    RepeatsOneTen (seqA p) := by
  intro n
  have hc : ((p % 11) ^ 5) % 11 = 10 := (pow5_mod11_eq_ten_iff p).mpr hp
  induction n with
  | zero =>
    simp [seqA_zero]
  | succ n ih =>
    rw [seqA_succ, hc, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- Even/odd form of Case 1: a_p(2k) = 1 and a_p(2k + 1) = 10. -/
theorem seqA_even_odd_of_nonres (p : Nat) (hp : mod11NonResSet p) (k : Nat) :
    seqA p (2 * k) = 1 ∧ seqA p (2 * k + 1) = 10 := by
  have h := seqA_of_nonres p hp
  constructor
  · have := h (2 * k)
    have he : (2 * k) % 2 = 0 := by omega
    simp [he] at this
    exact this
  · have := h (2 * k + 1)
    simp at this
    exact this

/-- Case 2 (nonzero quadratic residue mod 11): a_p(n) = 1 for all n. -/
theorem seqA_of_nonzero_res (p : Nat) (hp : mod11NonzeroResSet p) :
    ∀ n : Nat, seqA p n = 1 := by
  intro n
  have hc : ((p % 11) ^ 5) % 11 = 1 := (pow5_mod11_eq_one_iff p).mpr hp
  induction n with
  | zero => exact seqA_zero p
  | succ n ih =>
    rw [seqA_succ, hc, ih]

/-- Case 3 (divisible by 11, i.e., p = 11 for primes): a_p(0) = 1 and a_p(n+1) = 0. -/
theorem seqA_of_div11 (p : Nat) (hp : p % 11 = 0) :
    seqA p 0 = 1 ∧ ∀ n : Nat, seqA p (n + 1) = 0 := by
  have hc : ((p % 11) ^ 5) % 11 = 0 := (pow5_mod11_eq_zero_iff p).mpr hp
  refine ⟨seqA_zero p, ?_⟩
  intro n
  rw [seqA_succ, hc]
  simp

/-- For a prime `p`, `p % 11 = 0` holds iff `p = 11`. -/
theorem prime_mod11_eq_zero_iff (p : Nat) (hp : IsPrime p) :
    p % 11 = 0 ↔ p = 11 := by
  constructor
  · intro hmod
    have hdvd : 11 ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.2 11 hdvd with h1 | h11
    · omega
    · exact h11.symm
  · intro h; subst h; decide

/-- Residue trichotomy modulo 11. -/
private theorem mod11_trichotomy (p : Nat) :
    mod11NonResSet p ∨ mod11NonzeroResSet p ∨ p % 11 = 0 := by
  unfold mod11NonResSet mod11NonzeroResSet
  omega

/-! ### Periodicity equivalences (all three readings) -/

theorem detlefs_iff_mod11NonRes (p : Nat) :
    detlefsA191060 p ↔ mod11NonResSet p := by
  constructor
  · rintro ⟨_, hrep⟩
    rcases mod11_trichotomy p with hnr | hr | h0
    · exact hnr
    · exfalso
      have h1 := seqA_of_nonzero_res p hr 1
      have hrep1 := hrep 1
      rw [h1] at hrep1
      simp at hrep1
    · exfalso
      have h1 := (seqA_of_div11 p h0).2 0
      have hrep1 := hrep 1
      rw [h1] at hrep1
      simp at hrep1
  · intro hnr
    have hrep := seqA_of_nonres p hnr
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, hrep⟩
    · intro n
      rw [hrep (n + 2), hrep n]
      have : (n + 2) % 2 = n % 2 := by omega
      rw [this]
    · intro k hk1 hk2 hper
      have hk : k = 1 := by omega
      subst hk
      have h01 := hper.2 0
      have h0 := hrep 0
      have h1 := hrep 1
      simp only [Nat.zero_add] at h01
      rw [h0, h1] at h01
      simp at h01

theorem minPeriod2_iff_mod11NonRes (p : Nat) :
    HasMinPeriod (seqA p) 2 ↔ mod11NonResSet p := by
  constructor
  · intro ⟨hper2, hmin⟩
    rcases mod11_trichotomy p with hnr | hr | h0
    · exact hnr
    · exfalso
      apply hmin 1 (by omega) (by omega)
      refine ⟨by omega, ?_⟩
      intro n
      rw [seqA_of_nonzero_res p hr (n + 1), seqA_of_nonzero_res p hr n]
    · exfalso
      have h02 := hper2.2 0
      have h0val := (seqA_of_div11 p h0).1
      have h2val := (seqA_of_div11 p h0).2 1
      simp only [Nat.zero_add] at h02
      rw [h0val, h2val] at h02
      omega
  · intro hnr
    exact ((detlefs_iff_mod11NonRes p).mpr hnr).1

theorem eventualMinPeriod2_iff_mod11NonRes (p : Nat) :
    HasEventualMinPeriod (seqA p) 2 ↔ mod11NonResSet p := by
  constructor
  · intro ⟨_, hmin⟩
    rcases mod11_trichotomy p with hnr | hr | h0
    · exact hnr
    · exfalso
      apply hmin 1 (by omega) (by omega)
      refine ⟨by omega, 0, ?_⟩
      intro n _
      rw [seqA_of_nonzero_res p hr (n + 1), seqA_of_nonzero_res p hr n]
    · exfalso
      apply hmin 1 (by omega) (by omega)
      refine ⟨by omega, 1, ?_⟩
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [(seqA_of_div11 p h0).2 (m + 1), (seqA_of_div11 p h0).2 m]
  · intro hnr
    have hrep := seqA_of_nonres p hnr
    refine ⟨⟨by omega, 0, ?_⟩, ?_⟩
    · intro n _
      rw [hrep (n + 2), hrep n]
      have : (n + 2) % 2 = n % 2 := by omega
      rw [this]
    · intro k hk1 hk2 ⟨_, N, hN⟩
      have hk : k = 1 := by omega
      subst hk
      have hstep := hN N (by omega)
      rw [hrep (N + 1), hrep N] at hstep
      by_cases hpar : N % 2 = 0
      · have hpar1 : (N + 1) % 2 ≠ 0 := by omega
        simp [hpar, hpar1] at hstep
      · have hpar1 : (N + 1) % 2 = 0 := by omega
        simp [hpar, hpar1] at hstep

theorem oneBasedMinPeriod2_iff_mod11NonRes (p : Nat) :
    (HasMinPeriod (seqAOneBased p) 2 ∧ RepeatsTenOne (seqAOneBased p)) ↔ mod11NonResSet p := by
  constructor
  · intro ⟨_, hrep⟩
    rcases mod11_trichotomy p with hnr | hr | h0
    · exact hnr
    · exfalso
      have h0val := seqA_of_nonzero_res p hr 1
      have hrep0 := hrep 0
      unfold seqAOneBased at hrep0
      rw [h0val] at hrep0
      simp at hrep0
    · exfalso
      have h0val := (seqA_of_div11 p h0).2 0
      have hrep0 := hrep 0
      unfold seqAOneBased at hrep0
      rw [h0val] at hrep0
      simp at hrep0
  · intro hnr
    have hrep0 := seqA_of_nonres p hnr
    have hrep1 : RepeatsTenOne (seqAOneBased p) := by
      intro n
      unfold seqAOneBased
      rw [hrep0 (n + 1)]
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp [h, h1]
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, hrep1⟩
    · intro n
      rw [hrep1 (n + 2), hrep1 n]
      have : (n + 2) % 2 = n % 2 := by omega
      rw [this]
    · intro k hk1 hk2 hper
      have hk : k = 1 := by omega
      subst hk
      have h01 := hper.2 0
      have h0 := hrep1 0
      have h1 := hrep1 1
      simp only [Nat.zero_add] at h01
      rw [h0, h1] at h01
      simp at h01

/-! ### Main Theorems -/

/-- Main Theorem: For every prime p, p is a quadratic nonresidue modulo 11 iff
    the sequence p^(5n) mod 11 has minimal period 2, repeating [1, 10]. -/
theorem detlefs_iff_A191060 (p : Nat) (_hp : IsPrime p) :
    IsQuadNonResMod11 p ↔ detlefsA191060 p := by
  rw [isQuadNonResMod11_iff_mod11, detlefs_iff_mod11NonRes]

/-- Set-membership form of the main theorem for OEIS A191060. -/
theorem inA191060_iff_prime_and_detlefs (p : Nat) :
    inA191060 p ↔ IsPrime p ∧ detlefsA191060 p := by
  unfold inA191060
  constructor
  · rintro ⟨hp, hnr⟩
    exact ⟨hp, (detlefs_iff_A191060 p hp).mp hnr⟩
  · rintro ⟨hp, hd⟩
    exact ⟨hp, (detlefs_iff_A191060 p hp).mpr hd⟩

/-- Robustness across all three readings of Detlefs's wording for every prime p. -/
theorem detlefs_A191060_all_readings (p : Nat) (_hp : IsPrime p) :
    (IsQuadNonResMod11 p ↔ HasMinPeriod (seqA p) 2) ∧
    (IsQuadNonResMod11 p ↔ HasEventualMinPeriod (seqA p) 2) ∧
    (IsQuadNonResMod11 p ↔ HasMinPeriod (seqAOneBased p) 2 ∧ RepeatsTenOne (seqAOneBased p)) := by
  rw [isQuadNonResMod11_iff_mod11]
  exact ⟨(minPeriod2_iff_mod11NonRes p).symm,
         (eventualMinPeriod2_iff_mod11NonRes p).symm,
         (oneBasedMinPeriod2_iff_mod11NonRes p).symm⟩

#print axioms detlefs_iff_A191060
#print axioms inA191060_iff_prime_and_detlefs
#print axioms detlefs_A191060_all_readings
#print axioms isQuadNonResMod11_iff_mod11
#print axioms prime_mod11_eq_zero_iff