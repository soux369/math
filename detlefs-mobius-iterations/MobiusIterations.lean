/-
  Self-contained Lean 4 formalization of Gary Detlefs's four
  Möbius-iteration identities (OEIS comments, Nov 16 2010):

    (i)   A003462: a(n) = (3^n - 1) / 2,
          s(0) = 0, s(n) = (2 s(n-1) + 1) / (s(n-1) + 2)
          ⇒ s(n) = a(n) / (a(n) + 1)   for all n ≥ 0.

    (ii)  A007051: a(n) = (3^n + 1) / 2,
          s(1) = 2, s(n) = (2 s(n-1) + 1) / (s(n-1) + 2)
          ⇒ s(n) = a(n) / (a(n) - 1)   for all n ≥ 1.

    (iii) A168607: a(n) = 3^n + 2,
          s(1) = 5, s(n) = (2 s(n-1) + 1) / (s(n-1) + 2)
          ⇒ s(n) = a(n) / (a(n) - 4)   for all n ≥ 1 (hence n > 1).

    (iv)  A152011: a(0) = 1, a(n) = (3^n - (-1)^n) / 2 (n ≥ 1),
          s(1) = 2, s(n) = (s(n-1) + 2) / (2 s(n-1) + 1)
          ⇒ s(n) = a(n) / (a(n) + (-1)^n)   for all n ≥ 1.

  Also includes the closed forms of the 2×2 matrix powers
    M₊^k = (1/2) [[3^k + 1, 3^k - 1], [3^k - 1, 3^k + 1]]
    M₋^k = (1/2) [[3^k + (-1)^k, 3^k - (-1)^k], [3^k - (-1)^k, 3^k + (-1)^k]]
  for M₊ = [[2, 1], [1, 2]] and M₋ = [[1, 2], [2, 1]].
-/

/-! ### Self-contained exact rational numbers Q -/

/-- Raw rational pair `num / den` with `den ≠ 0`. -/
structure RawRat where
  num : Int
  den : Int
  den_ne : den ≠ 0

/-- Cross-multiplication equivalence on raw rationals. -/
def RawRat.equiv (x y : RawRat) : Prop :=
  x.num * y.den = y.num * x.den

private theorem rawRat_equiv_refl (x : RawRat) : RawRat.equiv x x :=
  rfl

private theorem rawRat_equiv_symm {x y : RawRat} (h : RawRat.equiv x y) :
    RawRat.equiv y x :=
  h.symm

private theorem rawRat_equiv_trans {x y z : RawRat}
    (hxy : RawRat.equiv x y) (hyz : RawRat.equiv y z) :
    RawRat.equiv x z := by
  unfold RawRat.equiv at *
  have h : (x.num * z.den) * y.den = (z.num * x.den) * y.den := by
    calc (x.num * z.den) * y.den
        = (x.num * y.den) * z.den := by
          rw [Int.mul_assoc, Int.mul_comm z.den y.den, ← Int.mul_assoc]
      _ = (y.num * x.den) * z.den := by rw [hxy]
      _ = (y.num * z.den) * x.den := by
          rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
      _ = (z.num * y.den) * x.den := by rw [hyz]
      _ = (z.num * x.den) * y.den := by
          rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right y.den_ne h

private def rawRatSetoid : Setoid RawRat where
  r := RawRat.equiv
  iseqv := ⟨rawRat_equiv_refl, rawRat_equiv_symm, rawRat_equiv_trans⟩

/-- Exact rational numbers constructed as a quotient of `RawRat`. -/
def Q : Type := Quotient rawRatSetoid

namespace Q

/-- Construct a rational number `p / q` given `q ≠ 0`. -/
def mk (p q : Int) (hq : q ≠ 0) : Q :=
  Quotient.mk rawRatSetoid ⟨p, q, hq⟩

/-- Embed an integer into `Q`. -/
def ofInt (z : Int) : Q :=
  mk z 1 (by decide)

/-- Rational equality criterion via cross-multiplication. -/
theorem mk_eq_mk_iff {p₁ q₁ p₂ q₂ : Int} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    mk p₁ q₁ hq₁ = mk p₂ q₂ hq₂ ↔ p₁ * q₂ = p₂ * q₁ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private theorem mul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

/-- Addition on `Q`. -/
def add : Q → Q → Q :=
  Quotient.lift₂
    (fun x y => mk (x.num * y.den + y.num * x.den) (x.den * y.den)
      (mul_ne_zero x.den_ne y.den_ne))
    (by
      intro x₁ y₁ x₂ y₂ hx hy
      apply Quotient.sound
      change (x₁.num * y₁.den + y₁.num * x₁.den) * (x₂.den * y₂.den) =
             (x₂.num * y₂.den + y₂.num * x₂.den) * (x₁.den * y₁.den)
      have hx' : x₁.num * x₂.den = x₂.num * x₁.den := hx
      have hy' : y₁.num * y₂.den = y₂.num * y₁.den := hy
      rw [Int.add_mul, Int.add_mul]
      have h1 : x₁.num * y₁.den * (x₂.den * y₂.den) = x₂.num * y₂.den * (x₁.den * y₁.den) := by
        calc x₁.num * y₁.den * (x₂.den * y₂.den)
            = (x₁.num * x₂.den) * (y₁.den * y₂.den) := by
              simp only [Int.mul_left_comm, Int.mul_comm]
          _ = (x₂.num * x₁.den) * (y₁.den * y₂.den) := by rw [hx']
          _ = x₂.num * y₂.den * (x₁.den * y₁.den) := by
              simp only [Int.mul_left_comm, Int.mul_comm]
      have h2 : y₁.num * x₁.den * (x₂.den * y₂.den) = y₂.num * x₂.den * (x₁.den * y₁.den) := by
        calc y₁.num * x₁.den * (x₂.den * y₂.den)
            = (y₁.num * y₂.den) * (x₁.den * x₂.den) := by
              simp only [Int.mul_left_comm, Int.mul_comm]
          _ = (y₂.num * y₁.den) * (x₁.den * x₂.den) := by rw [hy']
          _ = y₂.num * x₂.den * (x₁.den * y₁.den) := by
              simp only [Int.mul_left_comm, Int.mul_comm]
      rw [h1, h2])

/-- Multiplication on `Q`. -/
def mul : Q → Q → Q :=
  Quotient.lift₂
    (fun x y => mk (x.num * y.num) (x.den * y.den) (mul_ne_zero x.den_ne y.den_ne))
    (by
      intro x₁ y₁ x₂ y₂ hx hy
      apply Quotient.sound
      change (x₁.num * y₁.num) * (x₂.den * y₂.den) =
             (x₂.num * y₂.num) * (x₁.den * y₁.den)
      have hx' : x₁.num * x₂.den = x₂.num * x₁.den := hx
      have hy' : y₁.num * y₂.den = y₂.num * y₁.den := hy
      calc (x₁.num * y₁.num) * (x₂.den * y₂.den)
          = (x₁.num * x₂.den) * (y₁.num * y₂.den) := by
            simp only [Int.mul_left_comm, Int.mul_comm]
        _ = (x₂.num * x₁.den) * (y₂.num * y₁.den) := by rw [hx', hy']
        _ = (x₂.num * y₂.num) * (x₁.den * y₁.den) := by
            simp only [Int.mul_left_comm, Int.mul_comm])

/-- Multiplicative inverse on `Q` (with `inv 0 = 0`). -/
def inv : Q → Q :=
  Quotient.lift
    (fun x => if h : x.num = 0 then ofInt 0 else mk x.den x.num h)
    (by
      intro x y hxy
      have hxy' : x.num * y.den = y.num * x.den := hxy
      by_cases hx : x.num = 0
      · have hy : y.num = 0 := by
          rw [hx, Int.zero_mul] at hxy'
          rcases Int.mul_eq_zero.mp hxy'.symm with h | h
          · exact h
          · exact absurd h x.den_ne
        simp [hx, hy]
      · have hy : y.num ≠ 0 := by
          intro hy0
          rw [hy0, Int.zero_mul] at hxy'
          rcases Int.mul_eq_zero.mp hxy' with h | h
          · exact hx h
          · exact y.den_ne h
        simp only [hx, hy, ↓reduceDIte]
        apply Quotient.sound
        change x.den * y.num = y.den * x.num
        calc x.den * y.num = y.num * x.den := Int.mul_comm _ _
          _ = x.num * y.den := hxy'.symm
          _ = y.den * x.num := Int.mul_comm _ _)

/-- Division on `Q`. -/
def div (x y : Q) : Q := mul x (inv y)

instance : Add Q := ⟨add⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

theorem add_mk (p₁ q₁ p₂ q₂ : Int) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    add (mk p₁ q₁ hq₁) (mk p₂ q₂ hq₂) =
    mk (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) (mul_ne_zero hq₁ hq₂) := rfl

theorem mul_mk (p₁ q₁ p₂ q₂ : Int) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    mul (mk p₁ q₁ hq₁) (mk p₂ q₂ hq₂) =
    mk (p₁ * p₂) (q₁ * q₂) (mul_ne_zero hq₁ hq₂) := rfl

theorem inv_mk (p q : Int) (hp : p ≠ 0) (hq : q ≠ 0) :
    inv (mk p q hq) = mk q p hp := by
  change (if h : p = 0 then ofInt 0 else mk q p h) = mk q p hp
  simp [hp]

theorem ofInt_div_ofInt (p q : Int) (hq : q ≠ 0) :
    ofInt p / ofInt q = mk p q hq := by
  change mul (mk p 1 (by decide)) (inv (mk q 1 (by decide))) = mk p q hq
  rw [inv_mk q 1 hq (by decide), mul_mk, mk_eq_mk_iff]
  simp [Int.one_mul, Int.mul_one]

end Q

/-! ### Möbius maps and their action on fractions -/

/-- Möbius map for M₊ = [[2, 1], [1, 2]]: x ↦ (2x + 1) / (x + 2). -/
def mobiusPlus (x : Q) : Q :=
  (Q.ofInt 2 * x + Q.ofInt 1) / (x + Q.ofInt 2)

/-- Möbius map for M₋ = [[1, 2], [2, 1]]: x ↦ (x + 2) / (2x + 1). -/
def mobiusMinus (x : Q) : Q :=
  (x + Q.ofInt 2) / (Q.ofInt 2 * x + Q.ofInt 1)

/-- Action of `mobiusPlus` on a fraction `p / q` when `p + 2q ≠ 0`. -/
theorem mobiusPlus_mk (p q : Int) (hq : q ≠ 0) (hd : p + 2 * q ≠ 0) :
    mobiusPlus (Q.mk p q hq) = Q.mk (2 * p + q) (p + 2 * q) hd := by
  change Q.mul (Q.add (Q.mul (Q.mk 2 1 (by decide)) (Q.mk p q hq)) (Q.mk 1 1 (by decide)))
               (Q.inv (Q.add (Q.mk p q hq) (Q.mk 2 1 (by decide))))
         = Q.mk (2 * p + q) (p + 2 * q) hd
  rw [Q.mul_mk, Q.add_mk, Q.add_mk]
  have hden : p * 1 + 2 * q ≠ 0 := by omega
  rw [Q.inv_mk (p * 1 + 2 * q) (q * 1) hden]
  rw [Q.mul_mk, Q.mk_eq_mk_iff]
  have h1 : (2 * p * 1 + 1 * (1 * q)) * (q * 1) * (p + 2 * q) =
            (2 * p + q) * (q * (p + 2 * q)) := by
    have ha : 2 * p * 1 + 1 * (1 * q) = 2 * p + q := by omega
    have hb : q * 1 = q := by omega
    rw [ha, hb, Int.mul_assoc]
  have h2 : (2 * p + q) * (1 * q * 1 * (p * 1 + 2 * q)) =
            (2 * p + q) * (q * (p + 2 * q)) := by
    have ha : 1 * q * 1 = q := by omega
    have hb : p * 1 + 2 * q = p + 2 * q := by omega
    rw [ha, hb]
  rw [h1, h2]

/-- Action of `mobiusMinus` on a fraction `p / q` when `2p + q ≠ 0`. -/
theorem mobiusMinus_mk (p q : Int) (hq : q ≠ 0) (hd : 2 * p + q ≠ 0) :
    mobiusMinus (Q.mk p q hq) = Q.mk (p + 2 * q) (2 * p + q) hd := by
  change Q.mul (Q.add (Q.mk p q hq) (Q.mk 2 1 (by decide)))
               (Q.inv (Q.add (Q.mul (Q.mk 2 1 (by decide)) (Q.mk p q hq)) (Q.mk 1 1 (by decide))))
         = Q.mk (p + 2 * q) (2 * p + q) hd
  rw [Q.mul_mk, Q.add_mk, Q.add_mk]
  have hden : 2 * p * 1 + 1 * (1 * q) ≠ 0 := by omega
  rw [Q.inv_mk (2 * p * 1 + 1 * (1 * q)) (1 * q * 1) hden]
  rw [Q.mul_mk, Q.mk_eq_mk_iff]
  have h1 : (p * 1 + 2 * q) * (1 * q * 1) * (2 * p + q) =
            (p + 2 * q) * (q * (2 * p + q)) := by
    have ha : p * 1 + 2 * q = p + 2 * q := by omega
    have hb : 1 * q * 1 = q := by omega
    rw [ha, hb, Int.mul_assoc]
  have h2 : (p + 2 * q) * (q * 1 * (2 * p * 1 + 1 * (1 * q))) =
            (p + 2 * q) * (q * (2 * p + q)) := by
    have ha : q * 1 = q := by omega
    have hb : 2 * p * 1 + 1 * (1 * q) = 2 * p + q := by omega
    rw [ha, hb]
  rw [h1, h2]

/-! ### 2×2 Matrices M₊ = [[2, 1], [1, 2]] and M₋ = [[1, 2], [2, 1]] and their powers -/

/-- Integer 2×2 matrix. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def Mat2.pow (X : Mat2) : Nat → Mat2
  | 0 => Mat2.id
  | k + 1 => Mat2.mul X (Mat2.pow X k)

def Mat2.smul (s : Int) (X : Mat2) : Mat2 :=
  ⟨s * X.a, s * X.b, s * X.c, s * X.d⟩

/-- M₊ = [[2, 1], [1, 2]]. -/
def matPlus : Mat2 := ⟨2, 1, 1, 2⟩

/-- M₋ = [[1, 2], [2, 1]]. -/
def matMinus : Mat2 := ⟨1, 2, 2, 1⟩

/-- Alternating sign (-1)^n as an integer. -/
def negOnePow : Nat → Int
  | 0 => 1
  | n + 1 => -negOnePow n

theorem negOnePow_succ (n : Nat) : negOnePow (n + 1) = -negOnePow n := rfl

private theorem int_pow3_succ (n : Nat) : (3 : Int) ^ (n + 1) = 3 * (3 : Int) ^ n := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem int_pow3_pos (n : Nat) : (3 : Int) ^ n ≥ 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [int_pow3_succ]
    omega

private theorem negOnePow_bounds (n : Nat) : negOnePow n = 1 ∨ negOnePow n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [negOnePow_succ]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Closed form for 2 · M₊^k = [[3^k + 1, 3^k - 1], [3^k - 1, 3^k + 1]]. -/
theorem two_mul_matPlus_pow (k : Nat) :
    Mat2.smul 2 (Mat2.pow matPlus k) =
      ⟨(3 : Int) ^ k + 1, (3 : Int) ^ k - 1, (3 : Int) ^ k - 1, (3 : Int) ^ k + 1⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ha : 2 * (Mat2.pow matPlus k).a = (3 : Int) ^ k + 1 := congrArg Mat2.a ih
    have hb : 2 * (Mat2.pow matPlus k).b = (3 : Int) ^ k - 1 := congrArg Mat2.b ih
    have hc : 2 * (Mat2.pow matPlus k).c = (3 : Int) ^ k - 1 := congrArg Mat2.c ih
    have hd : 2 * (Mat2.pow matPlus k).d = (3 : Int) ^ k + 1 := congrArg Mat2.d ih
    have hpa : matPlus.a = 2 := rfl
    have hpb : matPlus.b = 1 := rfl
    have hpc : matPlus.c = 1 := rfl
    have hpd : matPlus.d = 2 := rfl
    change Mat2.smul 2 (Mat2.mul matPlus (Mat2.pow matPlus k)) = _
    unfold Mat2.smul Mat2.mul
    rw [hpa, hpb, hpc, hpd, int_pow3_succ]
    dsimp only
    congr 1 <;> omega

/-- Closed form for 2 · M₋^k = [[3^k + (-1)^k, 3^k - (-1)^k], [3^k - (-1)^k, 3^k + (-1)^k]]. -/
theorem two_mul_matMinus_pow (k : Nat) :
    Mat2.smul 2 (Mat2.pow matMinus k) =
      ⟨(3 : Int) ^ k + negOnePow k, (3 : Int) ^ k - negOnePow k,
       (3 : Int) ^ k - negOnePow k, (3 : Int) ^ k + negOnePow k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ha : 2 * (Mat2.pow matMinus k).a = (3 : Int) ^ k + negOnePow k := congrArg Mat2.a ih
    have hb : 2 * (Mat2.pow matMinus k).b = (3 : Int) ^ k - negOnePow k := congrArg Mat2.b ih
    have hc : 2 * (Mat2.pow matMinus k).c = (3 : Int) ^ k - negOnePow k := congrArg Mat2.c ih
    have hd : 2 * (Mat2.pow matMinus k).d = (3 : Int) ^ k + negOnePow k := congrArg Mat2.d ih
    have hma : matMinus.a = 1 := rfl
    have hmb : matMinus.b = 2 := rfl
    have hmc : matMinus.c = 2 := rfl
    have hmd : matMinus.d = 1 := rfl
    change Mat2.smul 2 (Mat2.mul matMinus (Mat2.pow matMinus k)) = _
    unfold Mat2.smul Mat2.mul
    rw [hma, hmb, hmc, hmd, int_pow3_succ, negOnePow_succ]
    dsimp only
    congr 1 <;> omega

/-! ### The four OEIS sequences and Möbius iterations -/

/-- (i) OEIS A003462: a₁(n) = (3^n - 1) / 2. -/
def a1 (n : Nat) : Int := ((3 : Int) ^ n - 1) / 2

/-- (ii) OEIS A007051: a₂(n) = (3^n + 1) / 2. -/
def a2 (n : Nat) : Int := ((3 : Int) ^ n + 1) / 2

/-- (iii) OEIS A168607: a₃(n) = 3^n + 2. -/
def a3 (n : Nat) : Int := (3 : Int) ^ n + 2

/-- (iv) OEIS A152011: a₄(0) = 1, a₄(n) = (3^n - (-1)^n) / 2 for n ≥ 1. -/
def a4 : Nat → Int
  | 0 => 1
  | n + 1 => ((3 : Int) ^ (n + 1) - negOnePow (n + 1)) / 2

/-- Iteration (i): s₁(0) = 0, s₁(n + 1) = (2 s₁(n) + 1) / (s₁(n) + 2). -/
def s1 : Nat → Q
  | 0 => Q.ofInt 0
  | n + 1 => mobiusPlus (s1 n)

/-- Iteration (ii): s₂(1) = 2, s₂(n + 1) = (2 s₂(n) + 1) / (s₂(n) + 2) for n ≥ 1. -/
def s2 : Nat → Q
  | 0 => Q.ofInt 0
  | 1 => Q.ofInt 2
  | n + 2 => mobiusPlus (s2 (n + 1))

/-- Iteration (iii): s₃(1) = 5, s₃(n + 1) = (2 s₃(n) + 1) / (s₃(n) + 2) for n ≥ 1. -/
def s3 : Nat → Q
  | 0 => Q.ofInt 0
  | 1 => Q.ofInt 5
  | n + 2 => mobiusPlus (s3 (n + 1))

/-- Iteration (iv): s₄(1) = 2, s₄(n + 1) = (s₄(n) + 2) / (2 s₄(n) + 1) for n ≥ 1. -/
def s4 : Nat → Q
  | 0 => Q.ofInt 0
  | 1 => Q.ofInt 2
  | n + 2 => mobiusMinus (s4 (n + 1))

/-! ### Exact integer recurrences and denominator positivity -/

private theorem two_mul_a1 (n : Nat) : 2 * a1 n = (3 : Int) ^ n - 1 := by
  unfold a1
  induction n with
  | zero => decide
  | succ n ih =>
    rw [int_pow3_succ]
    omega

private theorem two_mul_a2 (n : Nat) : 2 * a2 n = (3 : Int) ^ n + 1 := by
  unfold a2
  induction n with
  | zero => decide
  | succ n ih =>
    rw [int_pow3_succ]
    omega

private theorem two_mul_a4_succ (m : Nat) :
    2 * (((3 : Int) ^ (m + 1) - negOnePow (m + 1)) / 2) =
      (3 : Int) ^ (m + 1) - negOnePow (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [int_pow3_succ (m + 1), negOnePow_succ (m + 1)]
    omega

private theorem two_mul_a4 (n : Nat) (hn : n ≥ 1) :
    2 * a4 n = (3 : Int) ^ n - negOnePow n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact two_mul_a4_succ m

theorem a1_succ (n : Nat) : a1 (n + 1) = 3 * a1 n + 1 := by
  have h1 := two_mul_a1 n
  have h2 := two_mul_a1 (n + 1)
  rw [int_pow3_succ] at h2
  omega

theorem a2_succ (n : Nat) : a2 (n + 1) = 3 * a2 n - 1 := by
  have h1 := two_mul_a2 n
  have h2 := two_mul_a2 (n + 1)
  rw [int_pow3_succ] at h2
  omega

theorem a3_succ (n : Nat) : a3 (n + 1) = 3 * a3 n - 4 := by
  unfold a3
  rw [int_pow3_succ]
  omega

theorem a4_succ (n : Nat) (hn : n ≥ 1) :
    a4 (n + 1) = 3 * a4 n + 2 * negOnePow n := by
  have h1 := two_mul_a4 n hn
  have h2 := two_mul_a4 (n + 1) (by omega)
  rw [int_pow3_succ, negOnePow_succ] at h2
  omega

theorem a1_den_pos (n : Nat) : a1 n + 1 ≥ 1 := by
  have h := two_mul_a1 n
  have hp := int_pow3_pos n
  omega

theorem a2_den_pos (n : Nat) (hn : n ≥ 1) : a2 n - 1 ≥ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := two_mul_a2 (m + 1)
  have hp := int_pow3_pos m
  rw [int_pow3_succ] at h
  omega

theorem a3_den_pos (n : Nat) (hn : n ≥ 1) : a3 n - 4 ≥ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a3
  have hp := int_pow3_pos m
  rw [int_pow3_succ]
  omega

theorem a4_den_pos (n : Nat) (hn : n ≥ 1) : a4 n + negOnePow n ≥ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := two_mul_a4 (m + 1) (by omega)
  have hp := int_pow3_pos m
  have hb := negOnePow_bounds (m + 1)
  rw [int_pow3_succ] at h
  rcases hb with h1 | h1 <;> omega

/-! ### Main Theorems: all four Detlefs Möbius-iteration identities -/

/-- Claim (i) — OEIS A003462:
    s₁(n) = a₁(n) / (a₁(n) + 1) for all n ≥ 0. -/
theorem detlefs_A003462 (n : Nat) :
    s1 n = Q.ofInt (a1 n) / Q.ofInt (a1 n + 1) := by
  induction n with
  | zero =>
    have hden : a1 0 + 1 ≠ 0 := by have := a1_den_pos 0; omega
    rw [Q.ofInt_div_ofInt _ _ hden]
    change Q.mk 0 1 (by decide) = Q.mk (a1 0) (a1 0 + 1) hden
    rw [Q.mk_eq_mk_iff]
    decide
  | succ n ih =>
    have hden_n : a1 n + 1 ≠ 0 := by have := a1_den_pos n; omega
    have hden_s : a1 (n + 1) + 1 ≠ 0 := by have := a1_den_pos (n + 1); omega
    rw [Q.ofInt_div_ofInt _ _ hden_n] at ih
    rw [Q.ofInt_div_ofInt _ _ hden_s]
    unfold s1
    rw [ih]
    have hrec := a1_succ n
    have hd : a1 n + 2 * (a1 n + 1) ≠ 0 := by have := a1_den_pos (n + 1); omega
    rw [mobiusPlus_mk (a1 n) (a1 n + 1) hden_n hd, Q.mk_eq_mk_iff]
    have hnum : 2 * a1 n + (a1 n + 1) = a1 (n + 1) := by omega
    have hden2 : a1 n + 2 * (a1 n + 1) = a1 (n + 1) + 1 := by omega
    rw [hnum, hden2]

/-- Claim (ii) — OEIS A007051:
    s₂(n) = a₂(n) / (a₂(n) - 1) for all n ≥ 1. -/
theorem detlefs_A007051 (n : Nat) (hn : n ≥ 1) :
    s2 n = Q.ofInt (a2 n) / Q.ofInt (a2 n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    have hden : a2 1 - 1 ≠ 0 := by have := a2_den_pos 1 (by omega); omega
    rw [Q.ofInt_div_ofInt _ _ hden]
    change Q.mk 2 1 (by decide) = Q.mk (a2 1) (a2 1 - 1) hden
    rw [Q.mk_eq_mk_iff]
    decide
  | succ m ih =>
    have hden_n : a2 (m + 1) - 1 ≠ 0 := by have := a2_den_pos (m + 1) (by omega); omega
    have hden_s : a2 (m + 2) - 1 ≠ 0 := by have := a2_den_pos (m + 2) (by omega); omega
    have ih' := ih (by omega)
    rw [Q.ofInt_div_ofInt _ _ hden_n] at ih'
    rw [Q.ofInt_div_ofInt _ _ hden_s]
    change mobiusPlus (s2 (m + 1)) = _
    rw [ih']
    have hrec : a2 (m + 2) = 3 * a2 (m + 1) - 1 := a2_succ (m + 1)
    have hpos_s : a2 (m + 2) - 1 ≥ 1 := a2_den_pos (m + 2) (by omega)
    have hd : a2 (m + 1) + 2 * (a2 (m + 1) - 1) ≠ 0 := by omega
    rw [mobiusPlus_mk (a2 (m + 1)) (a2 (m + 1) - 1) hden_n hd, Q.mk_eq_mk_iff]
    have hnum : 2 * a2 (m + 1) + (a2 (m + 1) - 1) = a2 (m + 2) := by omega
    have hden2 : a2 (m + 1) + 2 * (a2 (m + 1) - 1) = a2 (m + 2) - 1 := by omega
    rw [hnum, hden2]

/-- Claim (iii) — OEIS A168607:
    s₃(n) = a₃(n) / (a₃(n) - 4) for all n ≥ 1 (and hence all n > 1). -/
theorem detlefs_A168607 (n : Nat) (hn : n ≥ 1) :
    s3 n = Q.ofInt (a3 n) / Q.ofInt (a3 n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    have hden : a3 1 - 4 ≠ 0 := by have := a3_den_pos 1 (by omega); omega
    rw [Q.ofInt_div_ofInt _ _ hden]
    change Q.mk 5 1 (by decide) = Q.mk (a3 1) (a3 1 - 4) hden
    rw [Q.mk_eq_mk_iff]
    decide
  | succ m ih =>
    have hden_n : a3 (m + 1) - 4 ≠ 0 := by have := a3_den_pos (m + 1) (by omega); omega
    have hden_s : a3 (m + 2) - 4 ≠ 0 := by have := a3_den_pos (m + 2) (by omega); omega
    have ih' := ih (by omega)
    rw [Q.ofInt_div_ofInt _ _ hden_n] at ih'
    rw [Q.ofInt_div_ofInt _ _ hden_s]
    change mobiusPlus (s3 (m + 1)) = _
    rw [ih']
    have hrec : a3 (m + 2) = 3 * a3 (m + 1) - 4 := a3_succ (m + 1)
    have hpos_s : a3 (m + 2) - 4 ≥ 1 := a3_den_pos (m + 2) (by omega)
    have hd : a3 (m + 1) + 2 * (a3 (m + 1) - 4) ≠ 0 := by omega
    rw [mobiusPlus_mk (a3 (m + 1)) (a3 (m + 1) - 4) hden_n hd, Q.mk_eq_mk_iff]
    have hnum : 2 * a3 (m + 1) + (a3 (m + 1) - 4) = a3 (m + 2) := by omega
    have hden2 : a3 (m + 1) + 2 * (a3 (m + 1) - 4) = a3 (m + 2) - 4 := by omega
    rw [hnum, hden2]

/-- Claim (iv) — OEIS A152011:
    s₄(n) = a₄(n) / (a₄(n) + (-1)^n) for all n ≥ 1. -/
theorem detlefs_A152011 (n : Nat) (hn : n ≥ 1) :
    s4 n = Q.ofInt (a4 n) / Q.ofInt (a4 n + negOnePow n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    have hden : a4 1 + negOnePow 1 ≠ 0 := by have := a4_den_pos 1 (by omega); omega
    rw [Q.ofInt_div_ofInt _ _ hden]
    change Q.mk 2 1 (by decide) = Q.mk (a4 1) (a4 1 + negOnePow 1) hden
    rw [Q.mk_eq_mk_iff]
    decide
  | succ m ih =>
    have hden_n : a4 (m + 1) + negOnePow (m + 1) ≠ 0 := by
      have := a4_den_pos (m + 1) (by omega); omega
    have hden_s : a4 (m + 2) + negOnePow (m + 2) ≠ 0 := by
      have := a4_den_pos (m + 2) (by omega); omega
    have ih' := ih (by omega)
    rw [Q.ofInt_div_ofInt _ _ hden_n] at ih'
    rw [Q.ofInt_div_ofInt _ _ hden_s]
    change mobiusMinus (s4 (m + 1)) = _
    rw [ih']
    have hrec : a4 (m + 2) = 3 * a4 (m + 1) + 2 * negOnePow (m + 1) := a4_succ (m + 1) (by omega)
    have hsign : negOnePow (m + 2) = -negOnePow (m + 1) := rfl
    have hpos_s : a4 (m + 2) + negOnePow (m + 2) ≥ 1 := a4_den_pos (m + 2) (by omega)
    have hd : 2 * a4 (m + 1) + (a4 (m + 1) + negOnePow (m + 1)) ≠ 0 := by omega
    rw [mobiusMinus_mk (a4 (m + 1)) (a4 (m + 1) + negOnePow (m + 1)) hden_n hd, Q.mk_eq_mk_iff]
    have hnum : a4 (m + 1) + 2 * (a4 (m + 1) + negOnePow (m + 1)) = a4 (m + 2) := by omega
    have hden2 : 2 * a4 (m + 1) + (a4 (m + 1) + negOnePow (m + 1)) =
        a4 (m + 2) + negOnePow (m + 2) := by omega
    rw [hnum, hden2]

#print axioms detlefs_A003462
#print axioms detlefs_A007051
#print axioms detlefs_A168607
#print axioms detlefs_A152011
#print axioms two_mul_matPlus_pow
#print axioms two_mul_matMinus_pow
