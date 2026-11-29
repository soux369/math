# Math

Proofs and formalizations of open problems, mostly around OEIS sequences and
carryless arithmetic (A048720). All results are independently verified:
each folder carries a Lean 4 formalization and/or a stand-alone verification
script whose output was reproduced independently of the proof's author.

## Results

### A115774 ⊊ A115772 — `a115774-subset-a115772/`
An inclusion recorded as an open question ("Subset of A115772?") in the OEIS
cross-references since 2006. Proved by a 14-state (carry, mask) state-pair
argument; strictness witness 15. Lean 4 formalization included.
*Priority note:* Blake Stone published the same result earlier on
2026-11-27 (GitHub, `blakestone-x/math`). This folder is an independent
derivation and the first Lean formalization.

### Detlefs's conjecture is false; A115772 ⊊ {x OR 4x} — `a115772-detlefs-conjecture/`
Detlefs (2010) suggested {i : 13i = C(21, i)} equals {x OR 4x : x ≥ 0}.
The equality is false: the smallest counterexample is 325 = 65 OR (4·65)
(13·325 = 4225 ≠ 4097 = C(21, 325)). The inclusion
A115772 ⊆ {x OR 4x} holds (24 state pairs). Lean 4 formalization included.
*Priority note:* Blake Stone published the same result, with a different
proof of the inclusion, earlier on 2026-11-27. Independent derivation +
first Lean formalization here.

### A115770 ⊆ A391740 — `a115770-subset-a391740/`
Settles a "by conjecture" cross-reference: 7k = C(11, k) implies
5k = C(13, k) (10 state pairs), hence every term of A115770 is in A391740
with witness m = 13. Lean 4 formalization included.
*Priority note:* the underlying equivalence was already Lean-proved by
trureturing; the contribution is the direct proof of the inclusion and
its formalization.

### A115801 ⊆ A391850 — `a115801-subset-a391850/`
Proved via the equivalence 9k = C(25, k) ⟺ 15k = C(19, k) (8 coupled live
state pairs), giving the inclusion with uniform witness m = 19.
Lean 4 formalization included.
*Priority note:* the equivalence had only been asserted in an unrefereed
note; first proof + formalization here, as far as we know.

### A115807 ⊊ A048719 — `a115807-subset-a048719/`
Settles the "Subset of A048719?" cross-reference question: 15k = C(27, k)
implies both 3k = C(7, k) and 5k = C(5, k) (14 product states, 7 live);
strictness witness 99. Lean 4 formalization included.
*Priority note:* no earlier proof found; first published proof and
formalization known to us (checked 2026-11-27).

### A115876 ⊊ A115874 — `a115876-subset-a115874/`
Settles the "Subset of A115874?" cross-reference question: 41k = C(105, k)
implies 19k = C(55, k) (40 parity-consistent states, 9 live coupled
pairs); strictness witness 31. Lean 4 formalization included.
*Priority note:* no earlier proof found; first published proof and
formalization known to us (checked 2026-11-27).

### A115805 ⊊ A115823 — `a115805-subset-a115823/`
Settles the "by conjecture" containment: 13k = C(29, k) implies
(8k) XOR (13k) = 21k, i.e. (8k) AND (13k) = 0 (13 dead + 6 trim state
pairs; a one-step lookahead is essential); strictness witness 5.
Lean 4 formalization included.
*Priority note:* no earlier proof found; first published proof and
formalization known to us (checked 2026-11-27).

### A048715 = Detlefs's characterization — `a048715-detlefs-characterization/`
Proves Detlefs's 2024 "appears to be" description of A048715:
7x = C(7, x) ⟺ (x AND 5x) = x and (x OR 3x)/x = 3, for x ≥ 1
(both sides equal the bit-triple condition). Lean 4 formalization
included.
*Priority note:* no earlier proof found; first published proof and
formalization known to us (checked 2026-11-27).

### A048719 ⊊ A115767 and A115768 = A115767 ∖ A048719 — `a048719-a115767-a115768/`
Settles the "(?)" in OEIS A115767: A048719 is a proper subset
(witness 11), and A115768 is exactly the difference. One-line
algebraic proof via C(7, k) = (2k) XOR C(5, k). Lean 4 formalization
included.
*Priority note:* no earlier proof found; first published proof and
formalization known to us (checked 2026-11-27).

### A080148: Detlefs's binomial characterization — `a080148-detlefs/`
Proves Detlefs's 2011 "appears" comment: the positions of the
primes ≡ 3 (mod 4) are exactly the indices k with
binomial(prime(k), 3) odd (one application of Lucas's theorem).
Lean 4 formalization included.
*Priority note:* no earlier proof found (checked 2026-11-27).

### A036234: Detlefs's two binomial claims — `a036234-detlefs/`
Proves Detlefs's 2013 claims decoding a(n) = π(n) + 1 via
binomial(k·prime(i), prime(i)) mod prime(i) (Lucas's theorem;
Bertrand's postulate for the primality criterion).
Lean 4 formalization included (claim 2 takes Bertrand's postulate
as an explicit named hypothesis, not an axiom).
*Priority note:* no earlier proof found (checked 2026-11-27).

### A067793: Detlefs's claim is false — `a067793-detlefs-disproof/`
Disproves Detlefs's 2011 claim (counterexample 385 = 5·7·11) and
gives the corrected picture: S(n) ≡ 0 (mod n) ⟺ gcd(n, 6) = 1, and
φ(n) > 2n/3 ⟺ Π(1 − 1/p) > 2/3, with no bound on the number of
distinct prime factors (smallest 3-prime member 715).
Lean 4 formalization included.
*Priority note:* no earlier disproof found (checked 2026-11-27).

### A033199 + A084865: Detlefs's Fibonacci characterizations — `a033199-a084865-detlefs/`
Lean 4 formalization included (Fibonacci side unconditional;
Cox's sufficiency criteria as explicit named hypotheses).
Proves Detlefs's 2014 claims: primes of the form x² + 6y² (resp.
2x² + 3y²) are characterized by Fib(p) mod 6 conditions (Pisano
period 24 + Cox's classical criteria for discriminant −24;
exceptions 2, 3 for the second form).
*Priority note:* no earlier proof found (checked 2026-11-27).

### A014062: Detlefs's conjecture is false — `a014062-detlefs-disproof/`
Disproves Detlefs's claim on a(n) = binomial(n², n): for an odd
prime p, a(p⁴) ≡ p⁴ (mod p¹²) ⟺ p is a Wolstenholme prime, so
n = 16843⁴ is a counterexample (smallest among prime fourth
powers; global minimality open). Lean 4 formalization included
(reduction and the 16843 Wolstenholme sum as explicit named
hypotheses; the rest unconditional).
*Priority note:* no earlier disproof found (checked 2026-11-27).

### A191060: Detlefs's period-2 characterization — `a191060-detlefs/`
Proves Detlefs's 2014 claim: a prime p is a quadratic nonresidue
modulo 11 iff p^(5n) mod 11 has minimal period 2, repeating
[1, 10] (Euler's criterion modulo 11; the prime 11 itself gives
(1, 0, 0, ...)). Lean 4 formalization included.
*Priority note:* no earlier proof found (checked 2026-11-27).

### A045468: Detlefs's mod-210 characterization — `a045468-detlefs/`
Proves Detlefs's 2011 claim: a prime p satisfies p mod 5 ∈ {1, 4}
iff p^6 mod 210 = 1 (CRT across 210 = 2·3·5·7; for p > 7,
p^6 mod 210 is 1 or 169 according to the mod-5 class).
Lean 4 formalization included.
*Priority note:* no earlier proof found (checked 2026-11-27).

### A191059: Detlefs's Fibonacci characterization — `a191059-detlefs/`
Proves Detlefs's 2014 claim: (p|6) = -1 (Kronecker) iff
(p mod 6)(F(p) mod 6) = 5 — both sides depend only on
p mod 24 (Pisano period of F mod 6), and the good classes
are exactly {13, 17, 19, 23}. Lean 4 formalization included.
*Priority note:* no earlier proof found (checked 2026-11-27).

### A019335: Detlefs's primitive-root characterization — `a019335-detlefs/`
Proves Detlefs's 2014 claims: (5^n mod k) has exact period
k − 1 iff k is a prime with primitive root 5, and every such
prime is ≡ 2 or 3 (mod 5) (quadratic reciprocity; the case
5 | k is handled by the exact preperiod/period analysis —
eventually 0 only for k = 5^e). Lean 4 formalization included.
*Priority note:* no earlier proof found (checked 2026-11-27).

### Detlefs's Möbius-iteration identities — `detlefs-mobius-iterations/`
Proves all four of Detlefs's 2010 claims of the shape
s(n) = a(n)/(a(n) + c) for Möbius iterations: A003462 (c = +1),
A007051 (c = −1), A168607 (c = −4; holds for all n ≥ 1, not only
n > 1), A152011 (c = (−1)^n). Proof via the closed forms of the
powers of [[2, 1], [1, 2]] and [[1, 2], [2, 1]].
Lean 4 formalization included.
*Priority note:* no earlier proof found (checked 2026-11-27).

## Lean formalization status (as of 2026-11-29)

All 19 result folders carry a self-contained Lean 4 formalization
(no imports). Every file was compiled with Lean 4.36.0 and
axiom-audited: no `sorryAx` anywhere; the only axioms used are the
standard ones (`propext`, `Classical.choice`, `Quot.sound`) or
fewer. The Lean files were drafted with AI assistance and then
independently verified by compilation and the axiom audit; the
prose proof in each folder remains the primary proof.

16 of the 19 formalizations are fully unconditional. Three are
conditional on explicit named hypotheses, passed as ordinary
theorem arguments — never as axioms and never via `sorry` — so
exactly what is assumed is visible in the statement itself:

- `a036234-detlefs/`, claim 2: assumes Bertrand's postulate
  (`hBertrand : BertrandPostulate`), a classical theorem that is
  cited, not reproved, in this repository.
- `a033199-a084865-detlefs/`: assumes the sufficiency directions
  of Cox's classical criteria for discriminant −24
  (`CoxX2Plus6Y2Sufficiency`, `Cox2X2Plus3Y2Sufficiency`). The
  necessity directions and the Fibonacci side are proved
  unconditionally. This matches the folder's prose proof, which
  likewise cites Cox's criteria.
- `a014062-detlefs-disproof/`: assumes `WolstenholmeReduction`
  (the square-zero linearization in ℤ/p⁸ℤ) and
  `Wolstenholme16843` (the decisive half-sum at p = 16843). The
  latter is a finite computation that *is* verified directly by
  the folder's bundled scripts; it is recorded as a hypothesis
  only because Lean's kernel does not re-run a computation of
  that size. Everything else in the disproof is unconditional.

## Conventions

- One folder per result, named after the statement.
- Every claim ships with machine-checkable evidence (Lean file and/or a
  verification script) and an explicit priority/attribution note.
- Notation: C(a, b) = A048720(a, b), carryless multiplication.
