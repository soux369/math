/-
  Self-contained Lean 4 formalization of Gary Detlefs's primitive-root
  characterization of OEIS A019335 (May 21 2014):

    A019335 = { p prime | 5 is a primitive root modulo p }
            = { p prime | ord_p(5) = p - 1 }.

    Proved here:
      (a) For every integer k ≥ 2, the sequence (5^n mod k)_{n ≥ 0} has
          exact (minimal) period k - 1 if and only if k is a prime with
          primitive root 5 (i.e., ord_k(5) = k - 1).
          This holds identically for pure periodicity, eventual periodicity,
          and 1-based indexing n ↦ 5^(n+1) mod k.
      (b) Every prime p with primitive root 5 satisfies p ≡ 2 or 3 (mod 5).
          (Proved from scratch via Gauss's Lemma for a = 5, showing that
           5^((p - 1)/2) ≡ 1 (mod p) whenever p ≡ 1 or 4 (mod 5).)
-/

/-- Elementary definition of primality on Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Elementary Euler's totient function: count of j ∈ {0, ..., k - 1} coprime to k. -/
def phi (k : Nat) : Nat :=
  ((List.range k).filter (fun j => Nat.gcd j k == 1)).length

/-- The sequence a_k(n) = 5^n mod k (0-based). -/
def seq5 (k n : Nat) : Nat :=
  (5 ^ n) % k

/-- 1-based sequence n ↦ 5^(n+1) mod k. -/
def seq5OneBased (k n : Nat) : Nat :=
  seq5 k (n + 1)

/-- Pure period `d ≥ 1` of a sequence `f : Nat → Nat`. -/
def HasPeriod (f : Nat → Nat) (d : Nat) : Prop :=
  d ≥ 1 ∧ ∀ n : Nat, f (n + d) = f n

/-- Minimal pure period `d` of a sequence `f : Nat → Nat`. -/
def HasMinPeriod (f : Nat → Nat) (d : Nat) : Prop :=
  HasPeriod f d ∧ ∀ t : Nat, 1 ≤ t → t < d → ¬ HasPeriod f t

/-- Eventual period `d ≥ 1` of a sequence `f : Nat → Nat`. -/
def HasEventualPeriod (f : Nat → Nat) (d : Nat) : Prop :=
  d ≥ 1 ∧ ∃ N : Nat, ∀ n : Nat, n ≥ N → f (n + d) = f n

/-- Minimal eventual period `d` of a sequence `f : Nat → Nat`. -/
def HasEventualMinPeriod (f : Nat → Nat) (d : Nat) : Prop :=
  HasEventualPeriod f d ∧ ∀ t : Nat, 1 ≤ t → t < d → ¬ HasEventualPeriod f t

/-- Multiplicative order of `a` modulo `k` is `d`:
    d ≥ 1, a^d ≡ 1 (mod k), and no 1 ≤ t < d satisfies a^t ≡ 1 (mod k). -/
def HasOrder (k a d : Nat) : Prop :=
  d ≥ 1 ∧ (a ^ d) % k = 1 ∧ ∀ t : Nat, 1 ≤ t → t < d → (a ^ t) % k ≠ 1

/-- OEIS A019335: primes `p` with primitive root 5 (ord_p(5) = p - 1). -/
def inA019335 (p : Nat) : Prop :=
  IsPrime p ∧ HasOrder p 5 (p - 1)

/-! ### Elementary gcd, Euclid's lemma, and cancellation modulo k -/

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

private theorem coprime_dvd_of_dvd_mul_left {k a b : Nat}
    (hcop : Nat.gcd k a = 1) (hdvd : k ∣ a * b) : k ∣ b := by
  have h1 : k ∣ k * b := ⟨b, rfl⟩
  have hg := dvd_gcd_mul h1 hdvd
  rw [hcop, Nat.one_mul] at hg
  exact hg

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hdvd with h1 | hp_eq
  · exact Or.inr (coprime_dvd_of_dvd_mul_left h1 h)
  · left
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

private theorem coprime_mul_right {k a b : Nat}
    (ha : Nat.gcd k a = 1) (hb : Nat.gcd k b = 1) : Nat.gcd k (a * b) = 1 := by
  have h1 : Nat.gcd k (a * b) ∣ k := Nat.gcd_dvd_left k (a * b)
  have h2 : Nat.gcd k (a * b) ∣ a * b := Nat.gcd_dvd_right k (a * b)
  have hg_a : Nat.gcd (Nat.gcd k (a * b)) a = 1 := by
    have hd : Nat.gcd (Nat.gcd k (a * b)) a ∣ Nat.gcd k a :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) h1) (Nat.gcd_dvd_right _ _)
    rw [ha] at hd
    exact Nat.eq_one_of_dvd_one hd
  have hd_b : Nat.gcd k (a * b) ∣ b := coprime_dvd_of_dvd_mul_left hg_a h2
  have hd_kb : Nat.gcd k (a * b) ∣ Nat.gcd k b := Nat.dvd_gcd h1 hd_b
  rw [hb] at hd_kb
  exact Nat.eq_one_of_dvd_one hd_kb

private theorem coprime_pow {k a n : Nat} (ha : Nat.gcd k a = 1) :
    Nat.gcd k (a ^ n) = 1 := by
  induction n with
  | zero => simp [Nat.gcd_one_right]
  | succ n ih =>
    rw [Nat.pow_succ]
    exact coprime_mul_right ih ha

private theorem gcd_mod_eq {k a : Nat} : Nat.gcd (a % k) k = Nat.gcd a k :=
  (Nat.gcd_rec k a).symm.trans (Nat.gcd_comm k a)

private theorem dvd_sub_of_mod_eq {k x y : Nat} (hle : x ≤ y) (h : x % k = y % k) :
    k ∣ y - x := by
  have hx := Nat.div_add_mod x k
  have hy := Nat.div_add_mod y k
  refine ⟨y / k - x / k, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem mod_eq_of_mul_mod_eq {k a x y : Nat}
    (hcop : Nat.gcd k a = 1) (h : (a * x) % k = (a * y) % k) :
    x % k = y % k := by
  by_cases hxy : x ≤ y
  · have hdvd : k ∣ a * (y - x) := by
      rw [Nat.mul_sub_left_distrib]
      exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left a hxy) h
    have hsub : k ∣ y - x := coprime_dvd_of_dvd_mul_left hcop hdvd
    rcases hsub with ⟨c, hc⟩
    have hy : y = x + k * c := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  · have hle : y ≤ x := by omega
    have hdvd : k ∣ a * (x - y) := by
      rw [Nat.mul_sub_left_distrib]
      exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left a hle) h.symm
    have hsub : k ∣ x - y := coprime_dvd_of_dvd_mul_left hcop hdvd
    rcases hsub with ⟨c, hc⟩
    have hx : x = y + k * c := by omega
    rw [hx, Nat.add_mul_mod_self_left]

/-! ### Elementary properties of φ(k): φ(k) ≤ k - 1 and φ(k) = k - 1 ↔ IsPrime k -/

private theorem filter_length_le_of_mem_false {α : Type} (l : List α) (p : α → Bool)
    (x : α) (hx : x ∈ l) (hp : p x = false) :
    (l.filter p).length + 1 ≤ l.length := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | ht
    · simp only [List.filter, hp, List.length_cons]
      have hle : (t.filter p).length ≤ t.length := List.length_filter_le p t
      omega
    · have ih' := ih ht
      simp only [List.filter, List.length_cons]
      cases p a <;> simp <;> omega

private theorem filter_length_eq_length_iff {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.length ↔ ∀ x ∈ l, p x = true := by
  constructor
  · intro heq x hx
    cases hpx : p x with
    | true => rfl
    | false =>
      have hlt := filter_length_le_of_mem_false l p x hx hpx
      omega
  · intro hall
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : p a = true := hall a (by simp)
      have ht : ∀ x ∈ t, p x = true := fun x hx => hall x (by simp [hx])
      simp [List.filter, ha, ih ht]

private theorem range_succ_cons (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 1 + 1)
        = List.range (k + 1) ++ [k + 1] := List.range_succ
      _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
      _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
      _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [List.range_succ, List.map_append]; rfl

/-- For every k ≥ 2, φ(k) ≤ k - 1. -/
theorem phi_le_pred (k : Nat) (hk : k ≥ 2) : phi k ≤ k - 1 := by
  unfold phi
  have h0mem : 0 ∈ List.range k := List.mem_range.mpr (by omega)
  have h0false : (Nat.gcd 0 k == 1) = false := by
    rw [Nat.gcd_zero_left]
    cases h : (k == 1) with
    | false => rfl
    | true => have := beq_iff_eq.mp h; omega
  have hle := filter_length_le_of_mem_false (List.range k) (fun j => Nat.gcd j k == 1) 0 h0mem h0false
  rw [List.length_range] at hle
  omega

/-- For every k ≥ 2, φ(k) = k - 1 ↔ IsPrime k. -/
theorem phi_eq_pred_iff_prime (k : Nat) (hk : k ≥ 2) :
    phi k = k - 1 ↔ IsPrime k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hphi_eq : phi (m + 1) =
      (((List.range m).map (· + 1)).filter (fun j => Nat.gcd j (m + 1) == 1)).length := by
    unfold phi
    rw [range_succ_cons]
    have h0 : (Nat.gcd 0 (m + 1) == 1) = false := by
      rw [Nat.gcd_zero_left]
      cases h : (m + 1 == 1) with
      | false => rfl
      | true => have := beq_iff_eq.mp h; omega
    simp only [List.filter, h0]
  have hlen : ((List.range m).map (· + 1)).length = m := by
    rw [List.length_map, List.length_range]
  have hsub : m + 1 - 1 = m := by omega
  have hiff := filter_length_eq_length_iff ((List.range m).map (· + 1)) (fun j => Nat.gcd j (m + 1) == 1)
  rw [hlen] at hiff
  rw [hphi_eq, hsub, hiff]
  constructor
  · intro hall
    refine ⟨hk, ?_⟩
    intro d hdvd
    by_cases hd0 : d = 0
    · subst hd0; rcases hdvd with ⟨c, hc⟩; simp at hc
    · by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdm : d < m + 1
        · exfalso
          have hmem : d ∈ (List.range m).map (· + 1) := by
            rw [List.mem_map]
            exact ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩
          have hgcd1 : Nat.gcd d (m + 1) = 1 := beq_iff_eq.mp (hall d hmem)
          have hd_gcd : d ∣ Nat.gcd d (m + 1) := Nat.dvd_gcd (Nat.dvd_refl d) hdvd
          rw [hgcd1] at hd_gcd
          have := Nat.eq_one_of_dvd_one hd_gcd
          omega
        · right
          have hle : d ≤ m + 1 := Nat.le_of_dvd (by omega) hdvd
          omega
  · intro hprime x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' : y < m := List.mem_range.mp hy
    have hdvd : Nat.gcd (y + 1) (m + 1) ∣ m + 1 := Nat.gcd_dvd_right _ _
    rcases hprime.2 _ hdvd with h1 | hfull
    · exact beq_iff_eq.mpr h1
    · exfalso
      have hle : Nat.gcd (y + 1) (m + 1) ≤ y + 1 :=
        Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
      omega

/-! ### Pigeonhole principle on finite lists -/

private theorem pigeonhole_list {α : Type} [DecidableEq α] :
    ∀ (l : List α) (f : Nat → α),
      (∀ i, i ≤ l.length → f i ∈ l) →
      ∃ i j, i < j ∧ j ≤ l.length ∧ f i = f j := by
  intro l
  induction l with
  | nil =>
    intro f hf
    have h0 := hf 0 (Nat.le_refl 0)
    simp at h0
  | cons a t ih =>
    intro f hf
    simp only [List.length_cons] at hf ⊢
    by_cases hhit : ∃ i, i ≤ t.length + 1 ∧ f i = a
    · rcases hhit with ⟨i₀, hi₀, hfi₀⟩
      by_cases hhit2 : ∃ j, j ≤ t.length + 1 ∧ j ≠ i₀ ∧ f j = a
      · rcases hhit2 with ⟨j₀, hj₀, hne, hfj₀⟩
        by_cases hij : i₀ < j₀
        · exact ⟨i₀, j₀, hij, hj₀, by rw [hfi₀, hfj₀]⟩
        · exact ⟨j₀, i₀, by omega, hi₀, by rw [hfj₀, hfi₀]⟩
      · let g : Nat → α := fun idx => if idx < i₀ then f idx else f (idx + 1)
        have hg : ∀ idx, idx ≤ t.length → g idx ∈ t := by
          intro idx hidx
          by_cases hlt : idx < i₀
          · have hmem := hf idx (by omega)
            simp only [List.mem_cons] at hmem
            rcases hmem with hfa | hft
            · exfalso; exact hhit2 ⟨idx, by omega, by omega, hfa⟩
            · simpa [g, hlt] using hft
          · have hmem := hf (idx + 1) (by omega)
            simp only [List.mem_cons] at hmem
            rcases hmem with hfa | hft
            · exfalso; exact hhit2 ⟨idx + 1, by omega, by omega, hfa⟩
            · simpa [g, hlt] using hft
        rcases ih g hg with ⟨u, v, huv, hv, hguv⟩
        by_cases hu : u < i₀
        · by_cases hv' : v < i₀
          · exact ⟨u, v, huv, by omega, by simpa [g, hu, hv'] using hguv⟩
          · exact ⟨u, v + 1, by omega, by omega, by simpa [g, hu, hv'] using hguv⟩
        · have hv' : ¬ v < i₀ := by omega
          exact ⟨u + 1, v + 1, by omega, by omega, by simpa [g, hu, hv'] using hguv⟩
    · have hf' : ∀ i, i ≤ t.length → f i ∈ t := by
        intro i hi
        have hmem := hf i (by omega)
        simp only [List.mem_cons] at hmem
        rcases hmem with hfa | hft
        · exfalso; exact hhit ⟨i, by omega, hfa⟩
        · exact hft
      rcases ih f hf' with ⟨i, j, hij, hj, hfij⟩
      exact ⟨i, j, hij, by omega, hfij⟩

/-! ### Periodicity analysis for (5^n mod k) by gcd(5, k) -/

private theorem seq5_step (k n : Nat) :
    seq5 k (n + 1) = (5 * seq5 k n) % k := by
  unfold seq5
  rw [Nat.pow_succ, Nat.mul_comm, Nat.mul_mod]
  rw [Nat.mul_mod 5 (5 ^ n % k) k, Nat.mod_mod]

private theorem seq5_add_of_eq {k i d : Nat} (h : seq5 k (i + d) = seq5 k i) :
    ∀ n : Nat, n ≥ i → seq5 k (n + d) = seq5 k n := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = i + t := ⟨n - i, by omega⟩
  clear hn
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have heq1 : i + (t + 1) + d = (i + t + d) + 1 := by omega
    have heq2 : i + (t + 1) = (i + t) + 1 := by omega
    rw [heq1, heq2, seq5_step, seq5_step, ih]

private theorem seq5_coprime_cancel {k a b : Nat} (hcop : Nat.gcd k 5 = 1)
    (h : seq5 k (a + b) = seq5 k a) : (5 ^ b) % k = 1 % k := by
  unfold seq5 at h
  rw [Nat.pow_add] at h
  have h1 : (5 ^ a * 5 ^ b) % k = (5 ^ a * 1) % k := by simpa using h
  exact mod_eq_of_mul_mod_eq (coprime_pow hcop) h1

private theorem gcd_five_eq_one_of_not_dvd {k : Nat} (h5 : ¬ 5 ∣ k) :
    Nat.gcd k 5 = 1 := by
  have hd : Nat.gcd k 5 ∣ 5 := Nat.gcd_dvd_right k 5
  have hle : Nat.gcd k 5 ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hcases : Nat.gcd k 5 = 0 ∨ Nat.gcd k 5 = 1 ∨ Nat.gcd k 5 = 2 ∨
                Nat.gcd k 5 = 3 ∨ Nat.gcd k 5 = 4 ∨ Nat.gcd k 5 = 5 := by omega
  rcases hcases with h | h | h | h | h | h
  · rw [h] at hd; rcases hd with ⟨c, hc⟩; simp at hc
  · exact h
  · rw [h] at hd; rcases hd with ⟨c, hc⟩; omega
  · rw [h] at hd; rcases hd with ⟨c, hc⟩; omega
  · rw [h] at hd; rcases hd with ⟨c, hc⟩; omega
  · exfalso; exact h5 (by rw [← h]; exact Nat.gcd_dvd_left k 5)

/-- Case `gcd(5, k) = 1`: there exists a pure period `d` with `1 ≤ d ≤ φ(k)`. -/
private theorem exists_pure_period_le_phi {k : Nat} (hk : k ≥ 2) (hcop : Nat.gcd k 5 = 1) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ phi k ∧ (5 ^ d) % k = 1 := by
  let L := (List.range k).filter (fun j => Nat.gcd j k == 1)
  have hLlen : L.length = phi k := rfl
  have hf : ∀ i, i ≤ L.length → seq5 k i ∈ L := by
    intro i _
    simp only [L, List.mem_filter, List.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    apply beq_iff_eq.mpr
    unfold seq5
    rw [gcd_mod_eq, Nat.gcd_comm]
    exact coprime_pow hcop
  rcases pigeonhole_list L (seq5 k) hf with ⟨i, j, hij, hj, hseq⟩
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hadd : i + (j - i) = j := by omega
  rw [← hadd] at hseq
  have h1 := seq5_coprime_cancel hcop hseq.symm
  rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at h1
  exact h1

/-- Case `5 ∣ k`: write `k = 5^e * m` with `e ≥ 1` and `m % 5 ≠ 0`. -/
private theorem factor_out_five :
    ∀ k : Nat, k ≥ 1 → 5 ∣ k → ∃ e m : Nat, e ≥ 1 ∧ m ≥ 1 ∧ m % 5 ≠ 0 ∧ k = 5 ^ e * m := by
  intro k hk h5
  rcases h5 with ⟨q, hq⟩
  have hq_pos : q ≥ 1 := by omega
  by_cases hq5 : 5 ∣ q
  · have hlt : q < k := by omega
    rcases factor_out_five q hq_pos hq5 with ⟨e, m, he, hm, hm5, hqm⟩
    refine ⟨e + 1, m, by omega, hm, hm5, ?_⟩
    rw [hq, hqm, Nat.pow_succ, Nat.mul_comm (5 ^ e) 5, Nat.mul_assoc]
  · refine ⟨1, q, by omega, hq_pos, ?_, ?_⟩
    · intro hmod; exact hq5 (Nat.dvd_of_mod_eq_zero hmod)
    · rw [hq, Nat.pow_one]
termination_by k => k
decreasing_by exact hlt

/-- Case `5 ∣ k`: `(5^n mod k)` is never purely periodic and always has an eventual period `< k - 1`. -/
private theorem dvd_five_eventual_period_lt {k : Nat} (hk : k ≥ 2) (h5 : 5 ∣ k) :
    (∀ d : Nat, ¬ HasPeriod (seq5 k) d) ∧
    (∃ d : Nat, 1 ≤ d ∧ d < k - 1 ∧ HasEventualPeriod (seq5 k) d) := by
  constructor
  · intro d ⟨hd, hper⟩
    have h0 := hper 0
    have hd0 : 0 + d = d := by omega
    rw [hd0] at h0
    unfold seq5 at h0
    have h1 : (5 ^ 0) % k = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1] at h0
    have h5d : 5 ∣ 5 ^ d := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      exact ⟨5 ^ d', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h5mod : 5 ∣ (5 ^ d) % k := by
      have hdiv := Nat.div_add_mod (5 ^ d) k
      rcases h5d with ⟨a, ha⟩
      rcases h5 with ⟨b, hb⟩
      refine ⟨a - b * (5 ^ d / k), ?_⟩
      have hmul : 5 * (b * (5 ^ d / k)) = k * (5 ^ d / k) := by rw [hb, Nat.mul_assoc]
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [h0] at h5mod
    rcases h5mod with ⟨c, hc⟩
    omega
  · rcases factor_out_five k (by omega) h5 with ⟨e, m, he, hm, _, hkm⟩
    have h5e_ge : 5 ^ e ≥ 5 := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have hpow_pos : 5 ^ e' ≥ 1 := Nat.one_le_pow e' 5 (by decide)
      rw [Nat.pow_succ]
      omega
    by_cases hm1 : m = 1
    · subst hm1
      have hke : k = 5 ^ e := by rw [hkm, Nat.mul_one]
      refine ⟨1, by omega, by omega, by omega, e, ?_⟩
      intro n hn
      obtain ⟨t, rfl⟩ : ∃ t, n = e + t := ⟨n - e, by omega⟩
      have hzero : ∀ s, seq5 k (e + s) = 0 := by
        intro s
        unfold seq5
        rw [Nat.pow_add, ← hke, Nat.mul_mod_right]
      have hadd : e + t + 1 = e + (t + 1) := by omega
      rw [hadd, hzero (t + 1), hzero t]
    · let L := (List.range m).map (fun j => 5 ^ e * j)
      have hLlen : L.length = m := by rw [List.length_map, List.length_range]
      have hf : ∀ t, t ≤ L.length → seq5 k (e + t) ∈ L := by
        intro t _
        unfold seq5
        rw [Nat.pow_add, hkm, Nat.mul_mod_mul_left]
        rw [List.mem_map]
        exact ⟨5 ^ t % m, List.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      rcases pigeonhole_list L (fun t => seq5 k (e + t)) hf with ⟨i, j, hij, hj, hseq⟩
      have hm_lt : m < k - 1 := by
        rw [hkm]
        have : 5 ^ e * m ≥ 5 * m := Nat.mul_le_mul_right m h5e_ge
        omega
      refine ⟨j - i, by omega, by omega, by omega, e + i, ?_⟩
      have hadd : (e + i) + (j - i) = e + j := by omega
      apply seq5_add_of_eq
      rw [hadd]
      exact hseq.symm

/-! ### Part (a): Periodicity characterization of OEIS A019335 -/

/-- Part (a), pure periodicity: for every k ≥ 2,
    (5^n mod k) has minimal pure period k - 1 ↔ k is a prime with primitive root 5. -/
theorem detlefs_A019335_part_a (k : Nat) (hk : k ≥ 2) :
    HasMinPeriod (seq5 k) (k - 1) ↔ inA019335 k := by
  constructor
  · intro ⟨hper, hmin⟩
    by_cases h5 : 5 ∣ k
    · exfalso
      exact (dvd_five_eventual_period_lt hk h5).1 (k - 1) hper
    · have hcop : Nat.gcd k 5 = 1 := gcd_five_eq_one_of_not_dvd h5
      rcases exists_pure_period_le_phi hk hcop with ⟨d, hd1, hdphi, hpow⟩
      have hphi_le : phi k ≤ k - 1 := phi_le_pred k hk
      have hper_d : HasPeriod (seq5 k) d := by
        refine ⟨hd1, ?_⟩
        intro n
        unfold seq5
        rw [Nat.pow_add, Nat.mul_mod, hpow, Nat.mul_one, Nat.mod_mod]
      have hd_ge : k - 1 ≤ d := by
        by_cases hlt : d < k - 1
        · exfalso; exact hmin d hd1 hlt hper_d
        · omega
      have hd_eq : d = k - 1 := by omega
      have hphi_eq : phi k = k - 1 := by omega
      have hprime : IsPrime k := (phi_eq_pred_iff_prime k hk).mp hphi_eq
      refine ⟨hprime, by omega, ?_, ?_⟩
      · rw [← hd_eq]; exact hpow
      · intro t ht1 htk hpowt
        apply hmin t ht1 htk
        refine ⟨ht1, ?_⟩
        intro n
        unfold seq5
        rw [Nat.pow_add, Nat.mul_mod, hpowt, Nat.mul_one, Nat.mod_mod]
  · rintro ⟨hprime, hord1, hord_eq, hord_min⟩
    refine ⟨⟨hord1, ?_⟩, ?_⟩
    · intro n
      unfold seq5
      rw [Nat.pow_add, Nat.mul_mod, hord_eq, Nat.mul_one, Nat.mod_mod]
    · intro t ht1 htk ⟨_, hpert⟩
      have h0 := hpert 0
      have ht0 : 0 + t = t := by omega
      rw [ht0] at h0
      unfold seq5 at h0
      rw [Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at h0
      exact hord_min t ht1 htk h0

private theorem eventual_minPeriod_iff_inA019335 (k : Nat) (hk : k ≥ 2) :
    HasEventualMinPeriod (seq5 k) (k - 1) ↔ inA019335 k := by
  constructor
  · intro ⟨_, hmin⟩
    by_cases h5 : 5 ∣ k
    · exfalso
      rcases (dvd_five_eventual_period_lt hk h5).2 with ⟨d, hd1, hdlt, hevd⟩
      exact hmin d hd1 hdlt hevd
    · have hcop : Nat.gcd k 5 = 1 := gcd_five_eq_one_of_not_dvd h5
      rcases exists_pure_period_le_phi hk hcop with ⟨d, hd1, hdphi, hpow⟩
      have hphi_le : phi k ≤ k - 1 := phi_le_pred k hk
      have hev_d : HasEventualPeriod (seq5 k) d := by
        refine ⟨hd1, 0, ?_⟩
        intro n _
        unfold seq5
        rw [Nat.pow_add, Nat.mul_mod, hpow, Nat.mul_one, Nat.mod_mod]
      have hd_ge : k - 1 ≤ d := by
        by_cases hlt : d < k - 1
        · exfalso; exact hmin d hd1 hlt hev_d
        · omega
      have hd_eq : d = k - 1 := by omega
      have hphi_eq : phi k = k - 1 := by omega
      have hprime : IsPrime k := (phi_eq_pred_iff_prime k hk).mp hphi_eq
      refine ⟨hprime, by omega, ?_, ?_⟩
      · rw [← hd_eq]; exact hpow
      · intro t ht1 htk hpowt
        apply hmin t ht1 htk
        refine ⟨ht1, 0, ?_⟩
        intro n _
        unfold seq5
        rw [Nat.pow_add, Nat.mul_mod, hpowt, Nat.mul_one, Nat.mod_mod]
  · intro hA
    have ⟨hper, _⟩ := (detlefs_A019335_part_a k hk).mpr hA
    rcases hA with ⟨hprime, hord1, hord_eq, hord_min⟩
    have hcop : Nat.gcd k 5 = 1 := by
      have hd : Nat.gcd k 5 ∣ k := Nat.gcd_dvd_left k 5
      rcases hprime.2 _ hd with h1 | hkeq
      · exact h1
      · exfalso
        have h5k : k ∣ 5 := by rw [← hkeq]; exact Nat.gcd_dvd_right k 5
        have hle : k ≤ 5 := Nat.le_of_dvd (by decide) h5k
        have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rcases h5k with ⟨c, hc⟩; omega
        · rcases h5k with ⟨c, hc⟩; omega
        · rcases h5k with ⟨c, hc⟩; omega
        · simp at hord_eq
    refine ⟨⟨hper.1, 0, fun n _ => hper.2 n⟩, ?_⟩
    intro t ht1 htk ⟨_, N, hN⟩
    have hstep := hN N (Nat.le_refl N)
    have hpowt := seq5_coprime_cancel hcop hstep
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hpowt
    exact hord_min t ht1 htk hpowt

/-- Part (a), eventual periodicity and 1-based indexing:
    all three periodicity readings are equivalent to `inA019335 k` for k ≥ 2. -/
theorem detlefs_A019335_part_a_robust (k : Nat) (hk : k ≥ 2) :
    (HasEventualMinPeriod (seq5 k) (k - 1) ↔ inA019335 k) ∧
    (HasMinPeriod (seq5OneBased k) (k - 1) ↔ inA019335 k) := by
  refine ⟨eventual_minPeriod_iff_inA019335 k hk, ?_⟩
  constructor
  · intro ⟨⟨h1, hper⟩, hmin⟩
    apply (eventual_minPeriod_iff_inA019335 k hk).mp
    refine ⟨⟨h1, 1, ?_⟩, ?_⟩
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := hper m
      unfold seq5OneBased at this
      have heq : m + (k - 1) + 1 = m + 1 + (k - 1) := by omega
      rw [← heq]
      exact this
    · intro t ht1 htk ⟨_, N, hN⟩
      by_cases h5 : 5 ∣ k
      · rcases factor_out_five k (by omega) h5 with ⟨e, m, he, hm, hm5, hkm⟩
        by_cases he2 : e ≥ 2
        · have h0 := hper 0
          unfold seq5OneBased seq5 at h0
          have h5e_ge : 5 ^ e ≥ 25 := by
            obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
            have hpos : 5 ^ e' ≥ 1 := Nat.one_le_pow e' 5 (by decide)
            rw [Nat.pow_succ, Nat.pow_succ]; omega
          have h25k : 25 ∣ k := by
            obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
            refine ⟨5 ^ e' * m, ?_⟩
            rw [hkm, Nat.pow_succ, Nat.pow_succ]
            have h55 : 5 ^ e' * 5 * 5 = 25 * 5 ^ e' := by omega
            rw [h55, Nat.mul_assoc]
          have h25pow : 25 ∣ 5 ^ (0 + (k - 1) + 1) := by
            have hkge : 0 + (k - 1) + 1 = k := by omega
            rw [hkge]
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
            refine ⟨5 ^ k', ?_⟩
            rw [Nat.pow_succ, Nat.pow_succ]
            omega
          have h25mod : 25 ∣ (5 ^ (0 + (k - 1) + 1)) % k := by
            have hdiv := Nat.div_add_mod (5 ^ (0 + (k - 1) + 1)) k
            rcases h25pow with ⟨a, ha⟩
            rcases h25k with ⟨b, hb⟩
            refine ⟨a - b * (5 ^ (0 + (k - 1) + 1) / k), ?_⟩
            have hmul : 25 * (b * (5 ^ (0 + (k - 1) + 1) / k)) = k * (5 ^ (0 + (k - 1) + 1) / k) := by
              rw [hb, Nat.mul_assoc]
            rw [Nat.mul_sub_left_distrib]
            omega
          have h5lt : 5 < k := by rw [hkm]; have : 5 ^ e * m ≥ 25 * 1 := Nat.mul_le_mul h5e_ge hm; omega
          rw [h0, Nat.pow_one, Nat.mod_eq_of_lt h5lt] at h25mod
          rcases h25mod with ⟨c, hc⟩; omega
        · have he1 : e = 1 := by omega
          subst he1
          rw [Nat.pow_one] at hkm
          by_cases hm1 : m = 1
          · subst hm1
            have hk5 : k = 5 := by omega
            subst hk5
            apply hmin 1 (by omega) (by omega)
            refine ⟨by omega, ?_⟩
            intro n
            unfold seq5OneBased seq5
            have h5n1 : 5 ∣ 5 ^ (n + 1) := ⟨5 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
            have h5n2 : 5 ∣ 5 ^ (n + 1 + 1) := ⟨5 ^ (n + 1), by rw [Nat.pow_succ, Nat.mul_comm]⟩
            rw [Nat.mod_eq_zero_of_dvd h5n1, Nat.mod_eq_zero_of_dvd h5n2]
          · let L := (List.range m).map (fun j => 5 * j)
            have hLlen : L.length = m := by rw [List.length_map, List.length_range]
            have hf : ∀ r, r ≤ L.length → seq5OneBased k r ∈ L := by
              intro r _
              unfold seq5OneBased seq5
              rw [Nat.pow_succ, Nat.mul_comm (5 ^ r) 5, hkm, Nat.mul_mod_mul_left]
              rw [List.mem_map]
              exact ⟨5 ^ r % m, List.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
            rcases pigeonhole_list L (seq5OneBased k) hf with ⟨i, j, hij, hj, hseq⟩
            have hcopm : Nat.gcd m 5 = 1 :=
              gcd_five_eq_one_of_not_dvd (fun hd => hm5 (Nat.mod_eq_zero_of_dvd hd))
            apply hmin (j - i) (by omega) (by omega)
            refine ⟨by omega, ?_⟩
            intro n
            unfold seq5OneBased seq5 at hseq ⊢
            rw [Nat.pow_succ, Nat.mul_comm (5 ^ i) 5, hkm, Nat.mul_mod_mul_left] at hseq
            rw [Nat.pow_succ, Nat.mul_comm (5 ^ j) 5, Nat.mul_mod_mul_left] at hseq
            have hcancel : (5 ^ i) % m = (5 ^ j) % m := Nat.eq_of_mul_eq_mul_left (by decide) hseq
            have hadd : i + (j - i) = j := by omega
            rw [← hadd] at hcancel
            have hpowd := seq5_coprime_cancel hcopm hcancel.symm
            rw [Nat.pow_succ, Nat.mul_comm (5 ^ (n + (j - i))) 5, hkm, Nat.mul_mod_mul_left]
            rw [Nat.pow_succ, Nat.mul_comm (5 ^ n) 5, Nat.mul_mod_mul_left]
            congr 1
            rw [Nat.pow_add, Nat.mul_mod, hpowd, ← Nat.mul_mod, Nat.mul_one]
      · have hcop : Nat.gcd k 5 = 1 := gcd_five_eq_one_of_not_dvd h5
        have hpowt := seq5_coprime_cancel hcop (hN N (Nat.le_refl N))
        apply hmin t ht1 htk
        refine ⟨ht1, ?_⟩
        intro n
        unfold seq5OneBased seq5
        have heq : n + t + 1 = (n + 1) + t := by omega
        rw [heq, Nat.pow_add, Nat.mul_mod, hpowt, ← Nat.mul_mod, Nat.mul_one]
  · intro hA
    have ⟨hper, _⟩ := (detlefs_A019335_part_a k hk).mpr hA
    rcases hA with ⟨hprime, hord1, hord_eq, hord_min⟩
    have hcop : Nat.gcd k 5 = 1 := by
      have hd : Nat.gcd k 5 ∣ k := Nat.gcd_dvd_left k 5
      rcases hprime.2 _ hd with h1 | hkeq
      · exact h1
      · exfalso
        have h5k : k ∣ 5 := by rw [← hkeq]; exact Nat.gcd_dvd_right k 5
        have hle : k ≤ 5 := Nat.le_of_dvd (by decide) h5k
        have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rcases h5k with ⟨c, hc⟩; omega
        · rcases h5k with ⟨c, hc⟩; omega
        · rcases h5k with ⟨c, hc⟩; omega
        · simp at hord_eq
    refine ⟨⟨hper.1, fun n => by
      unfold seq5OneBased
      have heq : n + (k - 1) + 1 = (n + 1) + (k - 1) := by omega
      rw [heq]; exact hper.2 (n + 1)⟩, ?_⟩
    intro t ht1 htk ⟨_, hpert⟩
    have h0 := hpert 0
    unfold seq5OneBased at h0
    have heq : 0 + t + 1 = 1 + t := by omega
    rw [heq] at h0
    have hpowt := seq5_coprime_cancel hcop h0
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hpowt
    exact hord_min t ht1 htk hpowt

/-! ### Part (b): Gauss's Lemma for a = 5 ⇒ p ≡ 2 or 3 (mod 5) -/

/-- Product ∏_{j=1}^m f(j) on Nat. -/
private def prodRange (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => prodRange f m * f (m + 1)

/-- Product of a list of natural numbers. -/
private def listProd : List Nat → Nat
  | [] => 1
  | a :: t => a * listProd t

private theorem listProd_append (l₁ l₂ : List Nat) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a t ih => simp [listProd, ih, Nat.mul_assoc]

private theorem listProd_erase {x : Nat} :
    ∀ l : List Nat, x ∈ l → listProd l = x * listProd (l.erase x) := by
  intro l hx
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    by_cases hxa : a == x
    · have heq : a = x := beq_iff_eq.mp hxa
      subst heq
      simp [List.erase, listProd]
    · have hne : x ≠ a := fun h => hxa (beq_iff_eq.mpr h.symm)
      rcases hx with rfl | ht
      · exact absurd rfl hne
      · simp only [List.erase, hxa, listProd]
        rw [ih ht, ← Nat.mul_assoc, Nat.mul_comm a x, Nat.mul_assoc]

private theorem mem_erase_of_ne {x y : Nat} {l : List Nat} (hx : x ∈ l) (hne : x ≠ y) :
    x ∈ l.erase y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    by_cases hay : a == y
    · have heq : a = y := beq_iff_eq.mp hay
      subst heq
      rcases hx with rfl | ht
      · exact absurd rfl hne
      · simp [List.erase, ht]
    · simp only [List.erase, hay, List.mem_cons]
      rcases hx with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (ih ht)

private theorem length_erase_of_mem {x : Nat} {l : List Nat} (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    by_cases hax : a == x
    · simp [List.erase, hax]
    · have hne : x ≠ a := fun h => hax (beq_iff_eq.mpr h.symm)
      rcases hx with rfl | ht
      · exact absurd rfl hne
      · simp only [List.erase, hax, List.length_cons]
        have := ih ht
        omega

/-- If `f` maps `1..n` injectively into a list `l` of length `n`, then `∏_{j=1}^n f(j) = listProd l`. -/
private theorem prodRange_eq_listProd_of_inj :
    ∀ (n : Nat) (l : List Nat) (f : Nat → Nat),
      l.length = n →
      (∀ j, 1 ≤ j → j ≤ n → f j ∈ l) →
      (∀ i j, 1 ≤ i → i < j → j ≤ n → f i ≠ f j) →
      prodRange f n = listProd l := by
  intro n
  induction n with
  | zero =>
    intro l f hlen _ _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro l f hlen hmem hinj
    have hmem_last : f (n + 1) ∈ l := hmem (n + 1) (by omega) (by omega)
    have hlen' : (l.erase (f (n + 1))).length = n := by
      have := length_erase_of_mem hmem_last
      omega
    have hmem' : ∀ j, 1 ≤ j → j ≤ n → f j ∈ l.erase (f (n + 1)) := by
      intro j hj1 hjn
      exact mem_erase_of_ne (hmem j hj1 (by omega)) (hinj j (n + 1) hj1 (by omega) (by omega))
    have hinj' : ∀ i j, 1 ≤ i → i < j → j ≤ n → f i ≠ f j :=
      fun i j hi hij hj => hinj i j hi hij (by omega)
    have ih' := ih (l.erase (f (n + 1))) f hlen' hmem' hinj'
    change prodRange f n * f (n + 1) = listProd l
    rw [ih', listProd_erase l hmem_last, Nat.mul_comm]

private theorem listProd_range_one (n : Nat) :
    listProd ((List.range n).map (· + 1)) = prodRange (fun j => j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change listProd ((List.range (n + 1)).map (· + 1)) = prodRange (fun j => j) n * (n + 1)
    rw [List.range_succ, List.map_append, listProd_append, ih]
    simp [listProd]

/-- Count of j ∈ {1, ..., m} such that (5 * j) % p > p / 2. -/
private def gaussMu (p : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => gaussMu p m + if (5 * (m + 1)) % p > p / 2 then 1 else 0

/-- Gauss's signed residue magnitude r_j ∈ {1, ..., (p - 1) / 2}. -/
private def gaussAbs (p j : Nat) : Nat :=
  let r := (5 * j) % p
  if r > p / 2 then p - r else r

private theorem mod_eq_of_add_mod_eq_zero {p a b c : Nat}
    (ha : a < p) (hb : b < p) (hc : c < p)
    (h1 : (a + c) % p = 0) (h2 : (c + b) % p = 0) : a = b := by
  have h1' : a + c = 0 ∨ a + c = p := by
    have hdvd : p ∣ a + c := Nat.dvd_of_mod_eq_zero h1
    rcases hdvd with ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl (by omega)
    | succ k =>
      cases k with
      | zero => exact Or.inr (by omega)
      | succ k =>
        have : p * (k + 1 + 1) ≥ 2 * p := by
          rw [show k + 1 + 1 = k + 2 by omega, Nat.mul_add, Nat.mul_comm p 2]; omega
        omega
  have h2' : c + b = 0 ∨ c + b = p := by
    have hdvd : p ∣ c + b := Nat.dvd_of_mod_eq_zero h2
    rcases hdvd with ⟨k, hk⟩
    cases k with
    | zero => exact Or.inl (by omega)
    | succ k =>
      cases k with
      | zero => exact Or.inr (by omega)
      | succ k =>
        have : p * (k + 1 + 1) ≥ 2 * p := by
          rw [show k + 1 + 1 = k + 2 by omega, Nat.mul_add, Nat.mul_comm p 2]; omega
        omega
  rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> omega

/-- Product congruence over j = 1..m:
    if gaussMu p m is even then (5^m * m!) ≡ ∏ gaussAbs (mod p),
    else (5^m * m!) + ∏ gaussAbs ≡ 0 (mod p). -/
private theorem gauss_prod_congr (p : Nat) (hp : IsPrime p) (m : Nat) :
    let lhs := (5 ^ m * prodRange (fun j => j) m) % p
    let rhs := (prodRange (gaussAbs p) m) % p
    if gaussMu p m % 2 = 0 then lhs = rhs else (lhs + rhs) % p = 0 := by
  induction m with
  | zero =>
    simp [prodRange, gaussMu]
  | succ m ih =>
    dsimp only at ih ⊢
    have hstep_lhs : (5 ^ (m + 1) * prodRange (fun j => j) (m + 1)) % p =
        ((5 ^ m * prodRange (fun j => j) m) % p * ((5 * (m + 1)) % p)) % p := by
      have heq : 5 ^ (m + 1) * prodRange (fun j => j) (m + 1) =
                 (5 ^ m * prodRange (fun j => j) m) * (5 * (m + 1)) := by
        change 5 ^ (m + 1) * (prodRange (fun j => j) m * (m + 1)) = _
        rw [Nat.pow_succ]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [heq, Nat.mul_mod]
    have hstep_rhs : (prodRange (gaussAbs p) (m + 1)) % p =
        ((prodRange (gaussAbs p) m) % p * (gaussAbs p (m + 1) % p)) % p := by
      change (prodRange (gaussAbs p) m * gaussAbs p (m + 1)) % p = _
      rw [Nat.mul_mod]
    change if (gaussMu p m + if (5 * (m + 1)) % p > p / 2 then 1 else 0) % 2 = 0 then _ else _
    by_cases hbig : (5 * (m + 1)) % p > p / 2
    · have hga : gaussAbs p (m + 1) = p - (5 * (m + 1)) % p := by
        unfold gaussAbs; simp [hbig]
      have hlt : (5 * (m + 1)) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
      have hga_mod : gaussAbs p (m + 1) % p = p - (5 * (m + 1)) % p := by
        rw [hga]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hbig, ↓reduceIte]
      by_cases hev : gaussMu p m % 2 = 0
      · have hodd : (gaussMu p m + 1) % 2 ≠ 0 := by omega
        simp only [hev, ↓reduceIte] at ih
        simp only [hodd, ↓reduceIte]
        rw [hstep_lhs, hstep_rhs, ih, hga_mod]
        rw [← Nat.add_mod, ← Nat.mul_add]
        rw [show (5 * (m + 1)) % p + (p - (5 * (m + 1)) % p) = p by omega]
        rw [Nat.mul_mod_left]
      · have hev2 : (gaussMu p m + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at ih
        simp only [hev2, ↓reduceIte]
        rw [hstep_lhs, hstep_rhs, hga_mod]
        have hsum : ((5 ^ m * prodRange (fun j => j) m) % p * ((5 * (m + 1)) % p) +
                     prodRange (gaussAbs p) m % p * ((5 * (m + 1)) % p)) % p = 0 := by
          rw [← Nat.add_mul, Nat.mul_mod, ih, Nat.zero_mul, Nat.zero_mod]
        have hsum2 : (prodRange (gaussAbs p) m % p * ((5 * (m + 1)) % p) +
                      prodRange (gaussAbs p) m % p * (p - (5 * (m + 1)) % p)) % p = 0 := by
          rw [← Nat.mul_add, show (5 * (m + 1)) % p + (p - (5 * (m + 1)) % p) = p by omega,
              Nat.mul_mod_left]
        rw [Nat.add_mod] at hsum hsum2
        exact mod_eq_of_add_mod_eq_zero
          (Nat.mod_lt _ (by have := hp.1; omega))
          (Nat.mod_lt _ (by have := hp.1; omega))
          (Nat.mod_lt _ (by have := hp.1; omega))
          hsum hsum2
    · have hga : gaussAbs p (m + 1) = (5 * (m + 1)) % p := by
        unfold gaussAbs; simp [hbig]
      have hga_mod : gaussAbs p (m + 1) % p = (5 * (m + 1)) % p := by
        rw [hga, Nat.mod_mod]
      simp only [hbig, ↓reduceIte, Nat.add_zero]
      by_cases hev : gaussMu p m % 2 = 0
      · simp only [hev, ↓reduceIte] at ih ⊢
        rw [hstep_lhs, hstep_rhs, ih, hga_mod]
      · simp only [hev, ↓reduceIte] at ih ⊢
        rw [hstep_lhs, hstep_rhs, hga_mod]
        rw [← Nat.add_mod, ← Nat.add_mul, Nat.mul_mod, ih, Nat.zero_mul, Nat.zero_mod]

/-- For an odd prime p ≠ 5, `gaussAbs p` maps {1, ..., (p - 1)/2} injectively into {1, ..., (p - 1)/2}. -/
private theorem gaussAbs_prod_eq_fact (p : Nat) (hp : IsPrime p) (hodd : p % 2 = 1) (hp5 : p ≠ 5) :
    prodRange (gaussAbs p) ((p - 1) / 2) = prodRange (fun j => j) ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by omega
  have hp2 : p / 2 = h := by omega
  rw [← listProd_range_one h]
  apply prodRange_eq_listProd_of_inj h ((List.range h).map (· + 1)) (gaussAbs p)
  · rw [List.length_map, List.length_range]
  · intro j hj1 hjh
    rw [List.mem_map]
    have hndvd : ¬ p ∣ 5 * j := by
      intro hdvd
      rcases prime_dvd_mul hp hdvd with h5 | hj
      · have hle : p ≤ 5 := Nat.le_of_dvd (by decide) h5
        have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by have := hp.1; omega
        rcases this with rfl | rfl | rfl | rfl
        · omega
        · rcases h5 with ⟨c, hc⟩; omega
        · omega
        · exact hp5 rfl
      · have hle : p ≤ j := Nat.le_of_dvd (by omega) hj
        omega
    have hmod_pos : (5 * j) % p ≥ 1 := by
      have hne : (5 * j) % p ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hmod_lt : (5 * j) % p < p := Nat.mod_lt _ (by omega)
    unfold gaussAbs
    by_cases hbig : (5 * j) % p > p / 2
    · simp only [hbig, ↓reduceIte]
      exact ⟨p - (5 * j) % p - 1, List.mem_range.mpr (by omega), by omega⟩
    · simp only [hbig, ↓reduceIte]
      exact ⟨(5 * j) % p - 1, List.mem_range.mpr (by omega), by omega⟩
  · intro i j hi1 hij hjh heq
    unfold gaussAbs at heq
    have hlt_i : (5 * i) % p < p := Nat.mod_lt _ (by omega)
    have hlt_j : (5 * j) % p < p := Nat.mod_lt _ (by omega)
    have h5ne : ¬ p ∣ 5 := by
      intro h5
      have hle : p ≤ 5 := Nat.le_of_dvd (by decide) h5
      have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by have := hp.1; omega
      rcases this with rfl | rfl | rfl | rfl
      · omega
      · rcases h5 with ⟨c, hc⟩; omega
      · omega
      · exact hp5 rfl
    by_cases hbi : (5 * i) % p > p / 2 <;> by_cases hbj : (5 * j) % p > p / 2
    · simp only [hbi, hbj, ↓reduceIte] at heq
      have hmod_eq : (5 * i) % p = (5 * j) % p := by omega
      have hdvd : p ∣ 5 * (j - i) := by
        rw [Nat.mul_sub_left_distrib]
        exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left 5 (by omega)) hmod_eq
      rcases prime_dvd_mul hp hdvd with h5 | hji
      · exact h5ne h5
      · have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hji; omega
    · simp only [hbi, hbj, ↓reduceIte] at heq
      have hsum : (5 * i) % p + (5 * j) % p = p := by omega
      have hdvd : p ∣ 5 * (i + j) := by
        rw [Nat.mul_add]
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hsum, Nat.mod_self]
      rcases prime_dvd_mul hp hdvd with h5 | hij_dvd
      · exact h5ne h5
      · have hle : p ≤ i + j := Nat.le_of_dvd (by omega) hij_dvd; omega
    · simp only [hbi, hbj, ↓reduceIte] at heq
      have hsum : (5 * i) % p + (5 * j) % p = p := by omega
      have hdvd : p ∣ 5 * (i + j) := by
        rw [Nat.mul_add]
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, hsum, Nat.mod_self]
      rcases prime_dvd_mul hp hdvd with h5 | hij_dvd
      · exact h5ne h5
      · have hle : p ≤ i + j := Nat.le_of_dvd (by omega) hij_dvd; omega
    · simp only [hbi, hbj, ↓reduceIte] at heq
      have hdvd : p ∣ 5 * (j - i) := by
        rw [Nat.mul_sub_left_distrib]
        exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left 5 (by omega)) heq
      rcases prime_dvd_mul hp hdvd with h5 | hji
      · exact h5ne h5
      · have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hji; omega

private theorem coprime_fact_of_prime (p : Nat) (hp : IsPrime p) (m : Nat) (hm : m < p) :
    Nat.gcd p (prodRange (fun j => j) m) = 1 := by
  induction m with
  | zero => simp [prodRange, Nat.gcd_one_right]
  | succ m ih =>
    unfold prodRange
    apply coprime_mul_right (ih (by omega))
    have hd : Nat.gcd p (m + 1) ∣ p := Nat.gcd_dvd_left _ _
    rcases hp.2 _ hd with h1 | hpeq
    · exact h1
    · exfalso
      have hle : p ≤ m + 1 := by rw [← hpeq]; exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
      omega

/-- Explicit count of `gaussMu (10q + 1) (5q) = 2q`. -/
private theorem gaussMu_even_of_mod10_one (q : Nat) :
    gaussMu (10 * q + 1) (5 * q) = 2 * q := by
  have hp2 : (10 * q + 1) / 2 = 5 * q := by omega
  have h1 : ∀ m, m ≤ q → gaussMu (10 * q + 1) m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      change gaussMu (10 * q + 1) m + (if (5 * (m + 1)) % (10 * q + 1) > (10 * q + 1) / 2 then 1 else 0) = 0
      rw [ih (by omega), hp2, Nat.mod_eq_of_lt (by omega)]
      simp [show ¬ (5 * (m + 1) > 5 * q) by omega]
  have h2 : ∀ m, q ≤ m → m ≤ 2 * q → gaussMu (10 * q + 1) m = m - q := by
    intro m hlo hhi
    obtain ⟨t, rfl⟩ : ∃ t, m = q + t := ⟨m - q, by omega⟩
    clear hlo
    induction t with
    | zero => simpa using h1 q (Nat.le_refl q)
    | succ t ih =>
      change gaussMu (10 * q + 1) (q + t) +
        (if (5 * (q + t + 1)) % (10 * q + 1) > (10 * q + 1) / 2 then 1 else 0) = q + (t + 1) - q
      rw [ih (by omega), hp2, Nat.mod_eq_of_lt (by omega)]
      simp only [show 5 * (q + t + 1) > 5 * q by omega, ↓reduceIte]
      omega
  have h3 : ∀ m, 2 * q ≤ m → m ≤ 3 * q → gaussMu (10 * q + 1) m = q := by
    intro m hlo hhi
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * q + t := ⟨m - 2 * q, by omega⟩
    clear hlo
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have := h2 (2 * q) (by omega) (by omega)
      omega
    | succ t ih =>
      change gaussMu (10 * q + 1) (2 * q + t) +
        (if (5 * (2 * q + t + 1)) % (10 * q + 1) > (10 * q + 1) / 2 then 1 else 0) = q
      rw [ih (by omega), hp2]
      have hmod : (5 * (2 * q + t + 1)) % (10 * q + 1) = 5 * (2 * q + t + 1) - (10 * q + 1) := by
        have hsub : 5 * (2 * q + t + 1) = (5 * (2 * q + t + 1) - (10 * q + 1)) + (10 * q + 1) * 1 := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp [show ¬ (5 * (2 * q + t + 1) - (10 * q + 1) > 5 * q) by omega]
  have h4 : ∀ m, 3 * q ≤ m → m ≤ 4 * q → gaussMu (10 * q + 1) m = q + (m - 3 * q) := by
    intro m hlo hhi
    obtain ⟨t, rfl⟩ : ∃ t, m = 3 * q + t := ⟨m - 3 * q, by omega⟩
    clear hlo
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have := h3 (3 * q) (by omega) (by omega)
      omega
    | succ t ih =>
      change gaussMu (10 * q + 1) (3 * q + t) +
        (if (5 * (3 * q + t + 1)) % (10 * q + 1) > (10 * q + 1) / 2 then 1 else 0) = q + (3 * q + (t + 1) - 3 * q)
      rw [ih (by omega), hp2]
      have hmod : (5 * (3 * q + t + 1)) % (10 * q + 1) = 5 * (3 * q + t + 1) - (10 * q + 1) := by
        have hsub : 5 * (3 * q + t + 1) = (5 * (3 * q + t + 1) - (10 * q + 1)) + (10 * q + 1) * 1 := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp only [show 5 * (3 * q + t + 1) - (10 * q + 1) > 5 * q by omega, ↓reduceIte]
      omega
  have h5 : ∀ m, 4 * q ≤ m → m ≤ 5 * q → gaussMu (10 * q + 1) m = 2 * q := by
    intro m hlo hhi
    obtain ⟨t, rfl⟩ : ∃ t, m = 4 * q + t := ⟨m - 4 * q, by omega⟩
    clear hlo
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have := h4 (4 * q) (by omega) (by omega)
      omega
    | succ t ih =>
      change gaussMu (10 * q + 1) (4 * q + t) +
        (if (5 * (4 * q + t + 1)) % (10 * q + 1) > (10 * q + 1) / 2 then 1 else 0) = 2 * q
      rw [ih (by omega), hp2]
      have hmod : (5 * (4 * q + t + 1)) % (10 * q + 1) = 5 * (4 * q + t + 1) - 2 * (10 * q + 1) := by
        have hsub : 5 * (4 * q + t + 1) = (5 * (4 * q + t + 1) - 2 * (10 * q + 1)) + (10 * q + 1) * 2 := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp [show ¬ (5 * (4 * q + t + 1) - 2 * (10 * q + 1) > 5 * q) by omega]
  exact h5 (5 * q) (by omega) (Nat.le_refl _)

/-- Explicit count of `gaussMu (10q + 9) (5q + 4) = 2q + 2`. -/
private theorem gaussMu_even_of_mod10_nine (q : Nat) :
    gaussMu (10 * q + 9) (5 * q + 4) = 2 * q + 2 := by
  have hp2 : (10 * q + 9) / 2 = 5 * q + 4 := by omega
  have h1 : ∀ m, m ≤ q → gaussMu (10 * q + 9) m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      change gaussMu (10 * q + 9) m + (if (5 * (m + 1)) % (10 * q + 9) > (10 * q + 9) / 2 then 1 else 0) = 0
      rw [ih (by omega), hp2, Nat.mod_eq_of_lt (by omega)]
      simp [show ¬ (5 * (m + 1) > 5 * q + 4) by omega]
  have h2 : ∀ m, q ≤ m → m ≤ 2 * q + 1 → gaussMu (10 * q + 9) m = m - q := by
    intro m hlo hhi
    obtain ⟨t, rfl⟩ : ∃ t, m = q + t := ⟨m - q, by omega⟩
    clear hlo
    induction t with
    | zero => simpa using h1 q (Nat.le_refl q)
    | succ t ih =>
      change gaussMu (10 * q + 9) (q + t) +
        (if (5 * (q + t + 1)) % (10 * q + 9) > (10 * q + 9) / 2 then 1 else 0) = q + (t + 1) - q
      rw [ih (by omega), hp2, Nat.mod_eq_of_lt (by omega)]
      simp only [show 5 * (q + t + 1) > 5 * q + 4 by omega, ↓reduceIte]
      omega
  have h3 : ∀ m, 2 * q + 1 ≤ m → m ≤ 3 * q + 2 → gaussMu (10 * q + 9) m = q + 1 := by
    intro m hlo hhi
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * q + 1 + t := ⟨m - (2 * q + 1), by omega⟩
    clear hlo
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have := h2 (2 * q + 1) (by omega) (by omega)
      omega
    | succ t ih =>
      change gaussMu (10 * q + 9) (2 * q + 1 + t) +
        (if (5 * (2 * q + 1 + t + 1)) % (10 * q + 9) > (10 * q + 9) / 2 then 1 else 0) = q + 1
      rw [ih (by omega), hp2]
      have hmod : (5 * (2 * q + 1 + t + 1)) % (10 * q + 9) = 5 * (2 * q + 1 + t + 1) - (10 * q + 9) := by
        have hsub : 5 * (2 * q + 1 + t + 1) = (5 * (2 * q + 1 + t + 1) - (10 * q + 9)) + (10 * q + 9) * 1 := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp [show ¬ (5 * (2 * q + 1 + t + 1) - (10 * q + 9) > 5 * q + 4) by omega]
  have h4 : ∀ m, 3 * q + 2 ≤ m → m ≤ 4 * q + 3 → gaussMu (10 * q + 9) m = q + 1 + (m - (3 * q + 2)) := by
    intro m hlo hhi
    obtain ⟨t, rfl⟩ : ∃ t, m = 3 * q + 2 + t := ⟨m - (3 * q + 2), by omega⟩
    clear hlo
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have := h3 (3 * q + 2) (by omega) (by omega)
      omega
    | succ t ih =>
      change gaussMu (10 * q + 9) (3 * q + 2 + t) +
        (if (5 * (3 * q + 2 + t + 1)) % (10 * q + 9) > (10 * q + 9) / 2 then 1 else 0) =
        q + 1 + (3 * q + 2 + (t + 1) - (3 * q + 2))
      rw [ih (by omega), hp2]
      have hmod : (5 * (3 * q + 2 + t + 1)) % (10 * q + 9) = 5 * (3 * q + 2 + t + 1) - (10 * q + 9) := by
        have hsub : 5 * (3 * q + 2 + t + 1) = (5 * (3 * q + 2 + t + 1) - (10 * q + 9)) + (10 * q + 9) * 1 := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp only [show 5 * (3 * q + 2 + t + 1) - (10 * q + 9) > 5 * q + 4 by omega, ↓reduceIte]
      omega
  have h5 : ∀ m, 4 * q + 3 ≤ m → m ≤ 5 * q + 4 → gaussMu (10 * q + 9) m = 2 * q + 2 := by
    intro m hlo hhi
    obtain ⟨t, rfl⟩ : ∃ t, m = 4 * q + 3 + t := ⟨m - (4 * q + 3), by omega⟩
    clear hlo
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have := h4 (4 * q + 3) (by omega) (by omega)
      omega
    | succ t ih =>
      change gaussMu (10 * q + 9) (4 * q + 3 + t) +
        (if (5 * (4 * q + 3 + t + 1)) % (10 * q + 9) > (10 * q + 9) / 2 then 1 else 0) = 2 * q + 2
      rw [ih (by omega), hp2]
      have hmod : (5 * (4 * q + 3 + t + 1)) % (10 * q + 9) = 5 * (4 * q + 3 + t + 1) - 2 * (10 * q + 9) := by
        have hsub : 5 * (4 * q + 3 + t + 1) = (5 * (4 * q + 3 + t + 1) - 2 * (10 * q + 9)) + (10 * q + 9) * 2 := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp [show ¬ (5 * (4 * q + 3 + t + 1) - 2 * (10 * q + 9) > 5 * q + 4) by omega]
  exact h5 (5 * q + 4) (by omega) (Nat.le_refl _)

/-- Euler-criterion consequence of Gauss's Lemma:
    for any prime p ≡ 1 or 4 (mod 5), 5^((p - 1)/2) ≡ 1 (mod p). -/
theorem pow5_half_eq_one_of_mod5_one_or_four (p : Nat) (hp : IsPrime p)
    (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    (5 ^ ((p - 1) / 2)) % p = 1 := by
  have hodd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · have hp2 : p = 2 := by
        rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h2) with h1 | h2eq
        · omega
        · exact h2eq.symm
      subst hp2; omega
    · omega
  have hp5 : p ≠ 5 := by intro h; subst h; omega
  have hmu_even : gaussMu p ((p - 1) / 2) % 2 = 0 := by
    have hmod10 : p % 10 = 1 ∨ p % 10 = 9 := by omega
    rcases hmod10 with h1 | h9
    · obtain ⟨q, rfl⟩ : ∃ q, p = 10 * q + 1 := ⟨p / 10, by omega⟩
      have hh : (10 * q + 1 - 1) / 2 = 5 * q := by omega
      rw [hh, gaussMu_even_of_mod10_one q]
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, p = 10 * q + 9 := ⟨p / 10, by omega⟩
      have hh : (10 * q + 9 - 1) / 2 = 5 * q + 4 := by omega
      rw [hh, gaussMu_even_of_mod10_nine q]
      omega
  have hcong := gauss_prod_congr p hp ((p - 1) / 2)
  simp only [hmu_even, ↓reduceIte] at hcong
  rw [gaussAbs_prod_eq_fact p hp hodd hp5] at hcong
  have hfact_cop : Nat.gcd p (prodRange (fun j => j) ((p - 1) / 2)) = 1 :=
    coprime_fact_of_prime p hp ((p - 1) / 2) (by have := hp.1; omega)
  have hmul_eq : (prodRange (fun j => j) ((p - 1) / 2) * 5 ^ ((p - 1) / 2)) % p =
                 (prodRange (fun j => j) ((p - 1) / 2) * 1) % p := by
    rw [Nat.mul_comm, Nat.mul_one]
    exact hcong
  have hres := mod_eq_of_mul_mod_eq hfact_cop hmul_eq
  rw [Nat.mod_eq_of_lt (by have := hp.1; omega : 1 < p)] at hres
  exact hres

/-- Part (b): Every prime p with primitive root 5 satisfies p ≡ 2 or 3 (mod 5). -/
theorem detlefs_A019335_part_b (p : Nat) (hA : inA019335 p) :
    p % 5 = 2 ∨ p % 5 = 3 := by
  rcases hA with ⟨hp, _, hord_eq, hord_min⟩
  have hp5_ne0 : p % 5 ≠ 0 := by
    intro h0
    have hp5 : p = 5 := by
      rcases hp.2 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5eq
      · omega
      · exact h5eq.symm
    subst hp5
    simp at hord_eq
  have hp5_ne14 : ¬ (p % 5 = 1 ∨ p % 5 = 4) := by
    intro h14
    have hpow := pow5_half_eq_one_of_mod5_one_or_four p hp h14
    have hp_ge : p ≥ 11 := by
      have := hp.1
      have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p ≥ 11 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
      · omega
      · omega
      · exfalso; rcases hp.2 2 ⟨2, rfl⟩ with h | h <;> omega
      · omega
      · omega
      · omega
      · omega
      · exfalso; rcases hp.2 3 ⟨3, rfl⟩ with h | h <;> omega
      · omega
      · exact hge
    exact hord_min ((p - 1) / 2) (by omega) (by omega) hpow
  omega

/-- Non-sufficiency examples noted in the README: p = 13 (ord = 4) and p = 67 (ord = 22). -/
theorem non_sufficiency_examples :
    13 % 5 = 3 ∧ HasOrder 13 5 4 ∧ 67 % 5 = 2 ∧ HasOrder 67 5 22 := by
  refine ⟨by decide, ⟨by decide, by decide, ?_⟩, by decide, ⟨by decide, by decide, ?_⟩⟩
  · intro t ht1 ht4
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro t ht1 ht22
    have hfin : ∀ r : Fin 22, 1 ≤ r.val → (5 ^ r.val) % 67 ≠ 1 := by decide
    exact hfin ⟨t, ht22⟩ ht1

#print axioms detlefs_A019335_part_a
#print axioms detlefs_A019335_part_a_robust
#print axioms detlefs_A019335_part_b
#print axioms pow5_half_eq_one_of_mod5_one_or_four
#print axioms non_sufficiency_examples
