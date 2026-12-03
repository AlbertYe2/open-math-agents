import OMAReductions.R_oeis_a069056_R3

-- Credit: @AlbertYe2

/-! Forced prime factors for the even-exponent case of A069056. -/

namespace OMA.PrimeClosure

private theorem three_pow_mod_eight (m : ℕ) :
    3 ^ m % 8 = 1 ∨ 3 ^ m % 8 = 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- From exponent three onwards, the successor of a power of three is never a power of two. -/
theorem three_pow_add_one_ne_two_pow {m s : ℕ} (hm : 3 ≤ m) : 3 ^ m + 1 ≠ 2 ^ s := by
  intro heq
  have hlarge : 27 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide : 0 < 3) hm
  have hs : 3 ≤ s := by
    by_contra! hs
    have hsmall : 2 ^ s ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ 2)
    omega
  have hd : 8 ∣ 2 ^ s := Nat.pow_dvd_pow 2 hs
  have hmod := Nat.mod_eq_zero_of_dvd (heq ▸ hd : 8 ∣ 3 ^ m + 1)
  rcases three_pow_mod_eight m with h | h <;> omega

end OMA.PrimeClosure

namespace OMA.R_oeis_a069056_R3_H1_R1

private theorem find_prime_ne_two {n : ℕ} (hn : n ≠ 0)
    (hpow : ∀ s : ℕ, n ≠ 2 ^ s) : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r ≠ 2 := by
  by_contra! h
  exact hpow _ (Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) hn (fun {r} => h r))

private theorem four_power_chain {c : ℕ} {P : Finset ℕ} (hc : 4 ∣ c) (h2 : 2 ∈ P)
    (closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P) :
    ({2, 3, 5, 7, 11, 13, 17, 29, 37, 41, 53, 67, 113, 197, 211, 281, 401, 421, 1277, 3881} :
      Finset ℕ) ⊆ P := by
  have next {p r : ℕ} (hpP : p ∈ P) (hr : r.Prime) (h : r ∣ p ^ 4 - 1) :
      r ∈ P := closed p hpP r hr (h.trans (Nat.pow_sub_one_dvd_pow_sub_one p hc))
  have h3 : 3 ∈ P := next h2 (by norm_num) (by norm_num)
  have h5 : 5 ∈ P := next h2 (by norm_num) (by norm_num)
  have h13 : 13 ∈ P := next h5 (by norm_num) (by norm_num)
  have h7 : 7 ∈ P := next h13 (by norm_num) (by norm_num)
  have h17 : 17 ∈ P := next h13 (by norm_num) (by norm_num)
  have h29 : 29 ∈ P := next h17 (by norm_num) (by norm_num)
  have h421 : 421 ∈ P := next h29 (by norm_num) (by norm_num)
  have h211 : 211 ∈ P := next h421 (by norm_num) (by norm_num)
  have h401 : 401 ∈ P := next h421 (by norm_num) (by norm_num)
  have h53 : 53 ∈ P := next h211 (by norm_num) (by norm_num)
  have h113 : 113 ∈ P := next h211 (by norm_num) (by norm_num)
  have h197 : 197 ∈ P := next h211 (by norm_num) (by norm_num)
  have h37 : 37 ∈ P := next h401 (by norm_num) (by norm_num)
  have h41 : 41 ∈ P := next h401 (by norm_num) (by norm_num)
  have h67 : 67 ∈ P := next h401 (by norm_num) (by norm_num)
  have h281 : 281 ∈ P := next h53 (by norm_num) (by norm_num)
  have h1277 : 1277 ∈ P := next h113 (by norm_num) (by norm_num)
  have h11 : 11 ∈ P := next h197 (by norm_num) (by norm_num)
  have h3881 : 3881 ∈ P := next h197 (by norm_num) (by norm_num)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    (show 2 ∈ P ∧ 3 ∈ P ∧ 5 ∈ P ∧ 7 ∈ P ∧ 11 ∈ P ∧ 13 ∈ P ∧ 17 ∈ P ∧
      29 ∈ P ∧ 37 ∈ P ∧ 41 ∈ P ∧ 53 ∈ P ∧ 67 ∈ P ∧ 113 ∈ P ∧ 197 ∈ P ∧
      211 ∈ P ∧ 281 ∈ P ∧ 401 ∈ P ∧ 421 ∈ P ∧ 1277 ∈ P ∧ 3881 ∈ P from
      ⟨h2, h3, h5, h7, h11, h13, h17, h29, h37, h41, h53, h67, h113, h197, h211,
        h281, h401, h421, h1277, h3881⟩)

private theorem distinct_odd_factors {m : ℕ} (hm : 3 ≤ m) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ s ≠ 2 ∧ s ≠ 3 ∧ r ≠ s ∧
      r ∣ 3 ^ m - 1 ∧ s ∣ 3 ^ m + 1 := by
  have hmpos : m ≠ 0 := by omega
  have h27 : 27 ≤ 3 ^ m :=
    (by decide : 27 ≤ (3 : ℕ) ^ 3).trans (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨r, hr, hrd, hr₂⟩ := find_prime_ne_two (by omega : 3 ^ m - 1 ≠ 0)
    (fun _ => fun h => OMA.R_oeis_a069056_R3.odd_prime_pow_sub_one_ne_two_pow
      Nat.prime_three (by decide) hm h)
  obtain ⟨s, hs, hsd, hs₂⟩ := find_prime_ne_two (by omega : 3 ^ m + 1 ≠ 0)
    (fun _ => OMA.PrimeClosure.three_pow_add_one_ne_two_pow hm)
  have hdiv : 3 ∣ 3 ^ m := dvd_pow_self _ hmpos
  have hr₃ : r ≠ 3 := by
    intro he
    subst r
    have h1 := Nat.dvd_sub hdiv hrd
    rw [show 3 ^ m - (3 ^ m - 1) = 1 by omega] at h1
    exact Nat.prime_three.not_dvd_one h1
  have hs₃ : s ≠ 3 := by
    intro he
    subst s
    have h1 := Nat.dvd_sub hsd hdiv
    rw [show 3 ^ m + 1 - 3 ^ m = 1 by omega] at h1
    exact Nat.prime_three.not_dvd_one h1
  have hrs : r ≠ s := by
    intro he
    subst s
    have htwo := Nat.dvd_sub hsd hrd
    rw [show 3 ^ m + 1 - (3 ^ m - 1) = 2 by omega] at htwo
    exact hr₂ ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp htwo)
  exact ⟨r, s, hr, hs, hr₂, hr₃, hs₂, hs₃, hrs, hrd, hsd⟩

private theorem member_count {P : Finset ℕ} {r s : ℕ} (h2 : 2 ∈ P) (h3 : 3 ∈ P)
    (hr : r ∈ P) (hs : s ∈ P) (hr₂ : r ≠ 2) (hr₃ : r ≠ 3) (hs₂ : s ≠ 2)
    (hs₃ : s ≠ 3) (hrs : r ≠ s) : 4 ≤ P.card := by
  have subset : ({2, 3, r, s} : Finset ℕ) ⊆ P := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h2
      (And.intro h3 (And.intro hr hs))
  have hcard : ({2, 3, r, s} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hrs
    · simp [Ne.symm hr₃, Ne.symm hs₃]
    · simp [Ne.symm hr₂, Ne.symm hs₂]
  have h := Finset.card_le_card subset
  omega

/-- When four divides the exponent, the set must contain the first twenty primes in this chain. -/
def H1 : Prop :=
  ∀ c : ℕ, 2 < c → 4 ∣ c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
    ({2, 3, 5, 7, 11, 13, 17, 29, 37, 41, 53, 67, 113, 197, 211, 281, 401, 421, 1277, 3881} :
      Finset ℕ) ⊆ P →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

/-- For twice an odd exponent, two further primes must come from the separate factors of
\(3^{2m}-1\). -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → Odd m → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ∈ P →
    4 ≤ P.card →
    (∃ r s : ℕ, r ∈ P ∧ s ∈ P ∧ r ≠ 2 ∧ r ≠ 3 ∧ s ≠ 2 ∧ s ≠ 3 ∧ r ≠ s ∧
      r ∣ 3 ^ m - 1 ∧ s ∣ 3 ^ m + 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ (m + m) - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R3.H1 := by
  intro by4 twiceOdd c hc hce P hpr h2 _ closed
  by_cases hc4 : 4 ∣ c
  · exact by4 c hc hc4 P hpr (four_power_chain hc4 h2 closed) closed
  · obtain ⟨m, rfl⟩ := hce
    have hmodd : Odd m := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ho
      · exact (hc4 ⟨k, by omega⟩).elim
      · exact ho
    have hm : 3 ≤ m := by
      by_contra! hm
      have h2m : m = 2 := by omega
      exact hc4 ⟨1, by omega⟩
    have h3P : 3 ∈ P := closed 2 h2 3 Nat.prime_three
      ((by decide : 3 ∣ 2 ^ 2 - 1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ⟨m, by omega⟩))
    obtain ⟨r, s, hr, hs, hr₂, hr₃, hs₂, hs₃, hrs, hrd, hsd⟩ := distinct_odd_factors hm
    have hfac : 3 ^ (m + m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
      calc
        _ = (3 ^ m) ^ 2 - (1 : ℕ) ^ 2 := by rw [pow_add, pow_two]; norm_num
        _ = _ := by rw [Nat.sq_sub_sq, mul_comm]
    have hrP := closed 3 h3P r hr (hfac ▸ hrd.trans (Nat.dvd_mul_right _ _))
    have hsP := closed 3 h3P s hs (hfac ▸ hsd.trans (Nat.dvd_mul_left _ _))
    have hcard := member_count h2 h3P hrP hsP hr₂ hr₃ hs₂ hs₃ hrs
    exact twiceOdd m hm hmodd P hpr h2 h3P hcard
      ⟨r, s, hrP, hsP, hr₂, hr₃, hs₂, hs₃, hrs, hrd, hsd⟩ closed

end OMA.R_oeis_a069056_R3_H1_R1
