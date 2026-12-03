import OMAReductions.R_oeis_a228574_R1_H2_R1

/-! Reflection on the upper block reduces prime-sum permutations to Bertrand in the 1 mod 4 progression. -/

namespace OMA.PrimePermutation

private theorem from_prime_sum {n c : ℕ} (hle : n ≤ c) (hhi : c < 2 * n)
    (hc : (4 * c + 1).Prime) : ∃ m < n, (4 * (n + m) + 1).Prime := by
  refine ⟨c - n, by omega, ?_⟩
  rwa [Nat.add_sub_of_le hle]

/-- In the low range, a short increasing chain of certified primes covers overlapping intervals. -/
theorem finite_prime_sum {n : ℕ} (hn : 3 ≤ n) (hhi : n ≤ 6913) :
    ∃ m < n, (4 * (n + m) + 1).Prime := by
  by_cases hc0 : n ≤ 3
  · exact from_prime_sum hc0 (by omega) (by norm_num)
  by_cases hc1 : n ≤ 7
  · exact from_prime_sum hc1 (by omega) (by norm_num)
  by_cases hc2 : n ≤ 15
  · exact from_prime_sum hc2 (by omega) (by norm_num)
  by_cases hc3 : n ≤ 28
  · exact from_prime_sum hc3 (by omega) (by norm_num)
  by_cases hc4 : n ≤ 57
  · exact from_prime_sum hc4 (by omega) (by norm_num)
  by_cases hc5 : n ≤ 115
  · exact from_prime_sum hc5 (by omega) (by norm_num)
  by_cases hc6 : n ≤ 220
  · exact from_prime_sum hc6 (by omega) (by norm_num)
  by_cases hc7 : n ≤ 438
  · exact from_prime_sum hc7 (by omega) (by norm_num)
  by_cases hc8 : n ≤ 867
  · exact from_prime_sum hc8 (by omega) (by norm_num)
  by_cases hc9 : n ≤ 1729
  · exact from_prime_sum hc9 (by omega) (by norm_num)
  by_cases hc10 : n ≤ 3457
  · exact from_prime_sum hc10 (by omega) (by norm_num)
  exact from_prime_sum hhi (by omega) (by norm_num)

/-- The arithmetic interval form of the relevant Bertrand theorem. -/
theorem exists_prime_sum_of_progression {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hmod : p % 4 = 1) (hlo : 4 * n - 2 < p) (hhi : p ≤ 2 * (4 * n - 2)) :
    ∃ m < n, (4 * (n + m) + 1).Prime := by
  let c := p / 4
  have hc : p = 4 * c + 1 := by dsimp [c]; omega
  exact from_prime_sum (by omega) (by omega) (hc ▸ hp)

/-- The exact OEIS step follows from the large-input Bertrand bound in the 1 mod 4 progression. -/
theorem matching_of_progression_tail
    (bertrand : ∀ n : ℕ, 6913 < n →
      ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ 4 * n - 2 < p ∧ p ≤ 2 * (4 * n - 2)) :
    OMA.R_oeis_a228574_R1_H2_R1.H1 := by
  apply OMA.R_oeis_a228574_R1_H2_R1.window_matching
  intro n hn
  by_cases hsmall : n < 3
  · interval_cases n
    · exact ⟨0, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
  by_cases hs : n ≤ 6913
  · simpa only [Nat.add_comm n] using finite_prime_sum (by omega) hs
  obtain ⟨p, hp, hmod, hlo, hhi⟩ := bertrand n (by omega)
  simpa only [Nat.add_comm n] using exists_prime_sum_of_progression (by omega) hp hmod hlo hhi

end OMA.PrimePermutation

namespace OMA.R_oeis_a228574_R1_H2_R1_H1_R1

open Finset OMA.PrimePermutation

/-- The prime interval below the large-input analytic cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 6913 < n → 4 * n - 2 < 10000000000 →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ 4 * n - 2 < p ∧ p ≤ 2 * (4 * n - 2)

/-- A relaxed form of Ramaré and Rumely's large-input relative error bound. -/
def H2 : Prop :=
  ∀ x : ℕ, 10000000000 ≤ x →
    |(∑ p ∈ (range (x + 1)).filter (fun p => p.Prime ∧ p % 4 = 1),
        Real.log (p : ℝ)) - (x : ℝ) / 2| ≤ (x : ℝ) / 10

theorem prime_in_double_interval (h2 : H2) {x : ℕ} (hx : 10000000000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ x < p ∧ p ≤ 2 * x := by
  let theta (y : ℕ) : ℝ :=
    ∑ p ∈ (range (y + 1)).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)
  have hsmall : theta x - (x : ℝ) / 2 ≤ (x : ℝ) / 10 := (abs_le.mp (h2 x hx)).2
  have hlarge : -(((2 * x : ℕ) : ℝ) / 10) ≤ theta (2 * x) - ((2 * x : ℕ) : ℝ) / 2 := (abs_le.mp (h2 (2 * x) (by omega))).1
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  push_cast at hlarge
  have hg : theta x < theta (2 * x) := by linarith
  by_contra! h
  apply (ne_of_lt hg)
  dsimp only [theta]
  congr 1
  ext p
  simp only [mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hp, hprime, hmod⟩
    exact ⟨by omega, hprime, hmod⟩
  · rintro ⟨hp, hprime, hmod⟩
    refine ⟨?_, hprime, hmod⟩
    by_contra! hpx
    exact (not_lt_of_ge hp) (h p hprime hmod hpx)

theorem main : H1 → H2 → OMA.R_oeis_a228574_R1_H2_R1.H1 := by
  intro h1 h2
  apply OMA.PrimePermutation.matching_of_progression_tail
  intro n hn
  by_cases hsmall : 4 * n - 2 < 10000000000
  · exact h1 n hn hsmall
  · exact prime_in_double_interval h2 (Nat.le_of_not_gt hsmall)

end OMA.R_oeis_a228574_R1_H2_R1_H1_R1
