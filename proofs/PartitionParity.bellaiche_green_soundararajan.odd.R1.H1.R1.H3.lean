import OMAReductions.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1

/-! An elementary squarefree sieve for the discriminants 24k+23. -/

open Finset

private theorem prime_coprime_twenty_four {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p.Coprime 24 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hd' : p ∣ (2 : ℕ) ^ 3 * 3 := by exact hd
  rcases hp.dvd_mul.mp hd' with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    omega

private theorem block_count (K p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ((Ico K (2 * K)).filter (fun k => p ^ 2 ∣ 24 * k + 23)).card ≤ K / p ^ 2 + 1 := by
  classical
  let S := (Ico K (2 * K)).filter (fun k => p ^ 2 ∣ 24 * k + 23)
  change S.card ≤ _
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    have ha : a ∈ S := S.min'_mem hs
    have haK := (mem_Ico.mp (mem_filter.mp ha).1).1
    have hcop : (p ^ 2).Coprime 24 := (prime_coprime_twenty_four hp h5).pow_left _
    have hd (k : ℕ) (hk : k ∈ S) : p ^ 2 ∣ k - a := by
      have hle : a ≤ k := S.min'_le k hk
      have hsub := Nat.dvd_sub (mem_filter.mp hk).2 (mem_filter.mp ha).2
      have he : 24 * k + 23 - (24 * a + 23) = 24 * (k - a) := by omega
      rw [he] at hsub
      exact hcop.dvd_of_dvd_mul_left hsub
    calc
      S.card ≤ (range (K / p ^ 2 + 1)).card := by
        apply card_le_card_of_injOn (fun k => (k - a) / p ^ 2)
        · intro k hk
          have hk' := (mem_Ico.mp (mem_filter.mp hk).1).2
          have hdiv : (k - a) / p ^ 2 ≤ K / p ^ 2 :=
            Nat.div_le_div_right (by omega)
          apply mem_range.mpr
          change (k - a) / p ^ 2 < K / p ^ 2 + 1
          omega
        · intro i hi j hj he
          have hi' := Nat.div_mul_cancel (hd i hi)
          have hj' := Nat.div_mul_cancel (hd j hj)
          have hia : a ≤ i := S.min'_le i hi
          have hja : a ≤ j := S.min'_le j hj
          change (i - a) / p ^ 2 = (j - a) / p ^ 2 at he
          have he' : i - a = j - a := by rw [← hi', ← hj', he]
          omega
      _ = _ := card_range _
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private theorem reciprocal_square_sum (M : ℕ) (hM : 4 ≤ M) :
    (∑ p ∈ Icc 5 M, 1 / (p : ℚ) ^ 2) ≤ 1 / 4 - 1 / (M : ℚ) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases h : M < 4
    · have he : M = 3 := by omega
      subst M
      have he : Icc 5 (4 : ℕ) = ∅ := Icc_eq_empty_of_lt (by decide)
      norm_num [he]
    · have hM' : (4 : ℚ) ≤ (M : ℚ) := by exact_mod_cast Nat.le_of_not_gt h
      have hpos : (0 : ℚ) < (M : ℚ) := by linarith
      have hstep : 1 / ((M : ℚ) + 1) ^ 2 ≤ 1 / (M : ℚ) - 1 / ((M : ℚ) + 1) := by
        have hd : (0 : ℚ) < (M : ℚ) + 1 := by positivity
        field_simp [hpos.ne', hd.ne']
        nlinarith
      rw [sum_Icc_succ_top (by omega : 5 ≤ M + 1), Nat.cast_succ]
      linarith [ih (by omega)]

private theorem bad_count (K : ℕ) (hK : 1024 ≤ K) :
    (((Ico K (2 * K)).filter (fun k => ¬ Squarefree (24 * k + 23))).card : ℚ) ≤ K / 2 := by
  classical
  let N := Nat.sqrt (48 * K + 23)
  let P := (Icc 5 N).filter Nat.Prime
  let F (p : ℕ) := (Ico K (2 * K)).filter (fun k => p ^ 2 ∣ 24 * k + 23)
  let bad := (Ico K (2 * K)).filter (fun k => ¬ Squarefree (24 * k + 23))
  have hsub : bad ⊆ P.biUnion F := by
    intro k hk
    obtain ⟨hI, hn⟩ := mem_filter.mp hk
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨p, hp, hd⟩ := hn
    have hpos : 0 < 24 * k + 23 := by omega
    have hdiv : p ∣ 24 * k + 23 := (dvd_mul_right p p).trans hd
    have h5 : 5 ≤ p := by
      by_contra! h
      have hp2 := hp.two_le
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
      · omega
      · omega
      · norm_num at hp
    have hpn : p ≤ N := by
      apply Nat.le_sqrt.mpr
      exact (Nat.le_of_dvd hpos hd).trans (by have := (mem_Ico.mp hI).2; omega)
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨h5, hpn⟩, hp⟩,
      mem_filter.mpr ⟨hI, by simpa only [pow_two] using hd⟩⟩
  have hN : 4 * N ≤ K := by
    have hsq := Nat.le_sqrt.mp (show N ≤ Nat.sqrt (48 * K + 23) from le_rfl)
    by_contra! h
    have hpow : K ^ 2 < (4 * N) ^ 2 := Nat.pow_lt_pow_left h (by decide)
    have hprod : 1024 * K ≤ K ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right K hK
    nlinarith only [hsq, hpow, hprod, hK]
  have hcount : P.card ≤ N := by
    have hle := card_filter_le (s := Icc 5 N) (p := Nat.Prime)
    change P.card ≤ (Icc 5 N).card at hle
    rw [Nat.card_Icc] at hle
    omega
  have hss : ∑ p ∈ P, 1 / (p : ℚ) ^ 2 ≤ 1 / 4 := by
    by_cases h : 4 ≤ N
    · have hh : ∑ p ∈ P, 1 / (p : ℚ) ^ 2 ≤ ∑ p ∈ Icc 5 N, 1 / (p : ℚ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity)
      exact hh.trans ((reciprocal_square_sum N h).trans (sub_le_self _ (by positivity)))
    · have he : Icc 5 N = ∅ := Icc_eq_empty_of_lt (by omega)
      simp [P, he]
  have hindiv (p : ℕ) (hp : p ∈ P) : ((F p).card : ℚ) ≤ (K : ℚ) / (p : ℚ) ^ 2 + 1 := by
    obtain ⟨hI, hprime⟩ := mem_filter.mp hp
    have hb := block_count K p hprime (mem_Icc.mp hI).1
    have hbr : ((F p).card : ℚ) ≤ ((K / p ^ 2 : ℕ) : ℚ) + 1 := by exact_mod_cast hb
    exact hbr.trans (by
      have hcast : ((K / p ^ 2 : ℕ) : ℚ) ≤ (K : ℚ) / (p : ℚ) ^ 2 := by
        simpa using (Nat.cast_div_le (m := K) (n := p ^ 2) :
          ((K / p ^ 2 : ℕ) : ℚ) ≤ (K : ℚ) / ((p ^ 2 : ℕ) : ℚ))
      linarith)
  have hbound : (bad.card : ℚ) ≤ ∑ p ∈ P, ((F p).card : ℚ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le : (P.biUnion F).card ≤ _)
  have hcount' : (P.card : ℚ) ≤ (K : ℚ) / 4 := by
    have ht : 4 * P.card ≤ K := (Nat.mul_le_mul_left 4 hcount).trans hN
    exact (le_div_iff₀ (by decide)).mpr (by exact_mod_cast (show P.card * 4 ≤ K by omega))
  calc
    (bad.card : ℚ) ≤ ∑ p ∈ P, ((F p).card : ℚ) := hbound
    _ ≤ ∑ p ∈ P, ((K : ℚ) / (p : ℚ) ^ 2 + 1) := sum_le_sum hindiv
    _ = (K : ℚ) * (∑ p ∈ P, 1 / (p : ℚ) ^ 2) + P.card := by
      simp [sum_add_distrib, mul_sum, div_eq_mul_inv]
    _ ≤ (K : ℚ) * (1 / 4) + K / 4 :=
      add_le_add (mul_le_mul_of_nonneg_left hss (by positivity)) hcount'
    _ = K / 2 := by ring

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1.H3 := by
  classical
  refine ⟨1024, fun K hK => ?_⟩
  have hbad := bad_count K hK
  have hbadReal : (2 : ℚ) * (((Ico K (2 * K)).filter
      (fun k => ¬ Squarefree (24 * k + 23))).card : ℚ) ≤ K := by linarith only [hbad]
  have hbad' : 2 * ((Ico K (2 * K)).filter (fun k => ¬ Squarefree (24 * k + 23))).card ≤ K := by
    exact_mod_cast hbadReal
  have hsum := card_filter_add_card_filter_not (s := Ico K (2 * K))
    (p := fun k => Squarefree (24 * k + 23))
  rw [Nat.card_Ico] at hsum
  omega
