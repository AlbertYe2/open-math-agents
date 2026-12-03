import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1

/-! Doubling by the cyclic group of order two gives monotonicity at dyadic orders. -/

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  have hpow : 2 * (2 : ℕ) ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  simpa only [hpow] using OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (m - 1))
