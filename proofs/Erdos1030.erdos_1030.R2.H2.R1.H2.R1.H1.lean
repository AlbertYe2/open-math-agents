import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1

/-! For consecutive diagonal Ramsey ratios, the integer precision condition implies the real one. -/

open SimpleGraph

private theorem ratio_le_add_reciprocal {a b c d q : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : q * (a * d) ≤ q * (c * b) + b * d) :
    a / b ≤ c / d + 1 / q := by
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hq hb) hd)
  calc
    (a / b) * (q * b * d) = q * (a * d) := by
      field_simp
    _ ≤ q * (c * b) + b * d := h
    _ = (c / d + 1 / q) * (q * b * d) := by
      field_simp

private theorem ramsey_denominator_pos {k : ℕ} (hk : 3 ≤ k) :
    (0 : ℝ) < (classicalRamsey k k : ℝ) := by
  exact_mod_cast (Nat.zero_le _).trans_lt
    (OMA.R_Erdos1030_erdos_1030_R2.erdos_1947_lower_bound hk)

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1.H1 := by
  intro h δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K, hK⟩ := h (n + 1) (by omega)
  refine ⟨max 3 K, ?_⟩
  intro k m hk hkm
  have hk3 := (le_max_left 3 K).trans hk
  have he := hK k m ((le_max_right 3 K).trans hk) hkm
  have hreal :
      (n + 1 : ℝ) * ((classicalRamsey (m + 1) (m + 1) : ℝ) * classicalRamsey k k) ≤
        (n + 1 : ℝ) * ((classicalRamsey (k + 1) (k + 1) : ℝ) * classicalRamsey m m) +
          (classicalRamsey m m : ℝ) * classicalRamsey k k := by
    exact_mod_cast he
  exact (ratio_le_add_reciprocal (ramsey_denominator_pos (hk3.trans hkm))
    (ramsey_denominator_pos hk3) (by positivity) hreal).trans (add_le_add le_rfl hn.le)
