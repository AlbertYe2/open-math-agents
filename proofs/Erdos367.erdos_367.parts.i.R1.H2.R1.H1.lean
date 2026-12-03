import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R1

/-! Integer-power bounds at each fixed precision give a vanishing exponent excess. -/

open Filter Asymptotics Erdos367 Finset

private theorem power_excess (P : ℕ → ℕ)
    (hp : ∀ r : ℕ, 1 ≤ r → ∀ᶠ n : ℕ in atTop, P n ^ r ≤ n ^ (2 * r + 1)) :
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (P n : ℝ) ≤ (n : ℝ) ^ (2 + e n) := by
  let Q (n : ℕ) := max 1 (P n)
  let e (n : ℕ) := max 0 (Real.log (Q n : ℝ) / Real.log (n : ℝ) - 2)
  have hQpos (n : ℕ) : 0 < (Q n : ℝ) := by
    exact_mod_cast (show 0 < Q n by dsimp [Q]; omega)
  have hbound (r : ℕ) (hr : 1 ≤ r) : ∀ᶠ n : ℕ in atTop, e n ≤ 1 / (r : ℝ) := by
    have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
    filter_upwards [hp r hr, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlpos := Real.log_pos hn1
    have hpower : Q n ^ r ≤ n ^ (2 * r + 1) := by
      by_cases h : 1 ≤ P n
      · simpa [Q, max_eq_right h] using hn
      · rw [show Q n = 1 by exact max_eq_left (Nat.le_of_not_ge h), one_pow]
        exact Nat.succ_le_iff.mpr (pow_pos (by omega) _)
    have hpower' : (Q n : ℝ) ^ r ≤ (n : ℝ) ^ (2 * r + 1 : ℕ) := by
      exact_mod_cast hpower
    have hlog := Real.log_le_log (pow_pos (hQpos n) _) hpower'
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hfactor :
        (r : ℝ) * ((2 + 1 / (r : ℝ)) * Real.log n) = (2 * r + 1) * Real.log n := by
      field_simp
    rw [← hfactor] at hlog
    apply max_le (by positivity)
    apply (sub_le_iff_le_add).2
    rw [add_comm]
    exact (div_le_iff₀ hlpos).2 (le_of_mul_le_mul_left hlog hrpos)
  refine ⟨e, (isLittleO_one_iff ℝ).2 ?_, ?_⟩
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Eventually.of_forall fun n => ha.trans_le (le_max_left _ _)
    · obtain ⟨r, hr⟩ := exists_nat_gt (1 / b)
      have hrpos : 0 < (r : ℝ) := (by positivity : 0 ≤ 1 / b).trans_lt hr
      have hr1 : 1 ≤ r := by exact_mod_cast hrpos
      have hrb : 1 / (r : ℝ) < b := by
        apply (div_lt_iff₀ hrpos).2
        rw [mul_comm]
        exact (div_lt_iff₀ hb).1 hr
      exact (hbound r hr1).mono fun _ hn => hn.trans_lt hrb
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hPQ : (P n : ℝ) ≤ (Q n : ℝ) := by
      exact_mod_cast (le_max_right 1 (P n))
    apply hPQ.trans
    apply (Real.log_le_log_iff (hQpos n) (Real.rpow_pos_of_pos hn0 _)).1
    rw [Real.log_rpow hn0]
    apply (div_le_iff₀ (Real.log_pos hn1)).1
    have hex : Real.log (Q n : ℝ) / Real.log (n : ℝ) - 2 ≤ e n := le_max_right _ _
    linarith

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1.H1 := by
  intro h k hk
  apply power_excess
  intro r hr
  exact eventually_atTop.2 (h k hk r hr)
