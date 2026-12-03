import OMAReductions.R_oeis_a069197_R1

/-! Adjacent terms of A069197 are coprime and stay above one from the second pair onward. -/

namespace OMA.A069197

open OMA.S_oeis_a069197 OMA.R_oeis_a069197_R1

private theorem step_dvd_sum (s : ℕ) : step s ∣ s := by
  unfold step
  split_ifs with h3 h2
  · exact ⟨3, (Nat.div_mul_cancel h3).symm⟩
  · exact ⟨2, (Nat.div_mul_cancel h2).symm⟩
  · exact dvd_rfl

theorem adjacent_common_divisor (n d : ℕ) :
    d ∣ a (n + 1) → d ∣ a (n + 2) → d = 1 := by
  induction n with
  | zero =>
      intro h _
      exact Nat.dvd_one.mp h
  | succ n ih =>
      intro hy hz
      change d ∣ a (n + 2) at hy
      change d ∣ a (n + 3) at hz
      rw [a_rec] at hz
      have hsum := hz.trans (step_dvd_sum (a (n + 2) + a (n + 1)))
      exact ih ((Nat.dvd_add_iff_right hy).mpr hsum) hy

private theorem tail_lower_bounds (n : ℕ) : 2 ≤ a (n + 2) ∧ 2 ≤ a (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
      change 2 ≤ a (n + 3) ∧ 2 ≤ a (n + 4)
      refine ⟨ih.2, ?_⟩
      have hstep := step_le (a_rec (n + 1))
      change a (n + 3) + a (n + 2) ≤ 3 * a (n + 4) at hstep
      obtain ⟨hleft, hright⟩ := ih
      omega

theorem adjacent_ne (n : ℕ) : a (n + 2) ≠ a (n + 3) := by
  intro he
  have hdiv : a (n + 2) ∣ a (n + 3) := by rw [← he]
  have hone := adjacent_common_divisor (n + 1) (a (n + 2)) dvd_rfl hdiv
  have hlo := (tail_lower_bounds n).1
  omega

end OMA.A069197

open OMA.S_oeis_a069197 in
theorem OMA.solution : OMA.R_oeis_a069197_R1.H1 := by
  intro N c
  by_cases h : a (N + 2) = c
  · exact ⟨N + 3, by omega, fun h' => OMA.A069197.adjacent_ne N (h.trans h'.symm)⟩
  · exact ⟨N + 2, by omega, h⟩
