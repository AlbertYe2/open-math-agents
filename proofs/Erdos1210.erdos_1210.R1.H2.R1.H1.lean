import OMAReductions.R_Erdos1210_erdos_1210_R1_H2_R1

/-! The cleared integer inequality implies the rational reciprocal bound with the same constant. -/

open Finset

private theorem reciprocal_sum_mul_prod (B : Finset ℕ) (hB : ∀ b ∈ B, 0 < b) :
    ((∑ b ∈ B, (∏ x ∈ B, x) / b : ℕ) : ℚ) =
      ((∏ x ∈ B, x : ℕ) : ℚ) * ∑ b ∈ B, (1 : ℚ) / b := by
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (hB b hb).ne'
  have hd : b ∣ ∏ x ∈ B, x := dvd_prod_of_mem (fun x => x) hb
  calc
    _ = ((∏ x ∈ B, x : ℕ) : ℚ) / b := by
      apply (eq_div_iff hbq).mpr
      exact_mod_cast Nat.div_mul_cancel hd
    _ = _ := by push_cast; ring

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R1_H2_R1.H1 := by
  intro h
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  intro n B hB hcop
  let S := (range n).filter Nat.Prime
  let P := ∏ b ∈ B, b
  let Q := ∏ p ∈ S, p
  have hnat := hC n B hB hcop
  change Q * (∑ b ∈ B, P / b) ≤ P * (∑ p ∈ S, Q / p) + C * P * Q at hnat
  have hb : ∀ b ∈ B, 0 < b := fun b hb => lt_of_lt_of_le (by decide) (hB b hb).1
  have hs : ∀ p ∈ S, 0 < p := fun p hp => (mem_filter.mp hp).2.pos
  have hP : 0 < (P : ℚ) := by
    exact_mod_cast (prod_pos hb : 0 < P)
  have hQ : 0 < (Q : ℚ) := by
    exact_mod_cast (prod_pos hs : 0 < Q)
  have hcast : (Q : ℚ) * ((∑ b ∈ B, P / b : ℕ) : ℚ) ≤
      (P : ℚ) * ((∑ p ∈ S, Q / p : ℕ) : ℚ) + (C : ℚ) * P * Q := by
    exact_mod_cast hnat
  rw [show ((∑ b ∈ B, P / b : ℕ) : ℚ) =
    (P : ℚ) * ∑ b ∈ B, (1 : ℚ) / b from reciprocal_sum_mul_prod B hb,
    show ((∑ p ∈ S, Q / p : ℕ) : ℚ) =
      (Q : ℚ) * ∑ p ∈ S, (1 : ℚ) / p from reciprocal_sum_mul_prod S hs] at hcast
  apply le_of_mul_le_mul_left _ (mul_pos hP hQ)
  change (P * (Q : ℚ)) * (∑ b ∈ B, (1 : ℚ) / b) ≤
    (P * (Q : ℚ)) * ((∑ p ∈ S, (1 : ℚ) / p) + C)
  calc
    _ = (Q : ℚ) * ((P : ℚ) * ∑ b ∈ B, (1 : ℚ) / b) := by ring
    _ ≤ (P : ℚ) * ((Q : ℚ) * ∑ p ∈ S, (1 : ℚ) / p) + (C : ℚ) * P * Q := hcast
    _ = _ := by push_cast; ring
