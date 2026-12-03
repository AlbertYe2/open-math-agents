import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2

/-! The squarefree radical preserves the Euler totient ratio. -/

open Finset UniqueFactorizationMonoid

private theorem totient_ratio (n : ℕ) (hn : 0 < n) :
    (n.totient : ℚ) / n = ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
  rw [Nat.totient_eq_mul_prod_factors, mul_comm]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H2 := by
  intro d hd
  refine ⟨radical d, squarefree_radical, Nat.radical_pos d, (Nat.radical_le_self_iff).2 hd.ne', ?_⟩
  have hratio : ((radical d).totient : ℚ) / (radical d : ℕ) = (d.totient : ℚ) / d := by
    rw [totient_ratio _ (Nat.radical_pos d), totient_ratio d hd, Nat.primeFactors_radical]
  have hreal := congrArg (fun q : ℚ => (q : ℝ)) hratio
  push_cast at hreal
  exact hreal
