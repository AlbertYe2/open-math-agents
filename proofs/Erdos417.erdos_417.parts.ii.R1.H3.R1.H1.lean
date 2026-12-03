import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1

/-! A discrete dyadic totient gap yields the real frequently-large ratio. -/

open Filter Finset

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1 := by
  classical
  rintro ⟨M, hM, h⟩
  let D (x : ℝ) : Set ℕ := Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let W (x : ℝ) : Set ℕ := {k : ℕ | (k : ℝ) ≤ x} ∩ D (2 * x)
  change ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x in atTop,
    δ ≤ (((W x \ D x) ∩ {k : ℕ | x / 2 < (k : ℝ)}).ncard : ℝ) / (D x).ncard
  have hd (n : ℕ) : D (n : ℝ) = ↑((Icc 1 n).image Nat.totient) := by
    rw [coe_image]
    change Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ (n : ℝ)} =
      Nat.totient '' ↑(Icc 1 n : Finset ℕ)
    congr 1
    ext m
    simp
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  refine ⟨(M : ℝ)⁻¹, inv_pos.mpr hMpos, frequently_atTop.mpr ?_⟩
  intro X
  obtain ⟨N, hN⟩ := exists_nat_gt X
  obtain ⟨n, hn, hn₀, hc⟩ := h N
  let S := (Icc 1 n).image Nat.totient
  let T := (((Icc 1 (2 * n)).image Nat.totient) \ S).filter
    (fun k => n < 2 * k ∧ k ≤ n)
  have hW : ((W (n : ℝ) \ D (n : ℝ)) ∩ {k : ℕ | (n : ℝ) / 2 < (k : ℝ)}) =
      (T : Set ℕ) := by
    have he : D (2 * (n : ℝ)) = ↑((Icc 1 (2 * n)).image Nat.totient) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd (2 * n)
    dsimp only [W]
    rw [he, hd n]
    ext k
    simp only [T, S, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      mem_coe, mem_filter, Finset.mem_sdiff]
    have hle : (k : ℝ) ≤ (n : ℝ) ↔ k ≤ n := by exact_mod_cast (Iff.rfl : k ≤ n ↔ k ≤ n)
    have hlt : (n : ℝ) / 2 < (k : ℝ) ↔ n < 2 * k := by
      rw [div_lt_iff₀ (by norm_num : 0 < (2 : ℝ)), mul_comm (k : ℝ)]
      exact_mod_cast (Iff.rfl : n < 2 * k ↔ n < 2 * k)
    rw [hle, hlt]
    tauto
  have hS : 0 < (S.card : ℝ) := by
    exact_mod_cast (card_pos.mpr
      ⟨Nat.totient 1, mem_image_of_mem _ (mem_Icc.mpr ⟨by decide, hn₀⟩)⟩)
  refine ⟨(n : ℝ), hN.le.trans (by exact_mod_cast hn), ?_⟩
  rw [hW, hd n, Set.ncard_coe_finset, Set.ncard_coe_finset]
  change (M : ℝ)⁻¹ ≤ (T.card : ℝ) / S.card
  apply (le_div_iff₀ hS).mpr
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hMpos).mpr
  rw [mul_comm (T.card : ℝ)]
  exact_mod_cast hc
