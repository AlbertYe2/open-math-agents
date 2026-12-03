import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R2

/-! The quotient by the interpolation nodes has at most as many sign changes as its degree. -/

open Polynomial

private theorem root_between_of_neg_mul (q : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : q.eval a * q.eval b < 0) :
    ∃ x : ℝ, x ∈ Set.Ioo a b ∧ q.eval x = 0 := by
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' hab.le q.continuous.continuousOn
      (show 0 ∈ Set.Ioo (q.eval b) (q.eval a) from ⟨hb, ha⟩)
  · exact intermediate_value_Ioo hab.le q.continuous.continuousOn
      (show 0 ∈ Set.Ioo (q.eval a) (q.eval b) from ⟨ha, hb⟩)

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1_H2_R2.H1 := by
  classical
  intro s k g hdeg hnodes a b hab hdisjoint
  dsimp only
  intro hsign
  have hg : g ≠ 0 := by
    intro he
    have hi := hsign (0 : Fin (k + 1))
    simp [he] at hi

  let p : ℝ[X] := ∏ y ∈ s, (X - C y)
  have hroot : s.val ≤ g.roots := Finset.val_le_iff_val_subset.mpr fun x hx =>
    (g.mem_roots hg).mpr (hnodes x hx)
  have hdiv : p ∣ g := by
    simpa [p, Finset.prod_def] using
      (Multiset.prod_X_sub_C_dvd_iff_le_roots hg s.val).mpr hroot
  obtain ⟨q, hf⟩ := hdiv
  have hq : q ≠ 0 := by
    intro he
    exact hg (by rw [hf, he, mul_zero])
  have hp0 : p ≠ 0 := (monic_prod_of_monic s (fun y => X - C y)
    (fun y _ => monic_X_sub_C y)).ne_zero
  have hpdeg : p.natDegree = s.card := by
    dsimp [p]
    rw [natDegree_prod_of_monic s (fun y => X - C y) (fun y _ => monic_X_sub_C y)]
    simp
  have hqdeg : q.natDegree ≤ k := by
    rw [hf, natDegree_mul hp0 hq, hpdeg] at hdeg
    omega

  have eval_p (x : ℝ) : p.eval x = ∏ y ∈ s, (x - y) := by
    simp [p, eval_prod]
  have eval_weighted (x : ℝ) :
      g.eval x * (∏ y ∈ s, (x - y)) = q.eval x * (p.eval x) ^ 2 := by
    rw [← eval_p x, hf, eval_mul]
    ring
  have opposite (i : Fin (k + 1)) : q.eval (a i) * q.eval (b i) < 0 := by
    by_contra! h
    have hn := mul_nonneg h (mul_nonneg (sq_nonneg (p.eval (a i))) (sq_nonneg (p.eval (b i))))
    have hneg := hsign i
    change (g.eval (a i) * ∏ y ∈ s, (a i - y)) *
      (g.eval (b i) * ∏ y ∈ s, (b i - y)) < 0 at hneg
    rw [eval_weighted (a i), eval_weighted (b i)] at hneg
    have he : (q.eval (a i) * (p.eval (a i)) ^ 2) * (q.eval (b i) * (p.eval (b i)) ^ 2) =
        (q.eval (a i) * q.eval (b i)) * ((p.eval (a i)) ^ 2 * (p.eval (b i)) ^ 2) := by ring
    rw [he] at hneg
    exact (not_lt_of_ge hn) hneg

  choose z hwindow hzero using fun i => root_between_of_neg_mul q (hab i) (opposite i)
  have hz : Function.Injective z := by
    intro i j he
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim ((((hwindow i).2.trans_le (hdisjoint i j hlt)).trans (hwindow j).1).ne he)
    · rfl
    · exact False.elim ((((hwindow j).2.trans_le (hdisjoint j i hgt)).trans (hwindow i).1).ne he.symm)
  have hcount : k + 1 ≤ q.natDegree := by
    let Z : Finset ℝ := Finset.univ.image z
    have hcard : Z.card = k + 1 := by
      rw [show Z = Finset.univ.image z from rfl, Finset.card_image_of_injective _ hz]
      simp
    rw [← hcard]
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image z from hx)
    exact (q.mem_roots hq).mpr (hzero i)
  omega
