import OMAReductions.R_Erdos501_erdos_501_R1

/-! Outer regularity reduces bounded forbidden sets to bounded open forbidden sets. -/

open MeasureTheory

theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1.H1 := by
  intro openCase sets bounded small
  have covers (x : ℝ) : ∃ U : Set ℝ, sets x ⊆ U ∧ IsOpen U ∧ volume U < 1 :=
    (sets x).exists_isOpen_lt_of_lt (μ := volume) 1 (small x)
  choose openCover hCover hOpen hSmall using covers
  choose radius hRadius using fun x => (Metric.isBounded_iff_subset_ball (0:ℝ)).mp (bounded x)
  let U (x : ℝ) := openCover x ∩ Metric.ball 0 (radius x)
  have hSets (x : ℝ) : sets x ⊆ U x := fun _ h => ⟨hCover x h, hRadius x h⟩
  have hUOpen (x : ℝ) : IsOpen (U x) := (hOpen x).inter Metric.isOpen_ball
  have hUBound (x : ℝ) : U x ⊆ Set.Ioo (-radius x) (radius x) := by
    change openCover x ∩ Metric.ball 0 (radius x) ⊆ Set.Ioo (-radius x) (radius x)
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact Set.inter_subset_right
  have hUSmall (x : ℝ) : volume (U x) < 1 :=
    (measure_mono Set.inter_subset_left).trans_lt (hSmall x)
  obtain ⟨f, hf, hav⟩ := openCase U radius hUOpen hUBound hUSmall
  refine ⟨Set.range f, Set.infinite_range_of_injective hf, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hmem
  exact hav i j (fun h => hne (congrArg f h)) (hSets (f j) hmem)
