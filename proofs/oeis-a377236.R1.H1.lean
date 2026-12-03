import OMAReductions.R_oeis_a377236_R1

namespace OMA.GreedyRemainders

open OMA.S_oeis_a377236

private abbrev Extension := { a : ℕ → ℕ // Valid a }

-- The explicit even sequence and the greedy construction come from the parent reduction.
private theorem even_valid : Valid (fun i => 2 * i + 2) := by
  have hrem (i : ℕ) : remainder (fun j => 2 * j + 2) i = 2 * i + 2 :=
    Nat.mod_eq_of_lt (by dsimp; omega)
  refine ⟨?_, fun i => by dsimp; omega, ?_, ?_⟩
  · intro i j hij
    dsimp at hij
    omega
  · intro i j hij
    rw [hrem, hrem] at hij
    omega
  · intro i
    rw [hrem]
    have hd₁ : 2 ∣ 2 * (i + 2) + 2 := ⟨i + 3, by omega⟩
    have hd₂ : 2 ∣ 2 * i + 2 := ⟨i + 1, by omega⟩
    exact ⟨by omega, Nat.le_of_dvd (by positivity) (Nat.dvd_gcd hd₁ hd₂)⟩

private def possible (i : ℕ) (u : Extension) (m : ℕ) : Prop :=
  ∃ v : Extension, (∀ j < i, v.val j = u.val j) ∧ v.val i = m

private theorem possible_exists (i : ℕ) (u : Extension) : ∃ m, possible i u m :=
  ⟨u.val i, u, fun _ _ => rfl, rfl⟩

private noncomputable def nextExtension (i : ℕ) (u : Extension) : Extension := by
  classical
  exact Classical.choose (Nat.find_spec (possible_exists i u))

private theorem nextExtension_spec (i : ℕ) (u : Extension) :
    (∀ j < i, (nextExtension i u).val j = u.val j) ∧
    (∀ m, possible i u m → (nextExtension i u).val i ≤ m) := by
  classical
  have hs : possible i u (Nat.find (possible_exists i u)) := Nat.find_spec _
  have h := Classical.choose_spec hs
  refine ⟨h.1, fun m hm => ?_⟩
  exact h.2.le.trans (Nat.find_min' (possible_exists i u) hm)

private noncomputable def branch : ℕ → Extension
  | 0 => ⟨_, even_valid⟩
  | i + 1 => nextExtension i (branch i)

private noncomputable def sequence (j : ℕ) : ℕ :=
  (branch (j + 1)).val j

private theorem preserves {j N : ℕ} (hj : j < N) : (branch N).val j = sequence j := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : j = N
    · subst j
      rfl
    · exact ((nextExtension_spec N (branch N)).1 j (by omega)).trans (ih (by omega))

private theorem remainder_preserved {i N : ℕ} (hi : i + 1 < N) :
    remainder (branch N).val i = remainder sequence i := by
  unfold remainder
  rw [preserves (by omega : i < N), preserves hi]

private theorem sequence_valid : Valid sequence := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    let N := max i j + 1
    have hi : i < N := by dsimp [N]; omega
    have hj : j < N := by dsimp [N]; omega
    apply (branch N).property.1
    rw [preserves hi, preserves hj]
    exact hij
  · intro i
    exact (branch (i + 1)).property.2.1 i
  · intro i j hij
    let N := max i j + 2
    have hi : i + 1 < N := by dsimp [N]; omega
    have hj : j + 1 < N := by dsimp [N]; omega
    apply (branch N).property.2.2.1
    rwa [remainder_preserved hi, remainder_preserved hj]
  · intro i
    let N := i + 3
    have h := (branch N).property.2.2.2 i
    rwa [remainder_preserved (by dsimp [N]; omega), preserves (by dsimp [N]; omega)] at h

private theorem lex_least (b : ℕ → ℕ) (hb : Valid b) : sequence = b ∨ Earlier sequence b := by
  classical
  by_cases hab : sequence = b
  · exact Or.inl hab
  have hex : ∃ i, sequence i ≠ b i := by
    by_contra! he
    exact hab (funext he)
  let i := Nat.find hex
  have hne : sequence i ≠ b i := Nat.find_spec hex
  have hagree (j : ℕ) (hj : j < i) : sequence j = b j := by
    by_contra h
    exact Nat.find_min hex hj h
  refine Or.inr ⟨i, hagree, lt_of_le_of_ne ?_ hne⟩
  have hp : possible i (branch i) (b i) := by
    refine ⟨⟨b, hb⟩, ?_, rfl⟩
    intro j hj
    exact ((preserves hj).trans (hagree j hj)).symm
  exact (nextExtension_spec i (branch i)).2 (b i) hp

end OMA.GreedyRemainders

theorem OMA.solution : OMA.R_oeis_a377236_R1.H1 := by
  exact ⟨_, OMA.GreedyRemainders.sequence_valid, OMA.GreedyRemainders.lex_least⟩
