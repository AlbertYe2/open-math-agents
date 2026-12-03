import OMAReductions.R_oeis_a237839_R1

/-! Six qualifying values are forced by each eligible twin-prime lower endpoint. -/

namespace OMA.TwinCount

open Finset OMA.S_oeis_a237839

private theorem twin_lower_mod_six {p : ℕ} (h3 : 3 < p)
    (hp : p.Prime) (hp₂ : (p + 2).Prime) : p % 6 = 5 := by
  have hOdd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hn₁ : p % 3 ≠ 0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_iff_mod_eq_zero.mpr hz)
    omega
  have hn₂ : (p + 2) % 3 ≠ 0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp₂).mp
      (Nat.dvd_iff_mod_eq_zero.mpr hz)
    omega
  have hmod₂ : (p % 6) % 2 = 1 :=
    (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).trans hOdd
  have hmod₃ : (p % 6) % 3 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
  have hmod₃' : (p % 6 + 2) % 3 ≠ 0 := by
    rwa [Nat.add_mod (p % 6) 2 3, Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6), ← Nat.add_mod p 2 3]
  let r := p % 6
  have hr : r < 6 := Nat.mod_lt p (by decide)
  change r % 2 = 1 at hmod₂
  change r % 3 ≠ 0 at hmod₃
  change (r + 2) % 3 ≠ 0 at hmod₃'
  change r = 5
  interval_cases r <;> norm_num at *

theorem T_eq_first_six {p x : ℕ} (h3 : 3 < p) (hp : p.Prime) (hp₂ : (p + 2).Prime)
    (hpx : p ≤ x) (hxp : x ≤ p + 5) : T x = T p := by
  unfold T
  congr 1
  ext q
  simp only [mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hqx, hq, hq₂⟩
    refine ⟨?_, hq, hq₂⟩
    by_contra! hpq
    have hpm := twin_lower_mod_six h3 hp hp₂
    have hqm := twin_lower_mod_six (by omega) hq hq₂
    omega
  · rintro ⟨hqp, hq, hq₂⟩
    exact ⟨hqp.trans hpx, hq, hq₂⟩

/-- Full six-point plateaus beginning within the test interval at an eligible rank. -/
private def fullPlateauStarts (n : ℕ) : Finset ℕ :=
  (Icc n (n ^ 2 - 5)).filter
    (fun p => p.Prime ∧ (p + 2).Prime ∧ (T p).Prime ∧ (T p + 2).Prime)

theorem fullPlateau_lower_bound {n : ℕ} (hn : 5 ≤ n) :
    6 * (fullPlateauStarts n).card ≤
      ((Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card := by
  let F := fullPlateauStarts n
  let seg (p : ℕ) := Icc p (p + 5)
  have hsq : 5 ≤ n ^ 2 := by
    exact hn.trans (by simpa [pow_two] using Nat.le_mul_of_pos_right n (by omega : 0 < n))
  have hs : F.biUnion seg ⊆
      (Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime) := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hpn, hpprime, hp₂, ht, ht₂⟩ := mem_filter.mp hp
    have hpRange := mem_Icc.mp hpn
    have hxRange := mem_Icc.mp hx
    have hT := T_eq_first_six (by omega) hpprime hp₂ hxRange.1 hxRange.2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa [hT] using And.intro ht ht₂
  have hd : (F : Set ℕ).PairwiseDisjoint seg := by
    intro p hp q hq hne
    refine disjoint_left.mpr ?_
    intro x hxp hxq
    obtain ⟨hpRange, hpprime, hp₂, _, _⟩ := mem_filter.mp (show p ∈ F from hp)
    obtain ⟨hqRange, hqprime, hq₂, _, _⟩ := mem_filter.mp (show q ∈ F from hq)
    have hpLo := (mem_Icc.mp hpRange).1
    have hqLo := (mem_Icc.mp hqRange).1
    have hpSix := twin_lower_mod_six (by omega) hpprime hp₂
    have hqSix := twin_lower_mod_six (by omega) hqprime hq₂
    have hxp := mem_Icc.mp hxp
    have hxq := mem_Icc.mp hxq
    omega
  have hcard : (F.biUnion seg).card = 6 * F.card := by
    rw [card_biUnion hd]
    have hlen (p : ℕ) : (seg p).card = 6 := by
      rw [show seg p = Icc p (p + 5) from rfl, Nat.card_Icc]
      omega
    simp only [hlen, sum_const, nsmul_eq_mul]
    exact Nat.mul_comm _ _
  exact hcard ▸ card_le_card hs

end OMA.TwinCount

namespace OMA.TwinCount

open Finset OMA.S_oeis_a237839

private abbrev Twin (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime
private abbrev Eligible (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (T p).Prime ∧ (T p + 2).Prime

private theorem filtered_range_step (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    ((range (x + 1 + 1)).filter P).card =
      ((range (x + 1)).filter P).card + if P (x + 1) then 1 else 0 := by
  rw [Finset.range_add_one (n := x + 1), filter_insert]
  by_cases h : P (x + 1)
  · rw [if_pos h, card_insert_of_notMem (by simp), if_pos h]
  · rw [if_neg h, if_neg h, add_zero]

private theorem T_step (x : ℕ) :
    T (x + 1) = T x + if Twin (x + 1) then 1 else 0 :=
  filtered_range_step Twin x

/-- Counting twin-prime lower endpoints that themselves have a twin rank iterates the count. -/
theorem eligible_starts_through (x : ℕ) :
    ((range (x + 1)).filter Eligible).card = T (T x) := by
  induction x with
  | zero => decide
  | succ x ih =>
      rw [filtered_range_step, ih]
      by_cases h : Twin (x + 1)
      · have he : T (x + 1) = T x + 1 := by simp [T_step, h]
        have hiff : Eligible (x + 1) ↔ Twin (T x + 1) := by
          simp [Eligible, h.1, h.2, he]
        calc
          _ = T (T x) + if Twin (T x + 1) then 1 else 0 := by simp only [hiff]
          _ = T (T x + 1) := (T_step (T x)).symm
          _ = T (T (x + 1)) := congrArg T he.symm
      · have he : T (x + 1) = T x := by simp [T_step, h]
        have hno : ¬ Eligible (x + 1) := fun e => h ⟨e.1, e.2.1⟩
        rw [if_neg hno, add_zero]
        exact congrArg T he.symm

theorem full_plateau_starts_eq_nested {n : ℕ} (hn : 5 ≤ n) :
    (fullPlateauStarts n).card = T (T (n ^ 2 - 5)) - T (T (n - 1)) := by
  have hsq : n ≤ n ^ 2 - 5 + 1 := by
    have hm : 5 * n ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right n hn
    omega
  let x := n ^ 2 - 5
  have hs : (range n).filter Eligible ⊆ (range (x + 1)).filter Eligible := by
    exact filter_subset_filter _ (range_subset_range.mpr hsq)
  have he : fullPlateauStarts n =
      (range (x + 1)).filter Eligible \ (range n).filter Eligible := by
    ext p
    simp only [fullPlateauStarts, mem_filter, mem_Icc, mem_sdiff, mem_range, x, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpLo, hpHi⟩, hpE⟩
      exact ⟨⟨hpHi, hpE⟩, fun h => hpLo.not_gt h.1⟩
    · rintro ⟨⟨hpHi, hpE⟩, hnot⟩
      refine ⟨⟨?_, hpHi⟩, hpE⟩
      by_contra! h
      exact hnot ⟨h, hpE⟩
  have hlo : ((range n).filter Eligible).card = T (T (n - 1)) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using eligible_starts_through (n - 1)
  rw [he, card_sdiff_of_subset hs, hlo, eligible_starts_through]

/-- A sufficient lower bound expressed using two nested twin-prime counts. -/
theorem good_count_lower_bound_from_nested {n : ℕ} (hn : 5 ≤ n) :
    6 * (T (T (n ^ 2 - 5)) - T (T (n - 1))) ≤
      ((Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card := by
  rw [← full_plateau_starts_eq_nested hn]
  exact fullPlateau_lower_bound hn

end OMA.TwinCount

namespace OMA.R_oeis_a237839_R1_H2_R1

open OMA.S_oeis_a237839

/-- The initial interval, through the last index where the six-point estimate is insufficient
in the exact external search through 50,000. -/
def H1 : Prop :=
  ∀ n : ℕ, 104 < n → n ≤ 25772 →
    4 * n < ((Finset.Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card

/-- For larger indices it suffices to count full six-point plateaus at eligible twin ranks. -/
def H2 : Prop :=
  ∀ n : ℕ, 25772 < n → 4 * n < 6 * (T (T (n ^ 2 - 5)) - T (T (n - 1)))

theorem main : H1 → H2 → OMA.R_oeis_a237839_R1.H2 := by
  intro initial later n hn
  by_cases hsmall : n ≤ 25772
  · exact initial n hn hsmall
  · exact (later n (by omega)).trans_le
      (OMA.TwinCount.good_count_lower_bound_from_nested (by omega))

end OMA.R_oeis_a237839_R1_H2_R1
