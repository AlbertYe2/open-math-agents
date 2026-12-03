import OMAReductions.R_oeis_a069197_R1

-- Credit: @AlbertYe2

/-! A finite certificate for short coprime cycles of the Collatz–Fibonacci recurrence. -/

namespace OMA.A069197

/-- A positive coprime solution of the ratio equation fixes both coordinates. -/
theorem coprime_scale {x y b gap : ℕ} (hx : 0 < x) (hb : 0 < b)
    (hxy : x.Coprime y) (h : gap * x = b * y) :
    x = b / b.gcd gap ∧ y = gap / b.gcd gap := by
  have hxby : x ∣ b * y := h ▸ Nat.dvd_mul_left x gap
  obtain ⟨t, rfl⟩ := hxy.dvd_of_dvd_mul_right hxby
  have ht : 0 < t := Nat.pos_of_mul_pos_left hb
  have hgap : gap = y * t := by
    apply Nat.eq_of_mul_eq_mul_right hx
    exact h.trans (by ac_rfl)
  rw [hgap, Nat.gcd_mul_right, hxy.gcd_eq_one]
  simp [ht]

end OMA.A069197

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

namespace OMA.A069197.ShortCycles

open OMA.S_oeis_a069197 OMA.R_oeis_a069197_R1

private structure MatrixCode where
  xx : ℕ
  xy : ℕ
  yx : ℕ
  yy : ℕ
  den : ℕ

private def MatrixCode.next (s : MatrixCode) (d : ℕ) : MatrixCode :=
  ⟨d * s.yx, d * s.yy, s.xx + s.yx, s.xy + s.yy, d * s.den⟩

private def initialCode : MatrixCode := ⟨1, 0, 0, 1, 1⟩

private inductive Reaches : ℕ → MatrixCode → MatrixCode → Prop
  | zero (s : MatrixCode) : Reaches 0 s s
  | cons {n d : ℕ} {s r : MatrixCode} :
      d ∈ [1, 2, 3] → Reaches n (s.next d) r → Reaches (n + 1) s r

private theorem Reaches.snoc {n d : ℕ} {s r : MatrixCode}
    (h : Reaches n s r) (hd : d ∈ [1, 2, 3]) : Reaches (n + 1) s (r.next d) := by
  induction h with
  | zero s => exact .cons hd (.zero _)
  | cons hd' _ ih => exact .cons hd' ih

private def verifyDescendants (ok : MatrixCode → Bool) : ℕ → MatrixCode → Bool
  | 0, s => ok s
  | n + 1, s => verifyDescendants ok n (s.next 1) &&
      verifyDescendants ok n (s.next 2) && verifyDescendants ok n (s.next 3)

private theorem Reaches.verify {ok : MatrixCode → Bool} {n : ℕ} {s r : MatrixCode}
    (h : Reaches n s r) (hv : verifyDescendants ok n s = true) : ok r = true := by
  induction h with
  | zero s => exact hv
  | cons hd _ ih =>
      simp only [verifyDescendants, Bool.and_eq_true] at hv
      simp at hd
      rcases hd with rfl | rfl | rfl <;> exact ih (by tauto)

private def advance (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p
  | k + 1 => let q := advance p k; (q.2, step (q.1 + q.2))

private theorem step_multiplier (s : ℕ) :
    ∃ d ∈ [1, 2, 3], s = d * step s := by
  unfold step
  split_ifs with h₃ h₂
  · exact ⟨3, by simp, (Nat.mul_div_cancel' h₃).symm⟩
  · exact ⟨2, by simp, (Nat.mul_div_cancel' h₂).symm⟩
  · exact ⟨1, by simp, by simp⟩

private def determinant (s : MatrixCode) : ℤ :=
  (s.xx : ℤ) * s.yy - (s.xy : ℤ) * s.yx

private theorem det_next (s : MatrixCode) (d : ℕ) :
    determinant (s.next d) = -(d : ℤ) * determinant s := by
  simp only [MatrixCode.next, determinant, Nat.cast_mul, Nat.cast_add]
  ring

private theorem code_for_advance (x y n : ℕ) :
    ∃ s, Reaches n initialCode s ∧ 0 < s.yy ∧ (0 < n → 0 < s.xy) ∧
      0 < s.den ∧ determinant s = (-1 : ℤ) ^ n * s.den ∧
      s.xx * x + s.xy * y = s.den * (advance (x, y) n).1 ∧
      s.yx * x + s.yy * y = s.den * (advance (x, y) n).2 := by
  induction n with
  | zero =>
      refine ⟨initialCode, .zero _, by decide, by omega, by decide, by decide, ?_⟩
      simp [advance, initialCode]
  | succ n ih =>
      obtain ⟨s, hs, hyy, _, hden, hdet, hleft, hright⟩ := ih
      obtain ⟨d, hd, hmult⟩ := step_multiplier ((advance (x, y) n).1 + (advance (x, y) n).2)
      have hdpos : 0 < d := by simp at hd; omega
      refine ⟨s.next d, hs.snoc hd, by exact (Nat.le_add_left _ _).trans_lt' hyy,
        fun _ => Nat.mul_pos hdpos hyy, Nat.mul_pos hdpos hden, ?_, ?_, ?_⟩
      · rw [det_next, hdet, pow_succ]
        simp only [MatrixCode.next, Nat.cast_mul]
        ring
      · change d * s.yx * x + d * s.yy * y = (d * s.den) * (advance (x, y) n).2
        rw [show d * s.yx * x + d * s.yy * y = d * (s.yx * x + s.yy * y) by ring, hright]
        ring
      · change (s.xx + s.yx) * x + (s.xy + s.yy) * y =
          (d * s.den) * step ((advance (x, y) n).1 + (advance (x, y) n).2)
        calc
          _ = (s.xx * x + s.xy * y) + (s.yx * x + s.yy * y) := by ring
          _ = s.den * ((advance (x, y) n).1 + (advance (x, y) n).2) := by
            rw [hleft, hright, Nat.mul_add]
          _ = s.den * (d * step ((advance (x, y) n).1 + (advance (x, y) n).2)) :=
            congrArg (s.den * ·) hmult
          _ = _ := by ring

private def normalizedPair (s : MatrixCode) : ℕ × ℕ :=
  let gap := s.den - s.xx
  let divisor := s.xy.gcd gap
  (s.xy / divisor, gap / divisor)

private def shortPairs : List (ℕ × ℕ) :=
  [(1, 1), (4, 3), (3, 7), (7, 5), (5, 4),
    (32, 33), (33, 65), (65, 49), (49, 38), (38, 29), (29, 67), (67, 32)]

private def correctTrace (t : ℕ) (s : MatrixCode) : Prop :=
  (s.xx : ℤ) + s.yy = (s.den : ℤ) + (-1 : ℤ) ^ t

private def checkedState (t : ℕ) (s : MatrixCode) : Bool :=
  if _ : (s.xx : ℤ) + s.yy = (s.den : ℤ) + (-1 : ℤ) ^ t then
    let p := normalizedPair s
    (p.1 == 0) || (p.2 == 0) || (advance p t != p) || shortPairs.contains p
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem short_matrix_check : ∀ t : Fin 10,
    verifyDescendants (checkedState t.val) t.val initialCode = true := by
  intro t
  fin_cases t <;> rfl

private theorem trace_of_fixed {s : MatrixCode} {t x y : ℕ} (hx : 0 < x)
    (hden : 0 < s.den) (hdet : determinant s = (-1 : ℤ) ^ t * s.den)
    (hl : s.xx * x + s.xy * y = s.den * x) (hr : s.yx * x + s.yy * y = s.den * y) :
    correctTrace t s := by
  have hL : ((s.xx : ℤ) - s.den) * x + s.xy * (y : ℤ) = 0 := by
    have he : (s.xx : ℤ) * x + s.xy * (y : ℤ) = s.den * (x : ℤ) := by exact_mod_cast hl
    linarith only [he, sub_mul (s.xx : ℤ) s.den x]
  have hR : (s.yx : ℤ) * x + ((s.yy : ℤ) - s.den) * y = 0 := by
    have he : (s.yx : ℤ) * x + s.yy * (y : ℤ) = s.den * (y : ℤ) := by exact_mod_cast hr
    linarith only [he, sub_mul (s.yy : ℤ) s.den y]
  have hzero : (((s.xx : ℤ) - s.den) * ((s.yy : ℤ) - s.den) - s.xy * (s.yx : ℤ)) * x = 0 := by
    calc
      _ = ((s.yy : ℤ) - s.den) * (((s.xx : ℤ) - s.den) * x + s.xy * (y : ℤ)) -
        s.xy * ((s.yx : ℤ) * x + ((s.yy : ℤ) - s.den) * y) := by ring
      _ = 0 := by rw [hL, hR]; ring
  have hx' : (x : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hfixed := (mul_eq_zero.mp hzero).resolve_right hx'
  have hd' : (s.den : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left hd'
  calc
    (s.den : ℤ) * ((s.xx : ℤ) + s.yy - ((s.den : ℤ) + (-1 : ℤ) ^ t)) =
        determinant s - (-1 : ℤ) ^ t * s.den -
          (((s.xx : ℤ) - s.den) * ((s.yy : ℤ) - s.den) - s.xy * (s.yx : ℤ)) := by
            unfold determinant
            ring
    _ = 0 := by rw [hdet, hfixed]; ring

private theorem normalized_of_fixed {x y t : ℕ} (ht : 0 < t) (hx : 0 < x)
    (hcop : x.Coprime y) (hp : advance (x, y) t = (x, y)) :
    ∃ s, Reaches t initialCode s ∧ correctTrace t s ∧ normalizedPair s = (x, y) := by
  obtain ⟨s, hs, _, hxy, hden, hdet, hl, hr⟩ := code_for_advance x y t
  have hb := hxy ht
  rw [hp] at hl hr
  change s.xx * x + s.xy * y = s.den * x at hl
  have hxx : s.xx ≤ s.den := by
    apply Nat.le_of_mul_le_mul_right _ hx
    omega
  have hg : (s.den - s.xx) * x = s.xy * y := by
    rw [Nat.sub_mul]
    omega
  obtain ⟨hfirst, hsecond⟩ := OMA.A069197.coprime_scale hx hb hcop hg
  exact ⟨s, hs, trace_of_fixed hx hden hdet hl hr, Prod.ext hfirst.symm hsecond.symm⟩

private theorem short_cycle_classification {x y t : ℕ} (htlo : 2 ≤ t) (hthi : t < 10)
    (hx : 0 < x) (hy : 0 < y) (hcop : x.Coprime y)
    (hp : advance (x, y) t = (x, y)) : (x, y) ∈ shortPairs := by
  obtain ⟨s, hs, htrace, hn⟩ := normalized_of_fixed (by omega) hx hcop hp
  have allOk := short_matrix_check ⟨t, hthi⟩
  have memberOk := hs.verify allOk
  unfold correctTrace at htrace
  simpa [checkedState, htrace, hn, hp, Nat.ne_of_gt hx, Nat.ne_of_gt hy] using memberOk

private theorem advance_actual_pair (N t : ℕ) :
    advance (a (N + 2), a (N + 3)) t = (a (N + t + 2), a (N + t + 3)) := by
  induction t with
  | zero => simp [advance]
  | succ t ih =>
      rw [advance, ih]
      change (a (N + t + 3), step (a (N + t + 2) + a (N + t + 3))) =
        (a (N + t + 3), a (N + t + 4))
      rw [show a (N + t + 4) = step (a (N + t + 3) + a (N + t + 2)) by
        exact a_rec (N + t + 1), Nat.add_comm (a (N + t + 2)) (a (N + t + 3))]

end OMA.A069197.ShortCycles

namespace OMA.R_oeis_a069197_R1_H2_R1

open OMA.S_oeis_a069197 OMA.A069197.ShortCycles

/-- The orbit avoids the two nonconstant coprime cycles of period below ten. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (a n, a (n + 1)) ∉ ([(4, 3), (3, 7), (7, 5), (5, 4),
      (32, 33), (33, 65), (65, 49), (49, 38), (38, 29), (29, 67), (67, 32)] : List (ℕ × ℕ))

/-- The orbit has no eventual period of length ten or more. -/
def H2 : Prop :=
  ∀ N T : ℕ, 10 ≤ T → ∃ n ≥ N, a (n + T) ≠ a n

theorem main : H1 → H2 → OMA.R_oeis_a069197_R1.H2 := by
  intro hshort hlong N t ht
  by_cases hbig : 10 ≤ t
  · exact hlong N t hbig
  · by_contra! hper
    have hfixed : advance (a (N + 2), a (N + 3)) t = (a (N + 2), a (N + 3)) := by
      rw [advance_actual_pair]
      apply Prod.ext
      · exact (congrArg a (by omega : N + t + 2 = N + 2 + t)).trans (hper (N + 2) (by omega))
      · exact (congrArg a (by omega : N + t + 3 = N + 3 + t)).trans (hper (N + 3) (by omega))
    have hv := OMA.A069197.tail_lower_bounds N
    have hc : (a (N + 2)).Coprime (a (N + 3)) := by
      exact OMA.A069197.adjacent_common_divisor (N + 1) _
        (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hlisted := short_cycle_classification ht (by omega) (by omega) (by omega) hc hfixed
    rw [shortPairs, List.mem_cons] at hlisted
    rcases hlisted with hfixedPoint | hcycle
    · have hone := congrArg Prod.fst hfixedPoint
      change a (N + 2) = 1 at hone
      omega
    · exact hshort (N + 2) (by omega) hcycle

end OMA.R_oeis_a069197_R1_H2_R1
