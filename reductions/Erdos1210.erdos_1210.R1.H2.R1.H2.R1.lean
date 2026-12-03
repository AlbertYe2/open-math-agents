import OMAReductions.R_Erdos1210_erdos_1210_R1_H2_R1

-- Credit: @AlbertYe2

/-! Separate the reciprocal terms paid for by prime divisors of the common endpoint. -/


namespace OMA.ReciprocalSums

/-- Terms sharing a prime with `n` are bounded by the reciprocal sum over prime divisors
of `n` below `n`, since each prime can divide at most one difference. -/
theorem shared_prime_bound (n : ℕ) (B : Finset ℕ) (hB : ∀ b ∈ B, 2 ≤ b ∧ b < n)
    (hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y))
    (hshared : ∀ b ∈ B, ¬ b.Coprime n) :
    ∑ b ∈ B, (1 : ℚ) / b ≤
      ∑ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ p ∣ n), (1 : ℚ) / p := by
  let f (b : ℕ) := (b.gcd n).minFac
  have prime {b : ℕ} (hb : b ∈ B) : (f b).Prime := Nat.minFac_prime (hshared b hb)
  have dvd_left (b : ℕ) : f b ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left b n)
  have dvd_right (b : ℕ) : f b ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right b n)
  have dvd_diff (b : ℕ) : f b ∣ n - b := Nat.dvd_sub (dvd_right b) (dvd_left b)
  have le_self {b : ℕ} (hb : b ∈ B) : f b ≤ b :=
    Nat.le_of_dvd (by have h := (hB b hb).1; omega) (dvd_left b)
  have hinj : Set.InjOn f B := by
    intro x hx y hy heq
    by_contra hne
    have hd : f x ∣ n - y := heq ▸ dvd_diff y
    exact (prime hx).ne_one (Nat.eq_one_of_dvd_coprimes (hpair x hx y hy hne) (dvd_diff x) hd)
  have hsub : B.image f ⊆ (Finset.range n).filter (fun p => p.Prime ∧ p ∣ n) := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((le_self hb).trans_lt (hB b hb).2),
      prime hb, dvd_right b⟩
  calc
    ∑ b ∈ B, (1 : ℚ) / b ≤ ∑ b ∈ B, (1 : ℚ) / f b := by
      apply Finset.sum_le_sum
      intro b hb
      exact one_div_le_one_div_of_le (by exact_mod_cast (prime hb).pos) (by exact_mod_cast le_self hb)
    _ = ∑ p ∈ B.image f, (1 : ℚ) / p := by rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

end OMA.ReciprocalSums

namespace OMA.R_Erdos1210_erdos_1210_R1_H2_R1_H2_R1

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

private theorem cleared_of_reciprocal (B S : Finset ℕ) (C : ℕ)
    (hB : ∀ b ∈ B, 0 < b) (hS : ∀ p ∈ S, 0 < p)
    (h : (∑ b ∈ B, (1 : ℚ) / b) ≤ (∑ p ∈ S, (1 : ℚ) / p) + (C : ℚ)) :
    let P : ℕ := ∏ b ∈ B, b
    let Q : ℕ := ∏ p ∈ S, p
    Q * (∑ b ∈ B, P / b) ≤ P * (∑ p ∈ S, Q / p) + C * P * Q := by
  let P : ℕ := ∏ b ∈ B, b
  let Q : ℕ := ∏ p ∈ S, p
  change Q * (∑ b ∈ B, P / b) ≤ P * (∑ p ∈ S, Q / p) + C * P * Q
  have hcast : (Q : ℚ) * ((∑ b ∈ B, P / b : ℕ) : ℚ) ≤
      (P : ℚ) * ((∑ p ∈ S, Q / p : ℕ) : ℚ) + (C : ℚ) * P * Q := by
    rw [show ((∑ b ∈ B, P / b : ℕ) : ℚ) =
      (P : ℚ) * ∑ b ∈ B, (1 : ℚ) / b from reciprocal_sum_mul_prod B hB,
      show ((∑ p ∈ S, Q / p : ℕ) : ℚ) =
        (Q : ℚ) * ∑ p ∈ S, (1 : ℚ) / p from reciprocal_sum_mul_prod S hS]
    calc
      _ = ((P : ℚ) * Q) * (∑ b ∈ B, (1 : ℚ) / b) := by ring
      _ ≤ ((P : ℚ) * Q) * ((∑ p ∈ S, (1 : ℚ) / p) + C) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  exact_mod_cast hcast

/-- The reciprocal bound when the common endpoint is prime. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, n.Prime → ∀ B : Finset ℕ,
    (∀ b ∈ B, 2 ≤ b ∧ b < n) →
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y)) →
    (∑ b ∈ B, (1 : ℚ) / b) ≤
      (∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / p) + (C : ℚ)

/-- For a nonprime endpoint, the remaining offsets and the comparison primes are coprime
to that endpoint. The other offsets are charged to distinct prime divisors of the endpoint. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ¬ n.Prime → ∀ B : Finset ℕ,
    (∀ b ∈ B, 2 ≤ b ∧ b < n) →
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y)) →
    (∀ b ∈ B, b.Coprime n) →
    (∑ b ∈ B, (1 : ℚ) / b) ≤
      (∑ p ∈ (range n).filter (fun p => p.Prime ∧ ¬ p ∣ n), (1 : ℚ) / p) + (C : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos1210_erdos_1210_R1_H2_R1.H2 := by
  classical
  intro hprime hother
  obtain ⟨C₁, hc₁⟩ := hprime
  obtain ⟨C₂, hc₂⟩ := hother
  refine ⟨C₁ + C₂, ?_⟩
  intro n B hB hcop
  let S := (range n).filter Nat.Prime
  have hs : ∀ p ∈ S, 0 < p := fun p hp => (mem_filter.mp hp).2.pos
  have hb : ∀ b ∈ B, 0 < b := fun b hb => lt_of_lt_of_le (by decide) (hB b hb).1
  apply cleared_of_reciprocal B S (C₁ + C₂) hb hs
  by_cases hnp : n.Prime
  · linarith only [hc₁ n hnp B hB hcop, Nat.cast_add (R := ℚ) C₁ C₂, (show (0 : ℚ) ≤ (C₂ : ℚ) by positivity)]
  · let T := B.filter (fun b => b.Coprime n)
    let R := B.filter (fun b => ¬ b.Coprime n)
    have hTsub : T ⊆ B := filter_subset _ _
    have hRsub : R ⊆ B := filter_subset _ _
    have hT := hc₂ n hnp T (fun b hb => hB b (hTsub hb))
      (fun x hx y hy hxy => hcop x (hTsub hx) y (hTsub hy) hxy)
      (fun b hb => (mem_filter.mp hb).2)
    have hR := OMA.ReciprocalSums.shared_prime_bound n R (fun b hb => hB b (hRsub hb))
      (fun x hx y hy hxy => hcop x (hRsub hx) y (hRsub hy) hxy)
      (fun b hb => (mem_filter.mp hb).2)
    have hBsplit : (∑ b ∈ T, (1 : ℚ) / b) + (∑ b ∈ R, (1 : ℚ) / b) =
        ∑ b ∈ B, (1 : ℚ) / b := by
      simpa [T, R] using sum_filter_add_sum_filter_not (s := B) (fun b => b.Coprime n)
        (fun b => (1 : ℚ) / b)
    have hSsplit : (∑ p ∈ (range n).filter (fun p => p.Prime ∧ p ∣ n), (1 : ℚ) / p) +
        (∑ p ∈ (range n).filter (fun p => p.Prime ∧ ¬ p ∣ n), (1 : ℚ) / p) =
        ∑ p ∈ S, (1 : ℚ) / p := by
      simpa [S, filter_filter] using sum_filter_add_sum_filter_not (s := S) (fun p => p ∣ n)
        (fun p => (1 : ℚ) / p)
    calc
      _ = (∑ b ∈ T, (1 : ℚ) / b) + (∑ b ∈ R, (1 : ℚ) / b) := hBsplit.symm
      _ ≤ ((∑ p ∈ (range n).filter (fun p => p.Prime ∧ ¬ p ∣ n), (1 : ℚ) / p) + C₂) +
          (∑ p ∈ (range n).filter (fun p => p.Prime ∧ p ∣ n), (1 : ℚ) / p) :=
        add_le_add hT hR
      _ = (∑ p ∈ S, (1 : ℚ) / p) + (C₂ : ℚ) := by linarith only [hSsplit]
      _ ≤ _ := by
        push_cast
        linarith only [(show (0 : ℚ) ≤ (C₁ : ℚ) by positivity)]

end OMA.R_Erdos1210_erdos_1210_R1_H2_R1_H2_R1
