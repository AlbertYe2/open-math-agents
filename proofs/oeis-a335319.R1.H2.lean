import OMAReductions.R_oeis_a335319_R1

import Mathlib

/-! Machine-checked interval evaluation of the numerical zeta approximation.
The positive-average Euler acceleration is due to @NOELOO6 in PR #72634.
The certificate uses 384 terms and an outward-rounded grid of spacing 10^-130. -/

namespace OMA.TotientDigits

def exponents : List ℤ := [0,0,1,1,1,1,0,0,-1,-1,-1,0,0,1,1,0,0,-1,-1,-1,0,1,2,2,1,-1,-3,-3,-3,0,3,5,5,2,-2,-7,-8,-6,1,8,14,13,4,-8,-21,-24,-17,3,25,40,37,12,-25,-60,-68,-44,15,80,120,105,26,-87,-188,-209,-125,56,253,368,310,60,-289,-584,-630,-345,223,826,1146,920,111,-990,-1870]
def exponent (s : ℕ) : ℤ := exponents[s]?.getD 0

end OMA.TotientDigits
namespace OMA.TotientDigits.Grid

structure Interval where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr, Inhabited

def contains (S : ℕ) (i : Interval) (x : ℝ) : Prop :=
  (i.lo : ℝ) / S ≤ x ∧ x ≤ (i.hi : ℝ) / S

def ceilQuot (a b : ℕ) : ℕ := (a + b - 1) / b

def one (S : ℕ) : Interval := ⟨S, S⟩

def add (i j : Interval) : Interval := ⟨i.lo + j.lo, i.hi + j.hi⟩

def divideNat (i : Interval) (d : ℕ) : Interval :=
  ⟨i.lo / d, ceilQuot i.hi d⟩

def enclosure (S a b : ℕ) : Interval := divideNat ⟨a * S, a * S⟩ b

def mul (S : ℕ) (i j : Interval) : Interval :=
  ⟨i.lo * j.lo / S, ceilQuot (i.hi * j.hi) S⟩

def inv (S : ℕ) (i : Interval) : Interval :=
  ⟨S ^ 2 / i.hi, ceilQuot (S ^ 2) i.lo⟩

private theorem floor_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).2
  exact_mod_cast Nat.div_mul_le_self a b

private theorem le_ceil (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (ceilQuot a b : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).2
  have h : a ≤ b * ceilQuot a b := (ceilDiv_le_iff_le_mul hb).mp
    (show a ⌈/⌉ b ≤ a ⌈/⌉ b from le_rfl)
  rw [Nat.mul_comm] at h
  exact_mod_cast h

theorem contains_nonneg {S : ℕ} {i : Interval} {x : ℝ} (h : contains S i x) :
    0 ≤ x := (by positivity : 0 ≤ (i.lo : ℝ) / S).trans h.1

theorem contains_one {S : ℕ} (hS : 0 < S) : contains S (one S) 1 := by
  simp [contains, one, (by exact_mod_cast hS.ne' : (S : ℝ) ≠ 0)]

theorem contains_add {S : ℕ} (_hS : 0 < S) {i j : Interval} {x y : ℝ}
    (hx : contains S i x) (hy : contains S j y) : contains S (add i j) (x + y) := by
  simpa [contains, add, add_div] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem contains_divideNat {S : ℕ} (hS : 0 < S) {i : Interval} {d : ℕ}
    {x : ℝ} (hx : contains S i x) (hd : 0 < d) :
    contains S (divideNat i d) (x / d) := by
  have hSr : 0 ≤ (S : ℝ) := by positivity
  have hdr : 0 ≤ (d : ℝ) := by positivity
  constructor
  · calc
      ((i.lo / d : ℕ) : ℝ) / S ≤ ((i.lo : ℝ) / d) / S :=
        div_le_div_of_nonneg_right (floor_le _ _ hd) hSr
      _ = ((i.lo : ℝ) / S) / d := by ring
      _ ≤ x / d := div_le_div_of_nonneg_right hx.1 hdr
  · calc
      x / d ≤ ((i.hi : ℝ) / S) / d := div_le_div_of_nonneg_right hx.2 hdr
      _ = ((i.hi : ℝ) / d) / S := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_ceil _ _ hd) hSr

theorem contains_enclosure {S : ℕ} (hS : 0 < S) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    contains S (enclosure S a b) ((a : ℝ) / b) := by
  apply contains_divideNat hS _ hb
  simp [contains, (by exact_mod_cast hS.ne' : (S : ℝ) ≠ 0)]

theorem contains_mul {S : ℕ} (hS : 0 < S) {i j : Interval} {x y : ℝ}
    (hx : contains S i x) (hy : contains S j y) : contains S (mul S i j) (x * y) := by
  have hSr : 0 ≤ (S : ℝ) := by positivity
  constructor
  · calc
      ((i.lo * j.lo / S : ℕ) : ℝ) / S ≤ (((i.lo * j.lo : ℕ) : ℝ) / S) / S :=
        div_le_div_of_nonneg_right (floor_le _ _ hS) hSr
      _ = ((i.lo : ℝ) / S) * ((j.lo : ℝ) / S) := by push_cast; ring
      _ ≤ x * y := mul_le_mul hx.1 hy.1 (by positivity) (contains_nonneg hx)
  · calc
      x * y ≤ ((i.hi : ℝ) / S) * ((j.hi : ℝ) / S) :=
        mul_le_mul hx.2 hy.2 (contains_nonneg hy) (by positivity)
      _ = (((i.hi * j.hi : ℕ) : ℝ) / S) / S := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_ceil _ _ hS) hSr

theorem contains_inv {S : ℕ} (hS : 0 < S) {i : Interval} {x : ℝ}
    (hx : contains S i x) (hlo : 0 < i.lo) : contains S (inv S i) x⁻¹ := by
  have hSr : 0 < (S : ℝ) := by exact_mod_cast hS
  have hloor : 0 < (i.lo : ℝ) / S := by positivity
  have hxpos := hloor.trans_le hx.1
  have hhir : 0 < (i.hi : ℝ) := (div_pos_iff_of_pos_right hSr).1 (hxpos.trans_le hx.2)
  have hhi : 0 < i.hi := by exact_mod_cast hhir
  have cancel (b : ℕ) (hb : 0 < b) :
      (((S ^ 2 : ℕ) : ℝ) / b) / S = ((b : ℝ) / S)⁻¹ := by
    push_cast
    field_simp [hSr.ne', (by exact_mod_cast hb.ne' : (b : ℝ) ≠ 0)]
  constructor
  · calc
      ((S ^ 2 / i.hi : ℕ) : ℝ) / S ≤ (((S ^ 2 : ℕ) : ℝ) / i.hi) / S :=
        div_le_div_of_nonneg_right (floor_le _ _ hhi) hSr.le
      _ = ((i.hi : ℝ) / S)⁻¹ := cancel _ hhi
      _ ≤ x⁻¹ := inv_anti₀ hxpos hx.2
  · calc
      x⁻¹ ≤ ((i.lo : ℝ) / S)⁻¹ := inv_anti₀ hloor hx.1
      _ = (((S ^ 2 : ℕ) : ℝ) / i.lo) / S := (cancel _ hlo).symm
      _ ≤ _ := div_le_div_of_nonneg_right (le_ceil _ _ hlo) hSr.le

private def powLoop (S : ℕ) : ℕ → ℕ → Interval → Interval → Interval
  | 0, _, _, acc => acc
  | fuel + 1, e, i, acc => powLoop S fuel (e / 2) (mul S i i)
      (if e % 2 = 0 then acc else mul S acc i)

def powNat (S : ℕ) (i : Interval) (n : ℕ) : Interval :=
  powLoop S (n.log2 + 1) n i (one S)

def powInt (S : ℕ) (i : Interval) : ℤ → Interval
  | .ofNat n => powNat S i n
  | .negSucc n => powNat S (inv S i) (n + 1)

private theorem contains_powLoop {S : ℕ} (hS : 0 < S) (fuel e : ℕ)
    (he : e < 2 ^ fuel) {i acc : Interval} {x z : ℝ}
    (hx : contains S i x) (hz : contains S acc z) :
    contains S (powLoop S fuel e i acc) (z * x ^ e) := by
  induction fuel generalizing e x z i acc with
  | zero =>
    have : e = 0 := by simpa using he
    simpa [this, powLoop] using hz
  | succ fuel ih =>
    have half : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
    have hs : contains S (mul S i i) (x ^ 2) := by
      simpa only [pow_two] using contains_mul hS hx hx
    by_cases h : e % 2 = 0
    · simpa only [powLoop, if_pos h, ← pow_mul, show 2 * (e / 2) = e by omega] using
        ih (e / 2) half hs hz
    · have h₁ : 2 * (e / 2) + 1 = e := by omega
      have hh := ih (e / 2) half hs (contains_mul hS hz hx)
      rw [← pow_mul] at hh
      have hz' : (z * x) * x ^ (2 * (e / 2)) = z * x ^ e := by
        calc
          _ = z * x ^ (2 * (e / 2) + 1) := by rw [pow_succ]; ring
          _ = _ := by rw [h₁]
      simpa only [powLoop, if_neg h, hz'] using hh

theorem contains_powNat {S : ℕ} (hS : 0 < S) {i : Interval} {x : ℝ}
    (hx : contains S i x) (n : ℕ) : contains S (powNat S i n) (x ^ n) := by
  have h : n < 2 ^ (n.log2 + 1) := by
    by_cases hn : n = 0
    · simp [hn]
    · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  simpa [powNat] using contains_powLoop hS _ _ h hx (contains_one hS)

theorem contains_powInt {S : ℕ} (hS : 0 < S) {i : Interval} {x : ℝ}
    (hx : contains S i x) (hlo : 0 < i.lo) (k : ℤ) :
    contains S (powInt S i k) (x ^ k) := by
  cases k with
  | ofNat n => simpa [powInt] using contains_powNat hS hx n
  | negSucc n =>
    simpa [powInt, zpow_negSucc, inv_pow] using contains_powNat hS (contains_inv hS hx hlo) (n+1)

end OMA.TotientDigits.Grid

namespace OMA.TotientDigits

noncomputable def zetaNat (s : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^s

noncomputable def etaTerm (s j : ℕ) : ℝ :=
  (-1 : ℝ)^j * (1 / ((j+1 : ℕ) : ℝ)^s)

noncomputable def diff (s k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (Nat.choose k j : ℝ) * etaTerm s j

noncomputable def etaSum (s : ℕ) : ℝ :=
  ∑' k : ℕ, (1/2 : ℝ)^(k+1) * diff s k

end OMA.TotientDigits

namespace OMA.TotientDigits

open Finset

-- The positive-average recurrence follows the argument of @NOELOO6 on PR #72634.
private theorem hockey (k j : ℕ) :
    ∑ i ∈ range (k+1), i.choose j = (k+1).choose (j+1) := by
  induction k with
  | zero => cases j <;> simp [Nat.choose]
  | succ k ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (k+1) j]; exact Nat.add_comm _ _

private theorem sum_diff (s k : ℕ) :
    ∑ i ∈ range (k+1), diff s i =
      ∑ j ∈ range (k+1), ((k+1).choose (j+1) : ℝ)*etaTerm s j := by
  have pad (i : ℕ) (hi : i ∈ range (k+1)) : diff s i =
      ∑ j ∈ range (k+1), (i.choose j : ℝ)*etaTerm s j := by
    unfold diff
    apply sum_subset (range_mono (by simpa using hi : i+1 ≤ k+1))
    intro j _ hj
    have hij : i < j := by simpa using hj
    simp [Nat.choose_eq_zero_of_lt hij]
  calc
    _ = ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), (i.choose j : ℝ)*etaTerm s j :=
      sum_congr rfl pad
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_mul]
      congr 1
      exact_mod_cast hockey k j

private theorem etaTerm_succ_mul (s j : ℕ) :
    ((j+1 : ℕ) : ℝ) * etaTerm (s+1) j = etaTerm s j := by
  have hj : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold etaTerm
  rw [pow_succ]
  field_simp

theorem diff_succ (s k : ℕ) :
    diff (s+1) k = (∑ j ∈ range (k+1), diff s j) / ((k+1 : ℕ) : ℝ) := by
  apply (eq_div_iff (by positivity : ((k+1 : ℕ) : ℝ) ≠ 0)).mpr
  rw [sum_diff s k, diff, sum_mul]
  apply sum_congr rfl
  intro j _
  have hc : ((k+1 : ℕ) : ℝ)*(k.choose j : ℝ) =
      ((k+1).choose (j+1) : ℝ)*((j+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k j
  calc
    _ = (((k+1 : ℕ) : ℝ)*(k.choose j : ℝ))*etaTerm (s+1) j := by ring
    _ = _ := by rw [hc, mul_assoc, etaTerm_succ_mul]

private theorem diff_zero (k : ℕ) : diff 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [diff, etaTerm]
  · rw [if_neg hk]
    have h := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose_of_ne hk)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_zero] at h
    simpa only [diff, etaTerm, pow_zero, div_one, mul_one, one_mul, mul_comm] using h

theorem diff_one (k : ℕ) : diff 1 k = 1 / ((k+1 : ℕ) : ℝ) := by
  simpa [diff_zero] using diff_succ 0 k

theorem diff_mem_unit {s : ℕ} (hs : 1 ≤ s) (k : ℕ) : 0 ≤ diff s k ∧ diff s k ≤ 1 := by
  induction s, hs using Nat.le_induction generalizing k with
  | base =>
    rw [diff_one]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_add_left 1 k)⟩
  | succ s _ ih =>
    rw [diff_succ]
    refine ⟨div_nonneg (sum_nonneg (fun j _ => (ih j).1)) (by positivity), ?_⟩
    apply (div_le_one (by positivity)).mpr
    calc
      _ ≤ ∑ _j ∈ range (k+1), (1 : ℝ) := sum_le_sum fun j _ => (ih j).2
      _ = _ := by simp

end OMA.TotientDigits

namespace OMA.TotientDigits

open scoped BigOperators

private noncomputable def eulerWeight (j k : ℕ) : ℝ :=
  (1/2 : ℝ)^(k+1) * (k.choose j : ℝ)

/-- Each column of the binomial Euler summation kernel has mass one. -/
private theorem hasSum_eulerWeight (j : ℕ) : HasSum (eulerWeight j) 1 := by
  have hr : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one j hr).mul_right ((1/2 : ℝ)^(j+1))
  have he : (1 / (1 - (1/2 : ℝ))^(j+1)) * (1/2 : ℝ)^(j+1) = 1 := by
    rw [show 1 - (1/2 : ℝ) = 1/2 by norm_num, one_div]
    exact inv_mul_cancel₀ (by positivity)
  rw [he] at h
  have hshift : HasSum (fun n => eulerWeight j (n+j)) 1 := by
    apply h.congr_fun
    intro n
    rw [eulerWeight, Nat.add_assoc, pow_add]
    ring
  have hz : ∑ i ∈ Finset.range j, eulerWeight j i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [eulerWeight, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  simpa only [hz, add_zero] using (hasSum_nat_add_iff (f := eulerWeight j) j).mp hshift

/-- Euler's binomial transformation for every absolutely summable real series. -/
theorem hasSum_euler_transform (a : ℕ → ℝ) (ha : Summable fun j => |a j|) :
    HasSum (fun k : ℕ => (1/2 : ℝ)^(k+1) *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * a j) (∑' j, a j) := by
  have hw (j k : ℕ) : 0 ≤ eulerWeight j k := by unfold eulerWeight; positivity
  let F (j k : ℕ) := eulerWeight j k * a j
  have hf (j : ℕ) : HasSum (F j) (a j) := by
    simpa only [one_mul, F] using (hasSum_eulerWeight j).mul_right (a j)
  let G (x : ℕ × ℕ) := eulerWeight x.1 x.2 * |a x.1|
  have hg (j : ℕ) : HasSum (fun k => G (j,k)) |a j| := by
    simpa only [one_mul, G] using (hasSum_eulerWeight j).mul_right |a j|
  have hG : Summable G := (summable_prod_of_nonneg
    (f := G) (fun x => mul_nonneg (hw _ _) (abs_nonneg _))).mpr
    ⟨fun j => (hg j).summable, ha.congr (fun j => (hg j).tsum_eq.symm)⟩
  have hF : Summable (Function.uncurry F) := by
    apply hG.of_norm_bounded
    intro x
    change ‖eulerWeight x.1 x.2 * a x.1‖ ≤ eulerWeight x.1 x.2 * |a x.1|
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _ _)]
  have hrow (k : ℕ) : (1/2 : ℝ)^(k+1) *
      (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * a j) = ∑' j, F j k := by
    rw [tsum_eq_sum (s := Finset.range (k+1)), Finset.mul_sum]
    · exact Finset.sum_congr rfl (fun j _ => by dsimp [F,eulerWeight]; ring)
    · intro j hj
      have hkj : k < j := by simpa [Finset.mem_range] using hj
      simp [F,eulerWeight,Nat.choose_eq_zero_of_lt hkj]
  have hswap : (∑' k, ∑' j, F j k) = ∑' j, a j :=
    hF.tsum_comm.trans (tsum_congr (fun j => (hf j).tsum_eq))
  have hs : Summable (fun k => ∑' j, F j k) := hF.prod_symm.prod
  rw [← hswap]
  exact hs.hasSum.congr_fun hrow

/-- The binomially accelerated alternating series gives the corrected real zeta value. -/
theorem etaSum_eq_zeta {s : ℕ} (hs : 2 ≤ s) :
    etaSum s = (1 - 2/(2:ℝ)^s) * zetaNat s := by
  let b (j : ℕ) : ℝ := 1/((j+1 : ℕ) : ℝ)^s
  have hZ := (Real.summable_one_div_nat_pow.mpr (show 1 < s by omega)).hasSum
  have hb : HasSum b (zetaNat s) := by
    apply (hasSum_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^s) 1).mpr
    simpa [zetaNat, show s ≠ 0 by omega] using hZ
  have habs : Summable (fun j => |etaTerm s j|) := by
    apply hb.summable.congr
    intro j
    simp only [etaTerm, abs_mul, abs_neg_one_pow, one_mul]
    exact (abs_of_nonneg (by dsimp [b]; positivity : 0 ≤ b j)).symm
  have htr : etaSum s = ∑' j, etaTerm s j := (hasSum_euler_transform _ habs).tsum_eq
  let E := ∑' k : ℕ, b (2*k)
  let O := (1/(2:ℝ)^s) * zetaNat s
  have hE : HasSum (fun k => b (2*k)) E :=
    (hb.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).hasSum
  have hO : HasSum (fun k => b (2*k+1)) O := by
    apply (hb.mul_left (1/(2:ℝ)^s)).congr_fun
    intro k
    unfold b
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    simp only [one_div, mul_inv_rev, mul_comm]
  have htotal := (hE.even_add_odd hO).unique hb
  have hpos : HasSum (fun k => etaTerm s (2*k)) E := by
    apply hE.congr_fun
    intro k
    simp [etaTerm, pow_mul, b]
  have hneg : HasSum (fun k => etaTerm s (2*k+1)) (-O) := by
    apply hO.neg.congr_fun
    intro k
    simp [etaTerm, pow_succ, pow_mul, b]
  have halted := (hpos.even_add_odd hneg).tsum_eq
  rw [htr, halted]
  rw [show E = zetaNat s - O by linarith only [htotal]]
  dsimp [O]
  ring

end OMA.TotientDigits

namespace OMA.TotientDigits

private noncomputable def etaWeight (s k : ℕ) : ℝ :=
  (1/2 : ℝ)^(k+1) * diff s k

private theorem shifted_geom (n : ℕ) :
    HasSum (fun k : ℕ => (1/2 : ℝ)^(k+n+1)) (1/(2:ℝ)^n) := by
  apply (hasSum_geometric_two' (1/(2:ℝ)^n)).congr_fun
  intro k
  rw [one_div_pow, pow_succ, pow_add]
  field_simp

private theorem shifted_eta_weight (s n : ℕ) (hs : 1 ≤ s) :
    Summable (fun k => etaWeight s (k+n)) ∧
    0 ≤ ∑' k, etaWeight s (k+n) ∧
    (∑' k, etaWeight s (k+n)) ≤ 1/(2:ℝ)^n := by
  have hnonneg (k : ℕ) : 0 ≤ etaWeight s (k+n) := by
    unfold etaWeight
    exact mul_nonneg (by positivity) (diff_mem_unit hs _).1
  have hle (k : ℕ) : etaWeight s (k+n) ≤ (1/2 : ℝ)^(k+n+1) :=
    mul_le_of_le_one_right (by positivity) (diff_mem_unit hs _).2
  have hS := Summable.of_nonneg_of_le hnonneg hle (shifted_geom n).summable
  exact ⟨hS, tsum_nonneg hnonneg, (hS.tsum_le_tsum hle (shifted_geom n).summable).trans_eq
    (shifted_geom n).tsum_eq⟩

theorem etaSum_eq_partial_plus_tail (s n : ℕ) (hs : 1 ≤ s) :
    ∃ tail : ℝ, 0 ≤ tail ∧ tail ≤ 1/(2:ℝ)^n ∧
      etaSum s = (∑ i ∈ Finset.range n, etaWeight s i) + tail := by
  have hS : Summable (etaWeight s) := by
    simpa only [Nat.add_zero] using (shifted_eta_weight s 0 hs).1
  obtain ⟨_, h₀, h₁⟩ := shifted_eta_weight s n hs
  exact ⟨_, h₀, h₁, (hS.sum_add_tsum_nat_add n).symm⟩

theorem zeta_eq_eta_scale {s : ℕ} (hs : 2 ≤ s) :
    zetaNat s = etaSum s * (((2:ℝ)^(s-1))/((2:ℝ)^(s-1)-1)) := by
  have he := etaSum_eq_zeta hs
  have hpow : (2:ℝ)^s = (2:ℝ)^(s-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hbase : 0 < (2:ℝ)^(s-1) := by positivity
  have hbase' : 1 < (2:ℝ)^(s-1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [hpow] at he
  rw [he]
  field_simp [hbase.ne', (sub_pos.mpr hbase').ne']

end OMA.TotientDigits

namespace OMA.TotientDigits

open Grid

private def zeroI : Interval := ⟨0, 0⟩

private def scalar (S n : ℕ) : Interval := ⟨n*S, n*S⟩

private def ratio (S a b : ℕ) : Interval := divideNat (scalar S a) b

private theorem scalar_sound {S : ℕ} (hS : 0 < S) (n : ℕ) :
    contains S (scalar S n) (n : ℝ) := by
  have hSR : 0 < (S : ℝ) := by exact_mod_cast hS
  simp [contains, scalar, Nat.cast_mul, hSR.ne']

private theorem zero_sound (S : ℕ) : contains S zeroI 0 := by
  simp [contains, zeroI]

private theorem ratio_sound {S : ℕ} (hS : 0 < S) (a b : ℕ) (hb : 0 < b) :
    contains S (ratio S a b) ((a:ℝ)/(b:ℝ)) :=
  contains_divideNat hS (scalar_sound hS a) hb

private def getI (xs : List Interval) (i : ℕ) : Interval := xs[i]?.getD zeroI

/-- The interval obtained by adding the first n entries. -/
private def addPrefix (xs : List Interval) (n : ℕ) : Interval :=
  (xs.take n).foldl add zeroI

private theorem addPrefix_sound {S : ℕ} (hS : 0 < S) (xs : List Interval) (f : ℕ → ℝ)
    (hf : ∀ i < xs.length, contains S (getI xs i) (f i)) {n : ℕ}
    (hn : n ≤ xs.length) :
    contains S (addPrefix xs n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa [addPrefix] using zero_sound S
  | succ n ih =>
    have hlt : n < xs.length := by omega
    rw [Finset.sum_range_succ, addPrefix, List.take_succ_eq_append_getElem hlt,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih (by omega)
    have hnext := hf n hlt
    rw [getI, List.getElem?_eq_getElem hlt, Option.getD_some] at hnext
    exact contains_add hS hprev hnext

/-- Prefix averages are computed by a linear scan. -/
private def averageGrid (xs : List Interval) : List Interval :=
  ((xs.scanl add zeroI).tail.zipIdx).map fun p => divideNat p.1 (p.2 + 1)

private theorem length_averageGrid (xs : List Interval) :
    (averageGrid xs).length = xs.length := by simp [averageGrid, List.length_scanl]

private theorem getI_averageGrid (xs : List Interval) (i : ℕ) (hi : i < xs.length) :
    getI (averageGrid xs) i = divideNat (addPrefix xs (i+1)) (i+1) := by
  simp only [getI, averageGrid, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_tail,
    List.getElem?_scanl, if_pos (Nat.succ_le_of_lt hi), Option.map_some,
    Nat.zero_add, Option.getD_some, addPrefix]

private theorem averageGrid_sound {S : ℕ} (hS : 0 < S) (xs : List Interval)
    (s : ℕ) (h : ∀ i < xs.length, contains S (getI xs i) (diff s i)) :
    ∀ i < (averageGrid xs).length, contains S (getI (averageGrid xs) i) (diff (s+1) i) := by
  rw [length_averageGrid]
  intro i hi
  rw [getI_averageGrid _ _ hi, diff_succ]
  exact contains_divideNat hS (addPrefix_sound hS xs (diff s) h (by omega)) (Nat.succ_pos _)

/-- The m-th row represents the positive Euler differences at s = m+1. -/
private def differenceGrid (S n : ℕ) : ℕ → List Interval
  | 0 => (List.range n).map fun i => ratio S 1 (i+1)
  | m+1 => averageGrid (differenceGrid S n m)

private theorem length_differenceGrid (S n m : ℕ) : (differenceGrid S n m).length = n := by
  induction m with
  | zero => simp [differenceGrid]
  | succ m ih => simp only [differenceGrid, length_averageGrid, ih]

private theorem differenceGrid_sound {S n : ℕ} (hS : 0 < S) (m : ℕ) :
    ∀ i < (differenceGrid S n m).length,
      contains S (getI (differenceGrid S n m) i) (diff (m+1) i) := by
  induction m with
  | zero =>
    intro i hi
    have hlt : i < n := by simpa only [length_differenceGrid] using hi
    rw [getI, differenceGrid, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
      Option.getD_some, diff_one]
    simpa using ratio_sound hS 1 (i+1) (Nat.succ_pos i)
  | succ m ih =>
    exact averageGrid_sound hS (differenceGrid S n m) (m+1) ih

/-- The weighted sum of a row, before adding the analytic tail bound. -/
private def weightGrid (xs : List Interval) : List Interval :=
  xs.zipIdx.map fun p => divideNat p.1 (2^(p.2 + 1))

private theorem length_weightGrid (xs : List Interval) :
    (weightGrid xs).length = xs.length := by simp [weightGrid]

private theorem getI_weightGrid (xs : List Interval) (i : ℕ) (hi : i < xs.length) :
    getI (weightGrid xs) i = divideNat (getI xs i) (2^(i+1)) := by
  simp only [getI, weightGrid, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Nat.zero_add]

private theorem partialEta_sound {S : ℕ} (hS : 0 < S) (s : ℕ) (xs : List Interval)
    (hXs : ∀ i < xs.length, contains S (getI xs i) (diff s i)) :
    contains S (addPrefix (weightGrid xs) xs.length)
      (∑ i ∈ Finset.range xs.length, etaWeight s i) := by
  have len : (weightGrid xs).length = xs.length := length_weightGrid xs
  refine addPrefix_sound hS _ _ ?_ (Nat.le_of_eq len.symm)
  intro i hi
  have hi' : i < xs.length := by simpa only [length_weightGrid] using hi
  rw [getI_weightGrid _ _ hi']
  have h := contains_divideNat hS (hXs i hi') (by positivity : 0 < (2 : ℕ)^(i+1))
  simpa only [etaWeight, one_div_pow, Nat.cast_pow, Nat.cast_ofNat, one_div_mul_eq_div] using h

end OMA.TotientDigits

namespace OMA.TotientDigits

open Grid

private def boundedTailGrid (S n : ℕ) : Interval := divideNat ⟨0, S⟩ (2^n)

private theorem boundedTailGrid_sound {S : ℕ} (hS : 0 < S) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ 1/(2:ℝ)^n) : contains S (boundedTailGrid S n) r := by
  have hsR : 0 < (S : ℝ) := by exact_mod_cast hS
  have hx : contains S ⟨0, S⟩ (r*(2:ℝ)^n) := by
    unfold contains
    rw [Nat.cast_zero, zero_div, div_self hsR.ne']
    exact ⟨by positivity, (le_div_iff₀ (by positivity)).mp hR⟩
  have h := contains_divideNat hS hx (by positivity : 0 < (2:ℕ)^n)
  simpa [boundedTailGrid, mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^n ≠ 0)] using h

private def etaGrid (S : ℕ) (xs : List Interval) : Interval :=
  add (addPrefix (weightGrid xs) xs.length) (boundedTailGrid S xs.length)

private theorem etaGrid_sound {S : ℕ} (hS : 0 < S) (s : ℕ) (hs : 1 ≤ s)
    (xs : List Interval) (hXs : ∀ i < xs.length, contains S (getI xs i) (diff s i)) :
    contains S (etaGrid S xs) (etaSum s) := by
  obtain ⟨tail, h₀, h₁, hEta⟩ := etaSum_eq_partial_plus_tail s xs.length hs
  rw [hEta]
  exact contains_add hS (partialEta_sound hS s xs hXs) (boundedTailGrid_sound hS xs.length h₀ h₁)

private def zetaGrid (S s : ℕ) (xs : List Interval) : Interval :=
  mul S (etaGrid S xs) (ratio S (2^(s-1)) (2^(s-1)-1))

private theorem zetaGrid_sound {S : ℕ} (hS : 0 < S) (s : ℕ) (hs : 2 ≤ s)
    (xs : List Interval) (hXs : ∀ i < xs.length, contains S (getI xs i) (diff s i)) :
    contains S (zetaGrid S s xs) (zetaNat s) := by
  have hn : 1 < (2 : ℕ)^(s-1) := one_lt_pow₀ (by decide) (by omega)
  have hC := ratio_sound hS (2^(s-1)) (2^(s-1)-1) (by omega)
  have h := contains_mul hS (etaGrid_sound hS s (by omega) xs hXs) hC
  rw [zeta_eq_eta_scale hs]
  simpa only [zetaGrid, Nat.cast_sub hn.le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h

end OMA.TotientDigits

namespace OMA.TotientDigits

open Grid

private def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]

private theorem smallPrimes_nodup : smallPrimes.Nodup := by decide +kernel

private theorem smallPrimes_eq : smallPrimes.toFinset = Nat.primesBelow 128 := by decide +kernel

private theorem smallPrime_ge_two (p : ℕ) (hp : p ∈ smallPrimes) : 2 ≤ p := by
  have h : p ∈ Nat.primesBelow 128 := smallPrimes_eq ▸ List.mem_toFinset.mpr hp
  exact (Nat.mem_primesBelow.mp h).2.two_le

private noncomputable def baseReal (p : ℕ) : ℝ :=
  1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1))

private noncomputable def correctionReal (s p : ℕ) : ℝ :=
  1 - 1 / (p:ℝ)^s

private noncomputable def correctedZeta (s : ℕ) : ℝ :=
  zetaNat s * ∏ p ∈ Nat.primesBelow 128, correctionReal s p

private def rawPrimeGrid (S p : ℕ) : Interval :=
  let den := (p-1)^2*(p+1)
  enclosure S (den+p) den

private theorem rawPrimeGrid_sound {S : ℕ} (hS : 0 < S) (p : ℕ) (hp : 2 ≤ p) :
    contains S (rawPrimeGrid S p) (baseReal p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hden : 0 < (p-1)^2*(p+1) := Nat.mul_pos (pow_pos (by omega) _) (Nat.succ_pos _)
  have h := contains_enclosure hS ((p-1)^2*(p+1)+p) hden
  rw [Nat.cast_add, add_div, div_self (by exact_mod_cast hden.ne')] at h
  simpa only [rawPrimeGrid, baseReal, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ p)] using h

private def correctionPrimeGrid (S s p : ℕ) : Interval := enclosure S (p^s-1) (p^s)

private theorem correctionPrimeGrid_sound {S : ℕ} (hS : 0 < S) (s p : ℕ) (hp : 2 ≤ p) :
    contains S (correctionPrimeGrid S s p) (correctionReal s p) := by
  have hpow : 0 < p^s := pow_pos (by omega) _
  have h := contains_enclosure hS (p^s-1) hpow
  rw [Nat.cast_sub (Nat.succ_le_of_lt hpow), sub_div, div_self (by exact_mod_cast hpow.ne')] at h
  simpa only [correctionPrimeGrid, correctionReal, Nat.cast_pow, Nat.cast_one] using h

private def gridProd (S : ℕ) (f : ℕ → Interval) (ps : List ℕ) : Interval :=
  ps.foldl (fun t p => mul S t (f p)) (one S)

private theorem gridProd_sound {S : ℕ} (hS : 0 < S) (f : ℕ → Interval) (g : ℕ → ℝ)
    (ps : List ℕ) (h : ∀ p ∈ ps, contains S (f p) (g p)) :
    contains S (gridProd S f ps) (ps.map g).prod := by
  have aux (q : List ℕ) (init : Interval) (x : ℝ) (hx : contains S init x)
      (hf : ∀ p ∈ q, contains S (f p) (g p)) :
      contains S (q.foldl (fun t p => mul S t (f p)) init) (x*(q.map g).prod) := by
    induction q generalizing init x with
    | nil => simpa using hx
    | cons p q ih =>
      rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
      exact ih _ _ (contains_mul hS hx (hf p (by simp))) (fun y hy => hf y (by simp [hy]))
  simpa only [gridProd, one_mul] using aux ps (one S) 1 (contains_one hS) h

private def smallBaseGrid (S : ℕ) : Interval := gridProd S (rawPrimeGrid S) smallPrimes

private theorem smallBaseGrid_sound {S : ℕ} (hS : 0 < S) :
    contains S (smallBaseGrid S) (∏ p ∈ Nat.primesBelow 128, baseReal p) := by
  rw [← smallPrimes_eq, List.prod_toFinset _ smallPrimes_nodup]
  exact gridProd_sound hS _ _ _ (fun p hp => rawPrimeGrid_sound hS p (smallPrime_ge_two p hp))

private def smallCorrectionGrid (S s : ℕ) : Interval :=
  gridProd S (correctionPrimeGrid S s) smallPrimes

private theorem smallCorrectionGrid_sound {S : ℕ} (hS : 0 < S) (s : ℕ) :
    contains S (smallCorrectionGrid S s) (∏ p ∈ Nat.primesBelow 128, correctionReal s p) := by
  rw [← smallPrimes_eq, List.prod_toFinset _ smallPrimes_nodup]
  exact gridProd_sound hS _ _ _ (fun p hp => correctionPrimeGrid_sound hS s p (smallPrime_ge_two p hp))

private def correctedGrid (S s : ℕ) (xs : List Interval) : Interval :=
  mul S (zetaGrid S s xs) (smallCorrectionGrid S s)

private theorem correctedGrid_sound {S : ℕ} (hS : 0 < S) (s : ℕ)
    (hs : 2 ≤ s) (xs : List Interval) (hx : ∀ i < xs.length, contains S (getI xs i) (diff s i)) :
    contains S (correctedGrid S s xs) (correctedZeta s) :=
  contains_mul hS (zetaGrid_sound hS s hs xs hx) (smallCorrectionGrid_sound hS s)

end OMA.TotientDigits

namespace OMA.TotientDigits

open Grid

private noncomputable def correctedPower (s : ℕ) : ℝ := correctedZeta s ^ exponent s

/-- Advance from the row for s through the next n factors. The Boolean records
    positive lower endpoints for the reciprocal operations. -/
private def evaluateFactors (S : ℕ) : ℕ → List Interval → Interval → ℕ → Interval × Bool
  | _, _, accum, 0 => (accum, true)
  | s, xs, accum, n+1 =>
    let next := averageGrid xs
    let z := correctedGrid S (s+1) next
    let res := evaluateFactors S (s+1) next (mul S accum (powInt S z (exponent (s+1)))) n
    (res.1, decide (0 < z.lo) && res.2)

private theorem evaluateFactors_sound {S : ℕ} (hS : 0 < S)
    (s : ℕ) (hs : 1 ≤ s) (xs : List Interval)
    (hx : ∀ i < xs.length, contains S (getI xs i) (diff s i))
    (accum : Interval) (x : ℝ) (hacc : contains S accum x) (n : ℕ)
    (hvalid : (evaluateFactors S s xs accum n).2 = true) :
    contains S (evaluateFactors S s xs accum n).1
      (x * ∏ i ∈ Finset.range n, correctedPower (s+i+1)) := by
  induction n generalizing s xs accum x with
  | zero => simpa [evaluateFactors] using hacc
  | succ n ih =>
    let ys := averageGrid xs
    let z := correctedGrid S (s+1) ys
    let updated := mul S accum (powInt S z (exponent (s+1)))
    change (decide (0 < z.lo) && (evaluateFactors S (s+1) ys updated n).2) = true at hvalid
    obtain ⟨hpos, hRest⟩ := Bool.and_eq_true_iff.mp hvalid
    have hy := averageGrid_sound hS xs s hx
    have hz := correctedGrid_sound hS (s+1) (by omega) ys hy
    have hupd : contains S updated (x * correctedPower (s+1)) :=
      contains_mul hS hacc (contains_powInt hS hz (of_decide_eq_true hpos) (exponent (s+1)))
    have h := ih (s+1) (by omega) ys hy updated _ hupd hRest
    change contains S (evaluateFactors S (s+1) ys updated n).1 _
    have he : (x * correctedPower (s+1)) *
          (∏ i ∈ Finset.range n, correctedPower ((s+1)+i+1)) =
        x * ∏ i ∈ Finset.range (n+1), correctedPower (s+i+1) := by
      rw [Finset.prod_range_succ', Nat.add_zero, mul_assoc]
      apply congrArg (x * ·)
      rw [mul_comm (correctedPower (s+1))]
      apply congrArg (· * correctedPower (s+1))
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      omega
    rw [← he]
    exact h

private def cutoff : ℕ := 384
private def scale : ℕ := 10^130
private def digits : ℕ := 10^100

private def targetNumerator : ℕ :=
  22038565964378597878728283164800896625671731937878586341704955448716688681185269549757266041901395625

private def result : Interval × Bool :=
  evaluateFactors scale 1 (differenceGrid scale cutoff 0) (smallBaseGrid scale) 79

private def numericalCheck : Bool :=
  result.2 && decide ((targetNumerator - 1)*scale ≤ result.1.lo*digits) &&
    decide (result.1.hi*digits ≤ (targetNumerator + 1)*scale)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
private theorem numericalCheck_ok : numericalCheck = true := by decide +kernel

private noncomputable def approximation : ℝ :=
  (∏ p ∈ Nat.primesBelow 128, baseReal p) *
    ∏ s ∈ Finset.Icc 2 80, correctedPower s

private theorem approximation_in_result (hv : result.2 = true) :
    contains scale result.1 approximation := by
  have hS : 0 < scale := by norm_num [scale]
  have hInit := differenceGrid_sound (n := cutoff) hS 0
  have h := evaluateFactors_sound hS 1 (by decide) (differenceGrid scale cutoff 0)
    hInit (smallBaseGrid scale) _ (smallBaseGrid_sound hS) 79 hv
  have hset : (Finset.range 79).image (fun i : ℕ => i+2) = Finset.Icc 2 80 := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hi
      exact ⟨i-2, by omega, by omega⟩
  have he : (∏ i ∈ Finset.range 79, correctedPower (1 + i + 1)) =
      ∏ s ∈ Finset.Icc 2 80, correctedPower s := by
    rw [← hset, Finset.prod_image (by
      intro a _ b _ h
      change a+2=b+2 at h
      omega)]
    apply Finset.prod_congr rfl
    intro i _
    rw [show 1 + i + 1 = i + 2 by omega]
  rw [he] at h
  exact h

private theorem approximation_error :
    |approximation - (targetNumerator : ℝ)/(digits:ℝ)| ≤ 1/(digits:ℝ) := by
  have ⟨⟨hv, hlow⟩, hhigh⟩ :
      (result.2 = true ∧ (targetNumerator-1)*scale ≤ result.1.lo*digits) ∧
        result.1.hi*digits ≤ (targetNumerator+1)*scale := by
    simpa only [numericalCheck, Bool.and_eq_true, decide_eq_true_eq] using numericalCheck_ok
  obtain ⟨hL, hU⟩ := approximation_in_result hv
  have hS : 0 < (scale:ℝ) := by norm_num [scale]
  have hD : 0 < (digits:ℝ) := by norm_num [digits]
  have ht : 1 ≤ targetNumerator := by norm_num [targetNumerator]
  have hlo : ((targetNumerator:ℝ)-1)*(scale:ℝ) ≤ (result.1.lo:ℝ)*(digits:ℝ) := by
    exact_mod_cast hlow
  have hhi : (result.1.hi:ℝ)*(digits:ℝ) ≤ ((targetNumerator:ℝ)+1)*(scale:ℝ) := by
    exact_mod_cast hhigh
  have hLow : ((targetNumerator:ℝ)-1)/(digits:ℝ) ≤ (result.1.lo:ℝ)/(scale:ℝ) :=
    (div_le_div_iff₀ hD hS).mpr hlo
  have hHigh : (result.1.hi:ℝ)/(scale:ℝ) ≤ ((targetNumerator:ℝ)+1)/(digits:ℝ) :=
    (div_le_div_iff₀ hS hD).mpr hhi
  have h₁ := hLow.trans hL
  have h₂ := hU.trans hHigh
  rw [sub_div] at h₁
  rw [add_div] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exact_numerical_approximation : OMA.R_oeis_a335319_R1.H2 := by
  simpa only [approximation, baseReal, correctedPower, correctedZeta, zetaNat, correctionReal,
    exponent, exponents, targetNumerator, digits, Nat.cast_pow, Nat.cast_ofNat,
    OMA.R_oeis_a335319_R1.H2] using approximation_error

end OMA.TotientDigits

theorem OMA.solution : OMA.R_oeis_a335319_R1.H2 := OMA.TotientDigits.exact_numerical_approximation
