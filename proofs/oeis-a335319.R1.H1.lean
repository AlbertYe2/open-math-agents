import OMAReductions.R_oeis_a335319_R1

import Mathlib

/-! An exact polynomial certificate for the Euler-product tail.
The earlier computation and analytic enclosure are due to @NOELOO6 in PR #72634. -/

namespace A335319

open Polynomial

/-- An integer evaluation modulo B^m detects the first m coefficients if their
    absolute values are below the radix B. -/
theorem vanished_coeff_of_radix_dvd (B : ℤ) (hB : B ≠ 0) (m : ℕ) (P : ℤ[X])
    (hsmall : ∀ i < m, (P.coeff i).natAbs < B.natAbs) (hdiv : B ^ m ∣ P.eval B) :
    ∀ i < m, P.coeff i = 0 := by
  induction m generalizing P with
  | zero => omega
  | succ m ih =>
    have heq : P.eval B = B * P.divX.eval B + P.coeff 0 := by
      symm
      simpa only [eval_add, eval_mul, eval_X, eval_C] using
        congrArg (Polynomial.eval B) (X_mul_divX_add P)
    have hd0 : B ∣ P.coeff 0 := by
      have hfirst := (dvd_pow_self B (Nat.succ_ne_zero m)).trans hdiv
      have hsecond : B ∣ B * P.divX.eval B := ⟨_, rfl⟩
      have he : P.eval B - B * P.divX.eval B = P.coeff 0 := by linarith
      rw [← he]
      exact Int.dvd_sub hfirst hsecond
    have hc : P.coeff 0 = 0 := by
      by_contra h
      exact (not_le_of_gt (hsmall 0 (Nat.zero_lt_succ m))) (Int.natAbs_le_of_dvd_ne_zero hd0 h)
    have hn : B ^ m ∣ P.divX.eval B := by
      rw [pow_succ', heq, hc, add_zero] at hdiv
      exact (mul_dvd_mul_iff_left hB).mp hdiv
    intro i hi
    cases i with
    | zero => exact hc
    | succ i =>
      have hi' : i < m := Nat.lt_of_succ_lt_succ hi
      have ht := ih P.divX (fun j hj => by
        rw [coeff_divX]
        exact hsmall (j + 1) (Nat.succ_lt_succ hj)) hn i hi'
      simpa only [coeff_divX] using ht

end A335319

open scoped BigOperators
open Polynomial

namespace A335319

def exponents : List ℤ :=
  [0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1,
  0, 1, 2, 2, 1, -1, -3, -3, -3, 0, 3, 5, 5, 2, -2, -7, -8, -6, 1, 8,
  14, 13, 4, -8, -21, -24, -17, 3, 25, 40, 37, 12, -25, -60, -68, -44,
  15, 80, 120, 105, 26, -87, -188, -209, -125, 56, 253, 368, 310, 60,
  -289, -584, -630, -345, 223, 826, 1146, 920, 111, -990, -1870]

def exponent (j : ℕ) : ℤ := exponents[j]?.getD 0

def up {R : Type*} [CommRing R] (t : R) : R :=
  ∏ j ∈ Finset.Icc 2 80, (1 - t ^ j) ^ (exponent j).toNat

def down {R : Type*} [CommRing R] (t : R) : R :=
  ∏ j ∈ Finset.Icc 2 80, (1 - t ^ j) ^ (-(exponent j)).toNat

def leading {R : Type*} [CommRing R] (t : R) : R :=
  (1 - t + t ^ 3) * up t

def trailing {R : Type*} [CommRing R] (t : R) : R :=
  (1 - t) ^ 2 * (1 + t) * down t

noncomputable def difference : ℤ[X] := leading X - trailing X

lemma map_leading {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) : f (leading t) = leading (f t) := by
  simp [leading, up, map_prod]

lemma map_trailing {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) : f (trailing t) = trailing (f t) := by
  simp [trailing, down, map_prod]

lemma map_difference {R : Type*} [CommRing R] (g : ℤ[X] →+* R) :
    g difference = leading (g X) - trailing (g X) := by
  unfold difference
  exact (map_sub g (leading X) (trailing X)).trans
    (congrArg₂ (· - ·) (map_leading g (X : ℤ[X])) (map_trailing g (X : ℤ[X])))

lemma map_evaluated_difference {R : Type*} [CommRing R] (f : ℤ →+* R) (b : ℤ) :
    f (difference.eval b) = leading (f b) - trailing (f b) := by
  simpa only [RingHom.comp_apply, coe_evalRingHom, eval_X] using
    map_difference (f.comp (evalRingHom b))

def radix : ℕ := 2 ^ 85
def modulus : ℕ := radix ^ 81

private def modularPower {R : Type*} [Monoid R] (x : R) : ℕ → ℕ → R
  | 0, n => x ^ n
  | fuel+1, n =>
    if n = 0 then 1 else
      let q := modularPower x fuel (n / 2)
      if n % 2 = 0 then q * q else q * q * x

private theorem modularPower_eq {R : Type*} [Monoid R] (x : R) (fuel n : ℕ) :
    modularPower x fuel n = x ^ n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    simp only [modularPower, ih]
    split_ifs with h₀ h₂
    · simp [h₀]
    · rw [← pow_add]
      congr 1; omega
    · rw [← pow_add, ← pow_succ]
      congr 1; omega

private def weightedModularDifference : ZMod modulus :=
  let x : ZMod modulus := radix
  let es := (List.range 79).map (· + 2)
  let factors := es.map fun j => (j, 1 - modularPower x 8 j)
  let u := (factors.map fun p => modularPower p.2 16 (exponent p.1).toNat).prod
  let v := (factors.map fun p => modularPower p.2 16 (-(exponent p.1)).toNat).prod
  (1 - x + x ^ 3) * u - (1-x)^2 * (1+x) * v

private theorem equals_sumMod :
    weightedModularDifference = leading (radix : ZMod modulus) - trailing (radix : ZMod modulus) := by
  have hRange : ((List.range 79).map (· + 2)).toFinset = (Finset.Icc 2 80) := by
    ext i
    simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hi
      exact ⟨i-2, by omega, by omega⟩
  have hNoDup : List.Nodup ((List.range 79).map (· + 2)) :=
    List.Nodup.map (by intro i j h; change i + 2 = j + 2 at h; omega) List.nodup_range
  have hprod (f : ℕ → ZMod modulus) :
      (((List.range 79).map (· + 2)).map f).prod = ∏ j ∈ Finset.Icc 2 80, f j := by
    rw [← List.prod_toFinset f hNoDup, hRange]
  have hu := hprod (fun j => (1 - (radix : ZMod modulus) ^ j) ^ (exponent j).toNat)
  have hv := hprod (fun j => (1 - (radix : ZMod modulus) ^ j) ^ (-exponent j).toNat)
  simp only [List.map_map, Function.comp_def] at hu hv
  simp only [weightedModularDifference, modularPower_eq, List.map_map, Function.comp_def,
    leading, up, trailing, down, hu, hv]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem modularDifference_zero : weightedModularDifference = 0 := by decide +kernel

set_option maxRecDepth 8000 in
theorem radix_dvd_eval_difference : (radix : ℤ) ^ 81 ∣ difference.eval (radix : ℤ) := by
  have hc := modularDifference_zero
  rw [equals_sumMod] at hc
  have he : ((difference.eval (radix : ℤ) : ℤ) : ZMod modulus) = 0 := by
    have hp := map_evaluated_difference (Int.castRingHom (ZMod modulus)) (radix : ℤ)
    simp only [Int.coe_castRingHom, Int.cast_natCast] at hp
    exact hp.trans hc
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  simpa only [modulus, Nat.cast_pow] using hh

end A335319

namespace OMA.TotientEuler

open Finset Polynomial

/-- The sum of absolute coefficients weighted at radius one half. -/
noncomputable def L (P : Polynomial ℝ) : ℝ :=
  P.sum fun n a => |a| * (1/2 : ℝ)^n

theorem L_eq_sum (P : Polynomial ℝ) {K : ℕ} (hK : P.natDegree < K) :
    L P = ∑ n ∈ range K, |P.coeff n| * (1/2 : ℝ)^n :=
  P.sum_over_range' (by simp) K hK

theorem L_nonneg (P : Polynomial ℝ) : 0 ≤ L P := by
  rw [L_eq_sum P (Nat.lt_succ_self _)]
  exact sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by positivity)

private noncomputable def coeffAbs (P : Polynomial ℝ) : Polynomial ℝ :=
  ⟨⟨P.toFinsupp.coeff.mapRange abs abs_zero⟩⟩

private theorem coeffAbs_apply (P : Polynomial ℝ) (i : ℕ) :
    (coeffAbs P).coeff i = |P.coeff i| := rfl

private theorem L_eq_eval (P : Polynomial ℝ) : L P = (coeffAbs P).eval (1/2) := by
  let K := max P.natDegree (coeffAbs P).natDegree + 1
  have hP : P.natDegree < K := Nat.lt_succ_of_le (le_max_left _ _)
  have hA : (coeffAbs P).natDegree < K := Nat.lt_succ_of_le (le_max_right _ _)
  rw [L_eq_sum P hP, Polynomial.eval_eq_sum_range' hA]
  simp only [coeffAbs_apply]

private theorem eval_mono_coeff {P Q : Polynomial ℝ} (h : ∀ n, P.coeff n ≤ Q.coeff n)
    {r : ℝ} (hr : 0 ≤ r) : P.eval r ≤ Q.eval r := by
  let K := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree < K := Nat.lt_succ_of_le (le_max_left _ _)
  have hQ : Q.natDegree < K := Nat.lt_succ_of_le (le_max_right _ _)
  rw [Polynomial.eval_eq_sum_range' hP, Polynomial.eval_eq_sum_range' hQ]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (pow_nonneg hr i)

theorem L_add_le (P Q : Polynomial ℝ) : L (P+Q) ≤ L P + L Q := by
  simp only [L_eq_eval, ← Polynomial.eval_add]
  apply eval_mono_coeff _ (by norm_num)
  intro n
  simpa only [coeffAbs_apply, Polynomial.coeff_add] using abs_add_le (P.coeff n) (Q.coeff n)

theorem L_mul_le (P Q : Polynomial ℝ) : L (P*Q) ≤ L P * L Q := by
  simp only [L_eq_eval, ← Polynomial.eval_mul]
  apply eval_mono_coeff _ (by norm_num)
  intro n
  simp only [coeffAbs_apply, Polynomial.coeff_mul]
  simpa only [abs_mul, coeffAbs_apply] using
    (abs_sum_le_sum_abs (fun ij : ℕ × ℕ => P.coeff ij.1 * Q.coeff ij.2) (antidiagonal n))

@[simp] theorem L_neg (P : Polynomial ℝ) : L (-P) = L P := by
  rw [L_eq_eval, L_eq_eval P]
  congr 1
  ext i
  simp only [coeffAbs_apply, Polynomial.coeff_neg, abs_neg]

theorem L_sub_le (P Q : Polynomial ℝ) : L (P-Q) ≤ L P + L Q := by
  simpa only [sub_eq_add_neg, L_neg] using L_add_le P (-Q)

@[simp] theorem L_one : L 1 = 1 := by
  rw [L_eq_sum 1 (K := 1) (by simp)]
  simp

@[simp] theorem L_X_pow (i : ℕ) : L ((Polynomial.X : Polynomial ℝ)^i) = (1/2 : ℝ)^i := by
  simp [L, Polynomial.sum]

theorem L_pow_le (P : Polynomial ℝ) (n : ℕ) : L (P^n) ≤ (L P)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (L_mul_le (P^n) P).trans (mul_le_mul_of_nonneg_right ih (L_nonneg P))

theorem L_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    L (∏ i ∈ s, f i) ≤ ∏ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (L_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (L_nonneg _))

theorem abs_eval_le_of_coeff_vanish (P : Polynomial ℝ) (d : ℕ)
    (hvan : ∀ n < d, P.coeff n = 0) {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    |P.eval t| ≤ (2*t)^d * L P := by
  have ht' : 0 ≤ 2*t := by positivity
  have hh' : 2*t ≤ 1 := by linarith
  rw [Polynomial.eval_eq_sum_range, L_eq_sum P (Nat.lt_succ_self _), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  by_cases hi : i < d
  · simp [hvan i hi]
  · have hpow : (2*t)^i ≤ (2*t)^d := pow_le_pow_of_le_one ht' hh' (Nat.le_of_not_gt hi)
    calc
      |P.coeff i * t^i| = (2*t)^i * (|P.coeff i| * (1/2 : ℝ)^i) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht i), mul_left_comm, ← mul_pow]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (mul_nonneg (abs_nonneg _) (by positivity))

end OMA.TotientEuler

namespace A335319

open OMA.TotientEuler
open Polynomial

noncomputable def realDifference : ℝ[X] := difference.map (Int.castRingHom ℝ)

private lemma coeff_weight_le (P : ℝ[X]) (i : ℕ) :
    |P.coeff i| * (1/2 : ℝ)^i ≤ L P := by
  let K := max i P.natDegree + 1
  have hK : P.natDegree < K := Nat.lt_succ_of_le (le_max_right _ _)
  have hI : i < K := Nat.lt_succ_of_le (le_max_left _ _)
  rw [L_eq_sum _ hK]
  refine Finset.single_le_sum (f := fun j => |P.coeff j| * (1 / 2 : ℝ)^j) ?_ (Finset.mem_range.mpr hI)
  exact fun j _ => mul_nonneg (abs_nonneg _) (by positivity)

private lemma coeff_lt_radix (hL : L realDifference ≤ 15) (i : ℕ) (hi : i < 81) :
    (difference.coeff i).natAbs < radix := by
  have h := (coeff_weight_le realDifference i).trans hL
  have hval : |realDifference.coeff i| ≤ 15 * (2 : ℝ)^i := by
    rw [one_div_pow, one_div] at h
    exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^i)).mp (by simpa [div_eq_mul_inv] using h)
  have hpow : (2 : ℝ)^i ≤ 2^80 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hr : (15 : ℝ) * 2^80 < radix := by norm_num [radix]
  have hb := hval.trans_lt ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_lt hr)
  have hc : |realDifference.coeff i| = ((difference.coeff i).natAbs : ℝ) := by
    rw [realDifference, Polynomial.coeff_map]
    change |((difference.coeff i : ℤ) : ℝ)| = _
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hc] at hb
  exact_mod_cast hb

set_option maxRecDepth 8000 in
theorem real_coeff_vanish (hL : L realDifference ≤ 15) (i : ℕ) (hi : i < 81) :
    realDifference.coeff i = 0 := by
  have h := vanished_coeff_of_radix_dvd (radix : ℤ) (by norm_num [radix]) 81 difference
    (by simpa only [Int.natAbs_natCast] using coeff_lt_radix hL) radix_dvd_eval_difference i hi
  simp [realDifference, h]

lemma eval_realDifference (t : ℝ) : realDifference.eval t = leading t - trailing t := by
  simpa only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom, map_X, eval_X,
    realDifference] using map_difference ((evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))

theorem bounded_polynomial_tail (hL : L realDifference ≤ 15) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1/128) : |leading t - trailing t| ≤ 15 * (2*t)^81 := by
  rw [← eval_realDifference]
  have h := abs_eval_le_of_coeff_vanish realDifference 81 (real_coeff_vanish hL) ht (by linarith)
  calc
    _ ≤ (2*t)^81 * L realDifference := h
    _ ≤ (2*t)^81 * 15 := mul_le_mul_of_nonneg_left hL (pow_nonneg (mul_nonneg zero_le_two ht) _)
    _ = 15 * (2*t)^81 := mul_comm _ _

end A335319

namespace A335319

open scoped BigOperators

noncomputable def localF (t : ℝ) : ℝ := (1 - t + t^3)/((1-t)^2 * (1+t))

lemma localF_nonzero {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : localF t ≠ 0 := by
  have h₁ : 0 < 1-t := sub_pos.mpr hu
  have h₂ : 0 < 1+t := by positivity
  exact (div_pos (by positivity) (by positivity) : 0 < localF t).ne'

lemma polymer_up_pos {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : 0 < up t := by
  unfold up
  apply Finset.prod_pos
  intro j hj
  have hJ : j ≠ 0 := by
    have h := (Finset.mem_Icc.mp hj).1
    omega
  exact pow_pos (sub_pos.mpr (pow_lt_one₀ ht hu hJ)) _

lemma zpow_inverse_factor (a : ℝ) (e : ℤ) : (a⁻¹)^e = a^(-e).toNat / a^e.toNat := by
  cases e with
  | ofNat n =>
    change (a⁻¹) ^ (n : ℤ) = _
    rw [zpow_natCast, inv_pow]
    simp
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    have ht : (-((n + 1 : ℕ) : ℤ)).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [hneg, ht, neg_neg, zpow_neg, zpow_natCast, inv_pow, inv_inv]
    simp

theorem tail_factors_eq (t : ℝ) :
    (∏ s ∈ Finset.Icc 2 80, ((1 - t ^ s)⁻¹) ^ exponent s) = down t / up t := by
  rw [down, up, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun j _ => zpow_inverse_factor _ _)

lemma leading_eval {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    |down t / up t / localF t - 1| =
      |leading t - trailing t| / |leading t| := by
  have hN : 0 < 1 - t + t^3 := by nlinarith [pow_nonneg ht 3]
  have hD : 0 < (1 - t)^2 * (1+t) :=
    mul_pos (pow_pos (sub_pos.mpr hu) _) (by positivity)
  have hU := polymer_up_pos ht hu
  have hEq : down t / up t / localF t - 1 = (trailing t - leading t) / leading t := by
    unfold localF leading trailing
    field_simp [hN.ne', hD.ne', hU.ne']
  rw [hEq, abs_div, abs_sub_comm]

theorem abs_local_error {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 128)
    (hTail : |leading t - trailing t| ≤ 15 * (2*t)^81)
    (hDenom : 1/2 ≤ leading t) : |down t / up t / localF t - 1| ≤ 30 * (2*t)^81 := by
  rw [leading_eval ht (by linarith), abs_of_pos (by linarith : 0 < leading t)]
  apply (div_le_iff₀ (by linarith : 0 < leading t)).mpr
  have hq : 0 ≤ 30 * (2*t)^81 := by positivity
  have hL := mul_le_mul_of_nonneg_left hDenom hq
  linarith

theorem localF_at_prime (p : Nat.Primes) :
    localF (1/(p : ℝ)) = 1 + (p:ℝ)/(((p:ℝ)-1)^2*((p:ℝ)+1)) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.property.one_lt
  have h₀ : (p:ℝ) ≠ 0 := by positivity
  have h₁ : 0 < (p:ℝ)-1 := sub_pos.mpr hp
  have h₂ : 0 < (p:ℝ)+1 := by positivity
  have hRed : (1 : ℝ) - 1/(p:ℝ) ≠ 0 := by
    exact (sub_pos.mpr ((div_lt_one (by positivity : 0 < (p:ℝ))).mpr hp)).ne'
  unfold localF
  field_simp [h₀, h₁.ne', h₂.ne', hRed]
  ring

end A335319

-- This section uses the definitions in EulerCertificate and PolynomialNorm.
namespace A335319

open Polynomial Finset OMA.TotientEuler

private theorem up_weight : (∑ j ∈ Icc 2 80,
    ((exponent j).toNat : ℝ) * (1/2 : ℝ)^j) ≤ 1 := by
  have h : (∑ j ∈ Icc 2 80, ((exponent j).toNat : ℚ) * (1/2 : ℚ)^j) ≤ 1 := by decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h

private theorem down_weight : (∑ j ∈ Icc 2 80,
    ((-exponent j).toNat : ℝ) * (1/2 : ℝ)^j) ≤ 1 := by
  have h : (∑ j ∈ Icc 2 80, ((-exponent j).toNat : ℚ) * (1/2 : ℚ)^j) ≤ 1 := by decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h

private theorem product_norm_le_three (e : ℕ → ℕ)
    (h : (∑ j ∈ Icc 2 80, (e j : ℝ)*(1/2 : ℝ)^j) ≤ 1) :
    L (∏ j ∈ Icc 2 80, (1-(X : Polynomial ℝ)^j)^(e j)) ≤ 3 := by
  refine (L_prod_le _ _).trans ?_
  calc
    _ ≤ ∏ j ∈ Icc 2 80, Real.exp ((e j : ℝ)*(1/2 : ℝ)^j) := by
      apply prod_le_prod (fun i _ => L_nonneg _)
      intro j _
      refine (L_pow_le _ _).trans ?_
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (L_nonneg _)
      have h1 : L (1-(X : Polynomial ℝ)^j) ≤ 1+(1/2 : ℝ)^j := by
        simpa only [L_one, L_X_pow] using L_sub_le 1 ((X : Polynomial ℝ)^j)
      exact h1.trans (by simpa only [add_comm] using Real.add_one_le_exp ((1/2 : ℝ)^j))
    _ = Real.exp (∑ j ∈ Icc 2 80, (e j : ℝ)*(1/2 : ℝ)^j) := (Real.exp_sum _ _).symm
    _ ≤ 3 := (Real.exp_le_exp.mpr h).trans Real.exp_one_lt_three.le

theorem norm_difference_le : L (difference.map (Int.castRingHom ℝ)) ≤ 15 := by
  have hmap : difference.map (Int.castRingHom ℝ) =
      leading (X : Polynomial ℝ) - trailing X := by
    have hl := map_leading (Polynomial.mapRingHom (Int.castRingHom ℝ)) (X : Polynomial ℤ)
    have hr := map_trailing (Polynomial.mapRingHom (Int.castRingHom ℝ)) (X : Polynomial ℤ)
    have hx : Polynomial.mapRingHom (Int.castRingHom ℝ) (X : Polynomial ℤ) = X :=
      Polynomial.map_X _
    unfold difference
    exact (Polynomial.map_sub (Int.castRingHom ℝ)).trans
      (congrArg₂ (· - ·) (hl.trans (congrArg leading hx)) (hr.trans (congrArg trailing hx)))
  rw [hmap]
  have hX : L (X : Polynomial ℝ) = 1/2 := by simpa using L_X_pow 1
  have hminus : L (1-(X : Polynomial ℝ)) ≤ 3/2 := by
    have h := L_sub_le 1 (X : Polynomial ℝ)
    rw [L_one, hX] at h
    linarith
  have hplus : L (1+(X : Polynomial ℝ)) ≤ 3/2 := by
    have h := L_add_le 1 (X : Polynomial ℝ)
    rw [L_one, hX] at h
    linarith
  have hnum : L (1-(X : Polynomial ℝ)+X^3) ≤ 13/8 := by
    have h := L_add_le (1-(X : Polynomial ℝ)) (X^3)
    rw [L_X_pow] at h
    linarith
  have hu : L (up (X : Polynomial ℝ)) ≤ 3 :=
    product_norm_le_three (fun j => (exponent j).toNat) up_weight
  have hv : L (down (X : Polynomial ℝ)) ≤ 3 :=
    product_norm_le_three (fun j => (-exponent j).toNat) down_weight
  have hl : L (leading (X : Polynomial ℝ)) ≤ 13/8 * 3 := by
    rw [leading]
    exact (L_mul_le (1-X+X^3) (up X)).trans (mul_le_mul hnum hu (L_nonneg _) (by norm_num))
  have hs : L ((1-(X : Polynomial ℝ))^2) ≤ (3/2 : ℝ)^2 :=
    (L_pow_le _ _).trans (pow_le_pow_left₀ (L_nonneg _) hminus _)
  have hden : L ((1-(X : Polynomial ℝ))^2*(1+X)) ≤ (3/2 : ℝ)^2*(3/2) :=
    (L_mul_le _ _).trans (mul_le_mul hs hplus (L_nonneg _) (by norm_num))
  have hr : L (trailing (X : Polynomial ℝ)) ≤ (3/2 : ℝ)^2*(3/2)*3 := by
    rw [trailing]
    exact (L_mul_le ((1-X)^2*(1+X)) (down X)).trans (mul_le_mul hden hv (L_nonneg _) (by norm_num))
  linarith only [hl, hr, L_sub_le (leading (X : Polynomial ℝ)) (trailing (X : Polynomial ℝ))]

private theorem up_small_weight : (∑ j ∈ Icc 2 80,
    ((exponent j).toNat : ℝ) * (1/128 : ℝ)^j) ≤ 1/8 := by
  have h : (∑ j ∈ Icc 2 80, ((exponent j).toNat : ℚ) * (1/128 : ℚ)^j) ≤ 1/8 := by
    decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h

private theorem one_sub_product_le (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    1 - ∏ j ∈ s, f j ≤ ∑ j ∈ s, (1-f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hprod := Finset.prod_le_one (s := s) (fun j _ => (hf j).1) (fun j _ => (hf j).2)
    nlinarith only [ih, mul_nonneg (sub_nonneg.mpr (hf i).2) (sub_nonneg.mpr hprod)]

theorem half_le_leading {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/128) : 1/2 ≤ leading t := by
  have ht1 : t ≤ 1 := by linarith
  have hpow (j : ℕ) : 0 ≤ t^j ∧ t^j ≤ 1 := ⟨pow_nonneg ht j, pow_le_one₀ ht ht1⟩
  let f (j : ℕ) := (1-t^j)^(exponent j).toNat
  have hf (j : ℕ) : 0 ≤ f j ∧ f j ≤ 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr (hpow j).2) _, pow_le_one₀ (sub_nonneg.mpr (hpow j).2)
      (sub_le_self _ (hpow j).1)⟩
  have hdecr (j : ℕ) : 1-f j ≤ ((exponent j).toNat : ℝ)*t^j := by
    have hb := one_add_mul_le_pow (a := -(t^j)) (by linarith only [(hpow j).2]) (exponent j).toNat
    simp only [← sub_eq_add_neg, mul_neg] at hb
    dsimp [f]
    linarith only [hb]
  have hu : 1-up t ≤ 1/8 := by
    calc
      _ ≤ ∑ j ∈ Icc 2 80, (1-f j) := one_sub_product_le _ f hf
      _ ≤ ∑ j ∈ Icc 2 80, ((exponent j).toNat : ℝ)*t^j := sum_le_sum fun j _ => hdecr j
      _ ≤ ∑ j ∈ Icc 2 80, ((exponent j).toNat : ℝ)*(1/128 : ℝ)^j := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' j) (Nat.cast_nonneg _)
      _ ≤ 1/8 := up_small_weight
  have hnum : (3/4 : ℝ) ≤ 1-t+t^3 := by linarith only [ht', pow_nonneg ht 3]
  have hlow : (7/8 : ℝ) ≤ up t := by linarith only [hu]
  have h := mul_le_mul hnum hlow (by norm_num) (by linarith only [hnum])
  change 1/2 ≤ (1-t+t^3)*up t
  linarith only [h]

end A335319

namespace OMA.TotientEuler


open Filter
open scoped Topology BigOperators

/-- The finite product bound passes to the unconditionally convergent Euler product. -/
theorem norm_tprod_one_add_sub_one_le {ι R : Type*} [NormedCommRing R] [NormOneClass R]
    [CompleteSpace R] {d : ι → R} (hd : Summable fun i => ‖d i‖) :
    ‖(∏' i, (1 + d i)) - 1‖ ≤ Real.exp (∑' i, ‖d i‖) - 1 := by
  have hprod := (multipliable_one_add_of_summable hd).hasProd
  exact le_of_tendsto_of_tendsto' (hprod.sub tendsto_const_nhds).norm
    ((Real.continuous_exp.tendsto _ |>.comp hd.hasSum).sub tendsto_const_nhds)
    (fun s => s.norm_prod_one_add_sub_one_le d)

/-- Telescoping bounds the tail beginning at k+1 by 1/k. -/
theorem shifted_inv_sq {k : ℕ} (hk : 0 < k) :
    Summable (fun i : ℕ => 1 / ((i + (k + 1) : ℕ) : ℝ)^2) ∧
    (∑' i : ℕ, 1 / ((i + (k + 1) : ℕ) : ℝ)^2) ≤ 1 / (k : ℝ) := by
  have hs : Summable (fun i : ℕ => 1 / ((i + (k + 1) : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) (k+1)).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  refine ⟨hs, le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat tendsto_const_nhds ?_⟩
  intro N
  let g (i : ℕ) : ℝ := 1 / ((i : ℝ) + k)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    ∑ i ∈ Finset.range N, 1 / ((i + (k + 1) : ℕ) : ℝ)^2
      ≤ ∑ i ∈ Finset.range N, (g i - g (i+1)) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [g]
        push_cast
        have h₁ : 0 < (i:ℝ) + k := by positivity
        have h₂ : 0 < (i:ℝ) + k + 1 := by positivity
        rw [show (i:ℝ) + (k + 1) = i + k + 1 by ring,
          show (i:ℝ) + 1 + k = i + k + 1 by ring]
        field_simp
        nlinarith
    _ = g 0 - g N := Finset.sum_range_sub' g N
    _ ≤ 1 / (k : ℝ) := by
      dsimp [g]
      rw [Nat.cast_zero, zero_add]
      exact sub_le_self _ (by positivity)

/-- The same tail estimate for any injectively indexed family of integers above k. -/
theorem inv_sq_subseries {ι : Type*} {m : ι → ℕ} (hm : Function.Injective m)
    {k : ℕ} (hk : 0 < k) (hmin : ∀ i, k < m i) :
    Summable (fun i => 1 / (m i : ℝ)^2) ∧
    (∑' i, 1 / (m i : ℝ)^2) ≤ 1 / (k : ℝ) := by
  let j := fun i => m i - (k + 1)
  have hjk (i : ι) : j i + (k + 1) = m i := Nat.sub_add_cancel (hmin i)
  have hj : Function.Injective j := by
    intro a b hab
    apply hm
    rw [← hjk a, ← hjk b, hab]
  obtain ⟨hs, hle⟩ := shifted_inv_sq hk
  let f (n : ℕ) := 1 / ((n + (k + 1) : ℕ) : ℝ)^2
  have heq : (fun i => 1 / (m i : ℝ)^2) = f ∘ j := by
    funext i
    change 1 / (m i : ℝ)^2 = 1 / ((j i + (k+1) : ℕ) : ℝ)^2
    rw [hjk]
  rw [heq]
  exact ⟨hs.comp_injective hj, (tsum_comp_le_tsum_of_inj (f := f) hs
    (fun _ => by dsimp [f]; positivity) hj).trans hle⟩

/-- Real Euler product for the exact natural zeta sums used in the statement. -/
theorem real_zeta_hasProd {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p:ℝ)^s)⁻¹)
      (∑' n : ℕ, 1 / (n:ℝ)^s) := by
  let h : ℕ →*₀ ℝ := {
    toFun := fun n => 1 / (n : ℝ)^s
    map_zero' := by simp [show s ≠ 0 by omega]
    map_one' := by simp
    map_mul' := by intro a b; simp [mul_pow, div_eq_mul_inv, mul_comm] }
  have H : Summable (fun n => ‖h n‖) := by
    change Summable (fun n : ℕ => ‖1 / (n:ℝ)^s‖)
    apply (Real.summable_one_div_nat_pow.mpr (show 1 < s by omega)).congr
    intro n
    exact (Real.norm_of_nonneg (by positivity)).symm
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := h) H

/-- Any finite product over the primes below N, viewed as a product over all primes. -/
theorem small_prime_hasProd (N : ℕ) (f : ℕ → ℝ) :
    HasProd (fun p : Nat.Primes => if (p:ℕ) < N then f p else 1)
      (∏ p ∈ Nat.primesBelow N, f p) := by
  classical
  let u : Finset Nat.Primes := (Nat.primesBelow N).subtype Nat.Prime
  have hu (p : Nat.Primes) : p ∈ u ↔ (p:ℕ) < N := by
    rcases p with ⟨m, hm⟩
    exact (Finset.mem_subtype (s := Nat.primesBelow N) (a := (⟨m, hm⟩ : Subtype Nat.Prime))).trans
      (Nat.mem_primesBelow.trans (and_iff_left hm))
  have H := hasProd_prod_of_ne_finset_one (L := .unconditional Nat.Primes)
    (s := u) (f := fun p : Nat.Primes => if (p:ℕ) < N then f p else 1)
    (by intro p hp; exact if_neg (fun hn => hp ((hu p).mpr hn)))
  have hprod : (∏ p ∈ u, if (p:ℕ) < N then f p else 1) = ∏ p ∈ Nat.primesBelow N, f p := by
    calc
      _ = ∏ p ∈ u, f (p:ℕ) := Finset.prod_congr rfl (fun p hp => if_pos ((hu p).mp hp))
      _ = _ := Finset.prod_subtype_of_mem f (fun _ hp => (Nat.mem_primesBelow.mp hp).2)
  exact hprod ▸ H

/-- Removing the Euler factors below N gives exactly the corrected zeta expression. -/
theorem corrected_zeta_hasProd (N : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun p : Nat.Primes => if (p:ℕ) < N then 1 else (1 - 1/(p:ℝ)^s)⁻¹)
      ((∑' n : ℕ, 1/(n:ℝ)^s) * ∏ p ∈ Nat.primesBelow N, (1 - 1/(p:ℝ)^s)) := by
  apply ((real_zeta_hasProd hs).mul (small_prime_hasProd N (fun p => 1 - 1/(p:ℝ)^s))).congr_fun
  intro p
  have hp : 1 < (p:ℝ) := by exact_mod_cast p.property.one_lt
  have hpow : 1 < (p:ℝ)^s := one_lt_pow₀ hp (by omega)
  have hne : (1 - 1/(p:ℝ)^s) ≠ 0 := (sub_pos.mpr ((div_lt_one (by positivity)).mpr hpow)).ne'
  by_cases hn : (p:ℕ) < N
  · simp only [hn, if_true]
    exact (inv_mul_cancel₀ hne).symm
  · simp only [hn, if_false, mul_one]


/-- A finite list of signed zeta exponents can be taken inside the Euler product. -/
theorem approx_hasProd (N : ℕ) (e : ℕ → ℤ) (F : ℕ → ℝ) :
    HasProd (fun p : Nat.Primes => if (p:ℕ) < N then F p else
      ∏ s ∈ Finset.Icc 2 80, ((1 - 1 / (p:ℝ)^s)⁻¹) ^ e s)
      ((∏ p ∈ Nat.primesBelow N, F p) *
        ∏ s ∈ Finset.Icc 2 80, ((∑' n : ℕ, 1 / (n:ℝ)^s) *
          ∏ p ∈ Nat.primesBelow N, (1 - 1 / (p:ℝ)^s)) ^ e s) := by
  let U (s : ℕ) (p : Nat.Primes) : ℝ := if (p:ℕ) < N then 1 else (1 - 1/(p:ℝ)^s)⁻¹
  let z (s : ℕ) : ℝ := (∑' n : ℕ, 1/(n:ℝ)^s) * ∏ p ∈ Nat.primesBelow N, (1 - 1/(p:ℝ)^s)
  have H (s : ℕ) (hs : 2 ≤ s) : HasProd (fun p => (U s p) ^ e s) ((z s) ^ e s) := by
    have hz : 0 < z s := by
      refine mul_pos ((Real.summable_one_div_nat_pow.mpr (show 1 < s by omega)).tsum_pos
        (fun n => by positivity) 1 (by simp)) (Finset.prod_pos ?_)
      intro q hq
      have hp : 1 < (q:ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hq).2.one_lt
      have hpow : 1 < (q:ℝ)^s := one_lt_pow₀ hp (by omega)
      exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hpow)
    have h : HasProd (U s) (z s) := corrected_zeta_hasProd N hs
    cases hE : e s with
    | ofNat n =>
      change HasProd (fun p => (U s p) ^ (n : ℤ)) ((z s) ^ (n : ℤ))
      simpa only [zpow_natCast] using h.pow n
    | negSucc n =>
      simpa only [zpow_negSucc, inv_pow] using (h.inv₀ hz.ne').pow (n+1)
  have hW := hasProd_prod (s := Finset.Icc 2 80) (fun s hs => H s (Finset.mem_Icc.mp hs).1)
  apply ((small_prime_hasProd N F).mul hW).congr_fun
  intro p
  by_cases hp : (p:ℕ) < N <;> simp [U, hp]

/-- Summability and an exact uniform bound for the modeled relative errors. -/
theorem relative_tail_error {ι : Type*} {m : ι → ℕ} (hm : Function.Injective m)
    (hmin : ∀ i, 128 ≤ m i) (d : ι → ℝ)
    (hb : ∀ i, |d i| ≤ 30 * (2 / (m i : ℝ))^81) :
    Multipliable (fun i => 1 + d i) ∧ |(∏' i, (1 + d i)) - 1| ≤ 2 / (2:ℝ)^474 := by
  let C : ℝ := 120 * ((1:ℝ)/64)^79
  let g (i : ι) := 1 / (m i : ℝ)^2
  obtain ⟨hgs, hgb⟩ := inv_sq_subseries hm (by decide : 0 < 127) hmin
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hloc (i : ι) : ‖d i‖ ≤ C * g i := by
    have hm' : (128 : ℝ) ≤ m i := by exact_mod_cast hmin i
    have hpos : 0 < (m i : ℝ) := by linarith
    have hu : 2 / (m i : ℝ) ≤ 1/64 := (div_le_iff₀ hpos).mpr (by linarith)
    calc ‖d i‖ = |d i| := Real.norm_eq_abs _
         _ ≤ 30 * (2 / (m i : ℝ))^81 := hb i
         _ = 30 * ((2 / (m i : ℝ))^79 * (2 / (m i : ℝ))^2) := by rw [← pow_add]
         _ ≤ 30 * (((1:ℝ)/64)^79 * (2 / (m i : ℝ))^2) := by gcongr
         _ = C * g i := by dsimp [C, g]; ring
  have hs : Summable (fun i => ‖d i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hloc (hgs.mul_left C)
  have hE : (∑' i, ‖d i‖) ≤ 1/(2:ℝ)^474 := by
    calc (∑' i, ‖d i‖) ≤ ∑' i, C * g i := hs.tsum_le_tsum hloc (hgs.mul_left C)
         _ = C * ∑' i, g i := tsum_mul_left
         _ ≤ C * (1/127) := mul_le_mul_of_nonneg_left hgb hC
         _ = (120/127:ℝ) * (1/(2:ℝ)^474) := by
           have he : ((1:ℝ)/64)^79 = 1/(2:ℝ)^474 := by
             rw [div_pow, one_pow, show (64:ℝ) = 2^6 by norm_num, ← pow_mul]
           dsimp [C]
           rw [he]
           exact (show ∀ x : ℝ, 120 * x * (1/127) = (120/127) * x from fun x => by ring) _
         _ ≤ 1 * (1/(2:ℝ)^474) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
         _ = _ := one_mul _
  have h0 : 0 ≤ ∑' i, ‖d i‖ := tsum_nonneg (fun _ => norm_nonneg _)
  have h1 : |∑' i, ‖d i‖| ≤ 1 := by
    rw [abs_of_nonneg h0]
    exact hE.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  refine ⟨multipliable_one_add_of_summable hs, ?_⟩
  calc |(∏' i, (1 + d i)) - 1| ≤ Real.exp (∑' i, ‖d i‖) - 1 := norm_tprod_one_add_sub_one_le hs
       _ ≤ |Real.exp (∑' i, ‖d i‖) - 1| := le_abs_self _
       _ ≤ 2 * |∑' i, ‖d i‖| := Real.abs_exp_sub_one_le h1
       _ ≤ 2 / (2:ℝ)^474 := by rw [abs_of_nonneg h0, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hE) (by norm_num)


noncomputable def baseFactor (n : ℕ) : ℝ := 1 + (n:ℝ) / (((n:ℝ)-1)^2 * ((n:ℝ)+1))

noncomputable def modelFactor (e : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∏ s ∈ Finset.Icc 2 80, ((1 - 1 / (n:ℝ)^s)⁻¹) ^ e s

/-- The small-prime inclusive Euler product is bounded using 1 + 4/p². -/
theorem base_product_bound :
    Multipliable (fun p : Nat.Primes => baseFactor p) ∧ |∏' p : Nat.Primes, baseFactor p| ≤ 81 := by
  let d (p : Nat.Primes) := (p:ℝ) / (((p:ℝ)-1)^2 * ((p:ℝ)+1))
  have H (p : Nat.Primes) : ‖d p‖ ≤ 4 * (1 / (p:ℝ)^2) := by
    have hp : (2:ℝ) ≤ p := by exact_mod_cast p.property.two_le
    have h : 0 < (p:ℝ)-1 := by linarith
    rw [Real.norm_of_nonneg (by dsimp [d]; positivity)]
    dsimp [d]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg ((p:ℝ)-2)) (show 0 ≤ (p:ℝ) by positivity),
      sq_nonneg ((p:ℝ)-2), mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) (show 0 ≤ (p:ℝ) by positivity)]
  obtain ⟨hg, ht⟩ := inv_sq_subseries (m := fun p : Nat.Primes => (p:ℕ)) Subtype.val_injective
    (by decide : 0 < 1) (fun p => p.property.one_lt)
  have hs : Summable (fun p => ‖d p‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) H (hg.mul_left 4)
  have hsum : (∑' p, ‖d p‖) ≤ 4 := by
    calc (∑' p, ‖d p‖) ≤ ∑' p : Nat.Primes, 4*(1/(p:ℝ)^2) := hs.tsum_le_tsum H (hg.mul_left 4)
         _ = 4 * ∑' p : Nat.Primes, 1/(p:ℝ)^2 := tsum_mul_left
         _ ≤ 4 := by
           simp only [Nat.cast_one, div_one] at ht
           linarith
  have hprod := norm_tprod_one_add_sub_one_le hs
  let T := ∏' p : Nat.Primes, baseFactor p
  have he : |T-1| ≤ Real.exp 4 - 1 := hprod.trans (sub_le_sub_right (Real.exp_le_exp.mpr hsum) _)
  refine ⟨multipliable_one_add_of_summable hs, ?_⟩
  calc |T| = |(T-1)+1| := by rw [sub_add_cancel]
       _ ≤ |T-1|+|1| := abs_add_le _ _
       _ ≤ Real.exp 4 := by rw [abs_one]; linarith
       _ = (Real.exp 1)^4 := by rw [← Real.exp_nat_mul]; norm_num
       _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
       _ = 81 := by norm_num

/-- The exact estimate in H1 follows as soon as the local degree-80 cancellation bound is known. -/
theorem euler_approximation (e : ℕ → ℤ)
    (hb : ∀ p : Nat.Primes, 128 ≤ (p:ℕ) →
      |modelFactor e p / baseFactor p - 1| ≤ 30 * (2/(p:ℝ))^81) :
    |(∏' p : Nat.Primes, baseFactor p) -
      ((∏ p ∈ Nat.primesBelow 128, baseFactor p) *
      ∏ s ∈ Finset.Icc 2 80, ((∑' n : ℕ, 1/(n:ℝ)^s) *
      ∏ p ∈ Nat.primesBelow 128, (1 - 1/(p:ℝ)^s)) ^ e s)| ≤ (1:ℝ)/10^100 := by
  let S : Set Nat.Primes := {p | 128 ≤ (p:ℕ)}
  let d (p : Nat.Primes) := modelFactor e p / baseFactor p - 1
  have hi : Function.Injective (fun p : S => (p.1:ℕ)) :=
    Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨hm, hrel⟩ := relative_tail_error hi (fun p : S => p.2) (fun p => d p.1)
    (fun p => hb _ p.2)
  let R := ∏' p : S, (1 + d p.1)
  let T := ∏' p : Nat.Primes, baseFactor p
  have hR : HasProd (S.mulIndicator (fun p => 1 + d p)) R :=
    hasProd_subtype_iff_mulIndicator.mp hm.hasProd
  obtain ⟨hT, hTle⟩ := base_product_bound
  have hid : HasProd (fun p : Nat.Primes => if (p:ℕ) < 128 then baseFactor p else modelFactor e p)
      (T * R) := by
    apply (hT.hasProd.mul hR).congr_fun
    intro p
    by_cases h : (p:ℕ) < 128
    · have hs : p ∉ S := Nat.not_le.mpr h
      simp [h, Set.mulIndicator_of_notMem hs]
    · have hs : p ∈ S := Nat.le_of_not_gt h
      have hp : 1 < (p:ℝ) := by exact_mod_cast p.property.one_lt
      have hn : 0 < baseFactor p := by unfold baseFactor; positivity
      simp only [h, if_false, Set.mulIndicator_of_mem hs, d]
      field_simp [hn.ne']
      ring
  have heq := hid.unique (approx_hasProd 128 e baseFactor)
  rw [← heq]
  change |T - T*R| ≤ _
  have hnum : (162:ℝ)*10^100 ≤ 2^474 := by
    exact_mod_cast (by decide +kernel : (162:ℕ)*10^100 ≤ 2^474)
  calc |T-T*R| = |T| * |R-1| := by rw [← abs_mul, abs_sub_comm (T)]; congr 1; ring
       _ ≤ 81 * (2/(2:ℝ)^474) := mul_le_mul hTle hrel (abs_nonneg _) (by norm_num)
       _ = 162/(2:ℝ)^474 := by rw [← mul_div_assoc, show (81:ℝ) * 2 = 162 by norm_num]
       _ ≤ 1/(10:ℝ)^100 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hnum)

end OMA.TotientEuler

theorem OMA.solution : OMA.R_oeis_a335319_R1.H1 := by
  apply OMA.TotientEuler.euler_approximation A335319.exponent
  intro p hp
  have h128 : (128 : ℝ) ≤ p := by exact_mod_cast hp
  have ht : 0 ≤ 1/(p:ℝ) := by positivity
  have hu : 1/(p:ℝ) ≤ 1/128 := one_div_le_one_div_of_le (by norm_num) h128
  have hTail := A335319.bounded_polynomial_tail A335319.norm_difference_le ht hu
  have hDenom := A335319.half_le_leading ht hu
  have h := A335319.abs_local_error ht hu hTail hDenom
  rw [A335319.localF_at_prime, show 2 * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring] at h
  unfold OMA.TotientEuler.modelFactor OMA.TotientEuler.baseFactor
  simpa only [← one_div_pow, A335319.tail_factors_eq] using h
