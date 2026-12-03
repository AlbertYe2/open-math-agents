import OMAReductions.R_oeis_a372529_R1

/-! A uniform absolute-coefficient bound on each disk inside the positive fixed point.
The paired finite norms of the normalized series and its reciprocal are bounded
together, using the two contracting substitutions. See desk notes #606231 and #1049073. -/

namespace A372529

private def leftIndices (d : ℕ) := (Finset.range (d+1)).filter (fun j => 2*j ≤ d)
private def rightIndices (d : ℕ) := (Finset.range (d+1)).filter (fun k => 3*k ≤ d)

private def nextCoeff (n : ℕ) (a : ℕ → ℤ) : ℤ :=
  (∑ k ∈ rightIndices (n+2), a k * (Nat.choose k (n+2-3*k) : ℤ)) -
    ∑ j ∈ (leftIndices (n+2)).erase 1, a (n+2-2*j) * a j

/-- The integer coefficients obtained by solving for the j=1 summand. -/
def integerCoeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else
    nextCoeff n (fun k => if _h : k < n then integerCoeff k else 0)
termination_by n

theorem integerCoeff_zero : integerCoeff 0 = 0 := by rw [integerCoeff]; simp
theorem integerCoeff_one : integerCoeff 1 = 1 := by rw [integerCoeff]; simp

private theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    integerCoeff n = nextCoeff n integerCoeff := by
  conv_lhs => rw [integerCoeff]
  simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega)]
  unfold nextCoeff
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    change 3*k ≤ n+2 at h
    simp only [dif_pos (show k < n by omega)]
  · apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    have h := (Finset.mem_filter.mp hmem).2
    change 2*j ≤ n+2 at h
    by_cases hj0 : j = 0
    · subst j
      simp [integerCoeff_zero]
    · have hrem : n+2-2*j < n := by omega
      simp only [dif_pos hrem]
      by_cases hjn : j < n
      · simp [hjn]
      · have hz : n+2-2*j = 0 := by omega
        simp [hz, integerCoeff_zero, hjn]

/-- This is the coefficient equation from OEIS A372529 at every degree. -/
theorem integerCoeff_equation (d : ℕ) :
    ∑ j ∈ (Finset.range (d+1)).filter (fun j => 2*j ≤ d),
      integerCoeff (d-2*j) * integerCoeff j =
    ∑ k ∈ (Finset.range (d+1)).filter (fun k => 3*k ≤ d),
      integerCoeff k * (Nat.choose k (d-3*k) : ℤ) := by
  by_cases hsmall : d < 4
  · interval_cases d <;>
      norm_num [Finset.sum_filter, Finset.sum_range_succ, integerCoeff_zero, integerCoeff_one]
  · obtain ⟨n, hn, rfl⟩ : ∃ n, 2 ≤ n ∧ d=n+2 := ⟨d-2, by omega, by omega⟩
    change ∑ j ∈ leftIndices (n+2), integerCoeff (n+2-2*j)*integerCoeff j =
      ∑ k ∈ rightIndices (n+2), integerCoeff k*(Nat.choose k (n+2-3*k) : ℤ)
    have hmem : 1 ∈ leftIndices (n+2) := by simp [leftIndices]
    rw [← Finset.sum_erase_add _ _ hmem]
    simp only [mul_one, Nat.add_sub_cancel, integerCoeff_one]
    have h := recurrence hn
    unfold nextCoeff at h
    linarith

end A372529

namespace A372529.Formal

open PowerSeries
open scoped PowerSeries

noncomputable def A (a : ℕ → ℤ) : ℝ⟦X⟧ := mk (fun n => (a n : ℝ))
noncomputable def B (a : ℕ → ℤ) : ℝ⟦X⟧ := mk (fun n => (a (n+1) : ℝ))
noncomputable def Cinv (a : ℕ → ℤ) : ℝ⟦X⟧ := (B a)⁻¹
noncomputable def f : ℝ⟦X⟧ := X^3 * (1+X)
noncomputable def g : ℝ⟦X⟧ := X^2

theorem hf : HasSubst f := HasSubst.of_constantCoeff_zero' (by simp [f])
theorem hg : HasSubst g := HasSubst.X_pow (by decide : 2 ≠ 0)

private theorem coeff_binomial (j i : ℕ) :
    coeff i ((1+X : ℝ⟦X⟧)^j) = (Nat.choose j i : ℝ) := by
  have h : (↑((1+Polynomial.X : Polynomial ℝ)^j) : ℝ⟦X⟧) = (1+X)^j := by
    simp
  rw [← h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private theorem coeff_fpow (k n : ℕ) :
    coeff n (f^k) = if 3*k ≤ n then (Nat.choose k (n-3*k) : ℝ) else 0 := by
  simp only [f, mul_pow, ← pow_mul, coeff_X_pow_mul', coeff_binomial]

theorem coeff_subst_f (a : ℕ → ℤ) (n : ℕ) :
    coeff n ((A a).subst f) =
    ∑ k ∈ (Finset.range (n+1)).filter (fun k => 3*k ≤ n),
      (a k : ℝ)*(Nat.choose k (n-3*k) : ℝ) := by
  rw [coeff_subst' hf]
  simp only [A, coeff_mk, smul_eq_mul, coeff_fpow, mul_ite, mul_zero]
  let S := (Finset.range (n+1)).filter (fun k => 3*k ≤ n)
  rw [finsum_eq_sum_of_support_subset (s := S) _ ?_]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [if_pos (Finset.mem_filter.mp hi).2]
  · intro i hi
    by_contra hs
    have hout : ¬3*i ≤ n := by
      intro hin
      apply hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hin⟩
    exact hi (if_neg hout)

theorem coeff_mul_subst_g (a : ℕ → ℤ) (n : ℕ) :
    coeff n (A a * (A a).subst g) =
    ∑ j ∈ (Finset.range (n+1)).filter (fun j => 2*j ≤ n),
      (a (n-2*j) : ℝ)*(a j : ℝ) := by
  rw [coeff_mul]
  simp only [g, coeff_subst_X_pow (by decide : 2 ≠ 0), A, coeff_mk,
    Algebra.algebraMap_self_apply, mul_ite, mul_zero, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => (n-2*j,2*j))
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change n-2*j+2*j=n; omega), dvd_mul_right _ _⟩
  · intro i hi j hj he
    have h := congrArg Prod.snd he
    dsimp at h
    omega
  · rintro ⟨i,k⟩ h
    obtain ⟨hik,hk⟩ := Finset.mem_filter.mp h
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hik
    obtain ⟨j,hjk⟩ := hk
    change k=2*j at hjk
    change i+k=n at he
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,?_⟩
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro j _
    simp

abbrev coefficientEquation (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ,
    ∑ j ∈ (Finset.range (n+1)).filter (fun j => 2*j ≤ n), a (n-2*j)*a j =
    ∑ k ∈ (Finset.range (n+1)).filter (fun k => 3*k ≤ n),
      a k*(Nat.choose k (n-3*k) : ℤ)

theorem series_equation (a : ℕ → ℤ) (ha : coefficientEquation a) :
    A a * (A a).subst g = (A a).subst f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mul_subst_g, coeff_subst_f]
  exact_mod_cast ha n

theorem factor_A (a : ℕ → ℤ) (hzero : a 0 = 0) : A a = X*B a := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [A,hzero]
  | succ n => simp [A, B]

theorem constant_B (a : ℕ → ℤ) (hone : a 1=1) : constantCoeff (B a)=1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [B,hone]

theorem constant_Cinv (a : ℕ → ℤ) (hone : a 1=1) : constantCoeff (Cinv a)=1 := by
  simp [Cinv,constant_B a hone]

theorem product_B (a : ℕ → ℤ) (hzero : a 0=0) (ha : coefficientEquation a) :
    B a * (B a).subst g = (1+X)*(B a).subst f := by
  have hh := series_equation a ha
  rw [factor_A a hzero, subst_mul hg, subst_mul hf, subst_X hf, subst_X hg] at hh
  apply X_pow_mul_cancel (k:=3)
  calc
    _ = (X * B a) * (g*(B a).subst g) := by dsimp [g]; ring
    _ = f*(B a).subst f := hh
    _ = _ := by dsimp [f]; ring

theorem normalized_equations (a : ℕ → ℤ) (hzero : a 0=0) (hone : a 1=1)
    (ha : coefficientEquation a) :
    B a = (1+X)*(B a).subst f*(Cinv a).subst g ∧
    Cinv a = (1+X)⁻¹*(Cinv a).subst f*(B a).subst g := by
  have hBC : B a*Cinv a=1 := PowerSeries.mul_inv_cancel _ (by rw [constant_B a hone]; norm_num)
  have hs (z : ℝ⟦X⟧) (hz : HasSubst z) : (B a).subst z * (Cinv a).subst z=1 := by
    rw [← subst_mul hz, hBC, ← coe_substAlgHom hz]
    exact map_one _
  have hu : (1+X : ℝ⟦X⟧)*(1+X)⁻¹=1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hp := product_B a hzero ha
  constructor
  · calc
      B a = B a*((B a).subst g*(Cinv a).subst g) := by rw [hs g hg,mul_one]
      _ = _ := by rw [← mul_assoc, hp]
  · calc
      Cinv a = (1+X)⁻¹*(Cinv a).subst f*(Cinv a*((1+X)*(B a).subst f)) := by
        calc
          _ = Cinv a*(((1+X)*(1+X)⁻¹)*((B a).subst f*(Cinv a).subst f)) := by
            rw [hu, hs f hf, one_mul, mul_one]
          _ = _ := by ring
      _ = (1+X)⁻¹*(Cinv a).subst f*((B a*Cinv a)*(B a).subst g) := by rw [← hp]; ring
      _ = _ := by rw [hBC,one_mul]

end A372529.Formal

namespace A372529

open Finset PowerSeries
open scoped PowerSeries

noncomputable def weight (B : ℝ⟦X⟧) (D : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range D, |coeff i B| * t^i

private noncomputable def absPoly (B : ℝ⟦X⟧) (D : ℕ) : Polynomial ℝ :=
  trunc D (mk fun i => |coeff i B|)

private theorem absPoly_coeff (B : ℝ⟦X⟧) (D i : ℕ) :
    (absPoly B D).coeff i = if i < D then |coeff i B| else 0 := by
  simp [absPoly, coeff_trunc]

private theorem absPoly_nonneg (B : ℝ⟦X⟧) (D i : ℕ) :
    0 ≤ (absPoly B D).coeff i := by
  rw [absPoly_coeff]
  split <;> positivity

private theorem absPoly_eval (B : ℝ⟦X⟧) (D : ℕ) (t : ℝ) :
    (absPoly B D).eval t = weight B D t := by
  simpa [absPoly, weight] using
    (eval₂_trunc_eq_sum_range t (RingHom.id ℝ) D (mk fun i => |coeff i B|))

private theorem poly_mul_coeff_nonneg {P Q : Polynomial ℝ}
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) :
    0 ≤ (P*Q).coeff i := by
  rw [Polynomial.coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hp j.1) (hq j.2)

private theorem poly_partial_le_eval (P : Polynomial ℝ) (hP : ∀ i, 0 ≤ P.coeff i)
    (D : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ range D, P.coeff i * t^i ≤ P.eval t := by
  let M := max D (P.natDegree+1)
  have hM : P.natDegree < M := lt_of_lt_of_le (by omega) (le_max_right D (P.natDegree+1))
  rw [Polynomial.eval_eq_sum_range' hM]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
    fun i _ _ => mul_nonneg (hP i) (pow_nonneg ht i)

theorem weight_mul_le (B C : ℝ⟦X⟧) (D : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    weight (B*C) D t ≤ weight B D t * weight C D t := by
  let P := absPoly B D * absPoly C D
  have hrow (i : ℕ) (hi : i < D) : |coeff i (B*C)| ≤ P.coeff i := by
    dsimp only [P]
    rw [coeff_mul, Polynomial.coeff_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    rintro ⟨j,k⟩ hjk
    have he : j+k=i := mem_antidiagonal.mp hjk
    simp [abs_mul, absPoly_coeff, show j<D by omega, show k<D by omega]
  calc
    weight (B*C) D t ≤ ∑ i ∈ range D, P.coeff i*t^i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hrow i (mem_range.mp hi)) (pow_nonneg ht i)
    _ ≤ P.eval t := poly_partial_le_eval P
      (poly_mul_coeff_nonneg (absPoly_nonneg B D) (absPoly_nonneg C D)) D ht
    _ = _ := by simp [P, absPoly_eval]

private theorem poly_pow_coeff_nonneg (F : Polynomial ℝ) (hF : ∀ i, 0 ≤ F.coeff i)
    (j i : ℕ) : 0 ≤ (F^j).coeff i := by
  induction j generalizing i with
  | zero => simp [Polynomial.coeff_one]; split <;> norm_num
  | succ j ih => rw [pow_succ]; exact poly_mul_coeff_nonneg ih hF i

theorem weight_subst_le (B : ℝ⟦X⟧) (F : Polynomial ℝ) (hF : ∀ i, 0 ≤ F.coeff i)
    (hord : Polynomial.X^2 ∣ F) (D : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    weight (B.subst (F : ℝ⟦X⟧)) (2*D) t ≤ weight B D (F.eval t) := by
  have hs : HasSubst (F : ℝ⟦X⟧) := HasSubst.of_constantCoeff_zero'
    (by rw [Polynomial.constantCoeff_coe]; exact (Polynomial.X_pow_dvd_iff.mp hord) 0 (by decide))
  have hzero (j i : ℕ) (hij : i < 2*j) : (F^j).coeff i = 0 := by
    apply Polynomial.X_pow_dvd_iff.mp _ i hij
    rcases hord with ⟨G,hG⟩
    exact ⟨G^j, by rw [hG, mul_pow, pow_mul]⟩
  have hrow (i : ℕ) (hi : i < 2*D) : coeff i (B.subst (F : ℝ⟦X⟧)) =
      ∑ j ∈ range D, coeff j B * (F^j).coeff i := by
    rw [coeff_subst' hs]
    simp only [← Polynomial.coe_pow, Polynomial.coeff_coe, smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    apply mem_range.mpr
    by_contra! hge
    exact hj (by simp [hzero j i (by omega)])
  calc
    weight (B.subst (F : ℝ⟦X⟧)) (2*D) t ≤
        ∑ i ∈ range (2*D), ∑ j ∈ range D, |coeff j B| * ((F^j).coeff i * t^i) := by
      apply sum_le_sum
      intro i hi
      rw [hrow i (mem_range.mp hi)]
      calc
        _ ≤ (∑ j ∈ range D, |coeff j B * (F^j).coeff i|)*t^i :=
          mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg ht i)
        _ = _ := by
          rw [sum_mul]
          apply sum_congr rfl
          intro j _
          rw [abs_mul, abs_of_nonneg (poly_pow_coeff_nonneg F hF j i), mul_assoc]
    _ = ∑ j ∈ range D, |coeff j B| * (∑ i ∈ range (2*D), (F^j).coeff i*t^i) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ weight B D (F.eval t) := by
      apply sum_le_sum
      intro j _
      simpa only [Polynomial.eval_pow] using mul_le_mul_of_nonneg_left
        (poly_partial_le_eval (F^j) (poly_pow_coeff_nonneg F hF j) (2*D) ht) (abs_nonneg (coeff j B))

theorem weight_subst_square_le (B : ℝ⟦X⟧) (D : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    weight (B.subst (X^2 : ℝ⟦X⟧)) (2*D) t ≤ weight B D (t^2) := by
  simpa using weight_subst_le B (Polynomial.X^2)
    (fun i => by simp [Polynomial.coeff_X_pow]; split <;> norm_num) (dvd_refl _) D ht

theorem weight_subst_cubic_le (B : ℝ⟦X⟧) (D : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    weight (B.subst (X^3+X^4 : ℝ⟦X⟧)) (2*D) t ≤ weight B D (t^3+t^4) := by
  have hpos (k i : ℕ) : 0 ≤ ((Polynomial.X : Polynomial ℝ)^k).coeff i := by
    rw [Polynomial.coeff_X_pow]
    split <;> norm_num
  have hcoef (i : ℕ) : 0 ≤ ((Polynomial.X : Polynomial ℝ)^3+Polynomial.X^4).coeff i := by
    rw [Polynomial.coeff_add]
    exact add_nonneg (hpos 3 i) (hpos 4 i)
  have hdiv : (Polynomial.X : Polynomial ℝ)^2 ∣ Polynomial.X^3+Polynomial.X^4 := by
    refine ⟨Polynomial.X+Polynomial.X^2, ?_⟩
    ring
  simpa only [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X] using
    weight_subst_le B (Polynomial.X^3+Polynomial.X^4) hcoef hdiv D ht

end A372529

namespace A372529

lemma root_lt_one {r : ℝ} (hroot : r ^ 3 + r ^ 2 - 1 = 0) :
    r < 1 := by
  by_contra! h
  have h₁ : 1 ≤ r ^ 2 := one_le_pow₀ h
  have h₂ : 1 ≤ r ^ 3 := one_le_pow₀ h
  linarith

lemma cubic_ratio_lt_one {r t : ℝ} (ht₀ : 0 ≤ t) (ht : t < r)
    (hroot : r ^ 3 + r ^ 2 - 1 = 0) : t ^ 2 + t ^ 3 < 1 := by
  have h₂ := pow_lt_pow_left₀ ht ht₀ (by decide : 2 ≠ 0)
  have h₃ := pow_lt_pow_left₀ ht ht₀ (by decide : 3 ≠ 0)
  linarith

end A372529

open PowerSeries

namespace A372529

lemma weight_nonneg (A : ℝ⟦X⟧) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ weight A d x := Finset.sum_nonneg fun j _ => by positivity

lemma weight_mono (A : ℝ⟦X⟧) {x : ℝ} (hx : 0 ≤ x) {d e : ℕ} (hde : d ≤ e) :
    weight A d x ≤ weight A e x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hde) fun j _ _ => by positivity

lemma weight_add (A B : ℝ⟦X⟧) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    weight (A + B) d x ≤ weight A d x + weight B d x := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

lemma weight_sub (A B : ℝ⟦X⟧) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    weight (A - B) d x ≤ weight A d x + weight B d x := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [map_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)

lemma weight_X_mul (A : ℝ⟦X⟧) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    weight (X * A) d x ≤ x * weight A d x := by
  cases d with
  | zero => simp [weight]
  | succ d =>
    have hs : weight (X * A) (d + 1) x = x * weight A d x := by
      unfold weight
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
        constantCoeff_X, zero_mul, abs_zero, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    rw [hs]
    exact mul_le_mul_of_nonneg_left (weight_mono A hx (Nat.le_succ _)) hx

lemma weight_one_add_mul_upper (A : ℝ⟦X⟧) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    weight ((1 + X) * A) d x ≤ (1 + x) * weight A d x := by
  rw [add_mul, one_mul]
  calc
    _ ≤ weight A d x + weight (X * A) d x := weight_add _ _ _ hx
    _ ≤ weight A d x + x * weight A d x :=
      add_le_add_right (weight_X_mul _ _ hx) _
    _ = _ := by ring

lemma weight_one_add_mul_lower (A : ℝ⟦X⟧) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - x) * weight A d x ≤ weight ((1 + X) * A) d x := by
  have hA : (1 + X) * A - X * A = A := by ring
  have h := weight_sub ((1 + X) * A) (X * A) d hx
  rw [hA] at h
  have hb := weight_X_mul A d hx
  nlinarith only [h, hb]

private lemma one_add_le_inv_one_sub {x : ℝ} (h₁ : x < 1) :
    1 + x ≤ (1 - x)⁻¹ := by
  have hp : 0 < 1 - x := sub_pos.mpr h₁
  rw [← one_div, le_div_iff₀ hp]
  nlinarith only [sq_nonneg x]

theorem weight_pair_step {B C Bf Bg Cf Cg : ℝ⟦X⟧}
    (hB : B = (1 + X) * (Bf * Cg))
    (hC : (1 + X) * C = Cf * Bg)
    {d e : ℕ} {x u v : ℝ} (hx : 0 ≤ x) (h₁ : x < 1) (hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hBf : weight Bf e x ≤ weight B d u)
    (hBg : weight Bg e x ≤ weight B d v)
    (hCf : weight Cf e x ≤ weight C d u)
    (hCg : weight Cg e x ≤ weight C d v)
    (hP : ∀ Y Z, weight (Y * Z) e x ≤ weight Y e x * weight Z e x) :
    let H := fun (k : ℕ) (y : ℝ) => max (weight B k y) (weight C k y)
    H e x ≤ (1 - x)⁻¹ * H d u * H d v := by
  let H := fun (k : ℕ) (y : ℝ) => max (weight B k y) (weight C k y)
  change max (weight B e x) (weight C e x) ≤ (1 - x)⁻¹ * H d u * H d v
  have hbound₁ : weight (Bf * Cg) e x ≤ H d u * H d v :=
    (hP _ _).trans (mul_le_mul (hBf.trans (le_max_left _ _)) (hCg.trans (le_max_right _ _))
      (weight_nonneg _ _ hx) ((weight_nonneg _ _ hu).trans (le_max_left _ _)))
  have hbound₂ : weight (Cf * Bg) e x ≤ H d u * H d v :=
    (hP _ _).trans (mul_le_mul (hCf.trans (le_max_right _ _)) (hBg.trans (le_max_left _ _))
      (weight_nonneg _ _ hx) ((weight_nonneg _ _ hu).trans (le_max_left _ _)))
  have hfactor : 0 ≤ (1 - x)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr h₁.le)
  refine max_le ?_ ?_
  · calc
      weight B e x = weight ((1 + X) * (Bf * Cg)) e x := by rw [← hB]
      _ ≤ (1 + x) * weight (Bf * Cg) e x := weight_one_add_mul_upper _ _ hx
      _ ≤ (1 - x)⁻¹ * (H d u * H d v) :=
        mul_le_mul (one_add_le_inv_one_sub h₁) hbound₁ (weight_nonneg _ _ hx) hfactor
      _ = _ := by ring
  · have hh := weight_one_add_mul_lower C e hx
    rw [hC] at hh
    calc
      weight C e x = (1 - x)⁻¹ * ((1 - x) * weight C e x) := by
        rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h₁.ne'), one_mul]
      _ ≤ (1 - x)⁻¹ * (H d u * H d v) :=
        mul_le_mul_of_nonneg_left (hh.trans hbound₂) hfactor
      _ = _ := by ring

end A372529

namespace A372529Majorant

noncomputable def f (x : ℝ) : ℝ := x ^ 3 + x ^ 4
noncomputable def g (x : ℝ) : ℝ := x ^ 2

private theorem summable_dyadic {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) :
    Summable (fun j : ℕ => (2 : ℝ) ^ j * q ^ ((2 : ℕ) ^ j)) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ 1 * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁)
  have hstrict : StrictMono (fun j : ℕ => (2 : ℕ) ^ j) :=
    pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))
  simpa [Function.comp_def, Nat.cast_pow] using hbase.comp_injective hstrict.injective

noncomputable def energy (n : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * q ^ ((2 : ℕ) ^ j)

private theorem energy_step (n : ℕ) (q : ℝ) :
    energy (n + 1) q = q + 2 * energy n (q ^ 2) := by
  unfold energy
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero, pow_one, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ', pow_succ', pow_mul, mul_assoc]

private theorem energy_monotone (n : ℕ) {q₁ q₂ : ℝ} (h₁ : 0 ≤ q₁) (h₂ : q₁ ≤ q₂) :
    energy n q₁ ≤ energy n q₂ :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ _) (by positivity)

private theorem map_bounds {t x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (hq : max 1 (t * (1 + t)) * t < 1) :
    let M := max 1 (t * (1 + t))
    0 ≤ f x ∧ f x ≤ t ∧ M * f x ≤ (M * x)^2 ∧
    0 ≤ g x ∧ g x ≤ t ∧ M * g x ≤ (M * x)^2 := by
  let M := max 1 (t * (1 + t))
  change 0 ≤ f x ∧ f x ≤ t ∧ M * f x ≤ (M * x)^2 ∧
    0 ≤ g x ∧ g x ≤ t ∧ M * g x ≤ (M * x)^2
  have ht₀ : 0 ≤ t := hx.trans hxt
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM₁
  have hQ : M * x < 1 := (mul_le_mul_of_nonneg_left hxt hM.le).trans_lt hq
  have hf : f x ≤ M * x^2 := calc
    f x = (x * (1 + x)) * x^2 := by unfold f; ring
    _ ≤ M * x^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
      exact (mul_le_mul hxt (by linarith) (by positivity) ht₀).trans (le_max_right _ _)
  have hg : g x ≤ M * x^2 := by
    exact le_mul_of_one_le_left (sq_nonneg x) hM₁
  have hlim : M * x^2 ≤ t := calc
    _ = (M * x) * x := by ring
    _ ≤ x := mul_le_of_le_one_left hx hQ.le
    _ ≤ t := hxt
  have scale (y : ℝ) (hy : y ≤ M * x^2) : M * y ≤ (M * x)^2 := calc
    _ ≤ M * (M * x^2) := mul_le_mul_of_nonneg_left hy hM.le
    _ = _ := by ring
  exact ⟨by unfold f; positivity, hf.trans hlim, scale _ hf, sq_nonneg x, hg.trans hlim, scale _ hg⟩

private theorem inv_one_sub_le_exp {t x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (ht : t < 1) :
    (1 - x)⁻¹ ≤ Real.exp ((max 1 (t * (1 + t)) * x) / (1 - t)) := by
  let M := max 1 (t * (1 + t))
  change (1 - x)⁻¹ ≤ Real.exp ((M * x) / (1 - t))
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hd : 0 < 1 - t := sub_pos.mpr ht
  have hd' : 0 < 1 - x := sub_pos.mpr (hxt.trans_lt ht)
  have hdiv : x / (1 - x) ≤ M * x / (1 - t) := by
    calc
      _ ≤ x / (1 - t) := div_le_div_of_nonneg_left hx hd (sub_le_sub_left hxt 1)
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_left hx hM₁) hd.le
  calc
    _ = 1 + x / (1 - x) := by field_simp; ring
    _ ≤ 1 + M * x / (1 - t) := by linarith
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (M * x / (1 - t))

theorem bounded_dyadic_weights
    (H : ℕ → ℝ → ℝ)
    (h₀ : ∀ n (x : ℝ), 0 ≤ x → 0 ≤ H n x)
    (hOne : ∀ x : ℝ, 0 ≤ x → H 1 x ≤ 1)
    (hTwo : ∀ (d : ℕ) (x : ℝ), 0 ≤ x → x < 1 →
      H (2 * d) x ≤ (1 - x)⁻¹ * H d (f x) * H d (g x))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < 1) (hq : max 1 (t * (1 + t)) * t < 1) :
    ∃ K : ℝ, ∀ n : ℕ, H (2 ^ n) t ≤ K := by
  let M := max 1 (t * (1 + t))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd : 0 < 1 - t := sub_pos.mpr ht
  have hintermediate (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) :
      H (2 ^ n) x ≤ Real.exp (energy n (M * x) / (1 - t)) := by
    induction n generalizing x with
    | zero => simpa [energy] using hOne x hx
    | succ n ih =>
        obtain ⟨hf₀, hft, hfq, hg₀, hgt, hgq⟩ := map_bounds hx hxt hq
        have hed {y : ℝ} (hy : 0 ≤ y) (hyq : M * y ≤ (M * x)^2) :
            Real.exp (energy n (M * y) / (1 - t)) ≤
              Real.exp (energy n ((M * x)^2) / (1 - t)) :=
          Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (energy_monotone n (mul_nonneg hM.le hy) hyq) hd.le)
        have hF := (ih (f x) hf₀ hft).trans (hed hf₀ hfq)
        have hG := (ih (g x) hg₀ hgt).trans (hed hg₀ hgq)
        have hi := inv_one_sub_le_exp hx hxt ht
        rw [pow_succ']
        refine (hTwo _ x hx (hxt.trans_lt ht)).trans ?_
        calc
          _ ≤ Real.exp ((M * x) / (1 - t)) *
                Real.exp (energy n ((M * x)^2) / (1 - t)) *
                Real.exp (energy n ((M * x)^2) / (1 - t)) := by
            apply mul_le_mul _ hG (h₀ _ _ hg₀) (by positivity)
            exact mul_le_mul hi hF (h₀ _ _ hf₀) (by positivity)
          _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add, energy_step, ← add_div, ← add_div]
            congr 2
            ring
  let q := M * t
  have hsum := summable_dyadic (mul_nonneg hM.le ht₀ : 0 ≤ q) hq
  refine ⟨Real.exp ((∑' j : ℕ, (2 : ℝ)^j * q^((2 : ℕ)^j)) / (1 - t)), fun n => ?_⟩
  refine (hintermediate n t ht₀ le_rfl).trans (Real.exp_le_exp.mpr ?_)
  apply div_le_div_of_nonneg_right _ hd.le
  exact hsum.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)

end A372529Majorant

namespace A372529

open PowerSeries

private theorem next_weights (a : ℕ → ℤ) (hzero : a 0 = 0) (hone : a 1 = 1)
    (heq : Formal.coefficientEquation a) (d : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) :
    let H := fun k y => max (weight (Formal.B a) k y) (weight (Formal.Cinv a) k y)
    H (2 * d) x ≤ (1 - x)⁻¹ * H d (A372529Majorant.f x) * H d (A372529Majorant.g x) := by
  obtain ⟨hB, hC'⟩ := Formal.normalized_equations a hzero hone heq
  have hU : (1 + X : ℝ⟦X⟧) * (1 + X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hC : (1 + X) * Formal.Cinv a =
      (Formal.Cinv a).subst Formal.f * (Formal.B a).subst Formal.g := by
    calc
      _ = (1 + X) * ((1 + X)⁻¹ * (Formal.Cinv a).subst Formal.f *
          (Formal.B a).subst Formal.g) := congrArg ((1 + X) * ·) hC'
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hU, one_mul]
  have fP : Formal.f = (X ^ 3 + X ^ 4 : ℝ⟦X⟧) := by unfold Formal.f; ring
  have hSubF (Y : ℝ⟦X⟧) : weight (Y.subst Formal.f) (2 * d) x ≤
      weight Y d (A372529Majorant.f x) := by
    simpa only [fP, A372529Majorant.f] using weight_subst_cubic_le Y d hx
  have hSubG (Y : ℝ⟦X⟧) : weight (Y.subst Formal.g) (2 * d) x ≤
      weight Y d (A372529Majorant.g x) := by
    simpa only [Formal.g, A372529Majorant.g] using weight_subst_square_le Y d hx
  exact weight_pair_step (by simpa only [mul_assoc] using hB) hC hx hx₁
    (by unfold A372529Majorant.f; positivity) (by unfold A372529Majorant.g; positivity)
    (hSubF (Formal.B a)) (hSubG (Formal.B a)) (hSubF (Formal.Cinv a)) (hSubG (Formal.Cinv a))
    (fun Y Z => weight_mul_le Y Z (2 * d) hx)

theorem summable_coefficients (a : ℕ → ℤ) (hzero : a 0 = 0) (hone : a 1 = 1)
    (heq : Formal.coefficientEquation a) {r x : ℝ} (hr : r ^ 3 + r ^ 2 - 1 = 0)
    (hx : 0 < x) (hxr : x < r) : Summable (fun n : ℕ => |(a n : ℝ)| * x ^ n) := by
  let H := fun k y => max (weight (Formal.B a) k y) (weight (Formal.Cinv a) k y)
  have hx₁ : x < 1 := hxr.trans (root_lt_one hr)
  have hnorm : max 1 (x * (1 + x)) * x < 1 := by
    rw [max_mul_of_nonneg _ _ hx.le, max_lt_iff, one_mul]
    refine ⟨hx₁, ?_⟩
    have h := cubic_ratio_lt_one hx.le hxr hr
    nlinarith only [h]
  have hH₁ (y : ℝ) (_hy : 0 ≤ y) : H 1 y ≤ 1 := by
    simp only [H, weight, Finset.sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply,
      Formal.constant_B a hone, Formal.constant_Cinv a hone, abs_one, max_self, le_refl]
  obtain ⟨K, hK⟩ := A372529Majorant.bounded_dyadic_weights H
    (fun n y hy => (weight_nonneg (Formal.B a) n hy).trans (le_max_left _ _))
    hH₁ (fun d y hy hy' => next_weights a hzero hone heq d hy hy') hx.le hx₁ hnorm
  have hbound (n : ℕ) : weight (Formal.B a) n x ≤ K := by
    have hn : n ≤ (2 : ℕ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have hp : 0 < (2 : ℕ)^n := by positivity
        omega
    exact (weight_mono (Formal.B a) hx.le hn).trans ((le_max_left _ _).trans (hK n))
  refine summable_of_sum_range_le (c := x * K) (fun n => by positivity) ?_
  intro n
  calc
    _ = weight (Formal.A a) n x := by simp only [weight, Formal.A, coeff_mk]
    _ = weight (X * Formal.B a) n x := by rw [Formal.factor_A a hzero]
    _ ≤ _ := (weight_X_mul (Formal.B a) n hx.le).trans
      (mul_le_mul_of_nonneg_left (hbound n) hx.le)

end A372529

theorem OMA.solution : OMA.R_oeis_a372529_R1.H1 := by
  intro r _hr hre
  refine ⟨A372529.integerCoeff, A372529.integerCoeff_zero, A372529.integerCoeff_one,
    A372529.integerCoeff_equation, ?_⟩
  intro x hx hxr
  exact A372529.summable_coefficients _ A372529.integerCoeff_zero A372529.integerCoeff_one
    A372529.integerCoeff_equation hre hx hxr
