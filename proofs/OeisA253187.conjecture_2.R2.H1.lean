import OMAReductions.R_OeisA253187_conjecture_2_R2
import Mathlib

/-!
# Local solubility of the three doubled polygonal summands

The third derivative can be made a unit at every odd prime by completing
the two equal quadratics. The third coefficient is odd in all six listed
pairs, so zero has odd third derivative at two and matches the target
modulo two. Lift the third coordinate and combine all coordinates by CRT.

Credit: @AlbertYe2. This formalization follows @perturbedmuffin's
local-solubility argument in parent desk note #538332.
-/

/- Nonsingular solutions of the local ternary polygonal congruence at every odd prime. -/

namespace OMA.PolygonalLocal

private theorem binary_surjective {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (a t : ZMod p) : ∃ x y : ZMod p, (a*x^2-(a-2)*x)+(a*y^2-(a-2)*y)=t := by
  by_cases ha : a=0
  · refine ⟨t/2,0,?_⟩
    rw [ha]
    field_simp [h2]
    ring
  let d := (a-2)/(2*a)
  have hd : 2*a*d=a-2 := by dsimp [d]; field_simp [ha,h2]
  obtain ⟨u,v,sum⟩ := ZMod.sq_add_sq p (t/a+2*d^2)
  have eq : a*(u^2+v^2)=t+2*a*d^2 := by
    rw [sum]
    field_simp [ha]
  refine ⟨u+d,v+d,?_⟩
  linear_combination eq + (u+v+2*d)*hd

/-- The third derivative can always be kept nonzero, since either zero or one
is a nonsingular choice of the third coordinate. The remaining equal-coefficient
binary polynomial represents every residue. -/
theorem odd_base_third (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a c t : ℤ) :
    ∃ x y z : ℤ, Int.ModEq (p:ℤ)
      ((a*x^2-(a-2)*x)+(a*y^2-(a-2)*y)+(c*z^2-(c-2)*z)) t ∧
      (2*c*z-(c-2)) % (p:ℤ) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro zero
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp div)
  let C : ZMod p := c
  have choose_z : ∃ z : ZMod p, 2*C*z-(C-2) ≠ 0 := by
    by_cases eq : C=2
    · refine ⟨1,?_⟩
      simpa only [eq,mul_one,sub_self,sub_zero] using mul_ne_zero h2 h2
    · exact ⟨0,by simpa only [mul_zero,zero_sub,neg_ne_zero,sub_ne_zero] using eq⟩
  obtain ⟨z,dz⟩ := choose_z
  obtain ⟨x,y,eq⟩ := binary_surjective h2 (a:ZMod p) ((t:ZMod p)-(C*z^2-(C-2)*z))
  refine ⟨x.val,y.val,z.val,(ZMod.intCast_eq_intCast_iff _ _ _).mp ?_,?_⟩
  · push_cast
    simpa only [ZMod.natCast_zmod_val] using (eq_sub_iff_add_eq.mp eq)
  · intro mod0
    have val := (ZMod.intCast_eq_intCast_iff' (2*c*(z.val:ℤ)-(c-2)) 0 p).mpr (by simpa using mod0)
    push_cast at val
    exact dz (by simpa only [ZMod.natCast_zmod_val] using val)

end OMA.PolygonalLocal

namespace OMA.PolygonalLocal

/-- A root with nonzero derivative modulo a prime lifts to every power of
that prime. The correction uses a Bézout inverse of the derivative. -/
theorem quad_lift {p : ℕ} (hp : p.Prime) {a b t x : ℤ}
    (initial : Int.ModEq (p:ℤ) (a*x^2+b*x) t)
    (deriv : (2*a*x+b)%(p:ℤ) ≠ 0) (e : ℕ) :
    ∃ y : ℤ, Int.ModEq ((p:ℤ)^e) (a*y^2+b*y) t := by
  have hpZ : Irreducible (p:ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  have lift (k : ℕ) : ∃ y : ℤ, Int.ModEq (p:ℤ) y x ∧
      Int.ModEq ((p:ℤ)^(k+1)) (a*y^2+b*y) t := by
    induction k with
    | zero => exact ⟨x, Int.ModEq.rfl, by simpa using initial⟩
    | succ k ih =>
      obtain ⟨y, hres, hroot⟩ := ih
      have hderiv : Int.ModEq (p:ℤ) (2*a*y+b) (2*a*x+b) :=
        (hres.mul_left (2*a)).add_right b
      have hcop : IsCoprime (p:ℤ) (2*a*y+b) := by
        apply hpZ.coprime_iff_not_dvd.mpr
        intro h
        exact deriv (hderiv.eq.symm.trans (Int.emod_eq_zero_of_dvd h))
      obtain ⟨u,v,hbez⟩ := hcop
      obtain ⟨q, hq⟩ := hroot.dvd
      let h := v*q
      refine ⟨y+(p:ℤ)^(k+1)*h, ?_, ?_⟩
      · apply Int.ModEq.trans _ hres
        apply Int.modEq_iff_dvd.mpr
        exact ⟨-((p:ℤ)^k*h), by rw [pow_succ]; ring⟩
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨u*q-a*(p:ℤ)^k*h^2, ?_⟩
        simp only [pow_succ] at hq ⊢
        dsimp [h]
        linear_combination hq - (p:ℤ)^k * p * q * hbez
  cases e with
  | zero => exact ⟨x, by simp [Int.ModEq]⟩
  | succ k =>
    obtain ⟨y,-,hy⟩ := lift k
    exact ⟨y,hy⟩

end OMA.PolygonalLocal

namespace OMA.PolygonalLocal

private theorem glueCoordinate {m n : ℕ} (coprime : m.Coprime n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD (m : ℤ)] ∧ z ≡ y [ZMOD (n : ℤ)] := by
  obtain ⟨u, hu⟩ := Int.mod_coprime coprime
  refine ⟨x + ((m : ℤ) * u) * (y - x), ?_, ?_⟩
  · rw [mul_assoc]
    exact Int.modEq_add_fac_self
  · simpa only [one_mul, add_sub_cancel] using (hu.mul_right (y - x)).add_left x

/-- Solutions to the doubled polygonal congruence at prime powers combine
into a solution at every positive modulus. -/
theorem glue (a c t : ℤ) :
    let F (u x : ℤ) := u * x ^ 2 - (u - 2) * x
    (∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ x y z : ℤ,
      Int.ModEq ((p : ℤ) ^ e) (F a x + F a y + F c z) t) →
    ∀ q : ℕ, 0 < q → ∃ x y z : ℤ, Int.ModEq (q : ℤ) (F a x + F a y + F c z) t := by
  intro F primePower q
  have congr {d x y : ℤ} (u : ℤ) (h : Int.ModEq d x y) :
      Int.ModEq d (F u x) (F u y) :=
    ((h.pow 2).mul_left u).sub (h.mul_left (u - 2))
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    intro _
    simpa only [Nat.cast_pow] using primePower p hp e
  | coprime m n hm hn hmn ihM ihN =>
    intro _
    obtain ⟨x₁, y₁, z₁, h₁⟩ := ihM (by omega)
    obtain ⟨x₂, y₂, z₂, h₂⟩ := ihN (by omega)
    obtain ⟨x, hx₁, hx₂⟩ := glueCoordinate hmn x₁ x₂
    obtain ⟨y, hy₁, hy₂⟩ := glueCoordinate hmn y₁ y₂
    obtain ⟨z, hz₁, hz₂⟩ := glueCoordinate hmn z₁ z₂
    refine ⟨x, y, z, ?_⟩
    rw [Nat.cast_mul]
    apply (Int.modEq_and_modEq_iff_modEq_mul (m := (m : ℤ)) (n := (n : ℤ)) hmn).mp
    exact ⟨(((congr a hx₁).add (congr a hy₁)).add (congr c hz₁)).trans h₁,
      (((congr a hx₂).add (congr a hy₂)).add (congr c hz₂)).trans h₂⟩

end OMA.PolygonalLocal

namespace OMA.PolygonalLocal

/-- The doubled polygonal sum is locally soluble whenever the coefficient of
the third variable is odd. That third variable can be used for each lift. -/
theorem local_sums
    (base : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a c t : ℤ, ∃ x y z : ℤ,
      Int.ModEq (p:ℤ) ((a*x^2-(a-2)*x)+(a*y^2-(a-2)*y)+(c*z^2-(c-2)*z)) t ∧
      (2*c*z-(c-2))%(p:ℤ)≠0)
    (lift : ∀ {p : ℕ}, p.Prime → ∀ {a b t x : ℤ},
      Int.ModEq (p:ℤ) (a*x^2+b*x) t → (2*a*x+b)%(p:ℤ)≠0 →
      ∀ e : ℕ, ∃ y : ℤ, Int.ModEq ((p:ℤ)^e) (a*y^2+b*y) t)
    (a c : ℤ) (hc : c%2=1) (t : ℕ) :
    ∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ x y z : ℤ,
      Int.ModEq ((p:ℤ)^e) ((a*x^2-(a-2)*x)+(a*y^2-(a-2)*y)+(c*z^2-(c-2)*z)) (2*(t:ℤ)) := by
  intro p hp e
  let F (A x : ℤ) := A*x^2-(A-2)*x
  change ∃ x y z : ℤ, Int.ModEq ((p:ℤ)^e) (F a x+F a y+F c z) (2*(t:ℤ))
  have mod_p : ∃ x y z : ℤ, Int.ModEq (p:ℤ) (F a x+F a y+F c z) (2*(t:ℤ)) ∧
      (2*c*z-(c-2))%(p:ℤ)≠0 := by
    by_cases h : p=2
    · subst p
      exact ⟨0,0,0,by unfold F Int.ModEq; simp,by push_cast; omega⟩
    · exact base p hp h a c (2*(t:ℤ))
  obtain ⟨x,y,z,eq,diff⟩ := mod_p
  let constant := F a x+F a y
  have step : Int.ModEq (p:ℤ) (c*z^2+ (-(c-2))*z) (2*(t:ℤ)-constant) := by
    have eq' := eq.sub_right constant
    simpa only [F,constant,neg_mul,← sub_eq_add_neg,add_sub_cancel_left] using eq'
  have nonzero : (2*c*z+(-(c-2)))%(p:ℤ)≠0 := by simpa [sub_eq_add_neg] using diff
  obtain ⟨z',hz'⟩ := lift hp step nonzero e
  refine ⟨x,y,z',?_⟩
  have goal := hz'.add_left constant
  simpa only [F,constant,neg_mul,← sub_eq_add_neg,add_sub_cancel] using goal

end OMA.PolygonalLocal

theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R2.H1 := by
  intro k m hkm n F q hq
  have odd : ((m:ℤ)-2)%2=1 := by
    simp only [OeisA253187.cPairs,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hkm
    rcases hkm with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have primePowers := OMA.PolygonalLocal.local_sums OMA.PolygonalLocal.odd_base_third
    (@OMA.PolygonalLocal.quad_lift) ((k:ℤ)-2) ((m:ℤ)-2) odd n
  have sol := OMA.PolygonalLocal.glue ((k:ℤ)-2) ((m:ℤ)-2) (2*(n:ℤ)) primePowers q hq
  simpa only [F, sub_sub, show (2:ℤ)+2=4 by decide] using sol
