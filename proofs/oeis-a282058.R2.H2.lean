import OMAReductions.R_oeis_a282058_R2
import Mathlib

/-!
For every one of the 25 exceptional roots, a suitable quaternion of norm p
takes a finite seed vector of norm 8m+1 to a vector with residues
odd, zero and four modulo eight. Legendre's three-square theorem supplies
a quaternion of the required residue profile for every odd p greater than 11.
The kernel validates the finite residue table, the norm identity and the
conversion to a triangular number and two odd squares.

Credit: @AlbertYe2.
The Legendre proof below is copied from the merged OMA proof of
Erdos940.erdos_940.variants.three_powerful.R1.H1, with its attribution retained.
-/

/-
Legendre–Gauss three squares, sufficiency. The squarefree reduction, auxiliary primes, and Minkowski argument are from Kenta Kitamura, KitaKen1/lean-eval-conway-schneeberger-fifteen, Submission/ConwayFifteen.lean at commit 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Used under the Apache License, Version 2.0. The source project includes benchmark scaffolding copyright 2026 Lean FRO, LLC under the same license. This extraction uses only the proof and adds the natural-number and zero cases.
-/
open Matrix
namespace ThreeSquares

def IsSum3Sq (n : ℤ) : Prop := ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n

theorem IsSum3Sq.mul_sq {n : ℤ} (k : ℤ) (h : IsSum3Sq n) :
    IsSum3Sq (k ^ 2 * n) := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

private lemma odd_sq_mod8 {k : ℕ} (hk : ¬ 2 ∣ k) : k ^ 2 % 8 = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := (Nat.even_mul_succ_self j).exists_two_nsmul _
  have : k ^ 2 = 8 * t + 1 := by subst hj; ring_nf; nlinarith [ht]
  omega

theorem isSum3Sq_of_core
    (core : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) →
      IsSum3Sq (m : ℤ)) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      IsSum3Sq (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : IsSum3Sq (m : ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h8 : n % 8 = 7
      · exact absurd (by omega : n = 4 ^ 0 * (8 * (n / 8) + 7))
          (hform 0 (n / 8))
      · -- strip the square part
        obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk2 : ¬ 2 ∣ k := by
          intro ⟨j, hj⟩
          exact h4 ⟨j ^ 2 * m, by subst hj; rw [← hmk]; ring⟩
        have hkodd : k ^ 2 % 8 = 1 := odd_sq_mod8 hk2
        have hmmod : m % 8 = n % 8 := by
          have h1 : n % 8 = k ^ 2 % 8 * (m % 8) % 8 := by
            rw [← Nat.mul_mod, hmk]
          rw [hkodd, one_mul] at h1
          omega
        have hcore : IsSum3Sq (m : ℤ) := by
          refine core m hsf ?_
          have hmod4 : ¬ n % 4 = 0 := fun hc => h4 (Nat.dvd_of_mod_eq_zero hc)
          omega
        have := hcore.mul_sq (k : ℤ)
        rwa [show ((k : ℤ)) ^ 2 * (m : ℤ) = ((n : ℕ) : ℤ) by
          rw [← hmk]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet

open Finset Function

end Dirichlet

namespace Ankeny

def formR (m c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + m * z

def formPsi (c b h' x y : ℤ) : ℤ := c * x ^ 2 + 2 * b * x * y + h' * y ^ 2

def formQ (m c b h' t x y z : ℤ) : ℤ :=
  formR m c b t x y z ^ 2 + formPsi c b h' x y

theorem c_mul_formPsi {m c b h' : ℤ} (hch : c * h' = b ^ 2 + m) (x y : ℤ) :
    c * formPsi c b h' x y = (c * x + b * y) ^ 2 + m * y ^ 2 := by
  unfold formPsi
  linear_combination y ^ 2 * hch

theorem formPsi_nonneg {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (x y : ℤ) : 0 ≤ formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c * x + b * y), sq_nonneg y]

theorem formPsi_pos {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h' | h'
      · exact h'
      · exact absurd rfl h'
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    have h2 : 0 < (c * x) ^ 2 := by
      rcases lt_or_gt_of_ne hcx with h' | h' <;> nlinarith
    nlinarith [h]
  · have hy2 : 0 < y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h, sq_nonneg (c * x + b * y), mul_pos hm hy2]

theorem formQ_pos {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ m c b h' t x y z := by
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ m c b h' t 0 0 z = (m * z) ^ 2 := by
      unfold formQ formR formPsi
      ring
    rw [hQ]
    have hmz : m * z ≠ 0 := mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc hm hch hxy'
    have h2 := sq_nonneg (formR m c b t x y z)
    unfold formQ
    linarith

theorem m_dvd_formQ {m c b h' t : ℤ} (hch : c * h' = b ^ 2 + m)
    (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m) (x y z : ℤ) :
    m ∣ formQ m c b h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : m ∣ c * formQ m c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + 2 * c * t * (c * x + b * y) * z
      + c * m * z ^ 2 + y ^ 2, ?_⟩
    unfold formQ formR formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

theorem eq_of_dvd_of_lt_two_mul {m v : ℤ} (hm : 0 < m) (hv : m ∣ v)
    (h0 : 0 < v) (h2 : v < 2 * m) : v = m := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  rw [hk, mul_one]

theorem formQ_eq_m {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ m c b h' t x y z < 2 * m) :
    formQ m c b h' t x y z = m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ hch hmt hcm x y z)
    (formQ_pos hc hm hch hne) hlt

theorem even_padicValNat_of_not_isSquare {p m : ℕ} [hp : Fact p.Prime]
    (hns : ¬ IsSquare (-(m : ZMod p))) :
    ∀ N a b : ℕ, N = a ^ 2 + m * b ^ 2 → N ≠ 0 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN : p ∣ N
    · have hpb : p ∣ b := by
        by_contra hpb
        apply hns
        have hb0 : (b : ZMod p) ≠ 0 := fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero : ((a : ZMod p)) ^ 2 + (m : ZMod p) * ((b : ZMod p)) ^ 2 = 0 := by
          have h1 : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          push_cast at h1
          exact h1
        refine ⟨(a : ZMod p) * ((b : ZMod p))⁻¹, ?_⟩
        field_simp
        linear_combination -hzero
      have hpa : p ∣ a := by
        have hmb : p ∣ m * b ^ 2 := Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2 : p ∣ a ^ 2 := by
          have hsub := Nat.dvd_sub hpN hmb
          have heq : N - m * b ^ 2 = a ^ 2 := by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have hNfac : N = p ^ 2 * (a' ^ 2 + m * b' ^ 2) := by rw [hN]; ring
      have hN'0 : a' ^ 2 + m * b' ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hNfac
        exact hN0 hNfac
      have hplt : 2 ≤ p := hp.out.two_le
      have hlt : a' ^ 2 + m * b' ^ 2 < N := by
        have h1 : 0 < a' ^ 2 + m * b' ^ 2 := Nat.pos_of_ne_zero hN'0
        have hp4 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [hNfac, h1, hp4]
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.pos.ne'
      have hval : padicValNat p N
          = 2 + padicValNat p (a' ^ 2 + m * b' ^ 2) := by
        rw [hNfac, padicValNat.mul hp2 hN'0, padicValNat.prime_pow]
      rw [hval]
      exact Even.add ⟨1, rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [padicValNat.eq_zero_of_not_dvd hpN]
      exact Even.zero

theorem core_of_minkowski_point
    {m : ℕ} (hm : 0 < m) (hsf : Squarefree m)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {δ c b h' t : ℤ} (hδ : δ = 1 ∨ δ = 2) (hcδ : c = δ * q)
    (hch : c * h' = b ^ 2 + (m : ℤ))
    (hmt : (m : ℤ) ∣ c * t ^ 2 + 1)
    (hcm : IsCoprime c (m : ℤ))
    (hC1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ (m : ℤ) c b h' t x y z < 2 * m) :
    ThreeSquares.IsSum3Sq (m : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hQm := formQ_eq_m hc hmZ hch hmt hcm hne hlt
  have hcpsi := c_mul_formPsi hch x y
  have hv0 : 0 ≤ formPsi c b h' x y := formPsi_nonneg hc hmZ hch x y
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR (m : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + v = (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcδ]
      intro hdvd
      rcases hppZ.dvd_mul.mp hdvd with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact hppZ.not_unit (isUnit_of_dvd_one hdδ)
        · have h2' : p ∣ 2 := by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq' : p ∣ q := by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hpcZ : ((c : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm : p ∣ m
    · -- impossible branch
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = (m : ℤ) - v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub hpmZ hpvZ
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - (m : ℤ) * y ^ 2 := by
          rw [hvd, hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c) (Dvd.dvd.mul_right hpmZ (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : (c - y ^ 2) * ((m₁ : ℕ) : ℤ)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + b * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(c - y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · exact h
        · exact absurd (Int.natCast_dvd_natCast.mp h) hpm₁
      have hsqc : IsSquare ((c : ℤ) : ZMod p) := by
        have h0 : ((c - y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0
        exact ⟨((y : ℤ) : ZMod p), by linear_combination h0⟩
      have hsqnc : IsSquare ((-c : ℤ) : ZMod p) := hC1 p hpp ⟨m₁, hm₁⟩ hp2
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqnc.mul hsqc.inv
        have he : ((-c : ℤ) : ZMod p) * ((c : ℤ) : ZMod p)⁻¹ = -1 := by
          push_cast
          field_simp
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    · -- descent branch
      have hmp0 : ((m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have hnsm : ¬ IsSquare (-((m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare ((m : ℕ) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          rw [hveq] at hcast  -- placeholder; fixed below if needed
          exact ⟨((R₁ : ℤ) : ZMod p), by linear_combination -hcast⟩
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((m : ℕ)) : ZMod p) * ((m : ℕ) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      -- ℕ-side equation `c·v = A² + m·y²`
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

theorem exists_prime_delta (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : ¬ 2 ∣ m₀)
    (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) (r : ℕ) (hr : r = 1 ∨ r = 5) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ q % 8 = r ∧ (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
  haveI : NeZero m₀ := ⟨hm₀.ne'⟩
  haveI : NeZero (8 * m₀) := ⟨by positivity⟩
  have h8m : Nat.Coprime 8 m₀ := by
    have h2 : Nat.Coprime 2 m₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have hδu : IsUnit ((δ : ℕ) : ZMod m₀) := by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru : IsUnit ((r : ℕ) : ZMod 8) := by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · exact ⟨⟨5, 5, by decide, by decide⟩, by rfl⟩
  set w : ZMod m₀ := -(((δ : ℕ) : ZMod m₀))⁻¹ with hw
  have hwu : IsUnit w := by
    rw [hw]
    have hmul : (-((((δ : ℕ) : ZMod m₀)))⁻¹) * (-(((δ : ℕ) : ZMod m₀))) = 1 := by
      rw [neg_mul_neg, mul_comm]
      exact ZMod.mul_inv_of_unit _ hδu
    exact ⟨⟨_, _, hmul, by rwa [mul_comm] at hmul⟩, rfl⟩
  set e2 := ZMod.chineseRemainder h8m with he2
  set α : ZMod (8 * m₀) := e2.symm (((r : ℕ) : ZMod 8), w) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hru, hwu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have hsplit : ((q : ZMod 8), (q : ZMod m₀)) = (((r : ℕ) : ZMod 8), w) := by
    have h1 : e2 ((q : ℕ) : ZMod (8 * m₀)) = (((r : ℕ) : ZMod 8), w) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : q % 8 = r := by
    have h1 : (q : ZMod 8) = ((r : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : q % 8 = r % 8 := (ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    rcases hr with h3 | h3 <;> omega
  have hqm₀ : (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
    have h1 : (q : ZMod m₀) = w := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : (((δ : ℤ) * q + 1 : ℤ) : ZMod m₀) = 0 := by
      push_cast
      rw [h1, hw]
      have := ZMod.mul_inv_of_unit _ hδu
      ring_nf
      ring_nf at this
      linear_combination -this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q, hqp, hqgt, hq8, hqm₀⟩

open scoped NumberTheorySymbols in

theorem jacobi_chain_odd {m : ℕ} (hm2 : m % 2 = 1)
    {δ q : ℕ} (hq4 : q % 4 = 1) (hqodd : q % 2 = 1)
    (hδcase : (δ = 1 ∧ m % 4 = 1) ∨ (δ = 2 ∧ m % 8 = 3))
    (hres : (m : ℤ) ∣ (δ : ℤ) * q + 1) :
    J((-(m : ℤ)) | q) = 1 := by
  have hoddm : Odd m := Nat.odd_iff.mpr hm2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-(m : ℤ)) | q) = J((-1 : ℤ) | q) * J(((m : ℕ) : ℤ) | q) := by
    rw [← jacobiSym.mul_left]
    congr 1
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have hδm : Int.gcd ((δ : ℕ) : ℤ) m = 1 := by
    rcases hδcase with ⟨h6, _⟩ | ⟨h6, _⟩ <;> subst h6
    · simp
    · have hcop : Nat.Coprime 2 m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hcop
  have h4 : J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) - (-1) = (δ : ℤ) * q + 1 by ring]
        exact hres))
    exact hmodeq
  have hsq := jacobiSym.sq_one hδm
  have h5 : J(((q : ℕ) : ℤ) | m)
      = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by
    calc J(((q : ℕ) : ℤ) | m)
        = J(((δ : ℕ) : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J(((δ : ℕ) : ℤ) | m)
          * (J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h4]
  rcases hδcase with ⟨h6, hm4⟩ | ⟨h6, hm8⟩ <;> subst h6
  · have e1 : J(((1 : ℕ) : ℤ) | m) = 1 := by
      norm_num [jacobiSym.one_left]
    have e2 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num
  · have hm4 : m % 4 = 3 := by omega
    have e1 : J(((2 : ℕ) : ℤ) | m) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by norm_num,
        jacobiSym.at_two hoddm, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hm2, hm8]
    have e2 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num

open scoped NumberTheorySymbols in

theorem jacobi_chain_even {m₀ : ℕ} (hm₀2 : m₀ % 2 = 1)
    {q : ℕ} (hqodd : q % 2 = 1) (hq4 : q % 4 = 1)
    (hcase : (m₀ % 4 = 1 ∧ q % 8 = 1) ∨ (m₀ % 4 = 3 ∧ q % 8 = 5))
    (hres : (m₀ : ℤ) ∣ (q : ℤ) + 1) :
    J((-((2 * m₀ : ℕ) : ℤ)) | q) = 1 := by
  have hoddm : Odd m₀ := Nat.odd_iff.mpr hm₀2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-((2 * m₀ : ℕ) : ℤ)) | q)
      = J((-1 : ℤ) | q) * (J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q)) := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have h4 : J(((q : ℕ) : ℤ) | m₀) = J((-1 : ℤ) | m₀) := by
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m₀ : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q : ℕ) : ℤ)) - (-1) = (q : ℤ) + 1 by ring]
        exact hres))
    exact hmodeq
  rcases hcase with ⟨hm4, hq8⟩ | ⟨hm4, hq8⟩
  · have e1 : J((2 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num
  · have e1 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num

theorem exists_b_h' {m q : ℕ} [Fact q.Prime] (hqodd : q % 2 = 1)
    {δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hmδ : δ = 2 → m % 2 = 1)
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b h' : ℤ, ((δ : ℤ) * q) * h' = b ^ 2 + (m : ℤ) := by
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + m := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h', hh'⟩ := hb₀
    refine ⟨(r.val : ℤ), h', ?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b : ℤ := if 2 ∣ (r.val : ℤ) then (r.val : ℤ) + q else (r.val : ℤ) with hb
    have hqb : (q : ℤ) ∣ b ^ 2 + m := by
      rw [hb]
      split_ifs with h
      · have hexp : ((r.val : ℤ) + q) ^ 2 + m
            = ((r.val : ℤ) ^ 2 + m) + (q : ℤ) * (2 * r.val + q) := by ring
        rw [hexp]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have hbodd : ¬ (2 : ℤ) ∣ b := by
      rw [hb]
      split_ifs with h
      · intro h2
        omega
      · exact h
    have h2b : (2 : ℤ) ∣ b ^ 2 + m := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨(b - 1) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, (m : ℤ) = 2 * j + 1 := ⟨((m : ℤ) - 1) / 2, by omega⟩
      exact ⟨2 * k ^ 2 + 2 * k + j + 1, by rw [hk, hj]; ring⟩
    have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc : Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h', hh'⟩ := hcop.mul_dvd h2b hqb
    refine ⟨b, h', ?_⟩
    push_cast
    linarith [hh']

theorem exists_ankeny_data {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ (q : ℕ) (δ c b h' t : ℤ),
      q.Prime ∧ q % 4 = 1 ∧ (δ = 1 ∨ δ = 2) ∧ c = δ * q ∧
      c * h' = b ^ 2 + (m : ℤ) ∧ ((m : ℤ) ∣ c * t ^ 2 + 1) ∧
      IsCoprime c (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p)) := by
  by_cases hpar : m % 2 = 1
  · -- odd case
    set δN : ℕ := if m % 8 = 3 then 2 else 1 with hδN
    have hδN12 : δN = 1 ∨ δN = 2 := by rw [hδN]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by omega
    have hqodd : q % 2 = 1 := by omega
    have hδcase : (δN = 1 ∧ m % 4 = 1) ∨ (δN = 2 ∧ m % 8 = 3) := by
      rw [hδN]
      split_ifs with h
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hJ := jacobi_chain_odd hpar hq4 hqodd hδcase hres
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ := exists_b_h' hqodd hδN12 (fun _ => hpar) hsq
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hδm : Nat.Coprime δN m := by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm : IsCoprime ((δN : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcast : ((δN : ℤ) * q) = (((δN * q : ℕ)) : ℤ) := by push_cast; ring
      rw [hcast, Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q, (δN : ℤ), (δN : ℤ) * q, b, h', 1, hqp, hq4, ?_, rfl, hch, ?_, hcm, ?_⟩
    · rcases hδN12 with h1 | h1
      · exact Or.inl (by rw [h1]; norm_num)
      · exact Or.inr (by rw [h1]; norm_num)
    · rw [one_pow, mul_one]
      exact hres
    · intro p hpp hpm hp2
      have hpd : ((p : ℕ) : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0 : (((δN : ℤ) * q + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  · -- even case
    have hm₀odd : (m / 2) % 2 = 1 := by omega
    have hm₀pos : 0 < m / 2 := by omega
    have hm2 : m = 2 * (m / 2) := by omega
    set r : ℕ := if m % 8 = 2 then 1 else 5 with hrdef
    have hr15 : r = 1 ∨ r = 5 := by rw [hrdef]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta (m / 2) hm₀pos (by omega) 1 (Or.inl rfl) r hr15 m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by rcases hr15 with h | h <;> omega
    have hqodd : q % 2 = 1 := by rcases hr15 with h | h <;> omega
    have hres' : ((m / 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by
      have hres2 := hres
      rw [Nat.cast_one, one_mul] at hres2
      exact hres2
    have hcase : ((m / 2) % 4 = 1 ∧ q % 8 = 1) ∨ ((m / 2) % 4 = 3 ∧ q % 8 = 5) := by
      rw [hrdef] at hq8
      split_ifs at hq8 with h
      · exact Or.inl ⟨by omega, hq8⟩
      · exact Or.inr ⟨by omega, hq8⟩
    have hJ := jacobi_chain_even hm₀odd hqodd hq4 hcase hres'
    have hJm : jacobiSym (-(m : ℤ)) q = 1 := by
      have hmcast : ((m : ℕ) : ℤ) = ((2 * (m / 2) : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm2
      rw [hmcast]
      exact hJ
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ :=
      exists_b_h' hqodd (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have hmdvd : (m : ℤ) ∣ (q : ℤ) + 1 := by
      have h2d : (2 : ℤ) ∣ (q : ℤ) + 1 := by omega
      have hcop2 : IsCoprime (2 : ℤ) ((m / 2 : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul := hcop2.mul_dvd h2d hres'
      have hmcast : ((m : ℕ) : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [hmcast]
      exact hmul
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hmdvd
      have hd2 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hcm : IsCoprime ((1 : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, one_mul, Int.gcd_natCast_natCast]
      exact hqm
    refine ⟨q, 1, (1 : ℤ) * q, b, h', 1, hqp, hq4, Or.inl rfl, rfl, ?_, ?_, hcm, ?_⟩
    · have hch2 := hch
      rw [Nat.cast_one] at hch2
      exact hch2
    · rw [one_pow, mul_one, one_mul]
      exact hmdvd
    · intro p hpp hpm hp2
      have hpm₀ : p ∣ m / 2 := by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd : ((p : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm₀) hres'
      have h0 : (((q : ℤ) + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0

def MinkowskiPoint : Prop :=
  ∀ m c b h' t : ℤ, 0 < m → 0 < c → c * h' = b ^ 2 + m →
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ formQ m c b h' t x y z < 2 * m

theorem isSum3Sq_of_minkowskiPoint (W3 : MinkowskiPoint) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ThreeSquares.IsSum3Sq (n : ℤ) := by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m hsf hmod
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
    exists_ankeny_data hm hmod
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  obtain ⟨x, y, z, hne, hlt⟩ :=
    W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt
end Ankeny

open Matrix
namespace Ankeny


private lemma gamma_five_half : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos

private lemma volume_const_gt {m : ℝ} (hm : 0 < m) :
    8 * (m * Real.sqrt m)
      < Real.sqrt (2 * m) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ := sqrt_pi_pos
  have h2m : Real.sqrt (2 * m) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs21 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 2 * Real.sqrt m) ^ 3
      = 2 * Real.sqrt 2 * (m * Real.sqrt m) := by
    linear_combination (Real.sqrt 2 * Real.sqrt m ^ 3) * h22
      + (2 * Real.sqrt 2 * Real.sqrt m) * hmm
  rw [gamma_five_half, h2m, hgam, hcube,
    show 2 * Real.sqrt 2 * (m * Real.sqrt m) * (4 / 3 * Real.pi)
      = 2 * Real.sqrt 2 * (4 / 3 * Real.pi) * (m * Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3, hs21, hs2]

private noncomputable def matM (m c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, m;
     Real.sqrt c, b / Real.sqrt c, 0;
     0, Real.sqrt (m / c), 0]

private lemma matM_entries (m c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + m * w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c * w 0 + b / Real.sqrt c * w 1
    ∧ (matM m c b t).mulVec w 2 = Real.sqrt (m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM_det {m c b t : ℝ} (hc : 0 < c) :
    (matM m c b t).det = m * Real.sqrt m := by
  have h1 : Real.sqrt c * Real.sqrt (m / c) = Real.sqrt m := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [matM, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination m * h1

private lemma matM_normsq {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) (w : Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0) ^ 2 + ((matM m c b t).mulVec w 1) ^ 2
      + ((matM m c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM_entries m c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ m hc.ne'
  have hbs : b / sc = b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-b) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + b * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in

private theorem exists_int_point {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 2 * m := by
  classical
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * m := by linarith
  have hrpos : (0 : ℝ) < Real.sqrt (2 * m) := Real.sqrt_pos.mpr h2m
  have hdet : LinearMap.det (Matrix.toLin' (matM m c b t)) = m * Real.sqrt m := by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have hdetpos : (0 : ℝ) < m * Real.sqrt m := mul_pos hm hsqm
  have hdetne : LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0 := by
    rw [hdet]
    exact hdetpos.ne'
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2 * m)) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} with hSdef
  have hSconv : Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' (matM m c b t))
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_setOf_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal ((m * Real.sqrt m)⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hdet,
      hs₀vol, abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2 * m)))
      = ENNReal.ofReal (Real.sqrt (2 * m) ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hkey := volume_const_gt hm
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith
  haveI : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (n j : ℝ) := by
    intro j
    rw [← hn]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_setOf_eq] at hxS'
    rw [matM_normsq hm hc hch] at hxS'
    rw [hxfun 0, hxfun 1, hxfun 2] at hxS'
    exact hxS'

theorem minkowskiPoint_holds : MinkowskiPoint := by
  intro m c b h' t hm hc hch
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ m c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < (((2 : ℤ) * m : ℤ) : ℝ) := by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

theorem sum_three_squares (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn hform
end Ankeny

namespace OMA.A282058

def Good (a b c d : ℤ) : Prop :=
  a%2+b%2+c%2+d%2=3 ∨
    (a%2+b%2+c%2+d%2=1 ∧
      (1 ≤ (if a%4=2 then 1 else 0)+(if b%4=2 then 1 else 0)+
        (if c%4=2 then 1 else 0)+(if d%4=2 then 1 else 0) ∧
       (if a%4=2 then 1 else 0)+(if b%4=2 then 1 else 0)+
        (if c%4=2 then 1 else 0)+(if d%4=2 then 1 else 0) ≤ 2))

instance (a b c d : ℤ) : Decidable (Good a b c d) := by unfold Good; infer_instance

private def rotate (a b c d : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (x,y,z) := v
  ((a*a+b*b-c*c-d*d)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z,
   2*(b*c+a*d)*x+(a*a-b*b+c*c-d*d)*y+2*(c*d-a*b)*z,
   2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a*a-b*b-c*c+d*d)*z)

private def norm (v : ℤ × ℤ × ℤ) : ℤ := v.1^2+v.2.1^2+v.2.2^2

private theorem rotate_norm (a b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    norm (rotate a b c d v) = (a^2+b^2+c^2+d^2)^2*norm v := by
  obtain ⟨x,y,z⟩ := v
  dsimp [rotate,norm]
  ring

private def pattern (v : ℤ × ℤ × ℤ) : Prop :=
  (v.1%2=1 ∧ ((v.2.1%8=0 ∧ v.2.2%8=4) ∨ (v.2.1%8=4 ∧ v.2.2%8=0))) ∨
  (v.2.1%2=1 ∧ ((v.1%8=0 ∧ v.2.2%8=4) ∨ (v.1%8=4 ∧ v.2.2%8=0))) ∨
  (v.2.2%2=1 ∧ ((v.1%8=0 ∧ v.2.1%8=4) ∨ (v.1%8=4 ∧ v.2.1%8=0)))

private instance (v : ℤ × ℤ × ℤ) : Decidable (pattern v) := by unfold pattern; infer_instance

private theorem good_mod (a b c d : ℤ) :
    Good a b c d → Good (a%4) (b%4) (c%4) (d%4) := by
  have mod2 (x : ℤ) : x%4%2=x%2 := by omega
  have mod4 (x : ℤ) : x%4%4=x%4 := by omega
  intro h
  simpa only [Good,mod2,mod4] using h

private theorem rotate_congr (a b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    pattern (rotate (a%4) (b%4) (c%4) (d%4) v) → pattern (rotate a b c d v) := by
  obtain ⟨x,y,z⟩ := v
  generalize ea : a%4 = A
  generalize eb : b%4 = B
  generalize ec : c%4 = C
  generalize ed : d%4 = D
  have ha : a = A+4*(a/4) := by omega
  have hb : b = B+4*(b/4) := by omega
  have hc : c = C+4*(c/4) := by omega
  have hd : d = D+4*(d/4) := by omega
  have ha' : ∃ u : ℤ, a = A+4*u := ⟨_,ha⟩
  have hb' : ∃ u : ℤ, b = B+4*u := ⟨_,hb⟩
  have hc' : ∃ u : ℤ, c = C+4*u := ⟨_,hc⟩
  have hd' : ∃ u : ℤ, d = D+4*u := ⟨_,hd⟩
  obtain ⟨u,rfl⟩ := ha'
  obtain ⟨w,rfl⟩ := hb'
  obtain ⟨i,rfl⟩ := hc'
  obtain ⟨j,rfl⟩ := hd'
  let sa := A*u+2*u^2
  let sb := B*w+2*w^2
  let sc := C*i+2*i^2
  let sd := D*j+2*j^2
  let ab := A*w+B*u+4*u*w
  let ac := A*i+C*u+4*u*i
  let ad := A*j+D*u+4*u*j
  let bc := B*i+C*w+4*w*i
  let bd := B*j+D*w+4*w*j
  let cd := C*j+D*i+4*i*j
  let base := rotate A B C D (x,y,z)
  let lift := rotate (A+4*u) (B+4*w) (C+4*i) (D+4*j) (x,y,z)
  have ex : lift.1 = base.1+8*((sa+sb-sc-sd)*x+(bc-ad)*y+(bd+ac)*z) := by
    dsimp [lift,base,rotate,sa,sb,sc,sd,bc,ad,bd,ac]
    ring
  have ey : lift.2.1 = base.2.1+8*((bc+ad)*x+(sa-sb+sc-sd)*y+(cd-ab)*z) := by
    dsimp [lift,base,rotate,sa,sb,sc,sd,bc,ad,cd,ab]
    ring
  have ez : lift.2.2 = base.2.2+8*((bd-ac)*x+(cd+ab)*y+(sa-sb-sc+sd)*z) := by
    dsimp [lift,base,rotate,sa,sb,sc,sd,bd,ac,cd,ab]
    ring
  change pattern base → pattern lift
  unfold pattern
  rw [ex,ey,ez]
  have stay (k t : ℤ) : (k+8*t)%2=k%2 ∧ (k+8*t)%8=k%8 := by omega
  intro h
  simpa only [stay] using h

private theorem pattern_arrange (v : ℤ × ℤ × ℤ) (h : pattern v) :
    ∃ x y z : ℤ, x%2=1 ∧ y%8=0 ∧ z%8=4 ∧ x^2+y^2+z^2=norm v := by
  obtain ⟨a,b,c⟩ := v
  rcases h with ⟨h,⟨h1,h2⟩|⟨h1,h2⟩⟩ | ⟨h,⟨h1,h2⟩|⟨h1,h2⟩⟩ | ⟨h,⟨h1,h2⟩|⟨h1,h2⟩⟩
  · exact ⟨a,b,c,h,h1,h2,rfl⟩
  · exact ⟨a,c,b,h,h2,h1,by dsimp [norm]; ring⟩
  · exact ⟨b,a,c,h,h1,h2,by dsimp [norm]; ring⟩
  · exact ⟨b,c,a,h,h2,h1,by dsimp [norm]; ring⟩
  · exact ⟨c,a,b,h,h1,h2,by dsimp [norm]; ring⟩
  · exact ⟨c,b,a,h,h2,h1,by dsimp [norm]; ring⟩

end OMA.A282058

namespace OMA.A282058
open OMA.S_oeis_a282058

/- For each root, the first array stores three-square seed vectors. The second
   array is indexed by the four quaternion residues, in lexicographic order. -/
private def seedData : ℕ → Array (ℤ × ℤ × ℤ) × Array ℕ
  | 4 => (#[(4, 1, 4), (1, 4, 4), (-2, 2, 5), (2, 2, 5)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0])
  | 7 => (#[(4, 4, 5), (-2, 2, 7), (4, 5, 4), (2, 2, 7)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 3, 0, 3,
      0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 2, 0, 0, 0, 0, 1, 0, 1,
      0, 0, 2, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 3, 0, 1, 0, 1, 0, 3, 3, 0, 3, 0, 0, 1, 0, 3, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 3, 0, 1, 2, 0, 0, 0, 0, 3, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 3, 0, 3, 0,
      0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 1, 0, 1,
      0, 0, 2, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 3, 0, 3, 0, 0, 3, 0, 1, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 3, 2, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 1, 0, 1, 0, 0, 3, 0, 1, 3, 0, 3, 0])
  | 9 => (#[(0, 3, 8), (0, 8, 3), (-6, 1, 6), (1, 6, 6), (6, 1, 6)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 4,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 4, 0, 3, 0, 3, 0, 2, 4, 0, 4, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 4, 0, 3, 0, 2, 0, 4, 3, 0, 3, 0, 0, 2, 0, 4, 2, 0, 2, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 4, 1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 0, 2, 2, 0, 2, 0, 0, 4, 0, 2, 3, 0, 3, 0,
      0, 0, 1, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 4, 0, 4, 0])
  | 14 => (#[(0, 7, 8), (0, 8, 7), (-10, 2, 3), (2, 10, 3)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0])
  | 22 => (#[(8, 7, 8), (7, 8, 8), (-2, 2, 13), (2, 2, 13)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0])
  | 42 => (#[(0, 9, 16), (0, 16, 9), (-18, 2, 3), (2, 18, 3)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0])
  | 43 => (#[(8, 5, 16), (5, 8, 16), (7, 10, 14), (10, 14, 7), (10, 7, 14)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 4, 0, 2,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 4, 0, 2, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 2, 0, 2, 0, 0, 3, 0, 4, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 2, 3, 0, 3, 0, 0, 2, 0, 2, 4, 0, 4, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 4, 0, 2,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 2, 4, 0, 4, 0, 0, 2, 0, 2, 3, 0, 3, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 2, 0, 4, 0, 4, 0, 3, 2, 0, 2, 0, 0, 4, 0, 3, 2, 0, 2, 0])
  | 48 => (#[(4, 12, 15), (5, 6, 18), (6, 18, 5), (4, 15, 12), (6, 5, 18)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 0, 0, 4, 0, 1,
      0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 3, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 4, 0, 1, 3, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 0, 2, 0, 0, 1, 0, 1, 4, 0, 4, 0,
      0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 4, 0, 1,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 1, 4, 0, 4, 0, 0, 1, 0, 1, 2, 0, 2, 0,
      0, 0, 0, 0, 0, 2, 0, 1, 3, 0, 0, 0, 0, 1, 0, 4, 0, 4, 0, 2, 1, 0, 1, 0, 0, 4, 0, 2, 1, 0, 1, 0])
  | 52 => (#[(4, 1, 20), (1, 4, 20), (10, 11, 14), (5, 14, 14), (14, 5, 14)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 4,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 4, 0, 3, 0, 3, 0, 2, 4, 0, 4, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 4, 0, 3, 0, 2, 0, 4, 3, 0, 3, 0, 0, 2, 0, 4, 2, 0, 2, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 4, 1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 0, 2, 2, 0, 2, 0, 0, 4, 0, 2, 3, 0, 3, 0,
      0, 0, 1, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 4, 0, 4, 0])
  | 67 => (#[(4, 11, 20), (4, 20, 11), (2, 7, 22), (2, 23, 2)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0,
      0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0])
  | 69 => (#[(12, 3, 20), (3, 12, 20), (-18, 2, 15), (2, 18, 15)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0])
  | 72 => (#[(0, 1, 24), (0, 24, 1), (6, 10, 21), (6, 21, 10), (21, 6, 10)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 4,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 4, 0, 2, 0, 2, 0, 3, 4, 0, 4, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 4, 0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 2, 0, 4, 3, 0, 3, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 4, 1, 0, 0, 0, 0, 2, 0, 3, 0, 4, 0, 2, 3, 0, 3, 0, 0, 4, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 4, 0, 4, 0])
  | 87 => (#[(0, 11, 24), (0, 24, 11), (-6, 6, 25), (6, 6, 25)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0])
  | 114 => (#[(12, 12, 25), (2, 3, 30), (2, 30, 3), (9, 16, 24), (3, 2, 30)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 0, 0, 1, 0, 4,
      0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 3, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 0, 2, 0, 2, 0, 1, 4, 0, 4, 0, 0, 2, 0, 1, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 4, 0, 2, 0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 4, 1, 0, 1, 0,
      0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4, 0, 1, 1, 0, 1, 0, 0, 4, 0, 1, 2, 0, 2, 0,
      0, 0, 0, 0, 0, 2, 0, 4, 3, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0, 2, 4, 0, 4, 0])
  | 144 => (#[(0, 8, 33), (6, 21, 26), (6, 26, 21), (0, 33, 8), (21, 6, 26)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 0, 0, 1, 0, 4,
      0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 3, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 0, 2, 0, 2, 0, 1, 4, 0, 4, 0, 0, 2, 0, 1, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 4, 0, 2, 0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 4, 1, 0, 1, 0,
      0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4, 0, 1, 1, 0, 1, 0, 0, 4, 0, 1, 2, 0, 2, 0,
      0, 0, 0, 0, 0, 2, 0, 4, 3, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0, 2, 4, 0, 4, 0])
  | 157 => (#[(4, 4, 35), (10, 14, 31), (4, 35, 4), (1, 10, 34), (10, 1, 34)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 3, 0, 4,
      0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 2, 0, 0, 0, 0, 1, 0, 1,
      0, 0, 2, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 3, 4, 0, 4, 0, 0, 1, 0, 3, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 3, 0, 1, 2, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 3, 0, 3, 0,
      0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0, 1, 0, 1,
      0, 0, 2, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 1, 0, 3, 0, 4, 0, 1, 3, 0, 3, 0, 0, 4, 0, 1, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 1, 0, 1, 0, 0, 3, 0, 1, 4, 0, 4, 0])
  | 159 => (#[(12, 20, 27), (6, 9, 34), (6, 34, 9), (11, 24, 24), (9, 6, 34)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 0, 0, 1, 0, 4,
      0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 3, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 0, 2, 0, 2, 0, 1, 4, 0, 4, 0, 0, 2, 0, 1, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 4, 0, 2, 0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 4, 1, 0, 1, 0,
      0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4, 0, 1, 1, 0, 1, 0, 0, 4, 0, 1, 2, 0, 2, 0,
      0, 0, 0, 0, 0, 2, 0, 4, 3, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0, 2, 4, 0, 4, 0])
  | 169 => (#[(8, 8, 35), (1, 14, 34), (14, 34, 1), (8, 35, 8), (14, 1, 34)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 0, 0, 4, 0, 1,
      0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 3, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 4, 0, 1, 3, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 2, 0, 2, 0, 0, 1, 0, 1, 4, 0, 4, 0,
      0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 4, 0, 1,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 1, 4, 0, 4, 0, 0, 1, 0, 1, 2, 0, 2, 0,
      0, 0, 0, 0, 0, 2, 0, 1, 3, 0, 0, 0, 0, 1, 0, 4, 0, 4, 0, 2, 1, 0, 1, 0, 0, 4, 0, 2, 1, 0, 1, 0])
  | 357 => (#[(0, 16, 51), (18, 33, 38), (2, 33, 42), (0, 51, 16)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 0, 0, 1, 0, 2,
      0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 3, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 0, 2, 0, 1, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 0, 2, 0, 0, 1, 0, 2, 1, 0, 1, 0,
      0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 2,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 2, 0, 1, 2, 0, 2, 0,
      0, 0, 0, 0, 0, 2, 0, 2, 3, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0, 2, 2, 0, 2, 0])
  | 402 => (#[(0, 9, 56), (0, 56, 9), (3, 38, 42), (38, 42, 3), (38, 3, 42)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 4, 0, 2,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 4, 0, 2, 1, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 2, 0, 2, 0, 0, 3, 0, 4, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 2, 0, 2, 3, 0, 3, 0, 0, 2, 0, 2, 4, 0, 4, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 4, 0, 2,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 0, 2, 0, 2, 4, 0, 4, 0, 0, 2, 0, 2, 3, 0, 3, 0,
      0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 2, 0, 4, 0, 4, 0, 3, 2, 0, 2, 0, 0, 4, 0, 3, 2, 0, 2, 0])
  | 489 => (#[(12, 13, 60), (12, 60, 13), (-58, 15, 18), (6, 31, 54)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0,
      0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0])
  | 507 => (#[(0, 24, 59), (6, 39, 50), (6, 50, 39), (0, 59, 24), (39, 6, 50)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3, 0, 0, 0, 0, 1, 0, 4,
      0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 3, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 4, 0, 2, 0, 2, 0, 1, 4, 0, 4, 0, 0, 2, 0, 1, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 1, 3, 0, 0, 0, 0, 4, 0, 2, 0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 4, 1, 0, 1, 0,
      0, 3, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1,
      0, 0, 3, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 1, 0, 1, 0, 4, 0, 1, 1, 0, 1, 0, 0, 4, 0, 1, 2, 0, 2, 0,
      0, 0, 0, 0, 0, 2, 0, 4, 3, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 0, 2, 4, 0, 4, 0])
  | 939 => (#[(4, 21, 84), (4, 84, 21), (30, 57, 58), (6, 9, 86)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 3,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 2, 3, 0, 3, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 3, 0, 3, 0, 0, 2, 0, 3, 2, 0, 2, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 3,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 0, 3, 0, 2, 3, 0, 3, 0,
      0, 0, 1, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 3, 0, 3, 0])
  | 952 => (#[(16, 31, 80), (16, 80, 31), (10, 11, 86), (5, 14, 86), (14, 5, 86)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 2, 0, 4,
      0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 4, 0, 3, 0, 3, 0, 2, 4, 0, 4, 0, 0, 3, 0, 2, 2, 0, 2, 0,
      0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 4, 0, 3, 0, 2, 0, 4, 3, 0, 3, 0, 0, 2, 0, 4, 2, 0, 2, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 1, 0, 0, 0, 0, 3, 0, 2,
      0, 0, 0, 0, 0, 3, 0, 4, 1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 0, 2, 2, 0, 2, 0, 0, 4, 0, 2, 3, 0, 3, 0,
      0, 0, 1, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 0, 0, 2, 0, 3, 4, 0, 4, 0])
  | 1029 => (#[(0, 48, 77), (30, 58, 63), (0, 77, 48), (30, 63, 58), (31, 54, 66)], #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 3, 0, 4,
      0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 2, 0, 0, 0, 0, 1, 0, 1,
      0, 0, 2, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 3, 4, 0, 4, 0, 0, 1, 0, 3, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 3, 0, 1, 2, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 3, 0, 3, 0,
      0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0, 1, 0, 1,
      0, 0, 2, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 1, 0, 3, 0, 4, 0, 1, 3, 0, 3, 0, 0, 4, 0, 1, 1, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 1, 0, 1, 0, 0, 3, 0, 1, 4, 0, 4, 0])
  | _ => (#[], #[])

private def seedAt (m : ℕ) (a b c d : Fin 4) : ℤ × ℤ × ℤ :=
  let (vectors, indices) := seedData m
  vectors[indices[64*a.val+16*b.val+4*c.val+d.val]!]!

private def checks (m : ℕ) (a b c d : Fin 4) : Prop :=
  Good a.val b.val c.val d.val →
    norm (seedAt m a b c d) = 8*(m:ℤ)+1 ∧
      pattern (rotate a.val b.val c.val d.val (seedAt m a b c d))

private instance (m : ℕ) (a b c d : Fin 4) : Decidable (checks m a b c d) := by
  unfold checks
  infer_instance

private theorem check_4 : ∀ a b c d : Fin 4, checks 4 a b c d := by decide +kernel

private theorem check_7 : ∀ a b c d : Fin 4, checks 7 a b c d := by decide +kernel

private theorem check_9 : ∀ a b c d : Fin 4, checks 9 a b c d := by decide +kernel

private theorem check_14 : ∀ a b c d : Fin 4, checks 14 a b c d := by decide +kernel

private theorem check_22 : ∀ a b c d : Fin 4, checks 22 a b c d := by decide +kernel

private theorem check_42 : ∀ a b c d : Fin 4, checks 42 a b c d := by decide +kernel

private theorem check_43 : ∀ a b c d : Fin 4, checks 43 a b c d := by decide +kernel

private theorem check_48 : ∀ a b c d : Fin 4, checks 48 a b c d := by decide +kernel

private theorem check_52 : ∀ a b c d : Fin 4, checks 52 a b c d := by decide +kernel

private theorem check_67 : ∀ a b c d : Fin 4, checks 67 a b c d := by decide +kernel

private theorem check_69 : ∀ a b c d : Fin 4, checks 69 a b c d := by decide +kernel

private theorem check_72 : ∀ a b c d : Fin 4, checks 72 a b c d := by decide +kernel

private theorem check_87 : ∀ a b c d : Fin 4, checks 87 a b c d := by decide +kernel

private theorem check_114 : ∀ a b c d : Fin 4, checks 114 a b c d := by decide +kernel

private theorem check_144 : ∀ a b c d : Fin 4, checks 144 a b c d := by decide +kernel

private theorem check_157 : ∀ a b c d : Fin 4, checks 157 a b c d := by decide +kernel

private theorem check_159 : ∀ a b c d : Fin 4, checks 159 a b c d := by decide +kernel

private theorem check_169 : ∀ a b c d : Fin 4, checks 169 a b c d := by decide +kernel

private theorem check_357 : ∀ a b c d : Fin 4, checks 357 a b c d := by decide +kernel

private theorem check_402 : ∀ a b c d : Fin 4, checks 402 a b c d := by decide +kernel

private theorem check_489 : ∀ a b c d : Fin 4, checks 489 a b c d := by decide +kernel

private theorem check_507 : ∀ a b c d : Fin 4, checks 507 a b c d := by decide +kernel

private theorem check_939 : ∀ a b c d : Fin 4, checks 939 a b c d := by decide +kernel

private theorem check_952 : ∀ a b c d : Fin 4, checks 952 a b c d := by decide +kernel

private theorem check_1029 : ∀ a b c d : Fin 4, checks 1029 a b c d := by decide +kernel

private theorem checked {m : ℕ} (hm : m ∈ known) : ∀ a b c d : Fin 4, checks m a b c d := by
  simp only [known, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_4
  · exact check_7
  · exact check_9
  · exact check_14
  · exact check_22
  · exact check_42
  · exact check_43
  · exact check_48
  · exact check_52
  · exact check_67
  · exact check_69
  · exact check_72
  · exact check_87
  · exact check_114
  · exact check_144
  · exact check_157
  · exact check_159
  · exact check_169
  · exact check_357
  · exact check_402
  · exact check_489
  · exact check_507
  · exact check_939
  · exact check_952
  · exact check_1029


/-- A quaternion of the chosen residue profile makes one of the finitely many
seed vectors into a three-square representation of the requested type. -/
theorem rotate_known {m p : ℕ} (hm : m ∈ known) {a b c d : ℤ}
    (hg : Good a b c d) (hN : a^2+b^2+c^2+d^2=(p:ℤ)) :
    ∃ x y z : ℤ, x%2=1 ∧ y%8=0 ∧ z%8=4 ∧ x^2+y^2+z^2=(p:ℤ)^2*(8*(m:ℤ)+1) := by
  let res (r : ℤ) : Fin 4 := ⟨(r%4).toNat, by omega⟩
  have cast (r : ℤ) : ((res r).val:ℤ)=r%4 := by dsimp [res]; omega
  let v := seedAt m (res a) (res b) (res c) (res d)
  have good' : Good ((res a).val:ℤ) ((res b).val:ℤ) ((res c).val:ℤ) ((res d).val:ℤ) := by
    simpa only [cast] using good_mod a b c d hg
  have cert := checked hm (res a) (res b) (res c) (res d) good'
  change norm v = 8*(m:ℤ)+1 ∧
    pattern (rotate ((res a).val:ℤ) ((res b).val:ℤ) ((res c).val:ℤ) ((res d).val:ℤ) v) at cert
  simp only [cast] at cert
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := pattern_arrange _ (rotate_congr a b c d v cert.2)
  rw [rotate_norm,hN,cert.1] at h
  exact ⟨x,y,z,hx,hy,hz,h⟩

end OMA.A282058

namespace OMA.A282058

private theorem profile_admissible (n : ℕ) (h4 : n%4 ≠ 0) (h8 : n%8 ≠ 7) :
    ∀ a b : ℕ, n ≠ 4^a*(8*b+7) := by
  intro a b eq
  cases a with
  | zero => simp only [pow_zero,one_mul] at eq; omega
  | succ k =>
    rw [pow_succ] at eq
    have : 4 ∣ n := ⟨4^k*(8*b+7),by rw [eq]; ring⟩
    omega

private theorem square_mod_parity (u : ℤ) : u^2%4=u%2 := by
  by_cases h : Odd u
  · rw [Int.sq_mod_four_eq_one_of_odd h, Int.odd_iff.mp h]
  · have even := Int.not_odd_iff_even.mp h
    obtain ⟨k,hk⟩ := even
    have eq : u^2 = 4*k^2 := by rw [hk]; ring
    rw [eq]
    omega

private theorem profile_odd_count {n : ℕ} {x y z : ℤ}
    (eq : x^2+y^2+z^2=(n:ℤ)) : x%2+y%2+z%2 = (n%4 : ℕ) := by
  have hx := square_mod_parity x
  have hy := square_mod_parity y
  have hz := square_mod_parity z
  omega

private theorem profile_twice_indicator (u : ℤ) :
    (if (2*u)%4=2 then 1 else 0 : ℕ) = (u%2).toNat := by
  split <;> omega

theorem norm_profile (p : ℕ) (hp : 11 < p) (odd : Odd p)
    (legendre : ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4^a*(8*b+7)) →
      ∃ x y z : ℤ, x^2+y^2+z^2=(n:ℤ)) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=(p:ℤ) ∧ Good a b c d := by
  have parity := Nat.odd_iff.mp odd
  by_cases c3 : p%4=3
  · let t : ℕ := if p%8=3 then 0 else 2
    let n := p-t^2
    have split : p=t^2+n ∧ n%8=3 ∧ t%2=0 := by
      dsimp [n,t]; split_ifs <;> norm_num <;> omega
    obtain ⟨x,y,z,hxyz⟩ := legendre n (by omega) (profile_admissible n (by omega) (by omega))
    refine ⟨t,x,y,z,?_,Or.inl ?_⟩
    · have sum : (p:ℤ)=(t:ℤ)^2+(n:ℤ) := by exact_mod_cast split.1
      linarith
    · have cnt := profile_odd_count hxyz
      omega
  · let t : ℕ := if p%16=1 ∨ p%16=13 then 3 else 1
    let n := (p-t^2)/4
    have split : p=t^2+4*n ∧ (n%4=1 ∨ n%4=2) ∧ t%2=1 := by
      dsimp [n,t]; split_ifs <;> norm_num <;> omega
    obtain ⟨x,y,z,hxyz⟩ := legendre n (by omega) (profile_admissible n (by omega) (by omega))
    refine ⟨t,2*x,2*y,2*z,?_,Or.inr ⟨?_,?_⟩⟩
    · have sum : (p:ℤ)=(t:ℤ)^2+4*(n:ℤ) := by exact_mod_cast split.1
      nlinarith only [sum,hxyz]
    · omega
    · have ct := profile_odd_count hxyz
      have ht4 : (t:ℤ)%4 ≠ 2 := by omega
      simp only [if_neg ht4, profile_twice_indicator, zero_add]
      omega

end OMA.A282058

namespace OMA.A282058
open OMA.S_oeis_a282058

/-- A three-square representation with residues odd, zero and four modulo
eight gives two odd square coordinates after the sum-and-difference change
of variables. The signs of all three input coordinates are unrestricted. -/
theorem convert {p m : ℕ} {x y z : ℤ}
    (hx : x % 2 = 1) (hy : y % 8 = 0) (hz : z % 8 = 4)
    (h : x^2 + y^2 + z^2 = (p:ℤ)^2 * (8*(m:ℤ)+1)) :
    IsTriPlusTwoOddSq ((p^2*(8*m+1))/8) := by
  let u := y / 4
  let v := z / 4
  have hy' : y = 4*u := by dsimp [u]; omega
  have hz' : z = 4*v := by dsimp [v]; omega
  have hplus : Odd (u+v) := Int.odd_iff.mpr (by dsimp [u,v]; omega)
  have hminus : Odd (u-v) := Int.odd_iff.mpr (by dsimp [u,v]; omega)
  have h' : x^2 + 8*(u+v)^2 + 8*(u-v)^2 = (p:ℤ)^2 * (8*(m:ℤ)+1) := by
    rw [hy', hz'] at h
    linear_combination h
  have hn : x.natAbs^2 + 8*(u+v).natAbs^2 + 8*(u-v).natAbs^2 = p^2*(8*m+1) := by
    exact_mod_cast (by simpa only [Int.natAbs_sq] using h' :
      (x.natAbs:ℤ)^2+8*((u+v).natAbs:ℤ)^2+8*((u-v).natAbs:ℤ)^2=(p:ℤ)^2*(8*(m:ℤ)+1))
  obtain ⟨k,hk⟩ := (Int.odd_iff.mpr hx).natAbs
  obtain ⟨i,hi⟩ := hplus.natAbs
  obtain ⟨j,hj⟩ := hminus.natAbs
  refine ⟨k,i,j,?_⟩
  rw [hk, hi, hj] at hn
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have hT : (2*k+1)^2 = 8*(k*(k+1)/2)+1 := by nlinarith only [ht]
  rw [hT] at hn
  omega

end OMA.A282058

theorem OMA.solution : OMA.R_oeis_a282058_R2.H2 := by
  intro m hm p hp hlo
  have hOdd := hp.odd_of_ne_two (by omega)
  obtain ⟨a,b,c,d,hN,hg⟩ :=
    OMA.A282058.norm_profile p hlo hOdd Ankeny.sum_three_squares
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := OMA.A282058.rotate_known hm hg hN
  exact OMA.A282058.convert hx hy hz h
