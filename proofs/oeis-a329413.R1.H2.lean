import OMAReductions.R_oeis_a329413_R1

import Mathlib

/-! A live finite prime-window prefix has an infinite continuation.
The prime selection and two-term extension follow @perturbedmuffin's desk note #608113. -/

namespace OMA.PrimeWindows

open OMA.S_oeis_a329413

structure Prefix where
  t : ℕ → ℕ
  n : ℕ
  size : 4 ≤ n
  positive : ∀ i ≤ n, 0 < t i
  injective : Set.InjOn t {i | i ≤ n}
  windows : ∀ i : ℕ, i+4 ≤ n → primeSums t i = 2
  live : ∃ i j : ℕ, n-3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i+t j).Prime

def Extends (p q : Prefix) : Prop :=
  p.n < q.n ∧ ∀ i ≤ p.n, q.t i = p.t i

def PickOne : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ), a ∈ S → ∀ B : ℕ,
    ∃ x : ℕ, B < x ∧ (x+a).Prime ∧ ∀ b ∈ S, b ≠ a → ¬ (x+b).Prime

def PickNone : Prop :=
  ∀ (S : Finset ℕ) (B : ℕ), ∃ x : ℕ, B < x ∧ ∀ b ∈ S, ¬ (x+b).Prime

end OMA.PrimeWindows

namespace OMA.PrimeWindows

/-- Isolate one prime shift by prescribing a progression modulo all unwanted shifts.
The arithmetic progression construction is due to @perturbedmuffin (desk note #608113). -/
theorem pickOne : PickOne := by
  intro S a ha B
  obtain ⟨p, hmax, hp⟩ := Nat.exists_infinite_primes (S.sup id + 2)
  have hbound (b : ℕ) (hb : b ∈ S) : b + 2 ≤ p := by
    have h : b ≤ S.sup id := Finset.le_sup (f := id) hb
    omega
  have ha' := hbound a ha
  let f (b : ℕ) := p - a + b
  let M := ∏ b ∈ S.erase a, f b
  have hf2 (b : ℕ) : 2 ≤ f b := by dsimp [f]; omega
  have hM : M ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun b _ => Nat.ne_of_gt (by have := hf2 b; omega))
  have hcop : p.Coprime M := by
    apply Nat.Coprime.prod_right
    intro b hb
    obtain ⟨hne, hbS⟩ := Finset.mem_erase.mp hb
    have hb' := hbound b hbS
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    change p - a + b = p * q at hq
    rcases q with _ | _ | q
    · simp at hq
      omega
    · simp at hq
      omega
    · change p-a+b = p*(q+2) at hq
      have h := Nat.mul_le_mul_left p (show 2 ≤ q+2 by omega)
      omega
  obtain ⟨q, hq, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (p+B+a) hM hcop
  refine ⟨q-a, by omega, ?_, ?_⟩
  · simpa only [Nat.sub_add_cancel (by omega : a ≤ q)] using hprime
  · intro b hb hne
    have hfactor : f b ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne,hb⟩)
    have hd : f b ∣ q-p := hfactor.trans hmod.symm.dvd'
    have he : q-a+b = (q-p) + f b := by dsimp [f]; omega
    exact Nat.not_prime_of_dvd_of_lt (he ▸ dvd_add hd dvd_rfl) (hf2 b)
      (by dsimp [f]; omega)

/-- Add a fresh distinguished element so that all original shifts are unwanted. -/
theorem pickNone : PickNone := by
  intro S B
  let a := S.sup id + 1
  obtain ⟨x, hx, _, h⟩ := pickOne (insert a S) a (Finset.mem_insert_self _ _) B
  refine ⟨x, hx, fun b hb => h b (Finset.mem_insert_of_mem hb) ?_⟩
  have hle : b ≤ S.sup id := Finset.le_sup (f := id) hb
  dsimp [a]
  omega

end OMA.PrimeWindows

namespace OMA.PrimeWindows

open OMA.S_oeis_a329413

def edge (a b : ℕ) : ℕ := if (a + b).Prime then 1 else 0

def countFour (a b c d : ℕ) : ℕ :=
  edge a b + edge a c + edge a d + edge b c + edge b d + edge c d

abbrev four := countFour

def three (b c d : ℕ) : ℕ := edge b c + edge b d + edge c d

def links (a b c d x : ℕ) : ℕ := edge x a + edge x b + edge x c + edge x d

theorem edge_le_one (a b : ℕ) : edge a b ≤ 1 := by unfold edge; split <;> decide

theorem edge_comm (a b : ℕ) : edge a b = edge b a := by simp [edge, Nat.add_comm]

theorem primeSums_formula (t : ℕ → ℕ) (i : ℕ) :
    primeSums t i = countFour (t i) (t (i+1)) (t (i+2)) (t (i+3)) +
      edge (t i) (t (i+4)) + edge (t (i+1)) (t (i+4)) +
      edge (t (i+2)) (t (i+4)) + edge (t (i+3)) (t (i+4)) := by
  rw [primeSums, Finset.card_filter, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [countFour, edge]
  omega

theorem window_links (t : ℕ → ℕ) (i : ℕ) :
    primeSums t i = countFour (t i) (t (i+1)) (t (i+2)) (t (i+3)) +
      links (t i) (t (i+1)) (t (i+2)) (t (i+3)) (t (i+4)) := by
  rw [primeSums_formula, links, edge_comm (t (i+4)) (t i),
    edge_comm (t (i+4)) (t (i+1)), edge_comm (t (i+4)) (t (i+2)),
    edge_comm (t (i+4)) (t (i+3))]
  omega

private theorem four_pos_iff (a b c d : ℕ) : 0 < countFour a b c d ↔
    (a+b).Prime ∨ (a+c).Prime ∨ (a+d).Prime ∨ (b+c).Prime ∨
      (b+d).Prime ∨ (c+d).Prime := by
  simp [countFour, edge, Nat.pos_iff_ne_zero]
  tauto

private theorem live_iff (t : ℕ → ℕ) (n : ℕ) (hn : 3 ≤ n) :
    (∃ i j : ℕ, n-3 ≤ i ∧ i < j ∧ j ≤ n ∧ (t i+t j).Prime) ↔
      0 < countFour (t (n-3)) (t (n-2)) (t (n-1)) (t n) := by
  rw [four_pos_iff]
  constructor
  · rintro ⟨i,j,hi,hij,hj,h⟩
    have I : i = n-3 ∨ i = n-2 ∨ i = n-1 := by omega
    have J : j = n-2 ∨ j = n-1 ∨ j = n := by omega
    rcases I with rfl | rfl | rfl <;> rcases J with rfl | rfl | rfl <;> first
      | omega
      | tauto
  · intro h
    rcases h with h | h | h | h | h | h
    · exact ⟨_, _, le_rfl, by omega, by omega, h⟩
    · exact ⟨_, _, le_rfl, by omega, by omega, h⟩
    · exact ⟨_, _, le_rfl, by omega, le_rfl, h⟩
    · exact ⟨_, _, by omega, by omega, by omega, h⟩
    · exact ⟨_, _, by omega, by omega, le_rfl, h⟩
    · exact ⟨_, _, by omega, by omega, le_rfl, h⟩

theorem trailing_bounds (p : Prefix) :
    1 ≤ countFour (p.t (p.n-3)) (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) ∧
    countFour (p.t (p.n-3)) (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) ≤ 2 := by
  have hn := p.size
  refine ⟨(live_iff p.t p.n (by omega)).1 p.live, ?_⟩
  have h := p.windows (p.n-4) (by omega)
  rw [primeSums_formula, show p.n-4+1=p.n-3 by omega,
    show p.n-4+2=p.n-2 by omega, show p.n-4+3=p.n-1 by omega,
    show p.n-4+4=p.n by omega, countFour] at h
  unfold countFour
  omega

end OMA.PrimeWindows

namespace OMA.PrimeWindows

open OMA.S_oeis_a329413

private structure Block where
  t : ℕ → ℕ
  n : ℕ
  size : 4 ≤ n
  positive : ∀ i ≤ n, 0 < t i
  injective : Set.InjOn t {i | i ≤ n}
  windows : ∀ i : ℕ, i+4 ≤ n → primeSums t i = 2

private def blockOf (p : Prefix) : Block :=
  ⟨p.t, p.n, p.size, p.positive, p.injective, p.windows⟩

private def finishBlock (q : Block)
    (h : 0 < countFour (q.t (q.n-3)) (q.t (q.n-2)) (q.t (q.n-1)) (q.t q.n)) : Prefix :=
  ⟨q.t, q.n, q.size, q.positive, q.injective, q.windows,
    (live_iff _ _ (by have := q.size; omega)).2 h⟩

private theorem append_block (p : Block) (x : ℕ) (xpos : 0 < x)
    (xfresh : ∀ i ≤ p.n, p.t i ≠ x)
    (hw : countFour (p.t (p.n-3)) (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) +
      links (p.t (p.n-3)) (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) x = 2) :
    ∃ q : Block, q.n = p.n+1 ∧ (∀ i ≤ p.n, q.t i = p.t i) ∧ q.t q.n = x ∧
      q.t (q.n-3) = p.t (p.n-2) ∧ q.t (q.n-2) = p.t (p.n-1) ∧
      q.t (q.n-1) = p.t p.n := by
  let t (i : ℕ) := if i ≤ p.n then p.t i else x
  have old (i : ℕ) (hi : i ≤ p.n) : t i = p.t i := if_pos hi
  have newval (i : ℕ) (hi : p.n < i) : t i = x := if_neg (by omega)
  have hn := p.size
  have pos (i : ℕ) (_hi : i ≤ p.n+1) : 0 < t i := by
    by_cases h : i ≤ p.n
    · rw [old i h]; exact p.positive i h
    · rw [newval i (by omega)]; exact xpos
  have inj : Set.InjOn t {i | i ≤ p.n+1} := by
    intro i hi j hj hij
    change i ≤ p.n+1 at hi
    change j ≤ p.n+1 at hj
    by_cases h : i ≤ p.n <;> by_cases k : j ≤ p.n
    · exact p.injective h k (by simpa only [old i h, old j k] using hij)
    · exact (xfresh i h (by simpa only [old i h, newval j (by omega : p.n < j)] using hij)).elim
    · exact (xfresh j k (by simpa only [old j k, newval i (by omega : p.n < i)] using hij.symm)).elim
    · omega
  have windows (i : ℕ) (hi : i+4 ≤ p.n+1) : primeSums t i = 2 := by
    rw [window_links]
    by_cases h : i+4 ≤ p.n
    · have hwin := p.windows i h
      rw [window_links] at hwin
      simpa only [old i (by omega), old (i+1) (by omega), old (i+2) (by omega),
        old (i+3) (by omega), old (i+4) h] using hwin
    · rw [old i (by omega), old (i+1) (by omega), old (i+2) (by omega),
        old (i+3) (by omega), newval (i+4) (by omega),
        show i+3=p.n by omega, show i+2=p.n-1 by omega,
        show i+1=p.n-2 by omega, show i=p.n-3 by omega]
      exact hw
  refine ⟨⟨t, p.n+1, by omega, pos, inj, windows⟩, rfl, old, newval (p.n+1) (by omega), ?_, ?_, ?_⟩
  · change t (p.n+1-3) = _
    rw [show p.n+1-3=p.n-2 by omega, old _ (by omega)]
  · change t (p.n+1-2) = _
    rw [show p.n+1-2=p.n-1 by omega, old _ (by omega)]
  · change t (p.n+1-1) = _
    rw [show p.n+1-1=p.n by omega, old _ (by omega)]

theorem append_one (p : Prefix) (x : ℕ) (hx : ∀ i ≤ p.n, p.t i < x)
    (hw : countFour (p.t (p.n-3)) (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) +
      links (p.t (p.n-3)) (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) x = 2)
    (hl : 0 < countFour (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) x) :
    ∃ q : Prefix, Extends p q := by
  obtain ⟨q, hn, hold, hlast, ha, hb, hc⟩ := append_block (blockOf p) x
    ((p.positive 0 (Nat.zero_le _)).trans (hx 0 (Nat.zero_le _)))
    (fun i hi => (hx i hi).ne) hw
  have hl' : 0 < countFour (q.t (q.n-3)) (q.t (q.n-2)) (q.t (q.n-1)) (q.t q.n) := by
    simpa only [ha, hb, hc, hlast, blockOf] using hl
  exact ⟨finishBlock q hl', by change p.n < q.n ∧ _; exact ⟨hn ▸ Nat.lt_succ_self _, hold⟩⟩

theorem append_two (p : Prefix) (x z : ℕ) (hx : ∀ i ≤ p.n, p.t i < x)
    (hz : ∀ i ≤ p.n, p.t i < z) (hne : x ≠ z)
    (hw : countFour (p.t (p.n-3)) (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) +
      links (p.t (p.n-3)) (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) x = 2)
    (hw' : countFour (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) x +
      links (p.t (p.n-2)) (p.t (p.n-1)) (p.t p.n) x z = 2)
    (hl : 0 < countFour (p.t (p.n-1)) (p.t p.n) x z) :
    ∃ q : Prefix, Extends p q := by
  obtain ⟨q, hqn, hqo, hqx, qa, qb, qc⟩ := append_block (blockOf p) x
    ((p.positive 0 (Nat.zero_le _)).trans (hx 0 (Nat.zero_le _)))
    (fun i hi => (hx i hi).ne) hw
  change q.n = p.n + 1 at hqn
  have zfresh (i : ℕ) (hi : i ≤ q.n) : q.t i ≠ z := by
    by_cases h : i ≤ p.n
    · rw [hqo i h]; exact (hz i h).ne
    · have : i = q.n := by omega
      rwa [this, hqx]
  have w : countFour (q.t (q.n-3)) (q.t (q.n-2)) (q.t (q.n-1)) (q.t q.n) +
      links (q.t (q.n-3)) (q.t (q.n-2)) (q.t (q.n-1)) (q.t q.n) z = 2 := by
    simpa only [qa, qb, qc, hqx, blockOf] using hw'
  obtain ⟨r, hrn, hro, hrz, ra, rb, rc⟩ := append_block q z
    ((p.positive 0 (Nat.zero_le _)).trans (hz 0 (Nat.zero_le _))) zfresh w
  have h : 0 < countFour (r.t (r.n-3)) (r.t (r.n-2)) (r.t (r.n-1)) (r.t r.n) := by
    simpa only [ra, rb, rc, hrz, qb, qc, hqx, blockOf] using hl
  refine ⟨finishBlock r h, ?_⟩
  change p.n < r.n ∧ ∀ i ≤ p.n, r.t i = p.t i
  exact ⟨by omega, fun i hi => (hro i (by omega)).trans (hqo i hi)⟩

end OMA.PrimeWindows

namespace OMA.PrimeWindows

open Finset

-- The last-four case split and the two-term extension are due to @perturbedmuffin,
-- Left to Solve note #608113.
theorem grow (pickOne : PickOne) (pickNone : PickNone) (p : Prefix) :
    ∃ q : Prefix, Extends p q := by
  let a := p.t (p.n-3)
  let b := p.t (p.n-2)
  let c := p.t (p.n-1)
  let d := p.t p.n
  let S : Finset ℕ := {a,b,c,d}
  let M := (range (p.n+1)).sup p.t
  have hM (i : ℕ) (hi : i ≤ p.n) : p.t i ≤ M :=
    le_sup (f := p.t) (mem_range.mpr (by omega))
  have hsize := p.size
  have away (i : ℕ) (hi : i < p.n) : p.t i ≠ d := by
    intro he
    have hh : i = p.n := p.injective (show i ≤ p.n by omega) (show p.n ≤ p.n by omega) he
    omega
  have ha : a ≠ d := away _ (by omega)
  have hb : b ≠ d := away _ (by omega)
  have hc : c ≠ d := away _ (by omega)
  have sa : a ∈ S := by simp [S]
  have sb : b ∈ S := by simp [S]
  have sc : c ∈ S := by simp [S]
  have sd : d ∈ S := by simp [S]
  have bounds : 1 ≤ countFour a b c d ∧ countFour a b c d ≤ 2 := trailing_bounds p
  by_cases hone : countFour a b c d = 1
  · obtain ⟨x, hx, hxd, hnot⟩ := pickOne S d sd M
    have xa : edge x a = 0 := by simp [edge, hnot _ sa ha]
    have xb : edge x b = 0 := by simp [edge, hnot _ sb hb]
    have xc : edge x c = 0 := by simp [edge, hnot _ sc hc]
    have xd : edge x d = 1 := by simp [edge, hxd]
    apply append_one p x (fun i hi => lt_of_le_of_lt (hM i hi) hx)
    · change countFour a b c d + links a b c d x = 2
      simp [hone, links, xa, xb, xc, xd]
    · change 0 < countFour b c d x
      simp only [countFour, edge_comm d x, xd]
      omega
  · have htwo : countFour a b c d = 2 := by omega
    by_cases hthree : 0 < three b c d
    · obtain ⟨x, hx, hnot⟩ := pickNone S M
      have x0 (u : ℕ) (hu : u ∈ S) : edge x u = 0 := by simp [edge, hnot _ hu]
      apply append_one p x (fun i hi => lt_of_le_of_lt (hM i hi) hx)
      · change countFour a b c d + links a b c d x = 2
        simp [htwo, links, x0 a sa, x0 b sb, x0 c sc, x0 d sd]
      · change 0 < countFour b c d x
        simpa only [countFour, edge_comm b x, edge_comm c x, edge_comm d x, x0 b sb, x0 c sc,
          x0 d sd, add_zero, three] using hthree
    · obtain ⟨z, hz, hzd, hzero⟩ := pickOne S d sd M
      let T := insert z S
      have sz : z ∈ T := mem_insert_self _ _
      obtain ⟨x, hx, hxz, hnot⟩ := pickOne T z sz z
      have hOld (u : ℕ) (hu : u ∈ S) : u ≤ M := by
        simp only [S, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hM _ (Nat.sub_le ..)
        · exact hM _ (Nat.sub_le ..)
        · exact hM _ (Nat.sub_le ..)
        · exact hM _ (Nat.le_refl _)
      have x0 (u : ℕ) (hu : u ∈ S) : edge x u = 0 := by
        have huz : u ≠ z := ne_of_lt (lt_of_le_of_lt (hOld u hu) hz)
        exact if_neg (hnot u (mem_insert_of_mem hu) huz)
      have zb : edge z b = 0 := if_neg (hzero b sb hb)
      have zc : edge z c = 0 := if_neg (hzero c sc hc)
      have zd : edge z d = 1 := if_pos hzd
      have zx : edge z x = 1 := by rw [edge_comm z x]; exact if_pos hxz
      have htail : countFour b c d x = 0 := by
        have ht : three b c d = 0 := by omega
        simpa only [countFour, edge_comm b x, edge_comm c x, edge_comm d x, x0 b sb, x0 c sc,
          x0 d sd, add_zero, three] using ht
      apply append_two p x z (fun i hi => (lt_of_le_of_lt (hM i hi) hz).trans hx)
        (fun i hi => lt_of_le_of_lt (hM i hi) hz) (ne_of_gt hx)
      · change countFour a b c d + links a b c d x = 2
        simp [htwo, links, x0 a sa, x0 b sb, x0 c sc, x0 d sd]
      · change countFour b c d x + links b c d x z = 2
        simp [htail, links, zb, zc, zd, zx]
      · change 0 < countFour c d x z
        simp only [countFour, edge_comm x z, zx]
        omega

end OMA.PrimeWindows

namespace OMA.PrimeWindows

open OMA.S_oeis_a329413
open OMA.R_oeis_a329413_R1

noncomputable def chain (extend : ∀ p : Prefix, ∃ q : Prefix, Extends p q)
    (initial : Prefix) : ℕ → Prefix
  | 0 => initial
  | i+1 => Classical.choose (extend (chain extend initial i))

private theorem chain_step (extend : ∀ p : Prefix, ∃ q : Prefix, Extends p q)
    (initial : Prefix) (i : ℕ) :
    Extends (chain extend initial i) (chain extend initial (i+1)) :=
  Classical.choose_spec (extend (chain extend initial i))

private theorem chain_mono (extend : ∀ p : Prefix, ∃ q : Prefix, Extends p q)
    (initial : Prefix) : StrictMono (fun i => (chain extend initial i).n) :=
  strictMono_nat_of_lt_succ (fun i => (chain_step extend initial i).1)

private theorem chain_unbounded (extend : ∀ p : Prefix, ∃ q : Prefix, Extends p q)
    (initial : Prefix) (i : ℕ) : i ≤ (chain extend initial i).n := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt (chain_step extend initial i).1)

private theorem chain_agree (extend : ∀ p : Prefix, ∃ q : Prefix, Extends p q)
    (initial : Prefix) {i j : ℕ} (hij : i ≤ j) {k : ℕ} (hk : k ≤ (chain extend initial i).n) :
    (chain extend initial j).t k = (chain extend initial i).t k := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      rfl
    · have hij' : i ≤ j := by omega
      have hk' := hk.trans ((chain_mono extend initial).monotone hij')
      exact ((chain_step extend initial j).2 k hk').trans (ih hij')

theorem infinite_continuation (extend : ∀ p : Prefix, ∃ q : Prefix, Extends p q)
    (initial : Prefix) :
    ∃ u : ℕ → ℕ, IsValid u ∧ ∀ i ≤ initial.n, u i = initial.t i := by
  let p := chain extend initial
  let u (i : ℕ) := (p i).t i
  have hLen (i : ℕ) : i ≤ (p i).n := chain_unbounded extend initial i
  have hAgree {i j : ℕ} (hij : i ≤ j) : u i = (p j).t i :=
    (chain_agree extend initial hij (hLen i)).symm
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact (p i).positive i (hLen i)
  · intro i j h
    let N := max i j
    have hi : i ≤ N := le_max_left _ _
    have hj : j ≤ N := le_max_right _ _
    exact (p N).injective (hi.trans (hLen N)) (hj.trans (hLen N))
      (by simpa only [hAgree hi, hAgree hj] using h)
  · intro i
    rw [primeSums_congr_window (t := (p (i+4)).t) (fun j _ hj => hAgree hj)]
    exact (p (i+4)).windows i (hLen (i+4))
  · intro i hi
    exact chain_agree extend initial (Nat.zero_le i) hi

end OMA.PrimeWindows

theorem OMA.solution : OMA.R_oeis_a329413_R1.H2 := by
  intro t n hsize hpos hinj hwindows hlive
  let initial : OMA.PrimeWindows.Prefix := ⟨t, n, hsize, hpos, hinj, hwindows, hlive⟩
  exact OMA.PrimeWindows.infinite_continuation
    (OMA.PrimeWindows.grow OMA.PrimeWindows.pickOne OMA.PrimeWindows.pickNone) initial
