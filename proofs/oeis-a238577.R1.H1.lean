import OMAReductions.R_oeis_a238577_R1

import Mathlib

namespace A238577

open Nat.Partition

def boundedParts (strict : Bool) (k : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ i ∈ p.parts, i ≤ k) ∧ (strict = true → p.parts.Nodup)

abbrev Bounded (strict : Bool) (n k : ℕ) := {p : Nat.Partition n // boundedParts strict k p}

noncomputable def count (strict : Bool) (n k : ℕ) : ℕ := by
  classical
  exact Fintype.card (Bounded strict n k)

def hasPart {strict : Bool} {n k : ℕ} (p : Bounded strict n (k + 1)) : Prop :=
  k + 1 ∈ p.1.parts

private def noPartEquiv (strict : Bool) (n k : ℕ) :
    {p : Bounded strict n (k+1) // ¬ hasPart p} ≃ Bounded strict n k where
  toFun p := ⟨p.1.1, ⟨fun i hi => by
    have hk := p.1.2.1 i hi
    have hne : i ≠ k + 1 := fun h => p.2 (by
      change k + 1 ∈ p.1.1.parts
      simpa only [h] using hi)
    omega, p.1.2.2⟩⟩
  invFun p := ⟨⟨p.1, ⟨fun i hi => (p.2.1 i hi).trans (Nat.le_succ k), p.2.2⟩⟩,
    fun hi => by
      have hk := p.2.1 (k + 1) hi
      omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def hasPartEquiv (strict : Bool) (n k : ℕ) (hkn : k + 1 ≤ n) :
    {p : Bounded strict n (k+1) // hasPart p} ≃
      Bounded strict (n - (k+1)) (if strict then k else k+1) where
  toFun p := by
    let q := partitionWithPartEquiv (Nat.succ_pos k) hkn ⟨p.1.1, p.2⟩
    refine ⟨q, ?_⟩
    have hparts : q.parts = p.1.1.parts.erase (k + 1) := rfl
    have hsub : q.parts ≤ p.1.1.parts := hparts ▸ Multiset.erase_le _ _
    constructor
    · intro i hi
      have hie := p.1.2.1 i (Multiset.mem_of_le hsub hi)
      cases hs : strict
      · exact hie
      · have hn' := p.1.2.2 hs
        have hne : k + 1 ∉ q.parts := by
          rw [hparts]
          exact hn'.notMem_erase
        have hne' : i ≠ k + 1 := fun h => hne (h ▸ hi)
        simp only [↓reduceIte]
        omega
    · intro hs
      exact Multiset.nodup_of_le hsub (p.1.2.2 hs)
  invFun q := by
    let p := (partitionWithPartEquiv (Nat.succ_pos k) hkn).symm q.1
    refine ⟨⟨p.1, ?_⟩, p.2⟩
    have hparts : p.1.parts = (k + 1) ::ₘ q.1.parts := rfl
    constructor
    · intro i hi
      rw [hparts, Multiset.mem_cons] at hi
      rcases hi with rfl | hi
      · exact le_rfl
      · have hle := q.2.1 i hi
        cases strict <;> simp_all
        omega
    · intro hs
      rw [hparts, Multiset.nodup_cons]
      refine ⟨fun hi => ?_, q.2.2 hs⟩
      have hle := q.2.1 (k + 1) hi
      simp [hs] at hle
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : {v : Nat.Partition n // k + 1 ∈ v.parts} => z.1)
      ((partitionWithPartEquiv (Nat.succ_pos k) hkn).left_inv ⟨p.1.1, p.2⟩)
  right_inv q := by
    apply Subtype.ext
    exact (partitionWithPartEquiv (Nat.succ_pos k) hkn).right_inv q.1

theorem count_succ (strict : Bool) (n k : ℕ) (hkn : k + 1 ≤ n) :
    count strict n (k+1) =
      count strict n k + count strict (n - (k+1)) (if strict then k else k+1) := by
  classical
  let e := Equiv.sumCompl (@hasPart strict n k)
  have h := Fintype.card_congr e
  change Fintype.card ({p : Bounded strict n (k+1) // hasPart p} ⊕
    {p : Bounded strict n (k+1) // ¬ hasPart p}) = Fintype.card (Bounded strict n (k+1)) at h
  rw [Fintype.card_sum, Fintype.card_congr (hasPartEquiv strict n k hkn),
    Fintype.card_congr (noPartEquiv strict n k), add_comm] at h
  exact h.symm

theorem count_of_lt (strict : Bool) (n k : ℕ) (hnk : n < k+1) :
    count strict n (k+1) = count strict n k := by
  classical
  have e : Bounded strict n (k+1) ≃ Bounded strict n k := {
    toFun := fun p => ⟨p.1, ⟨fun _ hi => (p.1.le_of_mem_parts hi).trans (by omega), p.2.2⟩⟩
    invFun := fun p => ⟨p.1, ⟨fun i hi => (p.2.1 i hi).trans (Nat.le_succ k), p.2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Fintype.card_congr e

private theorem empty_of_bounded_zero {strict : Bool} {n : ℕ} (p : Bounded strict n 0) :
    p.1.parts = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro i hi
  have hb := p.2.1 i hi
  have hp := p.1.parts_pos hi
  omega

theorem count_zero (strict : Bool) (n : ℕ) :
    count strict n 0 = if n = 0 then 1 else 0 := by
  classical
  by_cases h : n = 0
  · subst n
    have : Unique (Bounded strict 0 0) := {
      default := ⟨indiscrete 0, by simp [boundedParts]⟩
      uniq := fun p => Subtype.ext (Nat.Partition.ext (by simp)) }
    simp [count]
  · have : IsEmpty (Bounded strict n 0) := ⟨fun p => h (by
      have hsum := p.1.parts_sum
      rw [empty_of_bounded_zero p, Multiset.sum_zero] at hsum
      exact hsum.symm)⟩
    simp [count, h]

theorem count_is_ordinary (n k : ℕ) (hn : n ≤ k) :
    count false n k = Fintype.card (Nat.Partition n) := by
  classical
  have e : Bounded false n k ≃ Nat.Partition n := {
    toFun := Subtype.val
    invFun := fun p => ⟨p, ⟨fun i hi => (p.le_of_mem_parts hi).trans hn, by simp⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Fintype.card_congr e

theorem count_is_distinct (n k : ℕ) (hn : n ≤ k) :
    count true n k = (Nat.Partition.distincts n).card := by
  classical
  have e : Bounded true n k ≃ ↥(Nat.Partition.distincts n) := {
    toFun := fun p => ⟨p.1, by simpa [Nat.Partition.distincts] using p.2.2 rfl⟩
    invFun := fun p => ⟨p.1, ⟨fun i hi => (p.1.le_of_mem_parts hi).trans hn,
      fun _ => by simpa [Nat.Partition.distincts] using p.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

end A238577

namespace A238577

def get (xs : Array ℕ) (i : ℕ) : ℕ := xs[i]?.getD 0

def listValue (xs : List ℕ) (n : ℕ) : ℕ := xs[n]?.getD 0

def readInt (xs : List ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 0 else listValue xs n.toNat

def shiftAdd (k : ℕ) (xs : List ℕ) : List ℕ :=
  if xs.length ≤ k then xs else xs.zipWith (· + ·) (List.replicate k 0 ++ xs)

theorem length_shiftAdd (k : ℕ) (xs : List ℕ) : (shiftAdd k xs).length = xs.length := by
  unfold shiftAdd
  split
  · rfl
  · rw [List.length_zipWith, List.length_append, List.length_replicate, min_eq_left (by omega)]

private theorem readInt_neg (xs : List ℕ) {i : ℤ} (hi : i < 0) : readInt xs i = 0 := by
  simp [readInt, hi]

private theorem readInt_nat (xs : List ℕ) (i : ℕ) : readInt xs (i : ℤ) = listValue xs i := by
  simp [readInt]

private theorem nat_read_shiftAdd (xs : List ℕ) (k i : ℕ) (hi : i < xs.length) :
    listValue (shiftAdd k xs) i = listValue xs i + (if k ≤ i then listValue xs (i-k) else 0) := by
  unfold shiftAdd
  by_cases hk : xs.length ≤ k
  · rw [if_pos hk, if_neg (by omega : ¬k ≤ i), add_zero]
  · rw [if_neg hk]
    unfold listValue
    rw [List.getElem?_zipWith, List.getElem?_append, List.length_replicate]
    rw [List.getElem?_eq_getElem hi]
    by_cases hki : k ≤ i
    · rw [if_neg (by omega : ¬i < k), if_pos hki]
      have hi' : i - k < xs.length := by omega
      simp [List.getElem?_eq_getElem hi']
    · rw [if_pos (by omega : i < k), if_neg hki]
      simp [List.getElem?_replicate_of_lt (by omega : i < k)]

private theorem int_read_shiftAdd (xs : List ℕ) (k : ℕ) (i : ℤ) (hi : i < xs.length) :
    readInt (shiftAdd k xs) i = readInt xs i + readInt xs (i - (k : ℤ)) := by
  by_cases hn : i < 0
  · rw [readInt_neg _ hn, readInt_neg _ hn, readInt_neg _ (by omega), add_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hn' : n < xs.length := by exact_mod_cast hi
    rw [readInt_nat, readInt_nat, nat_read_shiftAdd xs k n hn']
    by_cases hk : k ≤ n
    · rw [if_pos hk, ← Int.ofNat_sub hk, readInt_nat]
    · rw [if_neg hk, readInt_neg _ (by omega)]

def geometric (k : ℕ) (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | j + 1 => shiftAdd (2 ^ j * k) (geometric k xs j)

theorem length_geometric (k : ℕ) (xs : List ℕ) (j : ℕ) :
    (geometric k xs j).length = xs.length := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [geometric, length_shiftAdd, ih]

private theorem geometric_telescope (k : ℕ) (xs : List ℕ) (j : ℕ) (i : ℤ)
    (hi : i < xs.length) :
    readInt (geometric k xs j) i + readInt xs (i - ((2 ^ j * k : ℕ) : ℤ)) =
      readInt xs i + readInt (geometric k xs j) (i - (k : ℤ)) := by
  induction j generalizing i with
  | zero => simp only [pow_zero, one_mul, geometric]
  | succ j ih =>
    have hlen := length_geometric k xs j
    have hi' : i < (geometric k xs j).length := by simpa only [hlen] using hi
    have hs : i - (k : ℤ) < (geometric k xs j).length := by omega
    rw [geometric, int_read_shiftAdd _ _ _ hi', int_read_shiftAdd _ _ _ hs]
    have H₁ := ih i hi
    have H₂ := ih (i - ((2 ^ j * k : ℕ) : ℤ)) (by omega)
    have hA : i - ((2 ^ (j + 1) * k : ℕ) : ℤ) =
        i - ((2 ^ j * k : ℕ) : ℤ) - ((2 ^ j * k : ℕ) : ℤ) := by
      rw [pow_succ, mul_comm (2^j) 2, mul_assoc]
      push_cast
      ring
    rw [hA]
    rw [show i - (k : ℤ) - ((2 ^ j * k : ℕ) : ℤ) =
      i - ((2 ^ j * k : ℕ) : ℤ) - (k : ℤ) by ring]
    omega

theorem geometric_correct (k : ℕ) (xs : List ℕ) (j : ℕ) (hk : 0 < k)
    (hw : xs.length ≤ 2 ^ j * k)
    (hOld : ∀ i < xs.length, listValue xs i = count false i (k - 1)) :
    ∀ i < xs.length, listValue (geometric k xs j) i = count false i k := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have he := geometric_telescope k xs j (i : ℤ) (by exact_mod_cast hi)
    have hz : (i : ℤ) - ((2 ^ j * k : ℕ) : ℤ) < 0 := by omega
    rw [readInt_neg _ hz, add_zero, readInt_nat, readInt_nat, hOld i hi] at he
    by_cases hki : k ≤ i
    · rw [← Int.ofNat_sub hki, readInt_nat, ih (i-k) (by omega) (by omega)] at he
      have hc := count_succ false i (k - 1) (by omega)
      exact he.trans (by simpa only [Nat.sub_add_cancel hk, Bool.false_eq_true, ↓reduceIte]
        using hc.symm)
    · rw [readInt_neg _ (by omega), add_zero] at he
      exact he.trans (by
        have hc := count_of_lt false i (k-1) (by omega)
        simpa only [Nat.sub_add_cancel hk] using hc.symm)

def fastStep (strict : Bool) (k : ℕ) (xs : List ℕ) : List ℕ :=
  if strict then shiftAdd k xs else geometric k xs (xs.length.log2 + 1)

theorem length_fastStep (strict : Bool) (k : ℕ) (xs : List ℕ) :
    (fastStep strict k xs).length = xs.length := by
  cases strict <;> simp [fastStep, length_shiftAdd, length_geometric]

theorem fastStep_correct (strict : Bool) (k : ℕ) (xs : List ℕ) (hk : 0 < k)
    (hOld : ∀ i < xs.length, listValue xs i = count strict i (k - 1)) :
    ∀ i < xs.length, listValue (fastStep strict k xs) i = count strict i k := by
  cases strict
  · simp only [fastStep, Bool.false_eq_true, ↓reduceIte]
    have hlen : xs.length ≤ 2 ^ (xs.length.log2 + 1) := by
      by_cases hz : xs.length = 0
      · simp [hz]
      · exact ((Nat.log2_lt hz).mp (Nat.lt_succ_self _)).le
    exact geometric_correct k xs _ hk (hlen.trans (Nat.le_mul_of_pos_right _ hk)) hOld
  · intro i hi
    simp only [fastStep, ↓reduceIte]
    rw [nat_read_shiftAdd xs k i hi, hOld i hi]
    by_cases hki : k ≤ i
    · rw [if_pos hki, hOld (i-k) (by omega)]
      have hc := count_succ true i (k-1) (by omega)
      simpa only [Nat.sub_add_cancel hk, ↓reduceIte] using hc.symm
    · rw [if_neg hki, add_zero]
      have hc := count_of_lt true i (k-1) (by omega)
      simpa only [Nat.sub_add_cancel hk] using hc.symm

def fastAdvance (strict : Bool) (start : ℕ) (old : List ℕ) : ℕ → List ℕ
  | 0 => old
  | j + 1 => fastStep strict (start + j + 1) (fastAdvance strict start old j)

theorem length_fastAdvance (strict : Bool) (start : ℕ) (old : List ℕ) (j : ℕ) :
    (fastAdvance strict start old j).length = old.length := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [fastAdvance, length_fastStep, ih]

theorem fastAdvance_correct (strict : Bool) (start : ℕ) (old : List ℕ)
    (hOld : ∀ i < old.length, listValue old i = count strict i start) (j : ℕ) :
    ∀ i < old.length, listValue (fastAdvance strict start old j) i = count strict i (start + j) := by
  induction j with
  | zero => simpa only [fastAdvance, Nat.add_zero] using hOld
  | succ j ih =>
    rw [fastAdvance]
    have hh := fastStep_correct strict (start+j+1) (fastAdvance strict start old j) (by omega)
      (by simpa only [length_fastAdvance, Nat.add_sub_cancel] using ih)
    simpa only [length_fastAdvance, Nat.add_succ] using hh

def initialRow (width : ℕ) : List ℕ := 1 :: List.replicate width 0

theorem initialRow_length (width : ℕ) : (initialRow width).length = width + 1 := by
  simp [initialRow]

theorem initialRow_correct (strict : Bool) (width : ℕ) :
    ∀ i < (initialRow width).length, listValue (initialRow width) i = count strict i 0 := by
  intro i hi
  cases i with
  | zero => simp [count_zero, listValue, initialRow]
  | succ n =>
    have h : n < width := by simpa [initialRow] using hi
    simp [count_zero, listValue, initialRow, h]

end A238577

namespace OMA.PartitionPrimes

/-- A prime, a Lucas witness, and the prime-power factorization of its predecessor. -/
abbrev PrattRow := ℕ × ℕ × List (ℕ × ℕ)

-- The Lucas test follows the checker by @ehsanmok, adapted by @manolosake
-- in proofs/oeis-a109132.R1.H1.lean. The table checks dependencies itself.
private def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then modPow f (a * a % m) (e / 2) m
    else a * modPow f (a * a % m) (e / 2) m % m

private theorem modPow_eq (f a e m : ℕ) : modPow f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [modPow]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

private def rowOk (known : List ℕ) (row : PrattRow) : Bool :=
  let (p,a,fs) := row
  p == 2 || (decide (1 < p) &&
    (fs.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 &&
    modPow p.log2.succ a (p - 1) p == 1 &&
    fs.all (fun qk => known.contains qk.1 &&
      modPow p.log2.succ a ((p - 1) / qk.1) p != 1))

private theorem rowOk_sound {known : List ℕ} (hknown : ∀ q ∈ known, Nat.Prime q)
    {row : PrattRow} (h : rowOk known row = true) : row.1.Prime := by
  obtain ⟨p, a, fs⟩ := row
  change p.Prime
  simp only [rowOk, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq, modPow_eq] at h
  rcases h with rfl | ⟨⟨⟨hp, hprod⟩, hpow⟩, hall⟩
  · exact Nat.prime_two
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hknown _ (hall qk hqk).1)).mp
      (hq.dvd_of_dvd_pow hqr)
    subst q
    apply (hall qk hqk).2
    have he := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rwa [h1] at he

/-- Check a block of topologically ordered rows, starting from certified primes. -/
def prattBlockOk (known : List ℕ) : List PrattRow → Bool
  | [] => true
  | row :: tail => rowOk known row && prattBlockOk (row.1 :: known) tail

theorem prime_of_prattBlockOk {known : List ℕ} {rows : List PrattRow}
    (hknown : ∀ q ∈ known, Nat.Prime q) (h : prattBlockOk known rows = true)
    {p : ℕ} (hp : p ∈ rows.map Prod.fst) : p.Prime := by
  induction rows generalizing known p with
  | nil => simp at hp
  | cons row tail ih =>
    obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp h
    have hrow := rowOk_sound hknown hr
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | htail
    · exact hrow
    · apply ih (known := row.1 :: known) _ ht htail
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hrow
      · exact hknown q hmem

def prattTableOk (rows : List PrattRow) : Bool := prattBlockOk [] rows

theorem prime_of_prattTableOk {rows : List PrattRow} (h : prattTableOk rows = true)
    {p : ℕ} (hp : p ∈ rows.map Prod.fst) : p.Prime :=
  prime_of_prattBlockOk (known := []) (by simp) h hp

private theorem rowOk_mono {known more : List ℕ} (hsub : ∀ p ∈ known, p ∈ more)
    {row : PrattRow} (h : rowOk known row = true) : rowOk more row = true := by
  obtain ⟨p, a, fs⟩ := row
  simp only [rowOk, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at h ⊢
  rcases h with htwo | ⟨hnum, hall⟩
  · exact Or.inl htwo
  · exact Or.inr ⟨hnum, fun qk hqk => ⟨hsub _ (hall qk hqk).1, (hall qk hqk).2⟩⟩

private theorem prattBlockOk_mono {known more : List ℕ} {rows : List PrattRow}
    (hsub : ∀ p ∈ known, p ∈ more) (h : prattBlockOk known rows = true) :
    prattBlockOk more rows = true := by
  induction rows generalizing known more with
  | nil => rfl
  | cons row tail ih =>
    rw [prattBlockOk, Bool.and_eq_true] at h ⊢
    refine ⟨rowOk_mono hsub h.1, ih ?_ h.2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub p hmem)

private theorem prattBlockOk_append {known : List ℕ} {u v : List PrattRow}
    (hu : prattBlockOk known u = true)
    (hv : prattBlockOk (u.map Prod.fst ++ known) v = true) :
    prattBlockOk known (u ++ v) = true := by
  induction u generalizing known with
  | nil => simpa using hv
  | cons row tail ih =>
    simp only [List.cons_append, prattBlockOk, Bool.and_eq_true] at hu ⊢
    refine ⟨hu.1, ih hu.2 (prattBlockOk_mono ?_ hv)⟩
    intro p
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append]
    tauto

/-- Verify each block separately, searching earlier rows in their original order. -/
theorem prattTableOk_append {u v : List PrattRow} (hu : prattTableOk u = true)
    (hv : prattBlockOk (u.map Prod.fst) v = true) : prattTableOk (u++v) = true := by
  exact prattBlockOk_append hu (by simpa using hv)

end OMA.PartitionPrimes

namespace OMA.PartitionPrimes

open OMA.S_oeis_a238577

/-- A valid index contributes to the count defining A238577. -/
theorem a_pos_of_witness {n k : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hp : (pt n * q k * r k + 1).Prime) : 0 < a n :=
  Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hp⟩⟩

/-- Two different valid indices contribute separate elements of the defining finset. -/
theorem one_lt_a_of_witnesses {n k j : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hp : (pt n * q k * r k + 1).Prime) (hj : j ∈ Finset.Icc 1 n)
    (hq : (pt n * q j * r j + 1).Prime) (hne : k ≠ j) : 1 < a n :=
  Finset.one_lt_card.mpr
    ⟨k, Finset.mem_filter.mpr ⟨hk, hp⟩, j, Finset.mem_filter.mpr ⟨hj, hq⟩, hne⟩

/-- Each pair is a witness index and the location of its target in the prime table. -/
abbrev WitnessRow := (ℕ × ℕ) × (ℕ × ℕ)

def witnessEntryOk (ordinary distinct primeAt : ℕ → ℕ) (n : ℕ) (entry : ℕ × ℕ) : Bool :=
  let k := entry.1
  decide (1 ≤ k ∧ k ≤ n) &&
    (ordinary n * distinct k * (ordinary k - distinct k) + 1 == primeAt entry.2)

def witnessRowOk (ordinary distinct primeAt : ℕ → ℕ) (n : ℕ) (row : WitnessRow) : Bool :=
  witnessEntryOk ordinary distinct primeAt n row.1 &&
    (decide (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20) ||
      (row.1.1 != row.2.1 && witnessEntryOk ordinary distinct primeAt n row.2))

private theorem witnessEntryOk_sound {ordinary distinct primeAt : ℕ → ℕ}
    (hp : ∀ i ≤ 300, ordinary i = pt i) (hq : ∀ i ≤ 300, distinct i = q i)
    (hpr : ∀ i, (primeAt i).Prime) {n : ℕ} (hn : n ≤ 300) {entry : ℕ × ℕ}
    (h : witnessEntryOk ordinary distinct primeAt n entry = true) :
    entry.1 ∈ Finset.Icc 1 n ∧ (pt n * q entry.1 * r entry.1 + 1).Prime := by
  simp only [witnessEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlo, hhi⟩, heq⟩ := h
  have hk := hhi.trans hn
  rw [hp n hn, hq _ hk, hp _ hk] at heq
  exact ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, heq ▸ hpr entry.2⟩

theorem witnessRowOk_sound {ordinary distinct primeAt : ℕ → ℕ}
    (hp : ∀ i ≤ 300, ordinary i = pt i) (hq : ∀ i ≤ 300, distinct i = q i)
    (hpr : ∀ i, (primeAt i).Prime) {n : ℕ} (hn : n ≤ 300) {row : WitnessRow}
    (h : witnessRowOk ordinary distinct primeAt n row = true) :
    0 < a n ∧ (a n = 1 → n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20) := by
  simp only [witnessRowOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨hfirst, hrest⟩ := h
  obtain ⟨hk, hp'⟩ := witnessEntryOk_sound hp hq hpr hn hfirst
  refine ⟨a_pos_of_witness hk hp', ?_⟩
  intro hone
  rcases hrest with hex | ⟨hne, hsecond⟩
  · exact hex
  · obtain ⟨hj, hq'⟩ := witnessEntryOk_sound hp hq hpr hn hsecond
    have htwo := one_lt_a_of_witnesses hk hp' hj hq' hne
    omega

/-- Rows are indexed by the sequence argument; 2 through 300 are checked. -/
def witnessRowsOk (ordinary distinct primeAt : ℕ → ℕ) (rows : ℕ → WitnessRow) : Bool :=
  (List.range 299).all fun i => witnessRowOk ordinary distinct primeAt (i + 2) (rows (i + 2))

theorem h1_of_witnessRowsOk {ordinary distinct primeAt : ℕ → ℕ} {rows : ℕ → WitnessRow}
    (hp : ∀ i ≤ 300, ordinary i = pt i) (hq : ∀ i ≤ 300, distinct i = q i)
    (hpr : ∀ i, (primeAt i).Prime) (h : witnessRowsOk ordinary distinct primeAt rows = true) :
    OMA.R_oeis_a238577_R1.H1 := by
  intro n hlo hhi
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
  have hi : i ∈ List.range 299 := List.mem_range.mpr (by omega)
  exact witnessRowOk_sound hp hq hpr hhi ((List.all_eq_true.mp h) i hi)

/-- Look up a certified prime, using the prime 2 as an out-of-range sentinel. -/
def certifiedPrimeAt (primes : Array ℕ) (i : ℕ) : ℕ :=
  (primes[i]?).getD 2

theorem certifiedPrimeAt_sound {primes : Array ℕ} (h : ∀ p ∈ primes.toList, Nat.Prime p)
    (i : ℕ) : (certifiedPrimeAt primes i).Prime := by
  unfold certifiedPrimeAt
  cases he : primes[i]? with
  | none => exact Nat.prime_two
  | some p => exact h p (Array.mem_toList_iff.mpr (Array.mem_of_getElem? he))

end OMA.PartitionPrimes

namespace OMA.PartitionPrimes

private def certificateBlock0 : List PrattRow := [
  (2, 0, []),
  (3, 2, [(2, 1)]),
  (5, 2, [(2, 2)]),
  (7, 3, [(2, 1), (3, 1)]),
  (11, 2, [(2, 1), (5, 1)]),
  (13, 2, [(2, 2), (3, 1)]),
  (17, 3, [(2, 4)]),
  (19, 2, [(2, 1), (3, 2)]),
  (23, 5, [(2, 1), (11, 1)]),
  (29, 2, [(2, 2), (7, 1)]),
  (31, 3, [(2, 1), (3, 1), (5, 1)]),
  (37, 2, [(2, 2), (3, 2)]),
  (41, 6, [(2, 3), (5, 1)]),
  (43, 3, [(2, 1), (3, 1), (7, 1)]),
  (47, 5, [(2, 1), (23, 1)]),
  (53, 2, [(2, 2), (13, 1)]),
  (59, 2, [(2, 1), (29, 1)]),
  (61, 2, [(2, 2), (3, 1), (5, 1)]),
  (67, 2, [(2, 1), (3, 1), (11, 1)]),
  (71, 7, [(2, 1), (5, 1), (7, 1)]),
  (73, 5, [(2, 3), (3, 2)]),
  (79, 3, [(2, 1), (3, 1), (13, 1)]),
  (83, 2, [(2, 1), (41, 1)]),
  (89, 3, [(2, 3), (11, 1)]),
  (97, 5, [(2, 5), (3, 1)]),
  (101, 2, [(2, 2), (5, 2)]),
  (103, 5, [(2, 1), (3, 1), (17, 1)]),
  (107, 2, [(2, 1), (53, 1)]),
  (109, 6, [(2, 2), (3, 3)]),
  (113, 3, [(2, 4), (7, 1)]),
  (127, 3, [(2, 1), (3, 2), (7, 1)]),
  (131, 2, [(2, 1), (5, 1), (13, 1)]),
  (137, 3, [(2, 3), (17, 1)]),
  (139, 2, [(2, 1), (3, 1), (23, 1)]),
  (149, 2, [(2, 2), (37, 1)]),
  (151, 6, [(2, 1), (3, 1), (5, 2)]),
  (157, 5, [(2, 2), (3, 1), (13, 1)]),
  (163, 2, [(2, 1), (3, 4)]),
  (167, 5, [(2, 1), (83, 1)]),
  (173, 2, [(2, 2), (43, 1)]),
  (179, 2, [(2, 1), (89, 1)]),
  (181, 2, [(2, 2), (3, 2), (5, 1)]),
  (191, 19, [(2, 1), (5, 1), (19, 1)]),
  (193, 5, [(2, 6), (3, 1)]),
  (197, 2, [(2, 2), (7, 2)]),
  (199, 3, [(2, 1), (3, 2), (11, 1)]),
  (211, 2, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (223, 3, [(2, 1), (3, 1), (37, 1)]),
  (227, 2, [(2, 1), (113, 1)]),
  (229, 6, [(2, 2), (3, 1), (19, 1)]),
  (233, 3, [(2, 3), (29, 1)]),
  (239, 7, [(2, 1), (7, 1), (17, 1)]),
  (241, 7, [(2, 4), (3, 1), (5, 1)]),
  (251, 6, [(2, 1), (5, 3)]),
  (257, 3, [(2, 8)]),
  (263, 5, [(2, 1), (131, 1)]),
  (269, 2, [(2, 2), (67, 1)]),
  (271, 6, [(2, 1), (3, 3), (5, 1)]),
  (277, 5, [(2, 2), (3, 1), (23, 1)]),
  (281, 3, [(2, 3), (5, 1), (7, 1)]),
  (283, 3, [(2, 1), (3, 1), (47, 1)]),
  (293, 2, [(2, 2), (73, 1)]),
  (307, 5, [(2, 1), (3, 2), (17, 1)]),
  (311, 17, [(2, 1), (5, 1), (31, 1)])
]

private def certificatePrefix0 : List PrattRow := certificateBlock0

private def certificateBlock1 : List PrattRow := [
  (313, 10, [(2, 3), (3, 1), (13, 1)]),
  (317, 2, [(2, 2), (79, 1)]),
  (331, 3, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (337, 10, [(2, 4), (3, 1), (7, 1)]),
  (347, 2, [(2, 1), (173, 1)]),
  (349, 2, [(2, 2), (3, 1), (29, 1)]),
  (353, 3, [(2, 5), (11, 1)]),
  (359, 7, [(2, 1), (179, 1)]),
  (367, 6, [(2, 1), (3, 1), (61, 1)]),
  (373, 2, [(2, 2), (3, 1), (31, 1)]),
  (379, 2, [(2, 1), (3, 3), (7, 1)]),
  (389, 2, [(2, 2), (97, 1)]),
  (397, 5, [(2, 2), (3, 2), (11, 1)]),
  (401, 3, [(2, 4), (5, 2)]),
  (409, 21, [(2, 3), (3, 1), (17, 1)]),
  (419, 2, [(2, 1), (11, 1), (19, 1)]),
  (421, 2, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (431, 7, [(2, 1), (5, 1), (43, 1)]),
  (433, 5, [(2, 4), (3, 3)]),
  (439, 15, [(2, 1), (3, 1), (73, 1)]),
  (443, 2, [(2, 1), (13, 1), (17, 1)]),
  (449, 3, [(2, 6), (7, 1)]),
  (457, 13, [(2, 3), (3, 1), (19, 1)]),
  (461, 2, [(2, 2), (5, 1), (23, 1)]),
  (463, 3, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (467, 2, [(2, 1), (233, 1)]),
  (479, 13, [(2, 1), (239, 1)]),
  (487, 3, [(2, 1), (3, 5)]),
  (491, 2, [(2, 1), (5, 1), (7, 2)]),
  (499, 7, [(2, 1), (3, 1), (83, 1)]),
  (503, 5, [(2, 1), (251, 1)]),
  (509, 2, [(2, 2), (127, 1)]),
  (521, 3, [(2, 3), (5, 1), (13, 1)]),
  (523, 2, [(2, 1), (3, 2), (29, 1)]),
  (547, 2, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (563, 2, [(2, 1), (281, 1)]),
  (569, 3, [(2, 3), (71, 1)]),
  (571, 3, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (577, 5, [(2, 6), (3, 2)]),
  (587, 2, [(2, 1), (293, 1)]),
  (593, 3, [(2, 4), (37, 1)]),
  (599, 7, [(2, 1), (13, 1), (23, 1)]),
  (601, 7, [(2, 3), (3, 1), (5, 2)]),
  (607, 3, [(2, 1), (3, 1), (101, 1)]),
  (617, 3, [(2, 3), (7, 1), (11, 1)]),
  (619, 2, [(2, 1), (3, 1), (103, 1)]),
  (631, 3, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (641, 3, [(2, 7), (5, 1)]),
  (643, 11, [(2, 1), (3, 1), (107, 1)]),
  (647, 5, [(2, 1), (17, 1), (19, 1)]),
  (659, 2, [(2, 1), (7, 1), (47, 1)]),
  (661, 2, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (673, 5, [(2, 5), (3, 1), (7, 1)]),
  (677, 2, [(2, 2), (13, 2)]),
  (683, 5, [(2, 1), (11, 1), (31, 1)]),
  (691, 3, [(2, 1), (3, 1), (5, 1), (23, 1)]),
  (719, 11, [(2, 1), (359, 1)]),
  (727, 5, [(2, 1), (3, 1), (11, 2)]),
  (733, 6, [(2, 2), (3, 1), (61, 1)]),
  (743, 5, [(2, 1), (7, 1), (53, 1)]),
  (751, 3, [(2, 1), (3, 1), (5, 3)]),
  (757, 2, [(2, 2), (3, 3), (7, 1)]),
  (761, 6, [(2, 3), (5, 1), (19, 1)]),
  (769, 11, [(2, 8), (3, 1)])
]

private def certificatePrefix1 : List PrattRow := certificatePrefix0 ++ certificateBlock1

private def certificateBlock2 : List PrattRow := [
  (797, 2, [(2, 2), (199, 1)]),
  (811, 3, [(2, 1), (3, 4), (5, 1)]),
  (827, 2, [(2, 1), (7, 1), (59, 1)]),
  (829, 2, [(2, 2), (3, 2), (23, 1)]),
  (839, 11, [(2, 1), (419, 1)]),
  (853, 2, [(2, 2), (3, 1), (71, 1)]),
  (857, 3, [(2, 3), (107, 1)]),
  (859, 2, [(2, 1), (3, 1), (11, 1), (13, 1)]),
  (887, 5, [(2, 1), (443, 1)]),
  (907, 2, [(2, 1), (3, 1), (151, 1)]),
  (911, 17, [(2, 1), (5, 1), (7, 1), (13, 1)]),
  (929, 3, [(2, 5), (29, 1)]),
  (947, 2, [(2, 1), (11, 1), (43, 1)]),
  (953, 3, [(2, 3), (7, 1), (17, 1)]),
  (971, 6, [(2, 1), (5, 1), (97, 1)]),
  (991, 6, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (997, 7, [(2, 2), (3, 1), (83, 1)]),
  (1013, 3, [(2, 2), (11, 1), (23, 1)]),
  (1019, 2, [(2, 1), (509, 1)]),
  (1021, 10, [(2, 2), (3, 1), (5, 1), (17, 1)]),
  (1031, 14, [(2, 1), (5, 1), (103, 1)]),
  (1033, 5, [(2, 3), (3, 1), (43, 1)]),
  (1051, 7, [(2, 1), (3, 1), (5, 2), (7, 1)]),
  (1061, 2, [(2, 2), (5, 1), (53, 1)]),
  (1063, 3, [(2, 1), (3, 2), (59, 1)]),
  (1087, 3, [(2, 1), (3, 1), (181, 1)]),
  (1091, 2, [(2, 1), (5, 1), (109, 1)]),
  (1109, 2, [(2, 2), (277, 1)]),
  (1117, 2, [(2, 2), (3, 2), (31, 1)]),
  (1129, 11, [(2, 3), (3, 1), (47, 1)]),
  (1151, 17, [(2, 1), (5, 2), (23, 1)]),
  (1163, 5, [(2, 1), (7, 1), (83, 1)]),
  (1171, 2, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (1181, 7, [(2, 2), (5, 1), (59, 1)]),
  (1187, 2, [(2, 1), (593, 1)]),
  (1213, 2, [(2, 2), (3, 1), (101, 1)]),
  (1223, 5, [(2, 1), (13, 1), (47, 1)]),
  (1229, 2, [(2, 2), (307, 1)]),
  (1231, 3, [(2, 1), (3, 1), (5, 1), (41, 1)]),
  (1259, 2, [(2, 1), (17, 1), (37, 1)]),
  (1277, 2, [(2, 2), (11, 1), (29, 1)]),
  (1279, 3, [(2, 1), (3, 2), (71, 1)]),
  (1289, 6, [(2, 3), (7, 1), (23, 1)]),
  (1319, 13, [(2, 1), (659, 1)]),
  (1327, 3, [(2, 1), (3, 1), (13, 1), (17, 1)]),
  (1361, 3, [(2, 4), (5, 1), (17, 1)]),
  (1367, 5, [(2, 1), (683, 1)]),
  (1381, 2, [(2, 2), (3, 1), (5, 1), (23, 1)]),
  (1409, 3, [(2, 7), (11, 1)]),
  (1423, 3, [(2, 1), (3, 2), (79, 1)]),
  (1429, 6, [(2, 2), (3, 1), (7, 1), (17, 1)]),
  (1451, 2, [(2, 1), (5, 2), (29, 1)]),
  (1453, 2, [(2, 2), (3, 1), (11, 2)]),
  (1481, 3, [(2, 3), (5, 1), (37, 1)]),
  (1487, 5, [(2, 1), (743, 1)]),
  (1511, 11, [(2, 1), (5, 1), (151, 1)]),
  (1523, 2, [(2, 1), (761, 1)]),
  (1543, 5, [(2, 1), (3, 1), (257, 1)]),
  (1549, 2, [(2, 2), (3, 2), (43, 1)]),
  (1579, 3, [(2, 1), (3, 1), (263, 1)]),
  (1583, 5, [(2, 1), (7, 1), (113, 1)]),
  (1601, 3, [(2, 6), (5, 2)]),
  (1609, 7, [(2, 3), (3, 1), (67, 1)]),
  (1627, 3, [(2, 1), (3, 1), (271, 1)])
]

private def certificatePrefix2 : List PrattRow := certificatePrefix1 ++ certificateBlock2

private def certificateBlock3 : List PrattRow := [
  (1663, 3, [(2, 1), (3, 1), (277, 1)]),
  (1669, 2, [(2, 2), (3, 1), (139, 1)]),
  (1697, 3, [(2, 5), (53, 1)]),
  (1699, 3, [(2, 1), (3, 1), (283, 1)]),
  (1733, 2, [(2, 2), (433, 1)]),
  (1741, 2, [(2, 2), (3, 1), (5, 1), (29, 1)]),
  (1753, 7, [(2, 3), (3, 1), (73, 1)]),
  (1777, 5, [(2, 4), (3, 1), (37, 1)]),
  (1783, 10, [(2, 1), (3, 4), (11, 1)]),
  (1789, 6, [(2, 2), (3, 1), (149, 1)]),
  (1811, 6, [(2, 1), (5, 1), (181, 1)]),
  (1831, 3, [(2, 1), (3, 1), (5, 1), (61, 1)]),
  (1871, 14, [(2, 1), (5, 1), (11, 1), (17, 1)]),
  (1889, 3, [(2, 5), (59, 1)]),
  (1901, 2, [(2, 2), (5, 2), (19, 1)]),
  (1907, 2, [(2, 1), (953, 1)]),
  (1931, 2, [(2, 1), (5, 1), (193, 1)]),
  (1933, 5, [(2, 2), (3, 1), (7, 1), (23, 1)]),
  (1949, 2, [(2, 2), (487, 1)]),
  (1951, 3, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (1973, 2, [(2, 2), (17, 1), (29, 1)]),
  (1997, 2, [(2, 2), (499, 1)]),
  (2003, 5, [(2, 1), (7, 1), (11, 1), (13, 1)]),
  (2027, 2, [(2, 1), (1013, 1)]),
  (2053, 2, [(2, 2), (3, 3), (19, 1)]),
  (2063, 5, [(2, 1), (1031, 1)]),
  (2083, 2, [(2, 1), (3, 1), (347, 1)]),
  (2113, 5, [(2, 6), (3, 1), (11, 1)]),
  (2203, 5, [(2, 1), (3, 1), (367, 1)]),
  (2269, 2, [(2, 2), (3, 4), (7, 1)]),
  (2273, 3, [(2, 5), (71, 1)]),
  (2287, 19, [(2, 1), (3, 2), (127, 1)]),
  (2311, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (2339, 2, [(2, 1), (7, 1), (167, 1)]),
  (2347, 3, [(2, 1), (3, 1), (17, 1), (23, 1)]),
  (2351, 13, [(2, 1), (5, 2), (47, 1)]),
  (2383, 5, [(2, 1), (3, 1), (397, 1)]),
  (2393, 3, [(2, 3), (13, 1), (23, 1)]),
  (2399, 11, [(2, 1), (11, 1), (109, 1)]),
  (2417, 3, [(2, 4), (151, 1)]),
  (2423, 5, [(2, 1), (7, 1), (173, 1)]),
  (2437, 2, [(2, 2), (3, 1), (7, 1), (29, 1)]),
  (2447, 5, [(2, 1), (1223, 1)]),
  (2459, 2, [(2, 1), (1229, 1)]),
  (2473, 5, [(2, 3), (3, 1), (103, 1)]),
  (2477, 2, [(2, 2), (619, 1)]),
  (2543, 5, [(2, 1), (31, 1), (41, 1)]),
  (2657, 3, [(2, 5), (83, 1)]),
  (2671, 7, [(2, 1), (3, 1), (5, 1), (89, 1)]),
  (2677, 2, [(2, 2), (3, 1), (223, 1)]),
  (2699, 2, [(2, 1), (19, 1), (71, 1)]),
  (2719, 3, [(2, 1), (3, 2), (151, 1)]),
  (2789, 2, [(2, 2), (17, 1), (41, 1)]),
  (2843, 2, [(2, 1), (7, 2), (29, 1)]),
  (2887, 5, [(2, 1), (3, 1), (13, 1), (37, 1)]),
  (2903, 5, [(2, 1), (1451, 1)]),
  (2909, 2, [(2, 2), (727, 1)]),
  (2917, 5, [(2, 2), (3, 6)]),
  (2939, 2, [(2, 1), (13, 1), (113, 1)]),
  (2953, 13, [(2, 3), (3, 2), (41, 1)]),
  (2963, 2, [(2, 1), (1481, 1)]),
  (3011, 2, [(2, 1), (5, 1), (7, 1), (43, 1)]),
  (3023, 5, [(2, 1), (1511, 1)]),
  (3041, 3, [(2, 5), (5, 1), (19, 1)])
]

private def certificatePrefix3 : List PrattRow := certificatePrefix2 ++ certificateBlock3

private def certificateBlock4 : List PrattRow := [
  (3137, 3, [(2, 6), (7, 2)]),
  (3221, 10, [(2, 2), (5, 1), (7, 1), (23, 1)]),
  (3251, 6, [(2, 1), (5, 3), (13, 1)]),
  (3319, 6, [(2, 1), (3, 1), (7, 1), (79, 1)]),
  (3347, 2, [(2, 1), (7, 1), (239, 1)]),
  (3359, 11, [(2, 1), (23, 1), (73, 1)]),
  (3371, 2, [(2, 1), (5, 1), (337, 1)]),
  (3389, 3, [(2, 2), (7, 1), (11, 2)]),
  (3407, 5, [(2, 1), (13, 1), (131, 1)]),
  (3413, 2, [(2, 2), (853, 1)]),
  (3433, 5, [(2, 3), (3, 1), (11, 1), (13, 1)]),
  (3457, 7, [(2, 7), (3, 3)]),
  (3467, 2, [(2, 1), (1733, 1)]),
  (3469, 2, [(2, 2), (3, 1), (17, 2)]),
  (3527, 5, [(2, 1), (41, 1), (43, 1)]),
  (3571, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]),
  (3583, 3, [(2, 1), (3, 2), (199, 1)]),
  (3593, 3, [(2, 3), (449, 1)]),
  (3623, 5, [(2, 1), (1811, 1)]),
  (3643, 2, [(2, 1), (3, 1), (607, 1)]),
  (3719, 7, [(2, 1), (11, 1), (13, 2)]),
  (3803, 2, [(2, 1), (1901, 1)]),
  (3851, 2, [(2, 1), (5, 2), (7, 1), (11, 1)]),
  (3853, 2, [(2, 2), (3, 2), (107, 1)]),
  (3911, 13, [(2, 1), (5, 1), (17, 1), (23, 1)]),
  (3917, 2, [(2, 2), (11, 1), (89, 1)]),
  (3943, 3, [(2, 1), (3, 3), (73, 1)]),
  (3947, 2, [(2, 1), (1973, 1)]),
  (3989, 2, [(2, 2), (997, 1)]),
  (4001, 3, [(2, 5), (5, 3)]),
  (4007, 5, [(2, 1), (2003, 1)]),
  (4049, 3, [(2, 4), (11, 1), (23, 1)]),
  (4073, 3, [(2, 3), (509, 1)]),
  (4111, 12, [(2, 1), (3, 1), (5, 1), (137, 1)]),
  (4177, 5, [(2, 4), (3, 2), (29, 1)]),
  (4201, 11, [(2, 3), (3, 1), (5, 2), (7, 1)]),
  (4231, 3, [(2, 1), (3, 2), (5, 1), (47, 1)]),
  (4271, 7, [(2, 1), (5, 1), (7, 1), (61, 1)]),
  (4327, 3, [(2, 1), (3, 1), (7, 1), (103, 1)]),
  (4363, 2, [(2, 1), (3, 1), (727, 1)]),
  (4441, 21, [(2, 3), (3, 1), (5, 1), (37, 1)]),
  (4483, 2, [(2, 1), (3, 3), (83, 1)]),
  (4517, 2, [(2, 2), (1129, 1)]),
  (4621, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (4721, 6, [(2, 4), (5, 1), (59, 1)]),
  (4783, 6, [(2, 1), (3, 1), (797, 1)]),
  (4787, 2, [(2, 1), (2393, 1)]),
  (4801, 7, [(2, 6), (3, 1), (5, 2)]),
  (4919, 13, [(2, 1), (2459, 1)]),
  (4943, 7, [(2, 1), (7, 1), (353, 1)]),
  (4969, 11, [(2, 3), (3, 3), (23, 1)]),
  (4993, 5, [(2, 7), (3, 1), (13, 1)]),
  (5039, 11, [(2, 1), (11, 1), (229, 1)]),
  (5087, 5, [(2, 1), (2543, 1)]),
  (5101, 6, [(2, 2), (3, 1), (5, 2), (17, 1)]),
  (5153, 5, [(2, 5), (7, 1), (23, 1)]),
  (5237, 3, [(2, 2), (7, 1), (11, 1), (17, 1)]),
  (5279, 7, [(2, 1), (7, 1), (13, 1), (29, 1)]),
  (5309, 2, [(2, 2), (1327, 1)]),
  (5399, 7, [(2, 1), (2699, 1)]),
  (5419, 3, [(2, 1), (3, 2), (7, 1), (43, 1)]),
  (5563, 2, [(2, 1), (3, 3), (103, 1)]),
  (5693, 2, [(2, 2), (1423, 1)]),
  (5783, 7, [(2, 1), (7, 2), (59, 1)])
]

private def certificatePrefix4 : List PrattRow := certificatePrefix3 ++ certificateBlock4

private def certificateBlock5 : List PrattRow := [
  (5807, 5, [(2, 1), (2903, 1)]),
  (5879, 11, [(2, 1), (2939, 1)]),
  (5881, 31, [(2, 3), (3, 1), (5, 1), (7, 2)]),
  (5927, 5, [(2, 1), (2963, 1)]),
  (6011, 2, [(2, 1), (5, 1), (601, 1)]),
  (6047, 5, [(2, 1), (3023, 1)]),
  (6053, 2, [(2, 2), (17, 1), (89, 1)]),
  (6067, 2, [(2, 1), (3, 2), (337, 1)]),
  (6247, 5, [(2, 1), (3, 2), (347, 1)]),
  (6263, 5, [(2, 1), (31, 1), (101, 1)]),
  (6277, 2, [(2, 2), (3, 1), (523, 1)]),
  (6361, 19, [(2, 3), (3, 1), (5, 1), (53, 1)]),
  (6427, 3, [(2, 1), (3, 3), (7, 1), (17, 1)]),
  (6469, 2, [(2, 2), (3, 1), (7, 2), (11, 1)]),
  (6491, 2, [(2, 1), (5, 1), (11, 1), (59, 1)]),
  (6653, 2, [(2, 2), (1663, 1)]),
  (6701, 2, [(2, 2), (5, 2), (67, 1)]),
  (6719, 11, [(2, 1), (3359, 1)]),
  (6737, 3, [(2, 4), (421, 1)]),
  (6779, 2, [(2, 1), (3389, 1)]),
  (6857, 3, [(2, 3), (857, 1)]),
  (6959, 7, [(2, 1), (7, 2), (71, 1)]),
  (6971, 2, [(2, 1), (5, 1), (17, 1), (41, 1)]),
  (6997, 5, [(2, 2), (3, 1), (11, 1), (53, 1)]),
  (7013, 2, [(2, 2), (1753, 1)]),
  (7019, 2, [(2, 1), (11, 2), (29, 1)]),
  (7027, 2, [(2, 1), (3, 1), (1171, 1)]),
  (7057, 5, [(2, 4), (3, 2), (7, 2)]),
  (7177, 10, [(2, 3), (3, 1), (13, 1), (23, 1)]),
  (7229, 2, [(2, 2), (13, 1), (139, 1)]),
  (7283, 2, [(2, 1), (11, 1), (331, 1)]),
  (7393, 5, [(2, 5), (3, 1), (7, 1), (11, 1)]),
  (7433, 3, [(2, 3), (929, 1)]),
  (7573, 2, [(2, 2), (3, 1), (631, 1)]),
  (7577, 3, [(2, 3), (947, 1)]),
  (7589, 2, [(2, 2), (7, 1), (271, 1)]),
  (7591, 6, [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]),
  (7607, 5, [(2, 1), (3803, 1)]),
  (7621, 2, [(2, 2), (3, 1), (5, 1), (127, 1)]),
  (7753, 10, [(2, 3), (3, 1), (17, 1), (19, 1)]),
  (7823, 5, [(2, 1), (3911, 1)]),
  (8087, 5, [(2, 1), (13, 1), (311, 1)]),
  (8111, 11, [(2, 1), (5, 1), (811, 1)]),
  (8167, 3, [(2, 1), (3, 1), (1361, 1)]),
  (8243, 2, [(2, 1), (13, 1), (317, 1)]),
  (8263, 3, [(2, 1), (3, 5), (17, 1)]),
  (8291, 2, [(2, 1), (5, 1), (829, 1)]),
  (8317, 6, [(2, 2), (3, 3), (7, 1), (11, 1)]),
  (8521, 13, [(2, 3), (3, 1), (5, 1), (71, 1)]),
  (8543, 5, [(2, 1), (4271, 1)]),
  (8693, 2, [(2, 2), (41, 1), (53, 1)]),
  (8731, 2, [(2, 1), (3, 2), (5, 1), (97, 1)]),
  (8803, 2, [(2, 1), (3, 3), (163, 1)]),
  (9013, 5, [(2, 2), (3, 1), (751, 1)]),
  (9157, 6, [(2, 2), (3, 1), (7, 1), (109, 1)]),
  (9281, 3, [(2, 6), (5, 1), (29, 1)]),
  (9283, 2, [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]),
  (9349, 2, [(2, 2), (3, 1), (19, 1), (41, 1)]),
  (9479, 7, [(2, 1), (7, 1), (677, 1)]),
  (9649, 7, [(2, 4), (3, 2), (67, 1)]),
  (9733, 2, [(2, 2), (3, 1), (811, 1)]),
  (9749, 2, [(2, 2), (2437, 1)]),
  (9829, 10, [(2, 2), (3, 3), (7, 1), (13, 1)]),
  (10037, 2, [(2, 2), (13, 1), (193, 1)])
]

private def certificatePrefix5 : List PrattRow := certificatePrefix4 ++ certificateBlock5

private def certificateBlock6 : List PrattRow := [
  (10079, 11, [(2, 1), (5039, 1)]),
  (10487, 5, [(2, 1), (7, 2), (107, 1)]),
  (10559, 23, [(2, 1), (5279, 1)]),
  (10711, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)]),
  (10867, 2, [(2, 1), (3, 1), (1811, 1)]),
  (10937, 3, [(2, 3), (1367, 1)]),
  (11047, 3, [(2, 1), (3, 1), (7, 1), (263, 1)]),
  (11171, 2, [(2, 1), (5, 1), (1117, 1)]),
  (11197, 2, [(2, 2), (3, 2), (311, 1)]),
  (11299, 3, [(2, 1), (3, 1), (7, 1), (269, 1)]),
  (11497, 7, [(2, 3), (3, 1), (479, 1)]),
  (11527, 5, [(2, 1), (3, 1), (17, 1), (113, 1)]),
  (11593, 5, [(2, 3), (3, 2), (7, 1), (23, 1)]),
  (11633, 3, [(2, 4), (727, 1)]),
  (11813, 2, [(2, 2), (2953, 1)]),
  (11827, 2, [(2, 1), (3, 4), (73, 1)]),
  (11887, 3, [(2, 1), (3, 1), (7, 1), (283, 1)]),
  (12377, 6, [(2, 3), (7, 1), (13, 1), (17, 1)]),
  (12457, 10, [(2, 3), (3, 2), (173, 1)]),
  (12527, 5, [(2, 1), (6263, 1)]),
  (12613, 2, [(2, 2), (3, 1), (1051, 1)]),
  (12893, 3, [(2, 2), (11, 1), (293, 1)]),
  (12983, 5, [(2, 1), (6491, 1)]),
  (13007, 5, [(2, 1), (7, 1), (929, 1)]),
  (13219, 3, [(2, 1), (3, 1), (2203, 1)]),
  (13339, 2, [(2, 1), (3, 3), (13, 1), (19, 1)]),
  (13873, 5, [(2, 4), (3, 1), (17, 2)]),
  (14327, 5, [(2, 1), (13, 1), (19, 1), (29, 1)]),
  (14813, 2, [(2, 2), (7, 1), (23, 2)]),
  (14867, 2, [(2, 1), (7433, 1)]),
  (14923, 2, [(2, 1), (3, 2), (829, 1)]),
  (15061, 2, [(2, 2), (3, 1), (5, 1), (251, 1)]),
  (15101, 2, [(2, 2), (5, 2), (151, 1)]),
  (15289, 11, [(2, 3), (3, 1), (7, 2), (13, 1)]),
  (15451, 3, [(2, 1), (3, 1), (5, 2), (103, 1)]),
  (15551, 7, [(2, 1), (5, 2), (311, 1)]),
  (15889, 21, [(2, 4), (3, 1), (331, 1)]),
  (16033, 5, [(2, 5), (3, 1), (167, 1)]),
  (16301, 2, [(2, 2), (5, 2), (163, 1)]),
  (16487, 5, [(2, 1), (8243, 1)]),
  (16699, 3, [(2, 1), (3, 1), (11, 2), (23, 1)]),
  (16831, 6, [(2, 1), (3, 2), (5, 1), (11, 1), (17, 1)]),
  (17209, 14, [(2, 3), (3, 2), (239, 1)]),
  (17387, 2, [(2, 1), (8693, 1)]),
  (17891, 2, [(2, 1), (5, 1), (1789, 1)]),
  (17977, 5, [(2, 3), (3, 1), (7, 1), (107, 1)]),
  (18061, 6, [(2, 2), (3, 1), (5, 1), (7, 1), (43, 1)]),
  (18307, 11, [(2, 1), (3, 4), (113, 1)]),
  (18433, 5, [(2, 11), (3, 2)]),
  (18713, 3, [(2, 3), (2339, 1)]),
  (18869, 2, [(2, 2), (53, 1), (89, 1)]),
  (19373, 2, [(2, 2), (29, 1), (167, 1)]),
  (19471, 11, [(2, 1), (3, 1), (5, 1), (11, 1), (59, 1)]),
  (20023, 3, [(2, 1), (3, 1), (47, 1), (71, 1)]),
  (20287, 5, [(2, 1), (3, 2), (7, 2), (23, 1)]),
  (20389, 6, [(2, 2), (3, 1), (1699, 1)]),
  (20773, 2, [(2, 2), (3, 2), (577, 1)]),
  (21323, 5, [(2, 1), (7, 1), (1523, 1)]),
  (21517, 5, [(2, 2), (3, 1), (11, 1), (163, 1)]),
  (22111, 6, [(2, 1), (3, 1), (5, 1), (11, 1), (67, 1)]),
  (22367, 5, [(2, 1), (53, 1), (211, 1)]),
  (22901, 2, [(2, 2), (5, 2), (229, 1)]),
  (23371, 2, [(2, 1), (3, 1), (5, 1), (19, 1), (41, 1)]),
  (23497, 5, [(2, 3), (3, 1), (11, 1), (89, 1)])
]

private def certificatePrefix6 : List PrattRow := certificatePrefix5 ++ certificateBlock6

private def certificateBlock7 : List PrattRow := [
  (23741, 2, [(2, 2), (5, 1), (1187, 1)]),
  (24151, 6, [(2, 1), (3, 1), (5, 2), (7, 1), (23, 1)]),
  (24223, 3, [(2, 1), (3, 1), (11, 1), (367, 1)]),
  (24571, 7, [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)]),
  (24733, 2, [(2, 2), (3, 3), (229, 1)]),
  (25229, 2, [(2, 2), (7, 1), (17, 1), (53, 1)]),
  (26083, 7, [(2, 1), (3, 4), (7, 1), (23, 1)]),
  (26711, 11, [(2, 1), (5, 1), (2671, 1)]),
  (26879, 13, [(2, 1), (89, 1), (151, 1)]),
  (27967, 3, [(2, 1), (3, 1), (59, 1), (79, 1)]),
  (28057, 5, [(2, 3), (3, 1), (7, 1), (167, 1)]),
  (28723, 2, [(2, 1), (3, 1), (4787, 1)]),
  (29527, 3, [(2, 1), (3, 1), (7, 1), (19, 1), (37, 1)]),
  (29867, 2, [(2, 1), (109, 1), (137, 1)]),
  (29959, 6, [(2, 1), (3, 1), (4993, 1)]),
  (30203, 2, [(2, 1), (15101, 1)]),
  (31013, 2, [(2, 2), (7753, 1)]),
  (32009, 3, [(2, 3), (4001, 1)]),
  (32051, 10, [(2, 1), (5, 2), (641, 1)]),
  (33191, 7, [(2, 1), (5, 1), (3319, 1)]),
  (33403, 3, [(2, 1), (3, 1), (19, 1), (293, 1)]),
  (34513, 11, [(2, 4), (3, 1), (719, 1)]),
  (35141, 2, [(2, 2), (5, 1), (7, 1), (251, 1)]),
  (35831, 11, [(2, 1), (5, 1), (3583, 1)]),
  (36067, 5, [(2, 1), (3, 1), (6011, 1)]),
  (36451, 7, [(2, 1), (3, 6), (5, 2)]),
  (36629, 2, [(2, 2), (9157, 1)]),
  (37199, 7, [(2, 1), (7, 1), (2657, 1)]),
  (37339, 3, [(2, 1), (3, 1), (7, 2), (127, 1)]),
  (37441, 17, [(2, 6), (3, 2), (5, 1), (13, 1)]),
  (37483, 2, [(2, 1), (3, 1), (6247, 1)]),
  (38371, 10, [(2, 1), (3, 1), (5, 1), (1279, 1)]),
  (38669, 2, [(2, 2), (7, 1), (1381, 1)]),
  (38747, 2, [(2, 1), (19373, 1)]),
  (40813, 2, [(2, 2), (3, 1), (19, 1), (179, 1)]),
  (41183, 5, [(2, 1), (59, 1), (349, 1)]),
  (41549, 3, [(2, 2), (13, 1), (17, 1), (47, 1)]),
  (41983, 6, [(2, 1), (3, 1), (6997, 1)]),
  (43543, 3, [(2, 1), (3, 2), (41, 1), (59, 1)]),
  (43717, 5, [(2, 2), (3, 1), (3643, 1)]),
  (44101, 6, [(2, 2), (3, 2), (5, 2), (7, 2)]),
  (44617, 5, [(2, 3), (3, 1), (11, 1), (13, 2)]),
  (46439, 7, [(2, 1), (7, 1), (31, 1), (107, 1)]),
  (46441, 7, [(2, 3), (3, 3), (5, 1), (43, 1)]),
  (46751, 11, [(2, 1), (5, 3), (11, 1), (17, 1)]),
  (47309, 2, [(2, 2), (11827, 1)]),
  (48121, 13, [(2, 3), (3, 1), (5, 1), (401, 1)]),
  (48491, 2, [(2, 1), (5, 1), (13, 1), (373, 1)]),
  (50101, 2, [(2, 2), (3, 1), (5, 2), (167, 1)]),
  (52517, 2, [(2, 2), (19, 1), (691, 1)]),
  (53197, 2, [(2, 2), (3, 1), (11, 1), (13, 1), (31, 1)]),
  (53897, 3, [(2, 3), (6737, 1)]),
  (56503, 3, [(2, 1), (3, 2), (43, 1), (73, 1)]),
  (58549, 2, [(2, 2), (3, 1), (7, 1), (17, 1), (41, 1)]),
  (59693, 2, [(2, 2), (14923, 1)]),
  (60859, 3, [(2, 1), (3, 3), (7, 2), (23, 1)]),
  (61651, 2, [(2, 1), (3, 2), (5, 2), (137, 1)]),
  (63377, 3, [(2, 4), (17, 1), (233, 1)]),
  (67289, 3, [(2, 3), (13, 1), (647, 1)]),
  (68209, 13, [(2, 4), (3, 1), (7, 2), (29, 1)]),
  (69163, 2, [(2, 1), (3, 1), (11527, 1)]),
  (70879, 3, [(2, 1), (3, 1), (11813, 1)]),
  (71389, 11, [(2, 2), (3, 3), (661, 1)]),
  (75037, 2, [(2, 2), (3, 1), (13, 2), (37, 1)])
]

private def certificatePrefix7 : List PrattRow := certificatePrefix6 ++ certificateBlock7

private def certificateBlock8 : List PrattRow := [
  (75521, 3, [(2, 8), (5, 1), (59, 1)]),
  (76943, 10, [(2, 1), (17, 1), (31, 1), (73, 1)]),
  (77359, 3, [(2, 1), (3, 1), (12893, 1)]),
  (77899, 14, [(2, 1), (3, 1), (12983, 1)]),
  (79333, 5, [(2, 2), (3, 1), (11, 1), (601, 1)]),
  (80629, 2, [(2, 2), (3, 1), (6719, 1)]),
  (85691, 2, [(2, 1), (5, 1), (11, 1), (19, 1), (41, 1)]),
  (89009, 3, [(2, 4), (5563, 1)]),
  (90977, 3, [(2, 5), (2843, 1)]),
  (91381, 17, [(2, 2), (3, 1), (5, 1), (1523, 1)]),
  (91453, 6, [(2, 2), (3, 1), (7621, 1)]),
  (96703, 3, [(2, 1), (3, 1), (71, 1), (227, 1)]),
  (99259, 2, [(2, 1), (3, 1), (71, 1), (233, 1)]),
  (100189, 2, [(2, 2), (3, 2), (11, 2), (23, 1)]),
  (100999, 3, [(2, 1), (3, 2), (31, 1), (181, 1)]),
  (102359, 11, [(2, 1), (61, 1), (839, 1)]),
  (103969, 7, [(2, 5), (3, 2), (19, 2)]),
  (106349, 2, [(2, 2), (11, 1), (2417, 1)]),
  (108187, 5, [(2, 1), (3, 1), (13, 1), (19, 1), (73, 1)]),
  (109843, 2, [(2, 1), (3, 1), (18307, 1)]),
  (110477, 2, [(2, 2), (71, 1), (389, 1)]),
  (112913, 3, [(2, 4), (7057, 1)]),
  (115873, 5, [(2, 5), (3, 1), (17, 1), (71, 1)]),
  (119671, 3, [(2, 1), (3, 1), (5, 1), (3989, 1)]),
  (124643, 2, [(2, 1), (7, 1), (29, 1), (307, 1)]),
  (138283, 2, [(2, 1), (3, 1), (19, 1), (1213, 1)]),
  (139393, 10, [(2, 7), (3, 2), (11, 2)]),
  (146819, 2, [(2, 1), (7, 1), (10487, 1)]),
  (148991, 13, [(2, 1), (5, 1), (47, 1), (317, 1)]),
  (151201, 17, [(2, 5), (3, 3), (5, 2), (7, 1)]),
  (156913, 5, [(2, 4), (3, 1), (7, 1), (467, 1)]),
  (160907, 2, [(2, 1), (43, 1), (1871, 1)]),
  (166099, 2, [(2, 1), (3, 1), (19, 1), (31, 1), (47, 1)]),
  (166619, 2, [(2, 1), (227, 1), (367, 1)]),
  (169889, 3, [(2, 5), (5309, 1)]),
  (171403, 12, [(2, 1), (3, 1), (7, 2), (11, 1), (53, 1)]),
  (178597, 2, [(2, 2), (3, 2), (11, 2), (41, 1)]),
  (180437, 2, [(2, 2), (79, 1), (571, 1)]),
  (187111, 7, [(2, 1), (3, 5), (5, 1), (7, 1), (11, 1)]),
  (195731, 6, [(2, 1), (5, 1), (23, 2), (37, 1)]),
  (198761, 3, [(2, 3), (5, 1), (4969, 1)]),
  (201517, 11, [(2, 2), (3, 1), (7, 1), (2399, 1)]),
  (205507, 23, [(2, 1), (3, 2), (7, 2), (233, 1)]),
  (213613, 2, [(2, 2), (3, 1), (7, 1), (2543, 1)]),
  (228251, 2, [(2, 1), (5, 3), (11, 1), (83, 1)]),
  (234197, 2, [(2, 2), (58549, 1)]),
  (234721, 13, [(2, 5), (3, 2), (5, 1), (163, 1)]),
  (249287, 5, [(2, 1), (124643, 1)]),
  (249317, 2, [(2, 2), (157, 1), (397, 1)]),
  (249383, 5, [(2, 1), (7, 1), (47, 1), (379, 1)]),
  (277007, 5, [(2, 1), (43, 1), (3221, 1)]),
  (286981, 6, [(2, 2), (3, 1), (5, 1), (4783, 1)]),
  (290677, 5, [(2, 2), (3, 1), (24223, 1)]),
  (295271, 7, [(2, 1), (5, 1), (29527, 1)]),
  (296797, 2, [(2, 2), (3, 1), (24733, 1)]),
  (303097, 5, [(2, 3), (3, 1), (73, 1), (173, 1)]),
  (309977, 3, [(2, 3), (38747, 1)]),
  (311473, 5, [(2, 4), (3, 3), (7, 1), (103, 1)]),
  (313147, 2, [(2, 1), (3, 4), (1933, 1)]),
  (317333, 2, [(2, 2), (79333, 1)]),
  (324811, 10, [(2, 1), (3, 4), (5, 1), (401, 1)]),
  (331753, 5, [(2, 3), (3, 1), (23, 1), (601, 1)]),
  (332393, 3, [(2, 3), (41549, 1)]),
  (335809, 7, [(2, 6), (3, 2), (11, 1), (53, 1)])
]

private def certificatePrefix8 : List PrattRow := certificatePrefix7 ++ certificateBlock8

private def certificateBlock9 : List PrattRow := [
  (341171, 10, [(2, 1), (5, 1), (109, 1), (313, 1)]),
  (342101, 2, [(2, 2), (5, 2), (11, 1), (311, 1)]),
  (344681, 3, [(2, 3), (5, 1), (7, 1), (1231, 1)]),
  (347051, 2, [(2, 1), (5, 2), (11, 1), (631, 1)]),
  (348991, 6, [(2, 1), (3, 1), (5, 1), (11633, 1)]),
  (369253, 5, [(2, 2), (3, 3), (13, 1), (263, 1)]),
  (369793, 5, [(2, 7), (3, 3), (107, 1)]),
  (370133, 2, [(2, 2), (7, 1), (13219, 1)]),
  (388163, 2, [(2, 1), (421, 1), (461, 1)]),
  (401537, 3, [(2, 7), (3137, 1)]),
  (403331, 2, [(2, 1), (5, 1), (53, 1), (761, 1)]),
  (410353, 5, [(2, 4), (3, 1), (83, 1), (103, 1)]),
  (418177, 15, [(2, 7), (3, 3), (11, 2)]),
  (432749, 2, [(2, 2), (108187, 1)]),
  (437413, 2, [(2, 2), (3, 1), (36451, 1)]),
  (438241, 13, [(2, 5), (3, 1), (5, 1), (11, 1), (83, 1)]),
  (448057, 15, [(2, 3), (3, 2), (7, 2), (127, 1)]),
  (451051, 3, [(2, 1), (3, 1), (5, 2), (31, 1), (97, 1)]),
  (451277, 3, [(2, 2), (7, 1), (71, 1), (227, 1)]),
  (456949, 7, [(2, 2), (3, 3), (4231, 1)]),
  (463399, 3, [(2, 1), (3, 1), (13, 2), (457, 1)]),
  (476027, 2, [(2, 1), (19, 1), (12527, 1)]),
  (483229, 2, [(2, 2), (3, 2), (31, 1), (433, 1)]),
  (517267, 2, [(2, 1), (3, 4), (31, 1), (103, 1)]),
  (545863, 5, [(2, 1), (3, 1), (90977, 1)]),
  (589207, 3, [(2, 1), (3, 1), (283, 1), (347, 1)]),
  (595159, 6, [(2, 1), (3, 1), (281, 1), (353, 1)]),
  (595207, 5, [(2, 1), (3, 2), (43, 1), (769, 1)]),
  (605837, 2, [(2, 2), (7, 2), (11, 1), (281, 1)]),
  (609289, 11, [(2, 3), (3, 1), (53, 1), (479, 1)]),
  (615821, 2, [(2, 2), (5, 1), (41, 1), (751, 1)]),
  (640853, 2, [(2, 2), (131, 1), (1223, 1)]),
  (652189, 2, [(2, 2), (3, 1), (17, 1), (23, 1), (139, 1)]),
  (656833, 10, [(2, 6), (3, 1), (11, 1), (311, 1)]),
  (659863, 3, [(2, 1), (3, 2), (7, 1), (5237, 1)]),
  (676919, 11, [(2, 1), (11, 1), (29, 1), (1061, 1)]),
  (680321, 3, [(2, 7), (5, 1), (1063, 1)]),
  (717293, 2, [(2, 2), (103, 1), (1741, 1)]),
  (722363, 2, [(2, 1), (31, 1), (61, 1), (191, 1)]),
  (726841, 14, [(2, 3), (3, 3), (5, 1), (673, 1)]),
  (742037, 2, [(2, 2), (47, 1), (3947, 1)]),
  (770311, 3, [(2, 1), (3, 5), (5, 1), (317, 1)]),
  (774997, 2, [(2, 2), (3, 1), (17, 1), (29, 1), (131, 1)]),
  (776327, 5, [(2, 1), (388163, 1)]),
  (785779, 2, [(2, 1), (3, 1), (7, 1), (53, 1), (353, 1)]),
  (790189, 2, [(2, 2), (3, 1), (7, 1), (23, 1), (409, 1)]),
  (831821, 2, [(2, 2), (5, 1), (11, 1), (19, 1), (199, 1)]),
  (837673, 13, [(2, 3), (3, 1), (11, 1), (19, 1), (167, 1)]),
  (859223, 5, [(2, 1), (7, 1), (13, 1), (4721, 1)]),
  (883639, 6, [(2, 1), (3, 2), (7, 1), (7013, 1)]),
  (908137, 5, [(2, 3), (3, 2), (12613, 1)]),
  (936739, 2, [(2, 1), (3, 3), (11, 1), (19, 1), (83, 1)]),
  (981037, 6, [(2, 2), (3, 2), (7, 1), (17, 1), (229, 1)]),
  (983809, 13, [(2, 8), (3, 2), (7, 1), (61, 1)]),
  (986581, 6, [(2, 2), (3, 5), (5, 1), (7, 1), (29, 1)]),
  (1006279, 6, [(2, 1), (3, 1), (7, 1), (13, 1), (19, 1), (97, 1)]),
  (1041151, 12, [(2, 1), (3, 1), (5, 2), (11, 1), (631, 1)]),
  (1062107, 2, [(2, 1), (47, 1), (11299, 1)]),
  (1069609, 17, [(2, 3), (3, 1), (41, 1), (1087, 1)]),
  (1074389, 2, [(2, 2), (7, 1), (38371, 1)]),
  (1077203, 2, [(2, 1), (7, 1), (76943, 1)]),
  (1108967, 5, [(2, 1), (109, 1), (5087, 1)]),
  (1114697, 5, [(2, 3), (11, 1), (53, 1), (239, 1)]),
  (1224869, 2, [(2, 2), (139, 1), (2203, 1)])
]

private def certificatePrefix9 : List PrattRow := certificatePrefix8 ++ certificateBlock9

private def certificateBlock10 : List PrattRow := [
  (1228309, 2, [(2, 2), (3, 1), (102359, 1)]),
  (1251791, 7, [(2, 1), (5, 1), (151, 1), (829, 1)]),
  (1274423, 5, [(2, 1), (17, 1), (37483, 1)]),
  (1300751, 11, [(2, 1), (5, 3), (11, 2), (43, 1)]),
  (1316963, 2, [(2, 1), (167, 1), (3943, 1)]),
  (1327013, 2, [(2, 2), (331753, 1)]),
  (1346143, 3, [(2, 1), (3, 1), (7, 1), (32051, 1)]),
  (1353839, 7, [(2, 1), (676919, 1)]),
  (1364821, 7, [(2, 2), (3, 1), (5, 1), (23, 2), (43, 1)]),
  (1390003, 2, [(2, 1), (3, 1), (19, 1), (89, 1), (137, 1)]),
  (1428769, 35, [(2, 5), (3, 2), (11, 2), (41, 1)]),
  (1430441, 3, [(2, 3), (5, 1), (11, 1), (3251, 1)]),
  (1436111, 31, [(2, 1), (5, 1), (13, 1), (11047, 1)]),
  (1497049, 13, [(2, 3), (3, 1), (7, 2), (19, 1), (67, 1)]),
  (1636757, 2, [(2, 2), (11, 1), (37199, 1)]),
  (1706797, 6, [(2, 2), (3, 2), (7, 1), (13, 1), (521, 1)]),
  (1744063, 3, [(2, 1), (3, 1), (290677, 1)]),
  (1776197, 2, [(2, 2), (19, 1), (23371, 1)]),
  (1847281, 11, [(2, 4), (3, 1), (5, 1), (43, 1), (179, 1)]),
  (1876057, 5, [(2, 3), (3, 1), (7, 1), (13, 1), (859, 1)]),
  (1938637, 2, [(2, 2), (3, 2), (7, 3), (157, 1)]),
  (1940293, 2, [(2, 2), (3, 2), (53897, 1)]),
  (1966499, 2, [(2, 1), (137, 1), (7177, 1)]),
  (2104901, 2, [(2, 2), (5, 2), (7, 1), (31, 1), (97, 1)]),
  (2136131, 6, [(2, 1), (5, 1), (213613, 1)]),
  (2140069, 6, [(2, 2), (3, 1), (7, 1), (73, 1), (349, 1)]),
  (2162249, 3, [(2, 3), (11, 1), (24571, 1)]),
  (2216917, 2, [(2, 2), (3, 3), (13, 1), (1579, 1)]),
  (2306867, 2, [(2, 1), (17, 1), (19, 1), (3571, 1)]),
  (2378447, 5, [(2, 1), (7, 1), (169889, 1)]),
  (2450713, 5, [(2, 3), (3, 1), (11, 1), (9283, 1)]),
  (2658701, 2, [(2, 2), (5, 2), (11, 1), (2417, 1)]),
  (2686913, 3, [(2, 6), (41983, 1)]),
  (2707657, 5, [(2, 3), (3, 1), (7, 1), (71, 1), (227, 1)]),
  (2857199, 7, [(2, 1), (23, 1), (179, 1), (347, 1)]),
  (2937971, 2, [(2, 1), (5, 1), (7, 1), (19, 1), (47, 2)]),
  (2958913, 7, [(2, 6), (3, 2), (11, 1), (467, 1)]),
  (3143117, 2, [(2, 2), (785779, 1)]),
  (3163051, 10, [(2, 1), (3, 4), (5, 2), (11, 1), (71, 1)]),
  (3440807, 5, [(2, 1), (139, 1), (12377, 1)]),
  (3459373, 5, [(2, 2), (3, 1), (7, 1), (41183, 1)]),
  (3491363, 2, [(2, 1), (7, 1), (249383, 1)]),
  (3535243, 2, [(2, 1), (3, 1), (589207, 1)]),
  (3719657, 3, [(2, 3), (29, 1), (16033, 1)]),
  (3850073, 3, [(2, 3), (37, 1), (13007, 1)]),
  (3878753, 3, [(2, 5), (53, 1), (2287, 1)]),
  (4052333, 2, [(2, 2), (607, 1), (1669, 1)]),
  (4087969, 11, [(2, 5), (3, 1), (97, 1), (439, 1)]),
  (4138877, 2, [(2, 2), (7, 1), (53, 1), (2789, 1)]),
  (4279969, 13, [(2, 5), (3, 2), (7, 1), (11, 1), (193, 1)]),
  (4366289, 3, [(2, 4), (31, 1), (8803, 1)]),
  (4460191, 12, [(2, 1), (3, 1), (5, 1), (7, 1), (67, 1), (317, 1)]),
  (4615703, 7, [(2, 1), (7, 2), (13, 1), (3623, 1)]),
  (5165659, 2, [(2, 1), (3, 2), (286981, 1)]),
  (5277901, 6, [(2, 2), (3, 1), (5, 2), (73, 1), (241, 1)]),
  (5359379, 2, [(2, 1), (1181, 1), (2269, 1)]),
  (5725627, 2, [(2, 1), (3, 1), (691, 1), (1381, 1)]),
  (5798803, 3, [(2, 1), (3, 1), (17, 1), (139, 1), (409, 1)]),
  (5852887, 3, [(2, 1), (3, 1), (13, 1), (75037, 1)]),
  (6073057, 10, [(2, 5), (3, 5), (11, 1), (71, 1)]),
  (6237701, 2, [(2, 2), (5, 2), (7, 2), (19, 1), (67, 1)]),
  (6499681, 14, [(2, 5), (3, 1), (5, 1), (11, 1), (1231, 1)]),
  (6529121, 3, [(2, 5), (5, 1), (13, 1), (43, 1), (73, 1)]),
  (6889081, 29, [(2, 3), (3, 1), (5, 1), (11, 1), (17, 1), (307, 1)])
]

private def certificatePrefix10 : List PrattRow := certificatePrefix9 ++ certificateBlock10

private def certificateBlock11 : List PrattRow := [
  (7087043, 2, [(2, 1), (1487, 1), (2383, 1)]),
  (7227667, 2, [(2, 1), (3, 2), (401537, 1)]),
  (7369849, 13, [(2, 3), (3, 2), (102359, 1)]),
  (8005757, 2, [(2, 2), (11, 1), (53, 1), (3433, 1)]),
  (8104667, 2, [(2, 1), (4052333, 1)]),
  (8324801, 3, [(2, 6), (5, 2), (11, 2), (43, 1)]),
  (8582641, 23, [(2, 4), (3, 1), (5, 1), (11, 1), (3251, 1)]),
  (9238069, 2, [(2, 2), (3, 2), (7, 2), (5237, 1)]),
  (9491857, 13, [(2, 4), (3, 1), (11, 1), (17977, 1)]),
  (9891473, 3, [(2, 4), (23, 1), (26879, 1)]),
  (9938051, 2, [(2, 1), (5, 2), (198761, 1)]),
  (10235131, 2, [(2, 1), (3, 1), (5, 1), (341171, 1)]),
  (10332769, 7, [(2, 5), (3, 1), (37, 1), (2909, 1)]),
  (10619863, 3, [(2, 1), (3, 1), (11, 1), (160907, 1)]),
  (10654799, 7, [(2, 1), (7, 1), (11, 1), (43, 1), (1609, 1)]),
  (10812341, 2, [(2, 2), (5, 1), (7, 2), (11, 1), (17, 1), (59, 1)]),
  (10988701, 2, [(2, 2), (3, 1), (5, 2), (36629, 1)]),
  (13178933, 2, [(2, 2), (13, 1), (19, 1), (13339, 1)]),
  (14029447, 3, [(2, 1), (3, 1), (29, 1), (80629, 1)]),
  (14179001, 3, [(2, 3), (5, 3), (11, 1), (1289, 1)]),
  (14266561, 19, [(2, 6), (3, 1), (5, 1), (7, 1), (11, 1), (193, 1)]),
  (14280811, 10, [(2, 1), (3, 1), (5, 1), (476027, 1)]),
  (18526411, 10, [(2, 1), (3, 2), (5, 1), (7, 2), (4201, 1)]),
  (18535961, 3, [(2, 3), (5, 1), (463399, 1)]),
  (19080673, 7, [(2, 5), (3, 1), (13, 1), (15289, 1)]),
  (19605697, 5, [(2, 6), (3, 1), (11, 1), (9283, 1)]),
  (19782947, 2, [(2, 1), (9891473, 1)]),
  (20120999, 13, [(2, 1), (23, 1), (437413, 1)]),
  (22539523, 3, [(2, 1), (3, 1), (53, 1), (70879, 1)]),
  (23390063, 5, [(2, 1), (17, 1), (199, 1), (3457, 1)]),
  (24150697, 10, [(2, 3), (3, 1), (1006279, 1)]),
  (24527809, 7, [(2, 6), (3, 2), (97, 1), (439, 1)]),
  (30066703, 3, [(2, 1), (3, 1), (19, 1), (97, 1), (2719, 1)]),
  (30207481, 7, [(2, 3), (3, 1), (5, 1), (139, 1), (1811, 1)]),
  (31708423, 6, [(2, 1), (3, 4), (195731, 1)]),
  (32308079, 11, [(2, 1), (11, 1), (271, 1), (5419, 1)]),
  (33834859, 2, [(2, 1), (3, 1), (19, 1), (296797, 1)]),
  (34458101, 2, [(2, 2), (5, 2), (37, 1), (67, 1), (139, 1)]),
  (39132151, 11, [(2, 1), (3, 1), (5, 2), (43, 1), (6067, 1)]),
  (41780099, 2, [(2, 1), (23, 1), (79, 1), (11497, 1)]),
  (42229969, 7, [(2, 4), (3, 1), (11, 3), (661, 1)]),
  (47127361, 11, [(2, 6), (3, 1), (5, 1), (7, 1), (7013, 1)]),
  (50169799, 6, [(2, 1), (3, 2), (7, 1), (439, 1), (907, 1)]),
  (52321891, 10, [(2, 1), (3, 1), (5, 1), (1744063, 1)]),
  (52802941, 6, [(2, 2), (3, 1), (5, 1), (23, 1), (83, 1), (461, 1)]),
  (55396321, 11, [(2, 5), (3, 1), (5, 1), (7, 1), (16487, 1)]),
  (55679497, 7, [(2, 3), (3, 1), (43, 1), (163, 1), (331, 1)]),
  (56118901, 2, [(2, 2), (3, 1), (5, 2), (283, 1), (661, 1)]),
  (59437409, 3, [(2, 5), (229, 1), (8111, 1)]),
  (59978543, 5, [(2, 1), (13, 1), (2306867, 1)]),
  (75274951, 6, [(2, 1), (3, 1), (5, 2), (113, 1), (4441, 1)]),
  (77525911, 14, [(2, 1), (3, 4), (5, 1), (7, 1), (11, 2), (113, 1)]),
  (78630193, 5, [(2, 4), (3, 2), (23, 1), (23741, 1)]),
  (83301859, 3, [(2, 1), (3, 5), (171403, 1)]),
  (83515423, 3, [(2, 1), (3, 1), (827, 1), (16831, 1)]),
  (83516297, 5, [(2, 3), (137, 1), (181, 1), (421, 1)]),
  (85888013, 2, [(2, 2), (7, 1), (17, 1), (180437, 1)]),
  (87463331, 2, [(2, 1), (5, 1), (1951, 1), (4483, 1)]),
  (94778857, 7, [(2, 3), (3, 3), (227, 1), (1933, 1)]),
  (97419169, 17, [(2, 5), (3, 2), (7, 1), (11, 1), (23, 1), (191, 1)]),
  (99542323, 2, [(2, 1), (3, 2), (11, 1), (59, 1), (8521, 1)]),
  (107610803, 2, [(2, 1), (13, 1), (4138877, 1)]),
  (111469093, 11, [(2, 2), (3, 1), (7, 1), (1327013, 1)]),
  (127438357, 5, [(2, 2), (3, 1), (10619863, 1)])
]

private def certificatePrefix11 : List PrattRow := certificatePrefix10 ++ certificateBlock11

private def certificateBlock12 : List PrattRow := [
  (133230931, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (131, 1), (167, 1)]),
  (145585969, 19, [(2, 4), (3, 1), (11, 1), (103, 1), (2677, 1)]),
  (148254791, 11, [(2, 1), (5, 1), (17, 1), (563, 1), (1549, 1)]),
  (150623413, 2, [(2, 2), (3, 1), (19, 1), (23, 1), (28723, 1)]),
  (153789641, 3, [(2, 3), (5, 1), (47, 1), (179, 1), (457, 1)]),
  (158683747, 2, [(2, 1), (3, 1), (13, 1), (17, 1), (119671, 1)]),
  (162996121, 23, [(2, 3), (3, 2), (5, 1), (7, 1), (71, 1), (911, 1)]),
  (167196481, 19, [(2, 6), (3, 1), (5, 1), (11, 1), (71, 1), (223, 1)]),
  (168583361, 3, [(2, 6), (5, 1), (11, 1), (47, 1), (1019, 1)]),
  (171776027, 2, [(2, 1), (85888013, 1)]),
  (175433287, 3, [(2, 1), (3, 1), (7, 1), (53, 2), (1487, 1)]),
  (181004143, 3, [(2, 1), (3, 1), (11, 2), (249317, 1)]),
  (187194199, 15, [(2, 1), (3, 1), (53, 1), (71, 1), (8291, 1)]),
  (190250539, 2, [(2, 1), (3, 1), (31708423, 1)]),
  (195073253, 2, [(2, 2), (11, 1), (1889, 1), (2347, 1)]),
  (205577773, 2, [(2, 2), (3, 1), (23, 1), (37, 1), (41, 1), (491, 1)]),
  (212844157, 5, [(2, 2), (3, 1), (7, 1), (19, 2), (7019, 1)]),
  (227311393, 5, [(2, 5), (3, 1), (7, 2), (11, 1), (23, 1), (191, 1)]),
  (247951633, 5, [(2, 4), (3, 1), (5165659, 1)]),
  (280061629, 10, [(2, 2), (3, 1), (7, 1), (11, 1), (303097, 1)]),
  (336659363, 2, [(2, 1), (13, 1), (109, 1), (211, 1), (563, 1)]),
  (349038091, 3, [(2, 1), (3, 2), (5, 1), (251, 1), (15451, 1)]),
  (354210209, 3, [(2, 5), (11, 1), (1006279, 1)]),
  (356093047, 3, [(2, 1), (3, 2), (19782947, 1)]),
  (385050089, 3, [(2, 3), (53, 1), (908137, 1)]),
  (408939521, 3, [(2, 10), (5, 1), (11, 1), (53, 1), (137, 1)]),
  (428962253, 2, [(2, 2), (31, 1), (3459373, 1)]),
  (466652077, 5, [(2, 2), (3, 1), (11, 1), (3535243, 1)]),
  (482530759, 3, [(2, 1), (3, 1), (2423, 1), (33191, 1)]),
  (504121157, 2, [(2, 2), (7, 1), (11, 1), (1636757, 1)]),
  (556018321, 7, [(2, 4), (3, 1), (5, 1), (11, 1), (13, 1), (17, 1), (953, 1)]),
  (576915571, 2, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (17, 1), (59, 1), (83, 1)]),
  (620272573, 2, [(2, 2), (3, 1), (127, 1), (367, 1), (1109, 1)]),
  (679610077, 7, [(2, 2), (3, 1), (2473, 1), (22901, 1)]),
  (680592001, 31, [(2, 7), (3, 1), (5, 3), (11, 1), (1289, 1)]),
  (691072399, 3, [(2, 1), (3, 4), (23, 1), (31, 2), (193, 1)]),
  (748776797, 2, [(2, 2), (187194199, 1)]),
  (761002157, 2, [(2, 2), (190250539, 1)]),
  (764280217, 5, [(2, 3), (3, 2), (7, 1), (73, 1), (20773, 1)]),
  (787073563, 3, [(2, 1), (3, 2), (11, 1), (47, 1), (83, 1), (1019, 1)]),
  (799385581, 2, [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (131, 1), (167, 1)]),
  (826708081, 7, [(2, 4), (3, 1), (5, 1), (11, 1), (313147, 1)]),
  (851335711, 3, [(2, 1), (3, 1), (5, 1), (607, 1), (46751, 1)]),
  (851376629, 2, [(2, 2), (212844157, 1)]),
  (862298779, 2, [(2, 1), (3, 1), (11, 1), (173, 1), (75521, 1)]),
  (903740479, 13, [(2, 1), (3, 1), (150623413, 1)]),
  (943112189, 2, [(2, 2), (149, 1), (157, 1), (10079, 1)]),
  (958314943, 3, [(2, 1), (3, 3), (13, 1), (43, 1), (53, 1), (599, 1)]),
  (1174430287, 5, [(2, 1), (3, 3), (53, 1), (410353, 1)]),
  (1199570861, 2, [(2, 2), (5, 1), (59978543, 1)]),
  (1226818561, 13, [(2, 10), (3, 1), (5, 1), (11, 1), (53, 1), (137, 1)]),
  (1242739081, 23, [(2, 3), (3, 2), (5, 1), (11, 1), (19, 1), (83, 1), (199, 1)]),
  (1303454653, 2, [(2, 2), (3, 1), (53, 2), (38669, 1)]),
  (1370552671, 3, [(2, 1), (3, 3), (5, 1), (67, 1), (239, 1), (317, 1)]),
  (1389955597, 5, [(2, 2), (3, 1), (23, 1), (41, 1), (113, 1), (1087, 1)]),
  (1516461697, 10, [(2, 7), (3, 3), (227, 1), (1933, 1)]),
  (1742312449, 7, [(2, 10), (3, 2), (97, 1), (1949, 1)]),
  (1793158753, 15, [(2, 5), (3, 1), (7, 1), (11, 1), (23, 1), (53, 1), (199, 1)]),
  (1795146053, 2, [(2, 2), (7, 1), (29, 1), (373, 1), (5927, 1)]),
  (1855103149, 2, [(2, 2), (3, 4), (5725627, 1)]),
  (1955953453, 2, [(2, 2), (3, 1), (162996121, 1)]),
  (1968600481, 34, [(2, 5), (3, 1), (5, 1), (7, 3), (11, 1), (1087, 1)]),
  (2001234211, 3, [(2, 1), (3, 1), (5, 1), (6361, 1), (10487, 1)]),
  (2160534839, 7, [(2, 1), (7, 1), (11, 1), (14029447, 1)])
]

private def certificatePrefix12 : List PrattRow := certificatePrefix11 ++ certificateBlock12

private def certificateBlock13 : List PrattRow := [
  (2205405451, 2, [(2, 1), (3, 2), (5, 2), (83, 1), (137, 1), (431, 1)]),
  (2241967081, 11, [(2, 3), (3, 1), (5, 1), (499, 1), (37441, 1)]),
  (2485257553, 5, [(2, 4), (3, 4), (73, 1), (109, 1), (241, 1)]),
  (2504230711, 3, [(2, 1), (3, 1), (5, 1), (6701, 1), (12457, 1)]),
  (2516153293, 5, [(2, 2), (3, 2), (619, 1), (112913, 1)]),
  (2548191361, 23, [(2, 7), (3, 1), (5, 1), (11, 1), (13, 1), (9281, 1)]),
  (2573773513, 10, [(2, 3), (3, 1), (31, 1), (3459373, 1)]),
  (2895184549, 2, [(2, 2), (3, 2), (2423, 1), (33191, 1)]),
  (3240953273, 3, [(2, 3), (19, 1), (193, 1), (110477, 1)]),
  (3251677441, 7, [(2, 8), (3, 1), (5, 1), (11, 1), (23, 1), (3347, 1)]),
  (3626690351, 7, [(2, 1), (5, 2), (3371, 1), (21517, 1)]),
  (3657616381, 2, [(2, 2), (3, 2), (5, 1), (11, 1), (1847281, 1)]),
  (3971230829, 2, [(2, 2), (97, 1), (10235131, 1)]),
  (4205547809, 3, [(2, 5), (7, 1), (11, 1), (1706797, 1)]),
  (4391098867, 2, [(2, 1), (3, 2), (7, 1), (11, 1), (23, 2), (53, 1), (113, 1)]),
  (4611316033, 5, [(2, 6), (3, 2), (8005757, 1)]),
  (4633486001, 3, [(2, 4), (5, 3), (11, 1), (13, 1), (17, 1), (953, 1)]),
  (4671684161, 6, [(2, 6), (5, 1), (11, 2), (13, 1), (9281, 1)]),
  (4696416353, 3, [(2, 5), (19, 1), (61, 1), (139, 1), (911, 1)]),
  (4759966531, 2, [(2, 1), (3, 2), (5, 1), (11, 1), (89, 2), (607, 1)]),
  (4835271871, 6, [(2, 1), (3, 2), (5, 1), (11, 1), (13, 1), (157, 1), (2393, 1)]),
  (5173792669, 2, [(2, 2), (3, 2), (11, 1), (173, 1), (75521, 1)]),
  (5309454833, 3, [(2, 4), (11, 3), (249317, 1)]),
  (5310191431, 3, [(2, 1), (3, 2), (5, 1), (83, 1), (641, 1), (1109, 1)]),
  (5349366811, 3, [(2, 1), (3, 2), (5, 1), (59437409, 1)]),
  (5634880751, 11, [(2, 1), (5, 3), (22539523, 1)]),
  (5649217993, 5, [(2, 3), (3, 4), (11, 2), (109, 1), (661, 1)]),
  (5712303991, 6, [(2, 1), (3, 1), (5, 1), (193, 1), (986581, 1)]),
  (6620830889, 3, [(2, 3), (7, 1), (10559, 1), (11197, 1)]),
  (7133449489, 14, [(2, 4), (3, 1), (11, 2), (157, 1), (7823, 1)]),
  (7346629513, 5, [(2, 3), (3, 2), (1319, 1), (77359, 1)]),
  (7423338149, 2, [(2, 2), (41, 1), (61, 1), (742037, 1)]),
  (7468310081, 6, [(2, 6), (5, 1), (7, 1), (11, 1), (303097, 1)]),
  (7510104097, 5, [(2, 5), (3, 1), (11, 2), (103, 1), (6277, 1)]),
  (9506284657, 23, [(2, 4), (3, 1), (11, 2), (1636757, 1)]),
  (9876472591, 3, [(2, 1), (3, 1), (5, 1), (31, 1), (10619863, 1)]),
  (11037852211, 3, [(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (19, 1), (37, 1), (971, 1)]),
  (11097645017, 3, [(2, 3), (17, 1), (1367, 1), (59693, 1)]),
  (11677251631, 6, [(2, 1), (3, 1), (5, 1), (11, 1), (113, 1), (313147, 1)]),
  (11710421419, 2, [(2, 1), (3, 1), (97, 1), (20120999, 1)]),
  (12879244501, 2, [(2, 2), (3, 1), (5, 3), (31, 1), (173, 1), (1601, 1)]),
  (13747925473, 5, [(2, 5), (3, 1), (9013, 1), (15889, 1)]),
  (15052244791, 11, [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1), (67, 1), (35831, 1)]),
  (15071086399, 3, [(2, 1), (3, 1), (17, 1), (23, 1), (113, 1), (139, 1), (409, 1)]),
  (17051643001, 17, [(2, 3), (3, 2), (5, 3), (7, 1), (31, 1), (8731, 1)]),
  (18090843937, 5, [(2, 5), (3, 1), (11, 1), (23, 1), (37, 1), (41, 1), (491, 1)]),
  (19543101139, 7, [(2, 1), (3, 2), (11, 1), (103, 1), (163, 1), (5879, 1)]),
  (20689883101, 6, [(2, 2), (3, 2), (5, 2), (83, 1), (173, 1), (1601, 1)]),
  (21115336153, 5, [(2, 3), (3, 1), (89, 1), (379, 1), (26083, 1)]),
  (21308060369, 3, [(2, 4), (7, 1), (190250539, 1)]),
  (23867861249, 3, [(2, 8), (7, 1), (11, 1), (31, 1), (139, 1), (281, 1)]),
  (24584683663, 5, [(2, 1), (3, 2), (7, 2), (11, 1), (733, 1), (3457, 1)]),
  (26039899201, 23, [(2, 6), (3, 1), (5, 2), (7, 1), (774997, 1)]),
  (26404713721, 17, [(2, 3), (3, 4), (5, 1), (7, 1), (11, 1), (109, 1), (971, 1)]),
  (26571111569, 3, [(2, 4), (71, 1), (23390063, 1)]),
  (28441673861, 2, [(2, 2), (5, 1), (14327, 1), (99259, 1)]),
  (30388671979, 3, [(2, 1), (3, 1), (7, 1), (24151, 1), (29959, 1)]),
  (30389487871, 3, [(2, 1), (3, 1), (5, 1), (7, 3), (19, 1), (37, 1), (4201, 1)]),
  (33075784213, 2, [(2, 2), (3, 1), (19, 1), (43, 1), (101, 1), (33403, 1)]),
  (34001359523, 2, [(2, 1), (13, 1), (19, 1), (83, 1), (137, 1), (6053, 1)]),
  (36165535891, 2, [(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (3535243, 1)]),
  (37027355201, 3, [(2, 6), (5, 2), (11, 3), (17387, 1)]),
  (40245080651, 2, [(2, 1), (5, 2), (643, 1), (1251791, 1)]),
  (41020541371, 3, [(2, 1), (3, 3), (5, 1), (31, 1), (83, 1), (137, 1), (431, 1)])
]

private def certificatePrefix13 : List PrattRow := certificatePrefix12 ++ certificateBlock13

private def certificateBlock14 : List PrattRow := [
  (43301373457, 5, [(2, 4), (3, 1), (11, 1), (59, 1), (1390003, 1)]),
  (43515769783, 5, [(2, 1), (3, 1), (37, 1), (2027, 1), (96703, 1)]),
  (45079046009, 3, [(2, 3), (5634880751, 1)]),
  (45081308891, 2, [(2, 1), (5, 1), (5807, 1), (776327, 1)]),
  (46302722621, 2, [(2, 2), (5, 1), (7, 1), (11, 1), (30066703, 1)]),
  (48807695773, 6, [(2, 2), (3, 3), (11, 1), (103, 1), (149, 1), (2677, 1)]),
  (55800787771, 2, [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (379, 1), (17977, 1)]),
  (59624493871, 6, [(2, 1), (3, 1), (5, 1), (29, 1), (31, 1), (373, 1), (5927, 1)]),
  (60356673281, 3, [(2, 8), (5, 1), (37, 1), (1274423, 1)]),
  (64455997427, 2, [(2, 1), (103969, 1), (309977, 1)]),
  (67456440511, 11, [(2, 1), (3, 1), (5, 1), (31, 1), (3371, 1), (21517, 1)]),
  (74693911951, 12, [(2, 1), (3, 2), (5, 2), (7, 2), (83, 1), (40813, 1)]),
  (76269464611, 2, [(2, 1), (3, 1), (5, 1), (31, 1), (59, 1), (1390003, 1)]),
  (78207279181, 2, [(2, 2), (3, 1), (5, 1), (1303454653, 1)]),
  (80470481477, 2, [(2, 2), (7, 2), (11, 1), (4517, 1), (8263, 1)]),
  (80630964769, 17, [(2, 5), (3, 1), (37, 1), (157, 1), (191, 1), (757, 1)]),
  (86799664001, 3, [(2, 7), (5, 3), (7, 1), (774997, 1)]),
  (95382538241, 3, [(2, 11), (5, 1), (11, 2), (23, 1), (3347, 1)]),
  (97788488341, 7, [(2, 2), (3, 1), (5, 1), (17, 1), (89, 1), (1077203, 1)]),
  (102157867297, 10, [(2, 5), (3, 2), (61, 1), (67, 1), (229, 1), (379, 1)]),
  (107438159467, 2, [(2, 1), (3, 2), (11, 1), (443, 1), (1224869, 1)]),
  (140667180161, 3, [(2, 7), (5, 1), (13, 1), (37, 1), (456949, 1)]),
  (147508101973, 2, [(2, 2), (3, 3), (7, 2), (11, 1), (733, 1), (3457, 1)]),
  (150864861461, 2, [(2, 2), (5, 1), (53, 1), (193, 1), (349, 1), (2113, 1)]),
  (158156367601, 19, [(2, 4), (3, 1), (5, 2), (7, 1), (11, 1), (59, 1), (67, 1), (433, 1)]),
  (158752191841, 7, [(2, 5), (3, 1), (5, 1), (11, 1), (30066703, 1)]),
  (160935120721, 26, [(2, 4), (3, 2), (5, 1), (11, 2), (1847281, 1)]),
  (185853665761, 17, [(2, 5), (3, 1), (5, 1), (7, 1), (2473, 1), (22367, 1)]),
  (195693214751, 17, [(2, 1), (5, 3), (11, 1), (67, 1), (1062107, 1)]),
  (200048270497, 5, [(2, 5), (3, 1), (29, 1), (31, 1), (991, 1), (2339, 1)]),
  (210463857031, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (761, 1), (1316963, 1)]),
  (214876318933, 2, [(2, 2), (3, 2), (11, 1), (443, 1), (1224869, 1)]),
  (218855319311, 13, [(2, 1), (5, 1), (31, 1), (37, 1), (19080673, 1)]),
  (221283519841, 7, [(2, 5), (3, 3), (5, 1), (127, 1), (403331, 1)]),
  (228173139461, 3, [(2, 2), (5, 1), (7, 1), (17, 1), (89, 1), (1077203, 1)]),
  (228204732751, 3, [(2, 1), (3, 1), (5, 3), (4801, 1), (63377, 1)]),
  (245119411879, 11, [(2, 1), (3, 1), (11, 1), (17, 1), (197, 1), (1108967, 1)]),
  (249824803927, 3, [(2, 1), (3, 1), (293, 1), (6427, 1), (22111, 1)]),
  (281050114057, 5, [(2, 3), (3, 1), (11710421419, 1)]),
  (284710522249, 7, [(2, 3), (3, 2), (43, 1), (59, 1), (83, 1), (89, 1), (211, 1)]),
  (298117730527, 3, [(2, 1), (3, 1), (7, 1), (11, 1), (751, 1), (859223, 1)]),
  (298226975201, 3, [(2, 5), (5, 2), (7, 3), (11, 1), (29, 1), (3407, 1)]),
  (298906296109, 2, [(2, 2), (3, 1), (7, 2), (53, 1), (73, 1), (83, 1), (1583, 1)]),
  (304262692963, 2, [(2, 1), (3, 1), (37, 1), (1370552671, 1)]),
  (324605522561, 3, [(2, 7), (5, 1), (11, 1), (47, 1), (981037, 1)]),
  (330204631189, 2, [(2, 2), (3, 1), (53197, 1), (517267, 1)]),
  (331083252449, 3, [(2, 5), (13, 1), (359, 1), (2216917, 1)]),
  (340154387107, 3, [(2, 1), (3, 1), (41, 1), (43, 1), (137, 1), (234721, 1)]),
  (373364582197, 2, [(2, 2), (3, 1), (19, 1), (521, 1), (3143117, 1)]),
  (376294776973, 5, [(2, 2), (3, 1), (43717, 1), (717293, 1)]),
  (417703545601, 7, [(2, 8), (3, 1), (5, 2), (11, 1), (17, 1), (317, 1), (367, 1)]),
  (482940967813, 2, [(2, 2), (3, 1), (40245080651, 1)]),
  (490238823757, 2, [(2, 2), (3, 1), (11, 1), (17, 1), (197, 1), (1108967, 1)]),
  (570914484227, 2, [(2, 1), (5153, 1), (55396321, 1)]),
  (688840115921, 6, [(2, 4), (5, 1), (11, 2), (67, 1), (1062107, 1)]),
  (722353248937, 10, [(2, 3), (3, 2), (11, 1), (83, 1), (10988701, 1)]),
  (724653719791, 14, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (37, 1), (652189, 1)]),
  (770477472773, 2, [(2, 2), (7, 1), (53197, 1), (517267, 1)]),
  (779483427823, 3, [(2, 1), (3, 3), (11, 1), (127, 1), (10332769, 1)]),
  (816748237121, 6, [(2, 6), (5, 1), (79, 1), (32308079, 1)]),
  (856793975581, 17, [(2, 2), (3, 2), (5, 1), (4759966531, 1)]),
  (945351510401, 6, [(2, 7), (5, 2), (11, 2), (157, 1), (15551, 1)]),
  (1015775385283, 2, [(2, 1), (3, 3), (7, 1), (67, 1), (83, 1), (483229, 1)]),
  (1065373921537, 10, [(2, 8), (3, 1), (17, 1), (1367, 1), (59693, 1)])
]

private def certificatePrefix14 : List PrattRow := certificatePrefix13 ++ certificateBlock14

private def certificateBlock15 : List PrattRow := [
  (1069553492671, 6, [(2, 1), (3, 1), (5, 1), (13, 1), (31, 1), (439, 1), (201517, 1)]),
  (1143403211311, 6, [(2, 1), (3, 1), (5, 1), (17, 1), (2241967081, 1)]),
  (1171432692373, 2, [(2, 2), (3, 1), (3469, 1), (4943, 1), (5693, 1)]),
  (1245442900451, 2, [(2, 1), (5, 2), (7, 2), (53, 1), (73, 1), (83, 1), (1583, 1)]),
  (1398341745571, 44, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (131, 1), (149, 1), (31013, 1)]),
  (1422363693511, 6, [(2, 1), (3, 2), (5, 1), (83, 1), (193, 1), (986581, 1)]),
  (1648611702781, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (47, 1), (83516297, 1)]),
  (1690239362659, 2, [(2, 1), (3, 1), (7, 1), (11, 1), (67, 1), (113, 1), (483229, 1)]),
  (1776228922513, 5, [(2, 4), (3, 2), (11, 2), (83, 1), (157, 1), (7823, 1)]),
  (1982972997679, 3, [(2, 1), (3, 1), (103, 1), (2351, 1), (1364821, 1)]),
  (2040642521537, 3, [(2, 6), (563, 1), (2473, 1), (22901, 1)]),
  (2118665884481, 19, [(2, 6), (5, 1), (6620830889, 1)]),
  (2173961159371, 2, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (37, 1), (652189, 1)]),
  (2463913008937, 10, [(2, 3), (3, 3), (109, 1), (283, 1), (369793, 1)]),
  (2513222523101, 2, [(2, 2), (5, 2), (1907, 1), (13178933, 1)]),
  (2874228866081, 3, [(2, 5), (5, 1), (11, 1), (13, 1), (17, 1), (2273, 1), (3251, 1)]),
  (2897645806879, 3, [(2, 1), (3, 1), (482940967813, 1)]),
  (3068829878531, 2, [(2, 1), (5, 1), (13, 1), (43, 1), (257, 1), (2136131, 1)]),
  (3297223405561, 11, [(2, 3), (3, 1), (5, 1), (7, 1), (47, 1), (83516297, 1)]),
  (3345365983699, 2, [(2, 1), (3, 2), (185853665761, 1)]),
  (3554626099201, 13, [(2, 11), (3, 1), (5, 2), (11, 3), (17387, 1)]),
  (4255894601729, 6, [(2, 17), (7, 2), (11, 1), (107, 1), (563, 1)]),
  (4684651977377, 3, [(2, 5), (7, 1), (56503, 1), (370133, 1)]),
  (4732045483691, 2, [(2, 1), (5, 1), (7, 2), (521, 1), (18535961, 1)]),
  (4769883688417, 10, [(2, 5), (3, 1), (7, 1), (11, 1), (751, 1), (859223, 1)]),
  (4919261449939, 2, [(2, 1), (3, 1), (11, 1), (23, 1), (27967, 1), (115873, 1)]),
  (5161680425947, 2, [(2, 1), (3, 1), (11, 1), (78207279181, 1)]),
  (6383345481313, 7, [(2, 5), (3, 1), (19, 1), (8087, 1), (432749, 1)]),
  (6752024647729, 17, [(2, 4), (3, 1), (140667180161, 1)]),
  (6776471863969, 7, [(2, 5), (3, 1), (61, 1), (67, 1), (199, 1), (229, 1), (379, 1)]),
  (6823458278657, 3, [(2, 8), (23, 1), (31, 1), (131, 1), (139, 1), (2053, 1)]),
  (7082759669789, 2, [(2, 2), (11, 1), (2477, 1), (7607, 1), (8543, 1)]),
  (9314490962401, 23, [(2, 5), (3, 1), (5, 2), (13, 1), (31, 2), (41, 1), (7577, 1)]),
  (9545073712753, 7, [(2, 4), (3, 1), (137, 1), (1997, 1), (726841, 1)]),
  (10186312216417, 5, [(2, 5), (3, 1), (7, 2), (1117, 1), (1938637, 1)]),
  (10963707205259, 2, [(2, 1), (43, 1), (67, 1), (5153, 1), (369253, 1)]),
  (11383590959137, 7, [(2, 5), (3, 3), (11, 1), (109, 1), (10988701, 1)]),
  (11921717522441, 3, [(2, 3), (5, 1), (11, 1), (17, 1), (139, 1), (3251, 1), (3527, 1)]),
  (12725261337097, 15, [(2, 3), (3, 4), (7, 1), (11, 1), (59, 1), (67, 1), (149, 1), (433, 1)]),
  (14011266665551, 6, [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (31, 1), (39132151, 1)]),
  (14057192308477, 2, [(2, 2), (3, 1), (1171432692373, 1)]),
  (14567568057901, 2, [(2, 2), (3, 3), (5, 2), (11, 1), (13, 1), (71, 1), (223, 1), (2383, 1)]),
  (14594722528289, 3, [(2, 5), (7, 1), (37, 1), (1327, 1), (1327013, 1)]),
  (15064269628321, 29, [(2, 5), (3, 3), (5, 1), (11, 1), (14867, 1), (21323, 1)]),
  (15285151248481, 17, [(2, 5), (3, 2), (5, 1), (53, 1), (643, 1), (311473, 1)]),
  (16253289918689, 3, [(2, 5), (79, 1), (199, 1), (32308079, 1)]),
  (18263720966833, 7, [(2, 4), (3, 2), (11, 1), (113, 1), (1319, 1), (77359, 1)]),
  (18796365555017, 3, [(2, 3), (7, 1), (997, 1), (336659363, 1)]),
  (19178806946209, 23, [(2, 5), (3, 1), (7, 3), (13, 1), (59, 1), (643, 1), (1181, 1)]),
  (19957480329793, 5, [(2, 6), (3, 1), (19, 1), (73, 1), (503, 1), (148991, 1)]),
  (23434318002881, 3, [(2, 6), (5, 1), (463, 1), (1777, 1), (89009, 1)]),
  (23837994176329, 23, [(2, 3), (3, 2), (331083252449, 1)]),
  (23847322276357, 5, [(2, 2), (3, 1), (23, 1), (503, 1), (171776027, 1)]),
  (23887029993481, 22, [(2, 3), (3, 2), (5, 1), (19, 1), (113, 1), (4441, 1), (6959, 1)]),
  (24042136811041, 7, [(2, 5), (3, 4), (5, 1), (1855103149, 1)]),
  (25132623283681, 17, [(2, 5), (3, 1), (5, 1), (11, 1), (4759966531, 1)]),
  (28392272902141, 6, [(2, 2), (3, 1), (5, 1), (7, 2), (521, 1), (18535961, 1)]),
  (28853727020821, 2, [(2, 2), (3, 2), (5, 1), (13, 1), (71, 1), (271, 1), (640853, 1)]),
  (30464128238959, 3, [(2, 1), (3, 2), (83, 1), (7589, 1), (2686913, 1)]),
  (32575515563009, 3, [(2, 10), (11, 1), (17, 1), (139, 1), (347, 1), (3527, 1)]),
  (33540529904971, 2, [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1), (5349366811, 1)]),
  (34204536467201, 6, [(2, 8), (5, 2), (11, 1), (157, 1), (199, 1), (15551, 1)]),
  (34893953622793, 5, [(2, 3), (3, 3), (11, 1), (109, 1), (197, 1), (827, 2)]),
  (37982187561473, 3, [(2, 9), (7, 3), (11, 1), (29, 1), (199, 1), (3407, 1)])
]

private def certificatePrefix15 : List PrattRow := certificatePrefix14 ++ certificateBlock15

private def certificateBlock16 : List PrattRow := [
  (39147712322291, 6, [(2, 1), (5, 1), (11, 1), (13, 1), (313, 1), (87463331, 1)]),
  (39153568875989, 2, [(2, 2), (7, 1), (1398341745571, 1)]),
  (40718063627363, 2, [(2, 1), (11, 1), (23, 1), (80470481477, 1)]),
  (42763660789501, 2, [(2, 2), (3, 4), (5, 3), (7, 1), (61, 1), (127, 1), (19471, 1)]),
  (50033299124261, 3, [(2, 2), (5, 1), (337, 1), (7423338149, 1)]),
  (51565920677041, 19, [(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1), (67, 1), (1436111, 1)]),
  (57270442276519, 3, [(2, 1), (3, 1), (9545073712753, 1)]),
  (60839219714047, 6, [(2, 1), (3, 1), (17, 1), (335809, 1), (1776197, 1)]),
  (61610463455677, 5, [(2, 2), (3, 1), (151, 1), (34001359523, 1)]),
  (63651620582551, 7, [(2, 1), (3, 2), (5, 2), (7, 4), (11, 1), (13, 1), (379, 1), (1087, 1)]),
  (64000552113401, 3, [(2, 3), (5, 2), (7, 2), (18713, 1), (348991, 1)]),
  (65755909529857, 5, [(2, 8), (3, 2), (7, 2), (13, 1), (59, 1), (643, 1), (1181, 1)]),
  (66524934432641, 3, [(2, 7), (5, 1), (19, 1), (73, 1), (503, 1), (148991, 1)]),
  (68119128977377, 10, [(2, 5), (3, 1), (61, 1), (1453, 1), (8005757, 1)]),
  (75401229540781, 2, [(2, 2), (3, 3), (5, 1), (11, 1), (13, 1), (23, 1), (113, 1), (157, 1), (2393, 1)]),
  (77237566066081, 31, [(2, 5), (3, 3), (5, 1), (7, 1), (641, 1), (1109, 1), (3593, 1)]),
  (81221222102929, 7, [(2, 4), (3, 1), (19, 1), (23, 1), (37, 1), (283, 1), (369793, 1)]),
  (84423274195723, 3, [(2, 1), (3, 1), (7, 2), (11, 2), (23497, 1), (100999, 1)]),
  (91021814534641, 37, [(2, 4), (3, 1), (5, 1), (11, 1), (313, 1), (1543, 1), (71389, 1)]),
  (91669928706049, 26, [(2, 15), (3, 1), (7, 2), (11, 1), (19, 1), (23, 1), (37, 1), (107, 1)]),
  (91710907490887, 3, [(2, 1), (3, 1), (15285151248481, 1)]),
  (99363842818151, 7, [(2, 1), (5, 2), (23, 1), (503, 1), (171776027, 1)]),
  (99968786321713, 5, [(2, 4), (3, 1), (7, 2), (11, 1), (37, 1), (53, 1), (1277, 1), (1543, 1)]),
  (101913187878113, 3, [(2, 5), (13, 1), (1151, 1), (212844157, 1)]),
  (131907496473457, 5, [(2, 4), (3, 1), (11, 1), (249824803927, 1)]),
  (132595157530189, 2, [(2, 2), (3, 2), (79, 1), (83, 1), (691, 1), (853, 1), (953, 1)]),
  (143000174835337, 10, [(2, 3), (3, 1), (7, 1), (13, 1), (31, 1), (79, 1), (131, 1), (409, 1), (499, 1)]),
  (155880842450617, 10, [(2, 3), (3, 3), (109, 1), (6620830889, 1)]),
  (167268299184901, 2, [(2, 2), (3, 2), (5, 2), (185853665761, 1)]),
  (182303621606251, 2, [(2, 1), (3, 2), (5, 5), (3240953273, 1)]),
  (191502022007873, 3, [(2, 6), (19, 1), (89, 1), (179, 1), (379, 1), (26083, 1)]),
  (195725867407171, 2, [(2, 1), (3, 1), (5, 1), (1114697, 1), (5852887, 1)]),
  (201791567781721, 17, [(2, 3), (3, 2), (5, 1), (7, 1), (829, 1), (5399, 1), (17891, 1)]),
  (212230401458431, 3, [(2, 1), (3, 1), (5, 1), (31, 1), (228204732751, 1)]),
  (225366801495421, 2, [(2, 2), (3, 1), (5, 1), (13, 1), (173, 1), (449, 1), (3719657, 1)]),
  (227513363082391, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (757, 1), (4049, 1), (10711, 1)]),
  (229081769106077, 2, [(2, 2), (57270442276519, 1)]),
  (231885589331969, 3, [(2, 14), (11, 1), (13, 1), (2273, 1), (43543, 1)]),
  (244308381764173, 5, [(2, 2), (3, 1), (11, 1), (23, 1), (80470481477, 1)]),
  (265980865527791, 7, [(2, 1), (5, 1), (7, 1), (23, 1), (1181, 1), (2269, 1), (61651, 1)]),
  (268800153534001, 13, [(2, 4), (3, 4), (5, 3), (11, 1), (61, 1), (127, 1), (19471, 1)]),
  (287557934032081, 7, [(2, 4), (3, 3), (5, 1), (23, 1), (113, 1), (127, 1), (403331, 1)]),
  (293520023120369, 3, [(2, 4), (11, 1), (317, 1), (7283, 1), (722363, 1)]),
  (310920311032273, 5, [(2, 4), (3, 2), (59, 2), (620272573, 1)]),
  (330447085647361, 13, [(2, 9), (3, 1), (5, 1), (11, 1), (277, 1), (3467, 1), (4073, 1)]),
  (360881439093761, 3, [(2, 10), (5, 1), (13, 1), (31, 1), (41, 1), (563, 1), (7577, 1)]),
  (390101815583371, 3, [(2, 1), (3, 2), (5, 1), (11, 2), (113, 1), (14867, 1), (21323, 1)]),
  (426429065118751, 3, [(2, 1), (3, 1), (5, 5), (19, 1), (197, 1), (2083, 1), (2917, 1)]),
  (463755128767751, 7, [(2, 1), (5, 3), (487, 1), (1091, 1), (3491363, 1)]),
  (471227069235553, 10, [(2, 5), (3, 1), (7, 1), (19, 1), (23, 1), (37, 1), (4049, 1), (10711, 1)]),
  (539049650100809, 6, [(2, 3), (7, 1), (11, 1), (19, 1), (37, 1), (34513, 1), (36067, 1)]),
  (548185360262951, 11, [(2, 1), (5, 2), (10963707205259, 1)]),
  (600678273542657, 3, [(2, 9), (29, 1), (31, 1), (563, 1), (991, 1), (2339, 1)]),
  (635293480336399, 3, [(2, 1), (3, 2), (13, 2), (83, 1), (2516153293, 1)]),
  (702675379731709, 2, [(2, 2), (3, 2), (23, 1), (113, 1), (7510104097, 1)]),
  (729673625259949, 2, [(2, 2), (3, 1), (307, 1), (347, 1), (9749, 1), (58549, 1)]),
  (789887532637369, 14, [(2, 3), (3, 3), (11, 1), (73, 1), (109, 1), (41780099, 1)]),
  (851866168818713, 3, [(2, 3), (545863, 1), (195073253, 1)]),
  (941201963128321, 7, [(2, 9), (3, 1), (5, 1), (23, 1), (37, 1), (113, 1), (1274423, 1)]),
  (961330181144257, 10, [(2, 6), (3, 2), (7, 1), (11, 1), (11171, 1), (1940293, 1)]),
  (1097778248023841, 6, [(2, 5), (5, 1), (199, 1), (313, 1), (1543, 1), (71389, 1)]),
  (1141983609177847, 3, [(2, 1), (3, 1), (23, 1), (113, 1), (463, 1), (1777, 1), (89009, 1)]),
  (1150255527272017, 5, [(2, 4), (3, 1), (11, 1), (19, 1), (23, 1), (37, 1), (197, 1), (827, 2)]),
  (1151148291592193, 3, [(2, 12), (17, 1), (43, 1), (59, 1), (89, 1), (211, 1), (347, 1)])
]

private def certificatePrefix16 : List PrattRow := certificatePrefix15 ++ certificateBlock16

private def certificateBlock17 : List PrattRow := [
  (1218009514118021, 3, [(2, 2), (5, 1), (13, 1), (4684651977377, 1)]),
  (1289512798412257, 5, [(2, 5), (3, 3), (11, 1), (109, 1), (34513, 1), (36067, 1)]),
  (1486093481448049, 14, [(2, 4), (3, 2), (11, 2), (89, 1), (958314943, 1)]),
  (1565515479291769, 7, [(2, 3), (3, 3), (19, 1), (109, 1), (8087, 1), (432749, 1)]),
  (1632418053262481, 12, [(2, 4), (5, 1), (11, 1), (487, 1), (1091, 1), (3491363, 1)]),
  (1702571792273213, 2, [(2, 2), (7, 1), (307, 1), (347, 1), (9749, 1), (58549, 1)]),
  (1803445876272041, 3, [(2, 3), (5, 1), (7, 1), (11, 1), (13, 1), (1151, 1), (39132151, 1)]),
  (1809520216632721, 7, [(2, 4), (3, 2), (5, 1), (2513222523101, 1)]),
  (1898375434521337, 11, [(2, 3), (3, 3), (109, 1), (80630964769, 1)]),
  (2025877428909379, 2, [(2, 1), (3, 3), (11, 1), (23, 1), (113, 1), (127, 1), (10332769, 1)]),
  (2195686678248313, 7, [(2, 3), (3, 1), (77899, 1), (1174430287, 1)]),
  (2229158456372123, 2, [(2, 1), (11, 1), (61, 1), (113, 1), (293, 1), (50169799, 1)]),
  (2354177183001601, 14, [(2, 10), (3, 1), (5, 2), (11, 1), (17, 1), (317, 1), (367, 1), (1409, 1)]),
  (2464819900981831, 3, [(2, 1), (3, 3), (5, 1), (7, 1), (19, 1), (37, 1), (1855103149, 1)]),
  (2509009992363841, 11, [(2, 6), (3, 1), (5, 1), (7, 1), (373364582197, 1)]),
  (2563643037847501, 6, [(2, 2), (3, 4), (5, 4), (7, 1), (277, 1), (6529121, 1)]),
  (2617551018459631, 3, [(2, 1), (3, 2), (5, 1), (11, 1), (31, 1), (89, 1), (958314943, 1)]),
  (2897783009486081, 3, [(2, 8), (5, 1), (37, 1), (47, 1), (1327, 1), (981037, 1)]),
  (2991497414022709, 6, [(2, 2), (3, 1), (887, 1), (281050114057, 1)]),
  (3066853506831073, 5, [(2, 5), (3, 2), (7, 1), (37, 1), (97, 1), (2887, 1), (146819, 1)]),
  (3274587938674343, 5, [(2, 1), (167, 1), (1777, 1), (1931, 1), (2857199, 1)]),
  (3390847361876251, 7, [(2, 1), (3, 3), (5, 4), (31, 1), (3240953273, 1)]),
  (3460036049683009, 14, [(2, 6), (3, 1), (19, 1), (439, 1), (2160534839, 1)]),
  (3524556866114539, 2, [(2, 1), (3, 2), (29, 1), (6752024647729, 1)]),
  (3739697105648593, 5, [(2, 4), (3, 1), (11, 1), (7082759669789, 1)]),
  (3805212421026721, 14, [(2, 5), (3, 3), (5, 1), (11, 1), (829, 1), (5399, 1), (17891, 1)]),
  (3944402167969891, 2, [(2, 1), (3, 3), (5, 1), (11, 1), (107, 1), (149, 1), (83301859, 1)]),
  (4066251170984161, 7, [(2, 5), (3, 1), (5, 1), (631, 1), (859, 1), (1429, 1), (10937, 1)]),
  (4404553781779537, 5, [(2, 4), (3, 1), (7, 1), (11, 1), (17, 1), (1259, 1), (55679497, 1)]),
  (4457699062799977, 10, [(2, 3), (3, 3), (7, 2), (37, 1), (53, 1), (109, 1), (1277, 1), (1543, 1)]),
  (4699794603136513, 7, [(2, 9), (3, 1), (11, 2), (23, 1), (113, 1), (1609, 1), (6047, 1)]),
  (4724438290675423, 5, [(2, 1), (3, 1), (11, 1), (37, 1), (983809, 1), (1966499, 1)]),
  (4888893323936257, 7, [(2, 9), (3, 1), (59, 1), (569, 1), (1409, 1), (67289, 1)]),
  (5622564762523633, 15, [(2, 4), (3, 1), (7, 1), (11, 1), (37, 1), (97, 1), (2887, 1), (146819, 1)]),
  (5935660549905673, 7, [(2, 3), (3, 3), (83, 1), (331083252449, 1)]),
  (5981833754977501, 2, [(2, 2), (3, 3), (5, 4), (7, 2), (277, 1), (6529121, 1)]),
  (7043562927808003, 2, [(2, 1), (3, 3), (83, 1), (837673, 1), (1876057, 1)]),
  (7376327160748603, 5, [(2, 1), (3, 1), (7, 1), (19, 1), (37, 1), (249824803927, 1)]),
  (7429248129223537, 13, [(2, 4), (3, 1), (7, 2), (11, 3), (23497, 1), (100999, 1)]),
  (7836387620310817, 11, [(2, 5), (3, 1), (7, 1), (71, 1), (227, 1), (24151, 1), (29959, 1)]),
  (8464836119577701, 2, [(2, 2), (5, 2), (431, 1), (18433, 1), (10654799, 1)]),
  (8788975756586621, 2, [(2, 2), (5, 1), (7, 1), (17, 1), (643, 1), (9649, 1), (595207, 1)]),
  (9068506253801773, 2, [(2, 2), (3, 1), (227, 1), (9349, 1), (356093047, 1)]),
  (9518880368802289, 29, [(2, 4), (3, 1), (11, 1), (53, 1), (340154387107, 1)]),
  (12861912897109249, 11, [(2, 8), (3, 1), (7, 2), (97, 1), (5783, 1), (609289, 1)]),
  (12973348254158177, 3, [(2, 5), (461, 1), (1033, 1), (851335711, 1)]),
  (14706754290953297, 3, [(2, 4), (11, 3), (13, 1), (17, 1), (677, 1), (4615703, 1)]),
  (15067088433335899, 2, [(2, 1), (3, 3), (17, 1), (61, 1), (83, 1), (227, 1), (14280811, 1)]),
  (15351530915263313, 3, [(2, 4), (7, 2), (11, 1), (19, 1), (167, 1), (911, 1), (615821, 1)]),
  (16413773111083307, 2, [(2, 1), (7, 1), (19, 1), (37, 1), (317, 1), (7283, 1), (722363, 1)]),
  (17166957577728001, 23, [(2, 12), (3, 1), (5, 3), (7, 1), (17, 1), (31, 1), (347, 1), (8731, 1)]),
  (18287478343539101, 2, [(2, 2), (5, 2), (91381, 1), (2001234211, 1)]),
  (19832278531596961, 17, [(2, 5), (3, 1), (5, 1), (11, 1), (13, 1), (173, 1), (449, 1), (3719657, 1)]),
  (20385504071920639, 3, [(2, 1), (3, 4), (7, 1), (43, 1), (547, 1), (764280217, 1)]),
  (21147341196687229, 2, [(2, 2), (3, 3), (29, 1), (6752024647729, 1)]),
  (22156181219009377, 5, [(2, 5), (3, 2), (7, 1), (11, 1), (10037, 1), (99542323, 1)]),
  (23302189618886641, 13, [(2, 4), (3, 1), (5, 1), (7, 2), (11, 1), (191, 1), (943112189, 1)]),
  (25252254585845761, 13, [(2, 11), (3, 1), (5, 1), (11, 1), (109843, 1), (680321, 1)]),
  (26739553256278721, 6, [(2, 6), (5, 1), (11, 2), (13, 1), (17, 1), (677, 1), (4615703, 1)]),
  (28939788694021441, 13, [(2, 6), (3, 1), (5, 1), (7591, 1), (3971230829, 1)]),
  (30182508327424001, 3, [(2, 12), (5, 3), (43543, 1), (1353839, 1)]),
  (30491431080548377, 35, [(2, 3), (3, 1), (29, 1), (59, 1), (619, 1), (1199570861, 1)]),
  (31316138785147201, 13, [(2, 6), (3, 1), (5, 2), (1114697, 1), (5852887, 1)]),
  (33256622793791431, 3, [(2, 1), (3, 2), (5, 1), (11, 1), (79, 1), (691, 1), (757, 1), (853, 1), (953, 1)])
]

private def certificatePrefix17 : List PrattRow := certificatePrefix16 ++ certificateBlock17

private def certificateBlock18 : List PrattRow := [
  (33882318951274561, 17, [(2, 6), (3, 1), (5, 1), (13, 2), (83, 1), (2516153293, 1)]),
  (39245888979055361, 3, [(2, 8), (5, 1), (7, 2), (59, 1), (277, 1), (569, 1), (67289, 1)]),
  (44116392043072801, 17, [(2, 5), (3, 2), (5, 2), (11, 1), (234197, 1), (2378447, 1)]),
  (45238005415818001, 7, [(2, 4), (3, 2), (5, 3), (2513222523101, 1)]),
  (52509874496555851, 2, [(2, 1), (3, 1), (5, 2), (11, 1), (83, 1), (47309, 1), (8104667, 1)]),
  (52841005261054081, 26, [(2, 7), (3, 1), (5, 1), (7, 1), (29, 1), (67, 1), (1409, 1), (1436111, 1)]),
  (53545137984205001, 3, [(2, 3), (5, 4), (7, 2), (37, 1), (4363, 1), (1353839, 1)]),
  (56561925196930301, 3, [(2, 2), (5, 2), (7, 1), (3041, 1), (26571111569, 1)]),
  (63272485338135041, 3, [(2, 9), (5, 1), (11, 1), (79, 1), (28441673861, 1)]),
  (67500888589078891, 2, [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (113, 1), (353, 1), (4801, 1), (46439, 1)]),
  (69471367091342833, 10, [(2, 4), (3, 1), (7, 1), (11, 1), (18796365555017, 1)]),
  (69653080876055489, 3, [(2, 6), (7, 2), (19, 1), (179, 1), (18713, 1), (348991, 1)]),
  (86154464400825281, 3, [(2, 6), (5, 1), (4177, 1), (64455997427, 1)]),
  (87250580517908897, 3, [(2, 5), (11, 1), (31, 1), (53, 1), (150864861461, 1)]),
  (99614621550935761, 11, [(2, 4), (3, 1), (5, 1), (17, 1), (3251, 1), (7510104097, 1)]),
  (106528453159288987, 2, [(2, 1), (3, 2), (7, 1), (83, 1), (10186312216417, 1)]),
  (108433364559577601, 3, [(2, 9), (5, 2), (631, 1), (859, 1), (1429, 1), (10937, 1)]),
  (108598896378106177, 5, [(2, 6), (3, 1), (7, 1), (3041, 1), (26571111569, 1)]),
  (109925820521703817, 5, [(2, 3), (3, 1), (7, 1), (103, 1), (2162249, 1), (2937971, 1)]),
  (120879729300036313, 7, [(2, 3), (3, 3), (109, 1), (151, 1), (34001359523, 1)]),
  (123471539883325057, 5, [(2, 7), (3, 1), (1409, 1), (228204732751, 1)]),
  (128824648871038033, 10, [(2, 4), (3, 1), (11, 1), (59, 2), (113, 1), (620272573, 1)]),
  (143809774015547971, 15, [(2, 1), (3, 2), (5, 1), (11, 1), (43, 2), (97, 1), (16831, 1), (48121, 1)]),
  (153503833779707137, 5, [(2, 8), (3, 1), (11, 1), (53, 1), (73, 1), (4696416353, 1)]),
  (157180221056368417, 5, [(2, 5), (3, 1), (167, 1), (1777, 1), (1931, 1), (2857199, 1)]),
  (163066055456882689, 14, [(2, 15), (3, 1), (11, 2), (1409, 1), (1609, 1), (6047, 1)]),
  (169082637514254977, 3, [(2, 7), (17, 1), (23, 1), (31, 1), (761, 1), (9013, 1), (15889, 1)]),
  (178632582464422351, 12, [(2, 1), (3, 2), (5, 2), (11, 1), (443, 1), (757, 1), (107610803, 1)]),
  (185089333957424947, 3, [(2, 1), (3, 2), (7, 1), (31, 1), (83, 1), (570914484227, 1)]),
  (226712656345044301, 2, [(2, 2), (3, 1), (5, 2), (227, 1), (9349, 1), (356093047, 1)]),
  (289891680526703501, 2, [(2, 2), (5, 3), (7, 1), (19, 1), (37, 1), (16301, 1), (7227667, 1)]),
  (291919551915198451, 2, [(2, 1), (3, 1), (5, 2), (17, 1), (31, 1), (643, 1), (9649, 1), (595207, 1)]),
  (309322583949271681, 7, [(2, 7), (3, 2), (5, 1), (17, 1), (1409, 1), (2241967081, 1)]),
  (311078489836648801, 26, [(2, 5), (3, 1), (5, 2), (7, 3), (367, 1), (25229, 1), (40813, 1)]),
  (315858530735548417, 5, [(2, 11), (3, 3), (7, 2), (11, 1), (17209, 1), (615821, 1)]),
  (328330155917076721, 13, [(2, 4), (3, 1), (5, 1), (11, 1), (419, 1), (29867, 1), (9938051, 1)]),
  (338618140856094721, 14, [(2, 12), (3, 1), (5, 1), (277, 1), (1409, 1), (3467, 1), (4073, 1)]),
  (340147097189827261, 6, [(2, 2), (3, 1), (5, 1), (31, 1), (91381, 1), (2001234211, 1)]),
  (405061298744361121, 19, [(2, 5), (3, 2), (5, 1), (263, 1), (1069553492671, 1)]),
  (405220361980413841, 17, [(2, 4), (3, 1), (5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (97, 1), (153789641, 1)]),
  (415750569579437137, 5, [(2, 4), (3, 1), (11, 2), (37, 1), (983809, 1), (1966499, 1)]),
  (491583444481244417, 3, [(2, 8), (7, 2), (199, 1), (263, 1), (748776797, 1)]),
  (502499622696352513, 10, [(2, 8), (3, 1), (7, 2), (11, 1), (97, 1), (223, 1), (56118901, 1)]),
  (556184264618223473, 5, [(2, 4), (7, 3), (11, 1), (52517, 1), (175433287, 1)]),
  (569298718033914881, 3, [(2, 10), (5, 1), (11, 1), (43, 2), (16831, 1), (324811, 1)]),
  (573752776150596967, 3, [(2, 1), (3, 1), (7, 1), (11, 2), (113, 1), (10037, 1), (99542323, 1)]),
  (575901795011026657, 7, [(2, 5), (3, 1), (199, 1), (7591, 1), (3971230829, 1)]),
  (575948061854529281, 3, [(2, 8), (5, 1), (7, 1), (31, 1), (97, 1), (139, 1), (153789641, 1)]),
  (579916684047679873, 7, [(2, 7), (3, 1), (1409, 1), (3469, 1), (6653, 1), (46441, 1)]),
  (636316307072380177, 5, [(2, 4), (3, 1), (11, 1), (19, 1), (23, 2), (37, 1), (27967, 1), (115873, 1)]),
  (649591472440689473, 3, [(2, 6), (53, 1), (563, 1), (340154387107, 1)]),
  (702651619738405121, 3, [(2, 8), (5, 1), (7, 1), (389, 1), (3853, 1), (52321891, 1)]),
  (705285185198376641, 3, [(2, 6), (5, 1), (11, 1), (13, 1), (313, 1), (563, 1), (87463331, 1)]),
  (742612381031328721, 23, [(2, 4), (3, 1), (5, 1), (11, 1), (263, 1), (1069553492671, 1)]),
  (745802382597876481, 7, [(2, 8), (3, 1), (5, 1), (23, 1), (113, 1), (109843, 1), (680321, 1)]),
  (767271712313719103, 7, [(2, 1), (7, 1), (19, 1), (23, 1), (47, 1), (61, 1), (1453, 1), (4441, 1), (6779, 1)]),
  (1001649495851893981, 6, [(2, 2), (3, 2), (5, 1), (7, 2), (13, 1), (41, 1), (83, 1), (1907, 1), (1346143, 1)]),
  (1020905296219497001, 7, [(2, 3), (3, 1), (5, 3), (13, 1), (19, 1), (197, 1), (1151, 1), (2083, 1), (2917, 1)]),
  (1078708610615583161, 3, [(2, 3), (5, 1), (61, 1), (1453, 1), (304262692963, 1)]),
  (1111917468919646887, 5, [(2, 1), (3, 1), (7, 1), (23, 1), (113, 1), (10186312216417, 1)]),
  (1141654646365919489, 3, [(2, 8), (11, 1), (461, 1), (1033, 1), (851335711, 1)]),
  (1208989582143399937, 14, [(2, 11), (3, 2), (11, 1), (17, 1), (205507, 1), (1706797, 1)]),
  (1220208174759079951, 3, [(2, 1), (3, 1), (5, 2), (31, 1), (499, 1), (2003, 1), (9829, 1), (26711, 1)]),
  (1442957040913098481, 31, [(2, 4), (3, 1), (5, 1), (7, 2), (11, 1), (53, 1), (210463857031, 1)])
]

private def certificatePrefix18 : List PrattRow := certificatePrefix17 ++ certificateBlock18

private def certificateBlock19 : List PrattRow := [
  (1521594794832716983, 5, [(2, 1), (3, 1), (7, 1), (23, 1), (37, 1), (131, 1), (953, 1), (2053, 1), (166099, 1)]),
  (1660408818757927681, 38, [(2, 8), (3, 1), (5, 1), (13, 1), (43, 1), (257, 1), (1409, 1), (2136131, 1)]),
  (1668552793854670417, 5, [(2, 4), (3, 1), (7, 3), (11, 1), (52517, 1), (175433287, 1)]),
  (1787739289306373023, 5, [(2, 1), (3, 1), (17, 1), (61, 2), (227, 1), (1453, 1), (14280811, 1)]),
  (1800829023943323893, 2, [(2, 2), (7, 1), (19, 1), (37, 1), (77899, 1), (1174430287, 1)]),
  (1820251278667433503, 3, [(2, 1), (3, 2), (11, 1), (83, 1), (317333, 1), (349038091, 1)]),
  (1936719865091547163, 3, [(2, 1), (3, 3), (11, 1), (113, 1), (28853727020821, 1)]),
  (1986775799388490163, 2, [(2, 1), (13, 1), (17, 1), (47, 1), (193, 1), (241, 1), (461, 1), (4460191, 1)]),
  (2295611704399703071, 3, [(2, 1), (3, 1), (5, 1), (61, 1), (1453, 1), (2351, 1), (7573, 1), (48491, 1)]),
  (2475700503546458057, 3, [(2, 3), (11, 1), (17, 1), (23, 1), (31, 1), (73, 1), (761, 1), (41780099, 1)]),
  (2696750585916726673, 7, [(2, 4), (3, 3), (109, 1), (57270442276519, 1)]),
  (2833466770765826497, 10, [(2, 6), (3, 3), (7, 3), (23, 1), (83, 1), (2504230711, 1)]),
  (3677968876135398769, 13, [(2, 4), (3, 2), (7, 1), (11, 1), (83, 1), (5783, 1), (691072399, 1)]),
  (3894624969054070721, 6, [(2, 6), (5, 1), (7, 2), (61, 1), (277, 1), (293, 1), (50169799, 1)]),
  (4146920793310814377, 10, [(2, 3), (3, 1), (11, 1), (13, 3), (79, 1), (1151, 1), (78630193, 1)]),
  (4198414743332716927, 6, [(2, 1), (3, 1), (23, 1), (113, 1), (4177, 1), (64455997427, 1)]),
  (4401400861226107621, 6, [(2, 2), (3, 3), (5, 1), (7, 2), (2063, 1), (80630964769, 1)]),
  (5200657590305701633, 5, [(2, 8), (3, 1), (31, 1), (139, 1), (837673, 1), (1876057, 1)]),
  (5362358939283525121, 11, [(2, 9), (3, 3), (5, 1), (5807, 1), (17209, 1), (776327, 1)]),
  (6451804005392723321, 3, [(2, 3), (5, 1), (7, 2), (37, 1), (4363, 1), (7589, 1), (2686913, 1)]),
  (7563821684008930801, 7, [(2, 4), (3, 1), (5, 2), (19, 1), (443, 1), (6959, 1), (107610803, 1)]),
  (8400751081774203871, 6, [(2, 1), (3, 2), (5, 1), (83, 1), (7087043, 1), (158683747, 1)]),
  (8992633693126137793, 5, [(2, 6), (3, 1), (19, 1), (23, 1), (113, 1), (439, 1), (2160534839, 1)]),
  (13540399153150617217, 15, [(2, 7), (3, 2), (7, 1), (17, 1), (1259, 1), (1409, 1), (55679497, 1)]),
  (13824105907465061389, 2, [(2, 2), (3, 2), (83, 1), (137, 1), (1021, 1), (33075784213, 1)]),
  (15014853010889450291, 2, [(2, 1), (5, 1), (11, 2), (13, 1), (73, 1), (113, 1), (1187, 1), (7027, 1), (13873, 1)]),
  (17006113351993497241, 7, [(2, 3), (3, 1), (5, 1), (19, 1), (3469, 1), (6653, 1), (6959, 1), (46441, 1)]),
  (20085808041043888151, 7, [(2, 1), (5, 2), (7, 1), (19, 1), (37, 1), (373, 1), (218855319311, 1)]),
  (20557820075633240401, 31, [(2, 4), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (379, 1), (15052244791, 1)]),
  (25000272324364639297, 10, [(2, 6), (3, 1), (103, 1), (199, 1), (2162249, 1), (2937971, 1)]),
  (25455775950034551073, 5, [(2, 5), (3, 3), (7, 1), (3593, 1), (1171432692373, 1)]),
  (26343968875415049041, 6, [(2, 4), (5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (79, 1), (131, 1), (409, 1), (499, 1), (3251, 1)]),
  (32804358655092111431, 11, [(2, 1), (5, 1), (7, 1), (23, 1), (103, 1), (2351, 1), (61651, 1), (1364821, 1)]),
  (34054792626354400321, 26, [(2, 6), (3, 1), (5, 1), (7, 3), (277, 1), (373364582197, 1)]),
  (35050188706093268753, 3, [(2, 4), (11, 1), (61, 1), (79, 1), (1453, 1), (28441673861, 1)]),
  (39564679722478662529, 11, [(2, 7), (3, 4), (7, 2), (3593, 1), (11171, 1), (1940293, 1)]),
  (39623614689172614613, 2, [(2, 2), (3, 1), (23, 1), (29, 1), (59, 1), (113, 1), (619, 1), (1199570861, 1)]),
  (40282502392862063423, 5, [(2, 1), (11, 1), (31, 1), (53, 1), (83, 1), (89, 1), (150864861461, 1)]),
  (42616424424240260791, 6, [(2, 1), (3, 1), (5, 1), (7, 2), (23, 1), (53, 1), (113, 1), (210463857031, 1)]),
  (51531526542946135141, 2, [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1), (379, 1), (2140069, 1), (3878753, 1)]),
  (58687268450409285391, 3, [(2, 1), (3, 2), (5, 1), (11, 1), (757, 1), (4007, 1), (19543101139, 1)]),
  (76331252898649265581, 14, [(2, 2), (3, 3), (5, 1), (7, 2), (2063, 1), (1398341745571, 1)]),
  (79033704604609399681, 61, [(2, 7), (3, 1), (5, 1), (7, 1), (19, 1), (37, 1), (4801, 1), (1742312449, 1)]),
  (84842924343126776051, 2, [(2, 1), (5, 2), (7, 2), (17, 1), (19, 1), (37, 1), (2897645806879, 1)]),
  (91704065088164011471, 3, [(2, 1), (3, 3), (5, 1), (13, 1), (2383, 1), (10963707205259, 1)]),
  (103982134816679715457, 10, [(2, 7), (3, 1), (7, 2), (19, 1), (23, 1), (37, 1), (97, 1), (5783, 1), (609289, 1)]),
  (112433554558800921841, 7, [(2, 4), (3, 1), (5, 1), (19, 1), (23, 1), (37, 1), (14813, 1), (1955953453, 1)]),
  (131393217808753758049, 7, [(2, 5), (3, 1), (19, 1), (23, 1), (37, 1), (431, 1), (18433, 1), (10654799, 1)]),
  (136989071210076362551, 12, [(2, 1), (3, 2), (5, 2), (7, 3), (13, 1), (191, 1), (379, 1), (943112189, 1)]),
  (184882931596272239569, 17, [(2, 4), (3, 3), (7, 1), (19, 1), (43, 1), (179, 1), (547, 1), (764280217, 1)]),
  (215253827783623603591, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1), (71, 1), (269, 1), (61651, 1), (3440807, 1)]),
  (239616822786467883121, 73, [(2, 4), (3, 2), (5, 1), (7, 3), (13, 1), (263, 1), (379, 1), (748776797, 1)]),
  (241831015955322568321, 22, [(2, 7), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1), (1871, 1), (43515769783, 1)]),
  (263409588411179639281, 13, [(2, 4), (3, 1), (5, 1), (19, 1), (6959, 1), (2140069, 1), (3878753, 1)]),
  (267028433182532637001, 19, [(2, 3), (3, 3), (5, 3), (7, 2), (11, 1), (23, 1), (53, 1), (15052244791, 1)]),
  (281411593314207965281, 11, [(2, 5), (3, 4), (5, 1), (7, 1), (2351, 1), (3593, 1), (7573, 1), (48491, 1)]),
  (305146039185333215101, 14, [(2, 2), (3, 3), (5, 2), (7, 2), (11, 1), (19, 1), (2063, 1), (5349366811, 1)]),
  (482615481002110316881, 7, [(2, 4), (3, 1), (5, 1), (19, 1), (23, 1), (37, 1), (419, 1), (29867, 1), (9938051, 1)]),
  (544874503342688238721, 23, [(2, 7), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (107, 1), (1871, 1), (83301859, 1)]),
  (550804396078750290751, 3, [(2, 1), (3, 3), (5, 3), (7, 1), (13, 1), (2383, 1), (376294776973, 1)]),
  (590034444671355435361, 17, [(2, 5), (3, 4), (5, 1), (7, 1), (23, 1), (353, 1), (3593, 1), (4801, 1), (46439, 1)]),
  (647451804586971281099, 2, [(2, 1), (61, 1), (73, 1), (1453, 1), (50033299124261, 1)]),
  (859373865672544666369, 11, [(2, 8), (3, 3), (31, 1), (139, 1), (28853727020821, 1)]),
  (873602687996643095501, 2, [(2, 2), (5, 3), (491, 1), (16301, 1), (30203, 1), (7227667, 1)])
]

private def certificatePrefix19 : List PrattRow := certificatePrefix18 ++ certificateBlock19

private def certificateBlock20 : List PrattRow := [
  (895333858158030947137, 5, [(2, 6), (3, 2), (13, 1), (1151, 1), (3413, 1), (6971, 1), (4366289, 1)]),
  (961252852671221660161, 7, [(2, 9), (3, 1), (5, 1), (13, 1), (1151, 1), (4801, 1), (1742312449, 1)]),
  (1082762517347472418241, 3, [(2, 6), (5, 1), (7, 2), (277, 1), (887, 1), (281050114057, 1)]),
  (1482146256686656615601, 3, [(2, 4), (5, 2), (7, 2), (13, 1), (17, 1), (41, 1), (1907, 1), (3251, 1), (1346143, 1)]),
  (1650036689860093234657, 7, [(2, 5), (3, 1), (11, 1), (37, 1), (83, 1), (1327, 1), (47309, 1), (8104667, 1)]),
  (1701796541753186062153, 5, [(2, 3), (3, 1), (17, 1), (23, 1), (31, 1), (223, 1), (761, 1), (138283, 1), (249287, 1)]),
  (1906032902672605092751, 3, [(2, 1), (3, 2), (5, 3), (7, 1), (13, 1), (17, 1), (29, 1), (103, 1), (1627, 1), (9479, 1), (11887, 1)]),
  (1928770405925681317249, 7, [(2, 7), (3, 2), (71, 1), (227, 1), (3413, 1), (6971, 1), (4366289, 1)]),
  (2243457227864451591721, 29, [(2, 3), (3, 2), (5, 1), (7, 1), (13, 1), (379, 1), (419, 1), (8167, 1), (52802941, 1)]),
  (2606163207175894324141, 2, [(2, 2), (3, 3), (5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (6857, 1), (385050089, 1)]),
  (2650283054565763530241, 7, [(2, 9), (3, 2), (5, 1), (71, 1), (79, 1), (595159, 1), (34458101, 1)]),
  (2752521439586512178707, 2, [(2, 1), (3, 1), (11, 1), (29, 1), (71, 1), (79, 1), (269, 1), (277007, 1), (3440807, 1)]),
  (3123137208737642446001, 3, [(2, 4), (5, 3), (7, 2), (17, 1), (173, 1), (3251, 1), (4327, 1), (770311, 1)]),
  (3139211015820614129921, 3, [(2, 8), (5, 1), (7, 2), (277, 1), (419, 1), (8167, 1), (52802941, 1)]),
  (3241945211402867838721, 17, [(2, 8), (3, 1), (5, 1), (31, 1), (139, 1), (790189, 1), (247951633, 1)]),
  (3636294928152554128897, 13, [(2, 9), (3, 3), (17209, 1), (15285151248481, 1)]),
  (4072621910251539522151, 7, [(2, 1), (3, 2), (5, 2), (7, 1), (13, 1), (379, 1), (499, 1), (2003, 1), (9829, 1), (26711, 1)]),
  (5479249541918996369233, 5, [(2, 4), (3, 2), (7, 1), (109, 1), (587, 1), (719, 1), (797, 1), (148254791, 1)]),
  (5886953943189312651841, 11, [(2, 6), (3, 3), (5, 1), (7, 4), (13, 1), (23, 1), (379, 1), (2504230711, 1)]),
  (9415657260000410209603, 2, [(2, 1), (3, 1), (7, 1), (19, 2), (23, 1), (47, 1), (953, 1), (4441, 1), (6779, 1), (20023, 1)]),
  (12632896723344295241177, 3, [(2, 3), (491, 1), (30203, 1), (545863, 1), (195073253, 1)]),
  (13321716312099661667281, 17, [(2, 4), (3, 2), (5, 1), (19, 1), (53, 1), (6857, 1), (6959, 1), (385050089, 1)]),
  (15869906637227647421761, 13, [(2, 6), (3, 3), (5, 1), (7, 2), (53, 1), (73, 1), (2063, 1), (4696416353, 1)]),
  (19252290551726001946177, 15, [(2, 6), (3, 2), (7, 1), (11, 1), (13, 3), (17, 1), (79, 1), (1871, 1), (78630193, 1)]),
  (19331360989292106431161, 47, [(2, 3), (3, 1), (5, 1), (11, 1), (19, 1), (6959, 1), (317333, 1), (349038091, 1)]),
  (21622068506085301382311, 3, [(2, 1), (3, 3), (5, 1), (7, 2), (13, 1), (83, 1), (379, 1), (5783, 1), (691072399, 1)]),
  (26758106644006192250251, 3, [(2, 1), (3, 2), (5, 3), (7, 2), (13, 1), (17, 1), (379, 1), (2897645806879, 1)]),
  (30699703567017308980801, 11, [(2, 6), (3, 3), (5, 2), (7, 3), (173, 1), (3593, 1), (4327, 1), (770311, 1)]),
  (61220659140210458374201, 17, [(2, 3), (3, 4), (5, 2), (11, 2), (13, 1), (19, 1), (227, 1), (234197, 1), (2378447, 1)]),
  (65794820313416137038181, 18, [(2, 2), (3, 2), (5, 1), (97, 1), (4007, 1), (48121, 1), (19543101139, 1)]),
  (71234710736641368097897, 23, [(2, 3), (3, 3), (11, 2), (13, 1), (19, 1), (41, 1), (227, 1), (349, 1), (20389, 1), (166619, 1)]),
  (114755506274779852272913, 5, [(2, 4), (3, 2), (11, 1), (89, 1), (797, 1), (6889081, 1), (148254791, 1)]),
  (199375168999993848689941, 2, [(2, 2), (3, 3), (5, 1), (7, 2), (73, 1), (2063, 1), (50033299124261, 1)]),
  (207381856052792832506341, 6, [(2, 2), (3, 1), (5, 1), (7, 2), (31, 1), (479, 1), (1777, 1), (32009, 1), (83515423, 1)]),
  (282184218822024716420161, 17, [(2, 6), (3, 2), (5, 1), (7, 1), (109, 1), (587, 1), (719, 1), (304262692963, 1)]),
  (291712616768137102441051, 3, [(2, 1), (3, 1), (5, 2), (7, 1), (23, 1), (61651, 1), (790189, 1), (247951633, 1)]),
  (317280237367655283960817, 7, [(2, 4), (3, 6), (17, 1), (23, 1), (461, 1), (4460191, 1), (33834859, 1)]),
  (337016819651100067806721, 17, [(2, 9), (3, 1), (5, 1), (53, 1), (79, 2), (3850073, 1), (34458101, 1)]),
  (749094771534068848866121, 31, [(2, 3), (3, 3), (5, 1), (11, 1), (13, 1), (19, 1), (227, 1), (7087043, 1), (158683747, 1)]),
  (857343450835910056974751, 6, [(2, 1), (3, 2), (5, 3), (97, 1), (373, 1), (48121, 1), (218855319311, 1)]),
  (901377922458962996634721, 17, [(2, 5), (3, 1), (5, 1), (7, 1), (367, 1), (14813, 1), (25229, 1), (1955953453, 1)]),
  (967534829946915637805917, 15, [(2, 2), (3, 1), (7, 1), (37, 1), (89, 1), (181, 1), (7229, 1), (32009, 1), (83515423, 1)]),
  (1868140915081446930090601, 13, [(2, 3), (3, 1), (5, 2), (7, 1), (271, 1), (1061, 1), (4111, 1), (376294776973, 1)]),
  (3356489481907372060810561, 47, [(2, 6), (3, 1), (5, 1), (7, 1), (11, 1), (13, 2), (17, 1), (73, 1), (1187, 1), (1871, 1), (7027, 1), (13873, 1)]),
  (4892419151711396301682753, 15, [(2, 6), (3, 1), (11, 1), (19, 1), (1451, 1), (1074389, 1), (78207279181, 1)]),
  (11386530303664052772448753, 13, [(2, 4), (3, 1), (7, 2), (11, 1), (19, 1), (97, 1), (223, 1), (953, 1), (20023, 1), (56118901, 1)]),
  (55207508970462642805830001, 11, [(2, 4), (3, 1), (5, 4), (7, 1), (13, 1), (332393, 1), (60839219714047, 1)]),
  (57573393557359753942099393, 5, [(2, 6), (3, 1), (7, 1), (137, 1), (367, 1), (1021, 1), (25229, 1), (33075784213, 1)]),
  (57640023929395853517093751, 6, [(2, 1), (3, 2), (5, 6), (89, 1), (173, 1), (295271, 1), (45079046009, 1)]),
  (101822579532873320549835457, 5, [(2, 6), (3, 2), (7, 2), (109, 1), (389, 1), (587, 1), (719, 1), (3853, 1), (52321891, 1)]),
  (107833724736832965690284033, 3, [(2, 11), (29, 1), (79, 1), (18869, 1), (1218009514118021, 1)]),
  (122492256635095395084897589, 2, [(2, 2), (3, 3), (7, 1), (13, 1), (233, 1), (1163, 1), (2447, 1), (18796365555017, 1)]),
  (355286556722920807858179001, 17, [(2, 3), (3, 1), (5, 3), (41, 1), (83, 1), (103, 1), (173, 1), (1627, 1), (1831, 1), (9479, 1), (69163, 1)]),
  (865970637299654396676685583, 5, [(2, 1), (7, 1), (17, 1), (31, 1), (223, 1), (281, 1), (283, 1), (11593, 1), (570914484227, 1)]),
  (946754346884213506995774001, 14, [(2, 4), (3, 2), (5, 3), (11, 1), (89, 1), (173, 1), (6889081, 1), (45079046009, 1)]),
  (1197794837608045645581749761, 23, [(2, 9), (3, 1), (5, 1), (13, 2), (37, 1), (599, 1), (5879, 1), (7082759669789, 1)]),
  (3015791193405013183380179191, 6, [(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (19, 1), (31, 1), (41, 1), (349, 1), (1277, 1), (5101, 1), (20389, 1), (166619, 1)]),
  (9526868439955413592414581973, 2, [(2, 2), (3, 2), (29, 1), (53, 1), (223, 1), (419, 1), (4919, 1), (10867, 1), (138283, 1), (249287, 1)]),
  (31425699190447173862613010721, 19, [(2, 5), (3, 1), (5, 1), (1063, 1), (1697, 1), (9733, 1), (85691, 1), (43515769783, 1)]),
  (54259582845149077087525277478751, 3, [(2, 1), (3, 1), (5, 4), (29, 1), (73, 1), (3719, 1), (30207481, 1), (60839219714047, 1)]),
  (10437280632328924019341521855855361, 11, [(2, 8), (3, 4), (5, 1), (91453, 1), (903740479, 1), (1218009514118021, 1)])
]

private def certificatePrefix20 : List PrattRow := certificatePrefix19 ++ certificateBlock20

private def certificates : List PrattRow := certificatePrefix20

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix0_valid : prattTableOk certificatePrefix0 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix1_valid : prattTableOk certificatePrefix1 = true := by
  exact prattTableOk_append certificatePrefix0_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix2_valid : prattTableOk certificatePrefix2 = true := by
  exact prattTableOk_append certificatePrefix1_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix3_valid : prattTableOk certificatePrefix3 = true := by
  exact prattTableOk_append certificatePrefix2_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix4_valid : prattTableOk certificatePrefix4 = true := by
  exact prattTableOk_append certificatePrefix3_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix5_valid : prattTableOk certificatePrefix5 = true := by
  exact prattTableOk_append certificatePrefix4_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix6_valid : prattTableOk certificatePrefix6 = true := by
  exact prattTableOk_append certificatePrefix5_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix7_valid : prattTableOk certificatePrefix7 = true := by
  exact prattTableOk_append certificatePrefix6_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix8_valid : prattTableOk certificatePrefix8 = true := by
  exact prattTableOk_append certificatePrefix7_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix9_valid : prattTableOk certificatePrefix9 = true := by
  exact prattTableOk_append certificatePrefix8_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix10_valid : prattTableOk certificatePrefix10 = true := by
  exact prattTableOk_append certificatePrefix9_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix11_valid : prattTableOk certificatePrefix11 = true := by
  exact prattTableOk_append certificatePrefix10_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix12_valid : prattTableOk certificatePrefix12 = true := by
  exact prattTableOk_append certificatePrefix11_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix13_valid : prattTableOk certificatePrefix13 = true := by
  exact prattTableOk_append certificatePrefix12_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix14_valid : prattTableOk certificatePrefix14 = true := by
  exact prattTableOk_append certificatePrefix13_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix15_valid : prattTableOk certificatePrefix15 = true := by
  exact prattTableOk_append certificatePrefix14_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix16_valid : prattTableOk certificatePrefix16 = true := by
  exact prattTableOk_append certificatePrefix15_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix17_valid : prattTableOk certificatePrefix17 = true := by
  exact prattTableOk_append certificatePrefix16_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix18_valid : prattTableOk certificatePrefix18 = true := by
  exact prattTableOk_append certificatePrefix17_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix19_valid : prattTableOk certificatePrefix19 = true := by
  exact prattTableOk_append certificatePrefix18_valid (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certificatePrefix20_valid : prattTableOk certificatePrefix20 = true := by
  exact prattTableOk_append certificatePrefix19_valid (by decide +kernel)

private theorem all_certificates_valid : prattTableOk certificates = true :=
  certificatePrefix20_valid

private def ordinaryRow0 : List ℕ := A238577.initialRow 300
private theorem ordinaryRow0_length : ordinaryRow0.length = 301 := by decide +kernel
private theorem ordinaryRow0_correct (i : ℕ) (hi : i < 301) :
    A238577.listValue ordinaryRow0 i = A238577.count false i 0 :=
  A238577.initialRow_correct false 300 i (by simpa only [A238577.initialRow_length] using hi)

private def ordinaryRow300 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11,
  15, 22, 30, 42, 56, 77, 101,
  135, 176, 231, 297, 385, 490, 627,
  792, 1002, 1255, 1575, 1958, 2436, 3010,
  3718, 4565, 5604, 6842, 8349, 10143, 12310,
  14883, 17977, 21637, 26015, 31185, 37338, 44583,
  53174, 63261, 75175, 89134, 105558, 124754, 147273,
  173525, 204226, 239943, 281589, 329931, 386155, 451276,
  526823, 614154, 715220, 831820, 966467, 1121505, 1300156,
  1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345,
  4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091,
  10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
  26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173,
  64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930,
  150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365,
  342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203,
  761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143,
  1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352,
  3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889,
  7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895,
  15065878135, 16670689208, 18440293320, 20390982757, 22540654445, 24908858009, 27517052599,
  30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324,
  60356673280, 66493182097, 73232243759, 80630964769, 88751778802, 97662728555, 107438159466,
  118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102,
  228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750,
  435157697830, 476715857290, 522115831195, 571701605655, 625846753120, 684957390936, 749474411781,
  819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571,
  1527273599625, 1667727404093, 1820701100652, 1987276856363, 2168627105469, 2366022741845, 2580840212973,
  2814570987591, 3068829878530, 3345365983698, 3646072432125, 3972999029388, 4328363658647, 4714566886083,
  5134205287973, 5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375,
  9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287, 15285151248481,
  16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615,
  29454549941750, 31946390696157, 34643126322519, 37561133582570, 40718063627362, 44132934884255, 47826239745920,
  51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871,
  90436839668817, 97862933703585, 105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445,
  156618412527946, 169296722391554, 182973889854026, 197726516681672, 213636919820625, 230793554364681, 249291451168559,
  269232701252579, 290726957916112, 313891991306665, 338854264248680, 365749566870782, 394723676655357, 425933084409356,
  459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615, 670448123060170, 722760953690372,
  779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606, 1218374349844333,
  1312051800816215, 1412749565173450, 1520980492851175, 1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075,
  2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773,
  3652430836071053, 3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605,
  6039763882095515, 6486674127079088, 6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025, 9253082936723602
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem ordinaryRow300_check : A238577.fastAdvance false 0
    ordinaryRow0 300 = ordinaryRow300 := by
  apply eq_of_beq
  decide +kernel

private theorem ordinaryRow300_length : ordinaryRow300.length = 301 := by decide +kernel

private theorem ordinaryRow300_correct (i : ℕ) (hi : i < 301) :
    A238577.listValue ordinaryRow300 i = A238577.count false i 300 := by
  rw [← ordinaryRow300_check]
  exact A238577.fastAdvance_correct false 0 ordinaryRow0
    (fun j hj => ordinaryRow0_correct j (by simpa only [ordinaryRow0_length] using hj))
    300 i (by simpa only [ordinaryRow0_length] using hi)

private def ordinaryTable : Array ℕ := ordinaryRow300.toArray
private theorem ordinaryTable_correct (i : ℕ) (hi : i < 301) :
    A238577.get ordinaryTable i = A238577.count false i 300 := by
  simpa [ordinaryTable, A238577.get, A238577.listValue] using ordinaryRow300_correct i hi

private def distinctRow0 : List ℕ := A238577.initialRow 300
private theorem distinctRow0_length : distinctRow0.length = 301 := by decide +kernel
private theorem distinctRow0_correct (i : ℕ) (hi : i < 301) :
    A238577.listValue distinctRow0 i = A238577.count true i 0 :=
  A238577.initialRow_correct true 300 i (by simpa only [A238577.initialRow_length] using hi)

private def distinctRow300 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4,
  5, 6, 8, 10, 12, 15, 18,
  22, 27, 32, 38, 46, 54, 64,
  76, 89, 104, 122, 142, 165, 192,
  222, 256, 296, 340, 390, 448, 512,
  585, 668, 760, 864, 982, 1113, 1260,
  1426, 1610, 1816, 2048, 2304, 2590, 2910,
  3264, 3658, 4097, 4582, 5120, 5718, 6378,
  7108, 7917, 8808, 9792, 10880, 12076, 13394,
  14848, 16444, 18200, 20132, 22250, 24576, 27130,
  29927, 32992, 36352, 40026, 44046, 48446, 53250,
  58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586,
  206848, 225585, 245920, 267968, 291874, 317788, 345856,
  376256, 409174, 444793, 483330, 525016, 570078, 618784,
  671418, 728260, 789640, 855906, 927406, 1004544, 1087744,
  1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578,
  2032290, 2194432, 2368800, 2556284, 2757826, 2974400, 3207086,
  3457027, 3725410, 4013544, 4322816, 4654670, 5010688, 5392550,
  5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856,
  9617150, 10327156, 11086968, 11899934, 12769602, 13699699, 14694244,
  15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318,
  25540982, 27342421, 29264960, 31316314, 33504746, 35839008, 38328320,
  40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550,
  102614114, 109420549, 116658616, 124354422, 132535702, 141231780, 150473568,
  160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098,
  248410816, 264288462, 281138048, 299016608, 317984256, 338104630, 359444904,
  382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336,
  583473184, 619503296, 657667584, 698087424, 740890786, 786212446, 834194700,
  884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056, 1258238720,
  1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684,
  1997357056, 2114965120, 2239229960, 2370513986, 2509198528, 2655684608, 2810394454,
  2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458,
  4402567324, 4654300706, 4919887992, 5200062976, 5495597248, 5807301632, 6136027874,
  6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928,
  13841323582, 14600965705, 15400801856, 16242882560, 17129359744, 18062490974, 19044644146,
  20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882,
  28991772486, 30542758738, 32173819904, 33888946600, 35692320960, 37588326642, 39581557440,
  41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084,
  59656252987, 62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136,
  85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298, 114872472064
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem distinctRow300_check : A238577.fastAdvance true 0
    distinctRow0 300 = distinctRow300 := by
  apply eq_of_beq
  decide +kernel

private theorem distinctRow300_length : distinctRow300.length = 301 := by decide +kernel

private theorem distinctRow300_correct (i : ℕ) (hi : i < 301) :
    A238577.listValue distinctRow300 i = A238577.count true i 300 := by
  rw [← distinctRow300_check]
  exact A238577.fastAdvance_correct true 0 distinctRow0
    (fun j hj => distinctRow0_correct j (by simpa only [distinctRow0_length] using hj))
    300 i (by simpa only [distinctRow0_length] using hi)

private def distinctTable : Array ℕ := distinctRow300.toArray
private theorem distinctTable_correct (i : ℕ) (hi : i < 301) :
    A238577.get distinctTable i = A238577.count true i 300 := by
  simpa [distinctTable, A238577.get, A238577.listValue] using distinctRow300_correct i hi

-- Each hexadecimal block stores 32 entries, least significant entry first.

private def packedOrdinary (i : ℕ) : ℕ :=
  let block : ℕ := match i / 32 with
    | 0 => 0x1aba00000000000015e400000000000011d50000000000000e860000000000000bc2000000000000098400000000000007a6000000000000062700000000000004e700000000000003ea0000000000000318000000000000027300000000000001ea0000000000000181000000000000012900000000000000e700000000000000b000000000000000870000000000000065000000000000004d0000000000000038000000000000002a000000000000001e0000000000000016000000000000000f000000000000000b000000000000000700000000000000050000000000000003000000000000000200000000000000010000000000000001
    | 1 => 0x16f8db000000000013d6bc0000000000111ce100000000000ebf4300000000000cb14c00000000000ae9d40000000000095f0a00000000000809e7000000000006e2cc000000000005e46b00000000000508cb0000000000044bf5000000000003a9470000000000031dc2000000000002a5d50000000000023f49000000000001e7520000000000019c560000000000015c2e00000000000125a7000000000000f71d000000000000cfb6000000000000ae2700000000000091da00000000000079d1000000000000659f000000000000548500000000000046390000000000003a230000000000003016000000000000279f000000000000209d
    | 2 => 0x63cda9b00000000058607180000000004e36041000000000452c72f0000000003d246e70000000003602b3d0000000002fae0950000000002a1094d00000000025160f900000000020acfb20000000001cc513d000000000195062c0000000001641de5000000000138e68f000000000112b9670000000000f108fc0000000000d3504a0000000000b91f440000000000a20bd700000000008dbd8300000000007bdff800000000006c2d5c00000000005e62d9000000000052498f000000000047ac7500000000003e60a00000000000363c2900000000002f1d77000000000028e389000000000023744000000000001eb58e00000000001a933e
    | 3 => 0xe948d46700000000d1c313a400000000bc897e3800000000a96492140000000098219741000000008892c850000000007a8e5453000000006dee8a78000000006290fb39000000005856a81f000000004f233f7c0000000046dd4cd8000000003f6d8e430000000038bf23e90000000032bef9f4000000002d5bf8ac0000000028867fe3000000002430956200000000204d7180000000001cd1aafc0000000019b2d14d0000000016e7977000000000146779cd00000000122ae65500000000102aee36000000000e616ae3000000000cc8b8e6000000000b5bdb4c000000000a163e330000000008f3d7780000000007f0f15200000000070a4800
    | 4 => 0x16bd26f96b00000014aa04abf200000012c5fae221000000110cfb5c2f0000000f7b4d70910000000e0d89bf000000000cc09102440000000b918898250000000a7dd290c600000009830ae671000000089f009a4000000007cfb383e900000007134e55ea000000066824e6b700000005ccaf0299000000053f87176d00000004bf65b465000000044b208bc800000003e1a687b80000000381ff0e77000000032b469d0700000002dcae40470000000295789fd80000000254f9a5f0000000021a93eaac00000001e5b87e3700000001b5e4ab88000000018aa1dca9000000016383a670000000014027c4c800000001203464be00000001035830c8
    | 5 => 0x1a7ea3e0a6c000001844c4cac3d000001639899b2890000014593a9bba30000012a069a7ddc00000110bed45a95000000f98dace281000000e4482446ae000000d0c6947c77000000bee478cd23000000ae8027f5050000009f7aa4585800000091b75f9760000000851c123517000000799087559b0000006efe7ab58a00000065516b85260000005c767fbf3e000000545c5d20770000004cf3111d5d000000462bef1f000000003ff97c5eaa0000003a4f52bb3b00000035220fe14f00000030673c11860000002c153c1eb300000028233b993f0000002489212c5f000000213f7bc1da0000001e3f78ddfd0000001b82d44d0b0000001903d0366a
    | 6 => 0x18b1e9b055af000016c2ca50cf6f000014f982a3a0d900001353401f5857000011cd64be4d7900001065836a33bf00000f195c5ba10a00000de6da02b06100000ccc0de0d1d700000bc72dde128700000ad6918d4f36000009f8afdf968b0000092c1cc508470000086f8731bafb000007c1b70f1867000007218b8777590000068df93d67fa0000060608d4668800000588d56507bc000005158b3a7a37000004ab667b7e2500000449b215a2c3000003efc6940d970000039d0932228c00000350eada25fd0000030ae759e1d2000002ca8483c9020000028f5181004700000258e61069ed00000226e1f1ef55000001f8ec3f8ebd000001ceb2ee5c2b
    | 7 => 0x1342fa80d196800011d7baca3c1a90001086a250d9fd00000f4dd9f8523e30000e2bab064772f0000d1e7cfd309090000c24d38b781510000b3d4caca1bc80000a669edb53a4a000099f976fff20200008e7190d8114a000083c1a359c63d000079da3e8e4df8000070ad06a4328b0000682ca0bc6d4e0000604ca1b434ad000059017d666ba10000524077b3fc5100004bff95eaa26f0000463591c2a4d8000040d9cca60ba700003be44463c0630000374d881a5bf90000330eae68ede300002f214bc836f800002b7f6a07ef80000028237fe81b9f0000250869b7ec6200002229620648ea00001f81fb3d055700001d0e1944f0dd00001ac9ebfc7df6
    | 8 => 0xcf9ddd28cfa8d000c1215ac210755000b3a20ef033ec5000a70f0ea6311530009b5889f52508f000906fba08552020008646d010a1b6f0007cd0e571c49d40007401ecbfdbd630006bcea3db036a0000642c86bff69f50005d11c356f6b5300056752ddfc97e7000504e363fd1eca0004a94ddd83ba570004541ae2536f6d000404dafd2efa2e0003bb262854d36d0003769b5055dc31000336dfe0dcf6c80002fb9f56f0115e0002c48adc097f3700029158e5e6f904000261c4de371fca0002358ece51b0af00020c7b11f120600001e6520d6176c10001c2dfe9ebf38e0001a1f45536aa23000183624631be0c000166ffc4880efd00014ca5b50294fe
    | 9 => 0x20dfa141854892001ea04bb2496341001c8777e67153c0001a929ff3943bf80018bf675f6744f700170b98831e46b0001575221cb8339b0013fa1501fa740d001298a1fc3c394800114f17c1b02e1400101be112f35c96000efd82f26a7157000df29afbd9f60e
    | _ => 0
  (block >>> (64 * (i % 32))) % 18446744073709551616

private def packedDistinct (i : ℕ) : ℕ :=
  let block : ℕ := match i / 32 with
    | 0 => 0x1540000000000000128000000000000010000000000000000de00000000000000c000000000000000a5000000000000008e000000000000007a00000000000000680000000000000059000000000000004c00000000000000400000000000000036000000000000002e00000000000000260000000000000020000000000000001b00000000000000160000000000000012000000000000000f000000000000000c000000000000000a0000000000000008000000000000000600000000000000050000000000000004000000000000000300000000000000020000000000000002000000000000000100000000000000010000000000000001
    | 1 => 0x3a0000000000000034520000000000002f2c0000000000002a80000000000000264000000000000022680000000000001eed0000000000001bc400000000000018ea0000000000001656000000000000140000000000000011e600000000000010010000000000000e4a0000000000000cc00000000000000b5e0000000000000a1e000000000000090000000000000008000000000000000718000000000000064a000000000000059200000000000004ec000000000000045900000000000003d6000000000000036000000000000002f8000000000000029c0000000000000249000000000000020000000000000001c00000000000000186
    | 2 => 0x4742200000000000416c0000000000003c0a000000000000371310000000000032800000000000002e492000000000002a6720000000000026d4600000000000238aa0000000000020840000000000001dbc0000000000001b2da0000000000018d420000000000016ac00000000000014b140000000000012e000000000000011358000000000000faea000000000000e483000000000000d002000000000000bd3e000000000000ac0e0000000000009c5a0000000000008e0000000000000080e000000000000074e700000000000069fa000000000000600000000000000056ea0000000000004ea40000000000004718000000000000403c
    | 3 => 0x38d862000000000034c003000000000030efae00000000002d62c000000000002a14c2000000000027017c00000000002425200000000000217c0000000000001f02a200000000001cb5ea00000000001a92d1000000000018967c000000000016be6000000000001508000000000000137106000000000011f75e000000000010990000000000000f540000000000000e26ae00000000000d0f6200000000000c0c8800000000000b1cc400000000000a3eba0000000000097120000000000008b2de00000000000802d80000000000076002000000000006c9790000000000063e56000000000005bdc00000000000054700000000000004d95c
    | 4 => 0x222dc200000000001ff3dea0000000001ddd95a0000000001be8c400000000001a13655000000000185b97600000000016bf906000000000153da0000000000013d43380000000001281cc00000000001145002000000000101c8000000000000f070be0000000000e037640000000000d10a730000000000c2d9420000000000b5941e0000000000a92c7800000000009d9474000000000092befe000000000088a00000000000007f2bf6000000000076580000000000006e1a1c00000000006668b800000000005f3ace000000000058881800000000005248a600000000004c7500000000000047064e000000000041f60000000000003d3de8
    | 5 => 0x10c1d380000000000fc0b8ce000000000ece72c0000000000dea2e5a000000000d13246b000000000c489800000000000b89d632000000000ad63638000000000a2d180000000000098de4000000000008f80b6000000000086b06a40000000007e655960000000007697f760000000006f411b8000000000685a00500000000061dc4620000000005bc1e1600000000056051ae00000000050a09260000000004b8f2ec00000000046cc1e00000000004252d8e0000000003e1f1400000000003a2cc0000000000036780dc00000000032fd6000000000002fb94c80000000002ca8a0000000000029c850e000000000271580c000000000248d800
    | 6 => 0x706b0474000000006a241e0b000000006433ceb4000000005e9596260000000059452d2800000000543e8372000000004f7dbe06000000004aff33000000000046bf67c00000000042bb0fa0000000003eef082e000000003b5857980000000037f42bb40000000034bfd6890000000031b8cd0c000000002edca65e000000002c2918a200000000299bf80000000000273336000000000024ecdec00000000022c718200000000020c02140000000001ed65006000000001d081062000000001b53e4000000000019b860020000000018342c660000000016c603dc00000000156cb1a800000000142711360000000012f40e000000000011d2a1a0
    | 7 => 0x2999a46ea0000000276a9640000000002557eb15a000000023603e000000000021823b00a00000001fbc9e60000000001e0e33c0000000001c75d577a00000001af26c00300000001982ed23c000000018265b6da000000016dbc5ae2000000015a24640000000001479028c00000000135f2aa0000000001253f887800000001156afe22000000010669d89c00000000f8316fd200000000eab7a06000000000ddf2c6be00000000d1d9b70000000000c663b80000000000bb887f4600000000b14029b400000000a7833756000000009e4a880000000000958f54c0000000008d4b2c42000000008577f008000000007e0fce8000000000770d4000
    | 8 => 0xde3ca2e3b0000000d330f049c0000000c8ad6f0120000000beabc3b000000000b525dcc360000000ac15eee480000000a3767200000000009b421e80000000009373ea2c000000008c07058f2000000084f6d98c000000007e3f049a8000000077db58800000000071c7d835200000006c00b5746000000066824ebba000000061492d79400000005c5203e0e00000005799ab3000000000531d2217800000004ed98ad0000000004acc29984000000046f26353200000004349bbd5e00000003fcfd498000000003c826b8000000000395f596400000000366490e49000000033901d63e000000030e021b2000000002e52d70d800000002be68c3fc
    | 9 => 0x1abeeed20000000019718be66a0000001833e6b000000000170546adf200000015e4fb900400000014d25ce00400000013ccc9a55600000012d3a8144000000011e6654200000000110474d320000000102d50b48a0000000f6078d9280000000e9d72f1a8
    | _ => 0
  (block >>> (64 * (i % 32))) % 18446744073709551616

private def packedPrime (i : ℕ) : ℕ :=
  let block : ℕ := match i / 32 with
    | 0 => 0x830000000000000000000000000000007f000000000000000000000000000000710000000000000000000000000000006d0000000000000000000000000000006b00000000000000000000000000000067000000000000000000000000000000650000000000000000000000000000006100000000000000000000000000000059000000000000000000000000000000530000000000000000000000000000004f0000000000000000000000000000004900000000000000000000000000000047000000000000000000000000000000430000000000000000000000000000003d0000000000000000000000000000003b000000000000000000000000000000350000000000000000000000000000002f0000000000000000000000000000002b00000000000000000000000000000029000000000000000000000000000000250000000000000000000000000000001f0000000000000000000000000000001d0000000000000000000000000000001700000000000000000000000000000013000000000000000000000000000000110000000000000000000000000000000d0000000000000000000000000000000b00000000000000000000000000000007000000000000000000000000000000050000000000000000000000000000000300000000000000000000000000000002
    | 1 => 0x13700000000000000000000000000000133000000000000000000000000000001250000000000000000000000000000011b00000000000000000000000000000119000000000000000000000000000001150000000000000000000000000000010f0000000000000000000000000000010d0000000000000000000000000000010700000000000000000000000000000101000000000000000000000000000000fb000000000000000000000000000000f1000000000000000000000000000000ef000000000000000000000000000000e9000000000000000000000000000000e5000000000000000000000000000000e3000000000000000000000000000000df000000000000000000000000000000d3000000000000000000000000000000c7000000000000000000000000000000c5000000000000000000000000000000c1000000000000000000000000000000bf000000000000000000000000000000b5000000000000000000000000000000b3000000000000000000000000000000ad000000000000000000000000000000a7000000000000000000000000000000a30000000000000000000000000000009d00000000000000000000000000000097000000000000000000000000000000950000000000000000000000000000008b00000000000000000000000000000089
    | 2 => 0x1fd000000000000000000000000000001f7000000000000000000000000000001f3000000000000000000000000000001eb000000000000000000000000000001e7000000000000000000000000000001df000000000000000000000000000001d3000000000000000000000000000001cf000000000000000000000000000001cd000000000000000000000000000001c9000000000000000000000000000001c1000000000000000000000000000001bb000000000000000000000000000001b7000000000000000000000000000001b1000000000000000000000000000001af000000000000000000000000000001a5000000000000000000000000000001a300000000000000000000000000000199000000000000000000000000000001910000000000000000000000000000018d000000000000000000000000000001850000000000000000000000000000017b000000000000000000000000000001750000000000000000000000000000016f00000000000000000000000000000167000000000000000000000000000001610000000000000000000000000000015d0000000000000000000000000000015b000000000000000000000000000001510000000000000000000000000000014b0000000000000000000000000000013d00000000000000000000000000000139
    | 3 => 0x301000000000000000000000000000002f9000000000000000000000000000002f5000000000000000000000000000002ef000000000000000000000000000002e7000000000000000000000000000002dd000000000000000000000000000002d7000000000000000000000000000002cf000000000000000000000000000002b3000000000000000000000000000002ab000000000000000000000000000002a5000000000000000000000000000002a10000000000000000000000000000029500000000000000000000000000000293000000000000000000000000000002870000000000000000000000000000028300000000000000000000000000000281000000000000000000000000000002770000000000000000000000000000026b000000000000000000000000000002690000000000000000000000000000025f0000000000000000000000000000025900000000000000000000000000000257000000000000000000000000000002510000000000000000000000000000024b000000000000000000000000000002410000000000000000000000000000023b0000000000000000000000000000023900000000000000000000000000000233000000000000000000000000000002230000000000000000000000000000020b00000000000000000000000000000209
    | 4 => 0x48b0000000000000000000000000000047f000000000000000000000000000004690000000000000000000000000000045d00000000000000000000000000000455000000000000000000000000000004430000000000000000000000000000043f00000000000000000000000000000427000000000000000000000000000004250000000000000000000000000000041b0000000000000000000000000000040900000000000000000000000000000407000000000000000000000000000003fd000000000000000000000000000003fb000000000000000000000000000003f5000000000000000000000000000003e5000000000000000000000000000003df000000000000000000000000000003cb000000000000000000000000000003b9000000000000000000000000000003b3000000000000000000000000000003a10000000000000000000000000000038f0000000000000000000000000000038b000000000000000000000000000003770000000000000000000000000000035b0000000000000000000000000000035900000000000000000000000000000355000000000000000000000000000003470000000000000000000000000000033d0000000000000000000000000000033b0000000000000000000000000000032b0000000000000000000000000000031d
    | 5 => 0x65b00000000000000000000000000000649000000000000000000000000000006410000000000000000000000000000062f0000000000000000000000000000062b0000000000000000000000000000060d00000000000000000000000000000607000000000000000000000000000005f3000000000000000000000000000005e7000000000000000000000000000005cf000000000000000000000000000005c9000000000000000000000000000005ad000000000000000000000000000005ab000000000000000000000000000005950000000000000000000000000000058f000000000000000000000000000005810000000000000000000000000000056500000000000000000000000000000557000000000000000000000000000005510000000000000000000000000000052f0000000000000000000000000000052700000000000000000000000000000509000000000000000000000000000004ff000000000000000000000000000004fd000000000000000000000000000004eb000000000000000000000000000004cf000000000000000000000000000004cd000000000000000000000000000004c7000000000000000000000000000004bd000000000000000000000000000004a30000000000000000000000000000049d00000000000000000000000000000493
    | 6 => 0x8ef000000000000000000000000000008e1000000000000000000000000000008dd0000000000000000000000000000089b00000000000000000000000000000841000000000000000000000000000008230000000000000000000000000000080f00000000000000000000000000000805000000000000000000000000000007eb000000000000000000000000000007d3000000000000000000000000000007cd000000000000000000000000000007b50000000000000000000000000000079f0000000000000000000000000000079d0000000000000000000000000000078d0000000000000000000000000000078b000000000000000000000000000007730000000000000000000000000000076d000000000000000000000000000007610000000000000000000000000000074f0000000000000000000000000000072700000000000000000000000000000713000000000000000000000000000006fd000000000000000000000000000006f7000000000000000000000000000006f1000000000000000000000000000006d9000000000000000000000000000006cd000000000000000000000000000006c5000000000000000000000000000006a3000000000000000000000000000006a1000000000000000000000000000006850000000000000000000000000000067f
    | 7 => 0xbe100000000000000000000000000000bcf00000000000000000000000000000bc300000000000000000000000000000b9300000000000000000000000000000b8900000000000000000000000000000b7b00000000000000000000000000000b6500000000000000000000000000000b5d00000000000000000000000000000b5700000000000000000000000000000b4700000000000000000000000000000b1b00000000000000000000000000000ae500000000000000000000000000000a9f00000000000000000000000000000a8b00000000000000000000000000000a7500000000000000000000000000000a6f00000000000000000000000000000a61000000000000000000000000000009ef000000000000000000000000000009ad000000000000000000000000000009a90000000000000000000000000000099b0000000000000000000000000000098f0000000000000000000000000000098500000000000000000000000000000977000000000000000000000000000009710000000000000000000000000000095f000000000000000000000000000009590000000000000000000000000000094f0000000000000000000000000000092f0000000000000000000000000000092b0000000000000000000000000000092300000000000000000000000000000907
    | 8 => 0xfd100000000000000000000000000000fa700000000000000000000000000000fa100000000000000000000000000000f9500000000000000000000000000000f6b00000000000000000000000000000f6700000000000000000000000000000f4d00000000000000000000000000000f4700000000000000000000000000000f0d00000000000000000000000000000f0b00000000000000000000000000000edb00000000000000000000000000000e8700000000000000000000000000000e3b00000000000000000000000000000e2700000000000000000000000000000e0900000000000000000000000000000dff00000000000000000000000000000df300000000000000000000000000000dc700000000000000000000000000000d8d00000000000000000000000000000d8b00000000000000000000000000000d8100000000000000000000000000000d6900000000000000000000000000000d5500000000000000000000000000000d4f00000000000000000000000000000d3d00000000000000000000000000000d2b00000000000000000000000000000d1f00000000000000000000000000000d1300000000000000000000000000000cf700000000000000000000000000000cb300000000000000000000000000000c9500000000000000000000000000000c41
    | 9 => 0x16970000000000000000000000000000163d000000000000000000000000000015bb0000000000000000000000000000152b00000000000000000000000000001517000000000000000000000000000014bd0000000000000000000000000000149f0000000000000000000000000000147500000000000000000000000000001421000000000000000000000000000013ed000000000000000000000000000013df000000000000000000000000000013af00000000000000000000000000001381000000000000000000000000000013690000000000000000000000000000134f00000000000000000000000000001337000000000000000000000000000012c1000000000000000000000000000012b3000000000000000000000000000012af000000000000000000000000000012710000000000000000000000000000120d000000000000000000000000000011a500000000000000000000000000001183000000000000000000000000000011590000000000000000000000000000110b000000000000000000000000000010e7000000000000000000000000000010af0000000000000000000000000000108700000000000000000000000000001069000000000000000000000000000010510000000000000000000000000000100f00000000000000000000000000000fe9
    | 10 => 0x1ce100000000000000000000000000001c7300000000000000000000000000001c3d00000000000000000000000000001c0900000000000000000000000000001b9100000000000000000000000000001b7300000000000000000000000000001b6b00000000000000000000000000001b6500000000000000000000000000001b5500000000000000000000000000001b3b00000000000000000000000000001b2f00000000000000000000000000001ac900000000000000000000000000001a7b00000000000000000000000000001a5100000000000000000000000000001a3f00000000000000000000000000001a2d000000000000000000000000000019fd0000000000000000000000000000195b000000000000000000000000000019450000000000000000000000000000191b000000000000000000000000000018d9000000000000000000000000000018850000000000000000000000000000187700000000000000000000000000001867000000000000000000000000000017b3000000000000000000000000000017a50000000000000000000000000000179f0000000000000000000000000000177b00000000000000000000000000001727000000000000000000000000000016f9000000000000000000000000000016f7000000000000000000000000000016af
    | 11 => 0x2735000000000000000000000000000026650000000000000000000000000000261500000000000000000000000000002605000000000000000000000000000025b100000000000000000000000000002507000000000000000000000000000024850000000000000000000000000000244300000000000000000000000000002441000000000000000000000000000023c500000000000000000000000000002335000000000000000000000000000022630000000000000000000000000000221b000000000000000000000000000021f50000000000000000000000000000215f000000000000000000000000000021490000000000000000000000000000207d00000000000000000000000000002063000000000000000000000000000020470000000000000000000000000000203300000000000000000000000000001fe700000000000000000000000000001faf00000000000000000000000000001f9700000000000000000000000000001e8f00000000000000000000000000001e4900000000000000000000000000001dc500000000000000000000000000001db700000000000000000000000000001da700000000000000000000000000001da500000000000000000000000000001d9900000000000000000000000000001d9500000000000000000000000000001d09
    | 12 => 0x3ad500000000000000000000000000003a4b00000000000000000000000000003a13000000000000000000000000000039dd000000000000000000000000000037f7000000000000000000000000000036310000000000000000000000000000341b000000000000000000000000000033a3000000000000000000000000000032cf000000000000000000000000000032b70000000000000000000000000000325d00000000000000000000000000003145000000000000000000000000000030ef000000000000000000000000000030a90000000000000000000000000000305900000000000000000000000000002e6f00000000000000000000000000002e3300000000000000000000000000002e2500000000000000000000000000002d7100000000000000000000000000002d4900000000000000000000000000002d0700000000000000000000000000002ce900000000000000000000000000002c2300000000000000000000000000002bbd00000000000000000000000000002ba300000000000000000000000000002b2700000000000000000000000000002ab900000000000000000000000000002a73000000000000000000000000000029d70000000000000000000000000000293f000000000000000000000000000028f70000000000000000000000000000275f
    | 13 => 0x5bc900000000000000000000000000005b4b000000000000000000000000000059750000000000000000000000000000575f0000000000000000000000000000565f0000000000000000000000000000540d0000000000000000000000000000534b0000000000000000000000000000512500000000000000000000000000004fa500000000000000000000000000004f3f00000000000000000000000000004e3700000000000000000000000000004c0f00000000000000000000000000004bad000000000000000000000000000049b50000000000000000000000000000491900000000000000000000000000004801000000000000000000000000000047830000000000000000000000000000468d00000000000000000000000000004639000000000000000000000000000045e3000000000000000000000000000043eb00000000000000000000000000004339000000000000000000000000000041bf0000000000000000000000000000413b0000000000000000000000000000406700000000000000000000000000003fad00000000000000000000000000003ea100000000000000000000000000003e1100000000000000000000000000003cbf00000000000000000000000000003c5b00000000000000000000000000003bb900000000000000000000000000003afd
    | 14 => 0x95e30000000000000000000000000000926b00000000000000000000000000009241000000000000000000000000000091db0000000000000000000000000000914f00000000000000000000000000008f1500000000000000000000000000008e6300000000000000000000000000008ce300000000000000000000000000008bf700000000000000000000000000008945000000000000000000000000000086d10000000000000000000000000000827b000000000000000000000000000081a700000000000000000000000000007d3300000000000000000000000000007d0900000000000000000000000000007925000000000000000000000000000075fb00000000000000000000000000007507000000000000000000000000000074ab000000000000000000000000000073570000000000000000000000000000703300000000000000000000000000006d9900000000000000000000000000006d3f000000000000000000000000000068ff00000000000000000000000000006857000000000000000000000000000065e30000000000000000000000000000628d0000000000000000000000000000609d00000000000000000000000000005ffb00000000000000000000000000005e9f00000000000000000000000000005e5700000000000000000000000000005cbd
    | 15 => 0x1251d000000000000000000000000000116dd000000000000000000000000000114df00000000000000000000000000010e2b00000000000000000000000000010a71000000000000000000000000000106d90000000000000000000000000000f7910000000000000000000000000000f0d30000000000000000000000000000edbb0000000000000000000000000000e92d0000000000000000000000000000e4b50000000000000000000000000000dcb70000000000000000000000000000d2890000000000000000000000000000cfcd0000000000000000000000000000cd250000000000000000000000000000c3b50000000000000000000000000000bd6b0000000000000000000000000000bbf90000000000000000000000000000b8cd0000000000000000000000000000b69f0000000000000000000000000000b5690000000000000000000000000000b5670000000000000000000000000000ae490000000000000000000000000000ac450000000000000000000000000000aac50000000000000000000000000000aa170000000000000000000000000000a3ff0000000000000000000000000000a24d0000000000000000000000000000a0df00000000000000000000000000009f6d0000000000000000000000000000975b0000000000000000000000000000970d
    | 16 => 0x2748b000000000000000000000000000264f100000000000000000000000000024ea1000000000000000000000000000245ff00000000000000000000000000023d830000000000000000000000000002208100000000000000000000000000021c2b0000000000000000000000000001e6e30000000000000000000000000001d3770000000000000000000000000001c4a10000000000000000000000000001b9110000000000000000000000000001af8d0000000000000000000000000001ad130000000000000000000000000001a69b00000000000000000000000000019f6d0000000000000000000000000001962100000000000000000000000000018fd700000000000000000000000000018a870000000000000000000000000001875d000000000000000000000000000183bb000000000000000000000000000179bf0000000000000000000000000001653d000000000000000000000000000164f50000000000000000000000000001636100000000000000000000000000015bb100000000000000000000000000014ebb00000000000000000000000000013af5000000000000000000000000000135e50000000000000000000000000001304b00000000000000000000000000012e2f00000000000000000000000000012c8f00000000000000000000000000012701
    | 17 => 0x51fc10000000000000000000000000005126900000000000000000000000000050fe90000000000000000000000000004f4cb0000000000000000000000000004d7950000000000000000000000000004c73b0000000000000000000000000004c0b10000000000000000000000000004bad900000000000000000000000000049ff90000000000000000000000000004875d0000000000000000000000000004816700000000000000000000000000046f750000000000000000000000000004610500000000000000000000000000043a0f0000000000000000000000000003ce270000000000000000000000000003cde50000000000000000000000000003cdc7000000000000000000000000000394e1000000000000000000000000000392d500000000000000000000000000037b9b0000000000000000000000000003426d000000000000000000000000000322c30000000000000000000000000003132d000000000000000000000000000308690000000000000000000000000002fc930000000000000000000000000002dae70000000000000000000000000002c0d50000000000000000000000000002b9a500000000000000000000000000029d8b000000000000000000000000000297a100000000000000000000000000028adb000000000000000000000000000288d3
    | 18 => 0x9c7550000000000000000000000000009658d00000000000000000000000000094c0900000000000000000000000000093e8d00000000000000000000000000091507000000000000000000000000000914d70000000000000000000000000008fd97000000000000000000000000000854470000000000000000000000000007e49300000000000000000000000000075f9d0000000000000000000000000007437b000000000000000000000000000712270000000000000000000000000006f8f50000000000000000000000000006e2cd0000000000000000000000000006e1eb0000000000000000000000000006d6390000000000000000000000000006afe10000000000000000000000000006aca500000000000000000000000000069a6d00000000000000000000000000066181000000000000000000000000000642f100000000000000000000000000062783000000000000000000000000000620810000000000000000000000000005ec430000000000000000000000000005a5d50000000000000000000000000005a4810000000000000000000000000005a2650000000000000000000000000005533f00000000000000000000000000054bab0000000000000000000000000005426900000000000000000000000000053855000000000000000000000000000534b3
    | 19 => 0x12b0a5000000000000000000000000001102490000000000000000000000000010ebe700000000000000000000000000106fd3000000000000000000000000001064d500000000000000000000000000105229000000000000000000000000001034db000000000000000000000000000fe2ff000000000000000000000000000f5ac7000000000000000000000000000f0dd5000000000000000000000000000f0301000000000000000000000000000ef82d000000000000000000000000000e4b23000000000000000000000000000ddb69000000000000000000000000000d7bb7000000000000000000000000000d1c57000000000000000000000000000cc829000000000000000000000000000cb14d000000000000000000000000000c0ead000000000000000000000000000bfd73000000000000000000000000000bd887000000000000000000000000000bd355000000000000000000000000000bc107000000000000000000000000000b5295000000000000000000000000000b1739000000000000000000000000000b05bb000000000000000000000000000af1ed000000000000000000000000000a6181000000000000000000000000000a5437000000000000000000000000000a1197000000000000000000000000000a05c10000000000000000000000000009f39d
    | 20 => 0x28918d0000000000000000000000000025651900000000000000000000000000244acf000000000000000000000000002333330000000000000000000000000021d3d50000000000000000000000000020fe490000000000000000000000000020a7a50000000000000000000000000020984300000000000000000000000000201e45000000000000000000000000001e01a3000000000000000000000000001d9b45000000000000000000000000001d94cd000000000000000000000000001ca059000000000000000000000000001c2ff1000000000000000000000000001b1a45000000000000000000000000001a9cbf000000000000000000000000001a0b2d0000000000000000000000000018f9950000000000000000000000000016d7d90000000000000000000000000015e9cf0000000000000000000000000015d3a90000000000000000000000000015cd21000000000000000000000000001535b30000000000000000000000000014d3550000000000000000000000000014a86f00000000000000000000000000148a5f00000000000000000000000000143fa5000000000000000000000000001418630000000000000000000000000013d90f00000000000000000000000000137237000000000000000000000000001319cf0000000000000000000000000012be15
    | 21 => 0x691e790000000000000000000000000063a06100000000000000000000000000632d61000000000000000000000000005f2e05000000000000000000000000005caae100000000000000000000000000594ed700000000000000000000000000587b9300000000000000000000000000575dbb0000000000000000000000000051c713000000000000000000000000005088cd000000000000000000000000004ed25b00000000000000000000000000466e1700000000000000000000000000440e9f00000000000000000000000000429fd100000000000000000000000000414ea1000000000000000000000000003f277d000000000000000000000000003e60a1000000000000000000000000003dd56d000000000000000000000000003b2f61000000000000000000000000003abf590000000000000000000000000038c1e90000000000000000000000000035f18b000000000000000000000000003546230000000000000000000000000034c92d000000000000000000000000003480a7000000000000000000000000003043ab000000000000000000000000002ff5cd000000000000000000000000002d2641000000000000000000000000002cd473000000000000000000000000002b98ef000000000000000000000000002950c90000000000000000000000000028ffc1
    | 22 => 0x17643c1000000000000000000000000017082a90000000000000000000000000164e76f0000000000000000000000000157ed03000000000000000000000000013305a7000000000000000000000000012ddd23000000000000000000000000012b28c1000000000000000000000000012325e1000000000000000000000000011ad619000000000000000000000000011ab0cb00000000000000000000000000d9e86b00000000000000000000000000d9b0c100000000000000000000000000d85ab900000000000000000000000000d6128700000000000000000000000000c9183500000000000000000000000000a7ac9d00000000000000000000000000a4fbb500000000000000000000000000a2944f00000000000000000000000000a20bd7000000000000000000000000009daa61000000000000000000000000009c2cfb0000000000000000000000000097a4830000000000000000000000000096ee910000000000000000000000000090d591000000000000000000000000008cf6350000000000000000000000000082f5f1000000000000000000000000007f06c1000000000000000000000000007baadb000000000000000000000000007a287d00000000000000000000000000707479000000000000000000000000006e4913000000000000000000000000006c23c3
    | 23 => 0x7988e1500000000000000000000000006a4e225000000000000000000000000066a02b300000000000000000000000005eee53300000000000000000000000005ce7fa100000000000000000000000005a635e9000000000000000000000000053695a3000000000000000000000000051e8c0d00000000000000000000000004fa5b8900000000000000000000000004fa581f00000000000000000000000004f715e300000000000000000000000004afcd31000000000000000000000000049ef397000000000000000000000000047c9ac70000000000000000000000000393332f000000000000000000000000038af16100000000000000000000000003584e7500000000000000000000000003519a09000000000000000000000000034d47e10000000000000000000000000325b57d000000000000000000000000031e5e6300000000000000000000000002fd87c700000000000000000000000002cf1b41000000000000000000000000028460d1000000000000000000000000027d838300000000000000000000000002551bf7000000000000000000000000020dc9f50000000000000000000000000204476b00000000000000000000000001ecfb6f00000000000000000000000001e3d50700000000000000000000000001ccedf900000000000000000000000001cac80f
    | 24 => 0x2263087300000000000000000000000021242a910000000000000000000000001e0c47450000000000000000000000001cc2d5c70000000000000000000000001bd08bad000000000000000000000000199171cd000000000000000000000000185fec0100000000000000000000000016f365e900000000000000000000000015398c77000000000000000000000000151cd1a100000000000000000000000014cde60b000000000000000000000000141103a300000000000000000000000010b166bd0000000000000000000000000ec771110000000000000000000000000d8c7f210000000000000000000000000cafbe7d0000000000000000000000000c40de2d0000000000000000000000000ba094e50000000000000000000000000b56fe2b0000000000000000000000000b285b570000000000000000000000000ac9e76f0000000000000000000000000a74e6470000000000000000000000000a3d181b0000000000000000000000000a0c60c100000000000000000000000009f7374100000000000000000000000009b71f9900000000000000000000000009755263000000000000000000000000092aa4c900000000000000000000000008fa54b500000000000000000000000008d6304700000000000000000000000008ad773100000000000000000000000007f0f153
    | 25 => 0x80c7253700000000000000000000000077486923000000000000000000000000755675a100000000000000000000000074957b2d0000000000000000000000006e92a0ad0000000000000000000000006affc1450000000000000000000000006ae16e6100000000000000000000000067d994010000000000000000000000005a635e8100000000000000000000000052d90a0d00000000000000000000000051b0f95f0000000000000000000000004db123bd0000000000000000000000004a12b189000000000000000000000000491fc401000000000000000000000000477fffad0000000000000000000000004600624f000000000000000000000000391eb9bf0000000000000000000000003836bffd00000000000000000000000035ddfc3f0000000000000000000000003365a29b00000000000000000000000032bef9f500000000000000000000000032be5a1f000000000000000000000000314690710000000000000000000000002fa5a7ed0000000000000000000000002ee9ca1b0000000000000000000000002d8dfd990000000000000000000000002d5bf8ad0000000000000000000000002ca16d5d0000000000000000000000002930ed8f00000000000000000000000028910281000000000000000000000000288206dd00000000000000000000000024f89bbd
    | 26 => 0x1ba7726a5000000000000000000000001b5e4ab89000000000000000000000001a92fcd110000000000000000000000018aa1dca9000000000000000000000001547ad77700000000000000000000000150b839c90000000000000000000000014fdd74ef0000000000000000000000013ed8dc1b0000000000000000000000013c8317470000000000000000000000013c77d9f10000000000000000000000013461cf9d000000000000000000000001203464bf0000000000000000000000011bb7534300000000000000000000000117eda06100000000000000000000000116743e41000000000000000000000001142d62b100000000000000000000000112db194100000000000000000000000105bad9f3000000000000000000000000faab9121000000000000000000000000ecb42c6d000000000000000000000000da02cbfd000000000000000000000000d82ae72f000000000000000000000000c1d0a901000000000000000000000000c12d05b9000000000000000000000000ac9102a50000000000000000000000009968aac900000000000000000000000097e2508100000000000000000000000095f973cd000000000000000000000000954387370000000000000000000000009422055100000000000000000000000085a1b3e90000000000000000000000008373d10b
    | 27 => 0x98d03c9bb0000000000000000000000095ecb324b0000000000000000000000089f009a410000000000000000000000086ba24893000000000000000000000007eaa392a3000000000000000000000007b3786a15000000000000000000000007135ac8ff000000000000000000000007134e55eb0000000000000000000000069f4180850000000000000000000000062fc2fc9100000000000000000000000625d7f4f900000000000000000000000610195441000000000000000000000005b95c808f0000000000000000000000058ea2a901000000000000000000000004f60f32d1000000000000000000000004ea9275d9000000000000000000000004d1368fdd0000000000000000000000048cdc0ed3000000000000000000000004364c5f21000000000000000000000003f85b6c79000000000000000000000003824e873f000000000000000000000003812f07370000000000000000000000033370b1e1000000000000000000000002ffa9acd5000000000000000000000002b9fed9ab000000000000000000000002b804b82f00000000000000000000000295789fd900000000000000000000000291e842330000000000000000000000024caf030f000000000000000000000002369e6471000000000000000000000001bfa31821000000000000000000000001bd255e41
    | 28 => 0x3207a06cd5000000000000000000000031009f998700000000000000000000002e93ce5ca100000000000000000000002d90397c1f00000000000000000000002b45bde1e1000000000000000000000025787b0f51000000000000000000000024f65e3561000000000000000000000024d2daa6f1000000000000000000000023203f1915000000000000000000000022582b0355000000000000000000000020c06ad48100000000000000000000001903d0366b000000000000000000000017c9155921000000000000000000000016c4a5ea95000000000000000000000016353e080100000000000000000000001435a9c381000000000000000000000012c5fae221000000000000000000000012bc6a1a450000000000000000000000123584604d000000000000000000000011c203ac23000000000000000000000011641aa58f00000000000000000000000fb4b798bf00000000000000000000000f01e077f300000000000000000000000e0d89bf0100000000000000000000000de1e5932f00000000000000000000000cfdfc733b00000000000000000000000b5d2a559d00000000000000000000000ac7db7a3d00000000000000000000000a7f0e2edb00000000000000000000000a7eeba77900000000000000000000000a21bdf3b700000000000000000000000a14f68611
    | 29 => 0xf80d3bf1010000000000000000000000ec80ee56c30000000000000000000000dc1b5749810000000000000000000000c77ce68b1d0000000000000000000000be29fd11410000000000000000000000b57cd533ef0000000000000000000000b364093c050000000000000000000000a8b8ba40ef0000000000000000000000a82f9bdaa90000000000000000000000a0621206d1000000000000000000000084ed27b0030000000000000000000000722482cd4d00000000000000000000007071865b8500000000000000000000006141124b010000000000000000000000579ceaa08d000000000000000000000056ee43673500000000000000000000004f32c80aa300000000000000000000004d161982e100000000000000000000004ce1bad09500000000000000000000004b93ff3281000000000000000000000046d778406300000000000000000000004598341f2d0000000000000000000000456fb681e1000000000000000000000045693390df0000000000000000000000424a11cd890000000000000000000000416fe4680900000000000000000000003a2ab7fc57000000000000000000000039124166a7000000000000000000000035220fe14f000000000000000000000035202dce0500000000000000000000003385868d61000000000000000000000032f4cb270f
    | 30 => 0x671155fc81d000000000000000000000634b5ce8d01000000000000000000000629c532c2a10000000000000000000006241407d8310000000000000000000005ce3d0a36610000000000000000000004b1cc20d3db0000000000000000000004795ad4ced300000000000000000000045693390de100000000000000000000044dc3e3deab000000000000000000000442bb045aa10000000000000000000003dee716000100000000000000000000033ba039d80100000000000000000000030ae759e1d30000000000000000000002ffb1d46ff90000000000000000000002ca8483c9030000000000000000000002a2a926251f00000000000000000000029d3563fc2100000000000000000000024927bc58dd00000000000000000000023daca8df290000000000000000000001fa2a2ec2cb0000000000000000000001ed4a53d3410000000000000000000001db1fc5c9c10000000000000000000001cdb266b02f00000000000000000000019d8f7e74910000000000000000000001898a1de66300000000000000000000017fd8ea37fd00000000000000000000014b2b7b91c700000000000000000000014593a9bba3000000000000000000000121fa2e81e3000000000000000000000110bed45a9500000000000000000000010a38246a2f0000000000000000000000f9065b22bf
    | 31 => 0x228b6acc2201000000000000000000001fbc61b5e309000000000000000000001f1bdd3eef01000000000000000000001e81435edd4b000000000000000000001da094089401000000000000000000001bb4fb8ac56f000000000000000000001a3e082647150000000000000000000019d2975737fd0000000000000000000016dba51545e10000000000000000000015ddbf0636210000000000000000000015b9a1f000090000000000000000000015b0632c52050000000000000000000015ae372ccf490000000000000000000015503a333ac1000000000000000000001226b686924100000000000000000000117169f9a9a10000000000000000000011185eb1254900000000000000000000109c5a99bab1000000000000000000000ec8439270e1000000000000000000000de6da02b061000000000000000000000db36c70a3a1000000000000000000000d4619407c21000000000000000000000d3fc6b8262d000000000000000000000cc8f1f43efd000000000000000000000cbe40928c4f000000000000000000000b92d4ae8209000000000000000000000ad7bdbcf009000000000000000000000a5a72e538210000000000000000000009f8afdf968b000000000000000000000943af856f610000000000000000000008ae62ba5e71000000000000000000000878b2ecd1e1
    | 32 => 0xb202faccd74300000000000000000000ae2b89fedc4100000000000000000000a5cdde9b6b6b0000000000000000000098212f8e1b05000000000000000000008dc5d63dd6b900000000000000000000820ed29fb6890000000000000000000078983743764d0000000000000000000077f81b787371000000000000000000005cb0835c84e1000000000000000000005aebcbff5131000000000000000000005a5ef28e00670000000000000000000053691c10224700000000000000000000535f918980010000000000000000000052c8aaec11f1000000000000000000004cc85344eb0b0000000000000000000049deca17779100000000000000000000463f45b04da1000000000000000000004493b7809dad000000000000000000003df4387c2fe1000000000000000000003c810b15e781000000000000000000003bcdfda12101000000000000000000003a354a2c94f90000000000000000000039e40c3bf497000000000000000000003808cdc9e9bd0000000000000000000037553c1457ff000000000000000000003416505e36a7000000000000000000002ee620626cb1000000000000000000002d81490570250000000000000000000026e4b0cf86fd00000000000000000000250869b7ec6300000000000000000000239c269085d500000000000000000000239ac97c9af3
    | 33 => 0x416f699011001000000000000000000041626bc1a9e51000000000000000000040ea0c75d46f700000000000000000003e66c6a83ff21000000000000000000036a531ff57ec1000000000000000000035804a8ac96010000000000000000000306c48c637c1900000000000000000002ce6605cb9cb90000000000000000000297a2613c4fad000000000000000000027f145c66bcfd0000000000000000000241cbca393c0f0000000000000000000222504f1e6a0100000000000000000001f29259ab672700000000000000000001ea4346e91a4900000000000000000001ac941a12016100000000000000000001a5c867b685070000000000000000000183d5c0f2c41f0000000000000000000162cba824e28b00000000000000000001483841fbb401000000000000000000012c8a35283601000000000000000000011ac7c6b149d1000000000000000000010af474b669f10000000000000000000105884c82a4d100000000000000000000f478e9aabe3100000000000000000000f1e87f01bfef00000000000000000000de327a4f8a4d00000000000000000000d2e6122e400100000000000000000000d0594178da9d00000000000000000000ceec15302c9700000000000000000000ccf84c25b57d00000000000000000000c105bdb080ff00000000000000000000b78742b75f59
    | 34 => 0x10c8da021436df00000000000000000010b27033d656010000000000000000000fd640f1275e690000000000000000000fa5eb178e9c510000000000000000000e723be09d30e10000000000000000000e0369b212b8630000000000000000000d84d20ea673a10000000000000000000d493c158cbbd10000000000000000000c8590d7fed3eb0000000000000000000c4ae26ba6c2410000000000000000000c0bf52c7e011b0000000000000000000ba2386aded6a70000000000000000000ae54979da52e10000000000000000000aa0c044b596350000000000000000000a4b84aeeaa501000000000000000000094ca616a301ef000000000000000000091b9ea89a0fcd00000000000000000008e9ee69552f4100000000000000000008c1bd9aa22247000000000000000000085d1c96bb2c0100000000000000000007eb6865f0ab9b00000000000000000007ccf7247ebb790000000000000000000732865882354300000000000000000006be8ff96ccaf9000000000000000000066dbfc1b9ed9100000000000000000006683976d3aba9000000000000000000060c7ae2e20f3d00000000000000000005ccacf2308c91000000000000000000058fd3fa0897790000000000000000000547981a1092710000000000000000000494ce18485de10000000000000000000453c5f06c0b85
    | 35 => 0x7626b8e40d97c70000000000000000006f41dcc00689410000000000000000006c53cb863fd8190000000000000000006b3ad4d749500100000000000000000066d095a0fb65410000000000000000005eff7b654b0ac100000000000000000059b6cab05df80100000000000000000052c937ceb8f7f10000000000000000004eb6edef2363610000000000000000004b21650ff8f77d000000000000000000486c8208c62bff00000000000000000046755a2cf662a100000000000000000040f85d5a81199d0000000000000000003cfd41c84b70010000000000000000003a503d5bb5c12b000000000000000000368a22d2f6735100000000000000000035876fe5de4e5b000000000000000000343fb7114fac510000000000000000002e1731063c8d610000000000000000002db1d7755d3d0100000000000000000021d15f0b0ab9f10000000000000000002037c225e6b92d0000000000000000001f3986e1e92e7d0000000000000000001e12b93dfd44650000000000000000001bd7272c6e4f210000000000000000001a64dc9fb0cb710000000000000000001a34bb0029da3b0000000000000000001906154a43de03000000000000000000154072341224dd000000000000000000151673aa959d0900000000000000000013f9b15f6597f1000000000000000000115e6c2deb0201
    | 36 => 0x40d1b492ae587f300000000000000000405e6f291229b8d0000000000000000032571f5b388154d0000000000000000029191c4c23ef7330000000000000000027aa163271a41cf00000000000000000258b3c352b92a810000000000000000024353b6a66e80010000000000000000022e6a9409c83f21000000000000000002215aec6c199d01000000000000000001feea3a3f6d0a43000000000000000001c9ad55ea45cc51000000000000000001b6a8b61a9db681000000000000000001ad73792d795ad90000000000000000018688f38bd6e98900000000000000000181d21ef19dd141000000000000000001813b92105fc2010000000000000000017a77105108009b00000000000000000161e6f873fa7ed100000000000000000135f9f0d23771a1000000000000000001321507666cdbc1000000000000000000f7751ba720fbc1000000000000000000f6cfd71d8a4df1000000000000000000efcfb35660116b000000000000000000e0c9fd7ca2ba01000000000000000000c8f2c5732cdcfd000000000000000000be3b04f0ff70c9000000000000000000bbba9d4428e081000000000000000000ba8d73e0914b4b000000000000000000a0b7b9eb2833110000000000000000009cbb9ff47fcd210000000000000000008b6ded977db301000000000000000000785fca2141d841
    | 37 => 0x140669c899c626f1000000000000000010ef0cdeb88af00f000000000000000010c7319e94ce280100000000000000000fd7f8da24d0990100000000000000000f6e530bfa81caa700000000000000000ef857c41fe5a1b900000000000000000e2afbf53a7a622900000000000000000de692e8d5b384dd00000000000000000aa5e58ea2aa393f00000000000000000a599f50c762eb0100000000000000000a4e4a06a92debd1000000000000000009c9ad23a11846c1000000000000000009c051ece35c490100000000000000000903d000a3f34341000000000000000008d4a64f57d66d110000000000000000080c4726cffc0181000000000000000007fe2db5f3e9f701000000000000000007fe03a19d245ee1000000000000000007f6611c2b59bd67000000000000000007e68e2af37f2c01000000000000000007b7f6a4523b2771000000000000000006f93cbe96957b01000000000000000006d27489c9c47d01000000000000000005c50af0b6f2dc510000000000000000059fa1c5b39907910000000000000000059f111ae7ea80a1000000000000000004b871fb936142bd000000000000000004b30367b03b10010000000000000000048e7689887c68f10000000000000000046227a903c4e801000000000000000004512c3d03fa79610000000000000000044aef40514d6281
    | 38 => 0x16d98941da90f935100000000000000016145155b27bdc12100000000000000015af2cf38cdc89c4100000000000000011d4c0c7054836951000000000000000116bf1ffe811b08170000000000000000ec01d9fdcb9996990000000000000000d05f7942e4c523330000000000000000bfd917145fd5840d0000000000000000bbe9294a288ae68100000000000000007ccc40b2e9fe17c10000000000000000749576998ba143df000000000000000068f817bf2bbfcdf100000000000000005989698f4de02d7900000000000000004a6aed0b56228e010000000000000000482c72862c9c3f0100000000000000003d14eac37f7b02e500000000000000003a43c3f7041c017f0000000000000000398cd27d7cf8e0a90000000000000000360c7cc655d5a7c10000000000000000330ac534c4fe3d71000000000000000027527f04025ec9c10000000000000000256cc85eb1649d910000000000000000225b747dbc246fc900000000000000001fdba6aeb6f92c1f00000000000000001b9272102ae4c9b300000000000000001ae09c74c439601b00000000000000001942d4e4d2ec461f000000000000000018fdd474c15af0f5000000000000000018cf53696a1d9b9f00000000000000001727e3ecf6b176510000000000000000170af505fffe03010000000000000000151dca67761664b7
    | 39 => 0x2f5bac38300251b3cd000000000000002e963549abda48c30100000000000000231932e1ecd80cb6cb000000000000001ffc5f714ac903b961000000000000001ddbf24ff26578d33f000000000000001d89a719ebdc52fc81000000000000001a29a29ef70b11715100000000000000108ac081e7f336df7d000000000000000f415ed123020ea061000000000000000e79c39133c5fd1149000000000000000e478ad90e6036a1f1000000000000000d1c145bbc58d2fe81000000000000000cfd59f6c7ab24e871000000000000000bab3f37e7d1fe7587000000000000000a05c41ebc2ca683d100000000000000076d1af277634ad73700000000000000071f727b722a4c0f61000000000000000618543a2c37d484f10000000000000005a30ac0b1def8e2810000000000000004f8a6495427511dcf0000000000000004996e9e2c4969d8f3000000000000000448d01f9970e5cb810000000000000004234f16174c7ed5ad00000000000000032e730fb798a2870f0000000000000002cb24c25d75eaec6500000000000000024f6bf438ec1f26b700000000000000022f0832801e5dbb3f000000000000000225e35b9ff9156dd500000000000000022511fa95be70f3810000000000000001e66b48eca118ff110000000000000001d89aed76b1722c410000000000000001c7407e645146b847
    | 40 => 0x184ce890dc2eab0175110000000000000f15a4333d4d6d6184690000000000000deebe8e1f27601dd9650000000000000cf6c75127115b9c303900000000000006803bf8cc33a32e064100000000000005aa8f537e32d8db7d8b0000000000000494227a8ba7e76f6ca70000000000000417f4869dd22fe53ab90000000000000413ab33fdc9ad88fe41000000000000035c4f32643087e5cd4100000000000002d22bf3c4606b29dbd100000000000002acd4a8fded1ce4a5d900000000000001fe6c7e57ae20420d43000000000000013f21e5cce9741a4241000000000000012907dccc112b950f5100000000000000dcc6fb91b2b7cfe26700000000000000c51fbabb3d0f90460100000000000000afbf071935829a0f0100000000000000aa2d4deaa2d4dd590100000000000000a94e3c4841bc2dfcb1000000000000009536e891d200e28e13000000000000008fac10dc537d8b3e01000000000000008d47c7ace1cbf1d3ad00000000000000799e392e659b382e2900000000000000688f11012036374581000000000000006753852a62b7519b8f000000000000005c412bda3852e00f49000000000000005972dbeb28a03f4de1000000000000005058e947b5871974b1000000000000003ab25934ce4bd2a5c100000000000000341c1028918f10fa0100000000000000308940d85009690341
    | 41 => 0x20299009ad672f17ca97edd923b01000002acda2af98764509ca6a21b2f5f00000000658abaa6b53b80bfbdfb4921000000001ec870dcfaaa62f9866f74d50000000009be9aa02ec013cf667dc8f70000000003decaec419eba7b9b538e0100000000030f2307fc2f6136d87de2310000000002cc506a503e11c81c603f0f000000000125e2dad52b736988100bb900000000006552be89aea51398058d3500000000005932adee6c8deec334580100000000005439c518cd30e32793e2c100000000002fadbff5545a543b977b7700000000002f9fa3eb2a32565f7565c100000000002daaa50ee3dd2e890a71710000000000096b310b6be75901d6a9f10000000000040c0292dab5eb3f1cb841000000000002c6c3a8cf1f50d5d79d410000000000018b981f36efce4b018a69000000000000cce22b11117da9fdc35d000000000000bedfcb8ae38424ae2461000000000000b58cae7d36faab8b999f0000000000009ea082498c09aab13349000000000000475db7e92909ba2cbe01000000000000432fcbcf4f23b7de2bf10000000000003dc5c5cbdeeff6c53a5b0000000000003bc13cb62690686104410000000000002bea3164bbd9e4f739e50000000000002a38264a1e939a40f515
    | _ => 0
  (block >>> (128 * (i % 32))) % 340282366920938463463374607431768211456

-- Each witness uses 8 bits for k and 11 for its prime-table index.

private def packedWitnessCode (i : ℕ) : ℕ :=
  let block : ℕ := match i / 32 with
    | 0 => 0x4c2109041d5205a1e0649e108b01cf4829140235c083f408fd830e90237e0a4640d0e841e8063ac0c67c14f8039ca0649816868253986a730d2840a1700895828e0042de0c32010a683058031b60a1180c4082039031460a1ac108b0385804086080740caf8480d0202206028083603008020520a0280c09020080301a08034100502004030060600c0c0081001020000000000000000000
    | 1 => 0x7ea4abc81e1296bcf1f6ea26d9045b5892b9046661a9b8096302a8b035840aa000d9386b080a54208948098f86acf0658e0c9880da709339106b426ba0256c8429e054f00890c0d7485271045780ea3415a109ab60766c249e8154b832510457610a981d4f83a11035a814ac42128029dc025e61c898116285283076e43a97019c3102c80b51410890155e85a42063ee086d80d06829a803
    | 2 => 0x82038f344da803b1e0471818e002dc50634a0770e18ce819e50a3210594274e2c35bf86340076f818c6c15b685b0f046ac12c2c11a884b45086c014c4c16049033d086c416c74199b842fa046de1ada031c287b01056c618bfc15f50f2fe056220cbec1591042d30398092f7875fd913e51f6cc1cca4256f822af0281e4cd5c35bc88ad60484e56adc0d9905b190962c12b7815f491b0708
    | 3 => 0x76c12e701e0f0ab70047cc1ee601e391136c047da20eec2a4d1536904a48cf31cce288f3ac0973210e101a1f0e3fe139445d1c091e406b5d047ba20e4c21e286b5b0482e2ecac09b8833250278e1cef836188e4231a72212d2411f209bb70d6aa0acb00e068c34f059586b258c1cd05b4b0572014dd021a382b1c0368c0ac680e1f913a70d90c5f1f0b65e9db4d0665008c000a098e3d514
    | 4 => 0x90a370142e3f8d4190d9a0531204e1e893f20a88626f6c221d0938802882270c845ec043a80491c3f0d849da02ba4047a810df40a6495438138ce32de009dc833ad057860eea8166917383039a65efe83614893a10586828e7416230bbe70ca4abd42921cb02b730377e10d940a168a3e00c902431806dd103392057dc1cd780a0d89bcb0a7fe20ea41dfe883bd0981c24d500a260dbb208
    | 5 => 0x9c64d0ec2e3888c2a098501300c1a7494c01069162b0281e6f133e8059b44b2c06e7d18c5a0f99a4312c3a588e3d9048ca230602605843f006948370b02e500dbc10395e3b29c726a12c9b1aa75113d0c69a385063979808ee00e7015bc9049323717849e902bc60489a22fd8224a0dc210c81814fc4222e89c160b878210482e17073eb087ee12ef01224893ba04a3e9f44509cf81b9402
    | 6 => 0x9f84d2243a6b8dc5c09a72d9414aa9bb145809968290000e590a46b0b9ea4b39c828797414048cc17044127b934c8189be3f068167611c3307986311bc362204c30079722f0bc1e7090c4e0a8b2170801a7b144dc20a44852e8627c14bfc049262702016688ec640da266d2dc623106bf3048aa190741e0e03bd30298236f440a28064420ba58a4f680dfc02bd703a16693c8ae0a83bf405
    | 7 => 0x9201516c164f8646906a2c5325c2e678948c0aa0443148165687477088c60d13c16710c4880a9882312816778e46807a3a613a06a941d4ee1c9da391b0229aac49c0d994270900e4005435048fc1507c0e570847b0a8f4151b82679904a9109762523c3695204fb2388a0d0dc16949f5213892a1d0ac125b094790b9e0411e02e1302402028e817088128b98cce178c21314c227f93c9e11
    | 8 => 0xa40533f462788ac7504984172ac269195d0e1d9cc252fc2e720947d059501317c0e98a14b30aa4e6136c4689104cb0d8ec0b15c0e4c0445403a77094b9068d9350c1fa20412f8328c12cc50d9221121c1e820f48407a6c9f4c10e4183c4703a2a4b424827f0ecc60ea1a4342082818fcb80d9f23928c2e6b0945604a70af478b2728b48d09a3859208228a13c3903a669522826528647307
    | 9 => 0x2979d4d80da34413ac46808bcea11a0e334005e8c904cc0b978131b40e9598cd90ea4c5935436969b4aa08a79394c8fe4e83c6a0396a13298226e8849206
    | _ => 0
  (block >>> (38 * (i % 32))) % 274877906944

private def packedWitnessRow (i : ℕ) : WitnessRow :=
  let w := packedWitnessCode i
  ((w % 256, (w >>> 8) % 2048), ((w >>> 19) % 256, w >>> 27))

private def packedPrimeAt (i : ℕ) : ℕ :=
  if i < 1341 then packedPrime i else 2

private theorem packedLookup_eq_get {f : ℕ → ℕ} {t : Array ℕ}
    (h : (List.range 301).map f = t.toList) {i : ℕ} (hi : i < 301) :
    f i = A238577.get t i := by
  have he := congrArg (fun l : List ℕ => (l[i]?).getD 0) h
  simpa only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
    Array.getElem?_toList, A238577.get] using he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem packedOrdinary_eq :
    (List.range 301).map packedOrdinary = ordinaryTable.toList := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem packedDistinct_eq :
    (List.range 301).map packedDistinct = distinctTable.toList := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem packedPrime_eq :
    (List.range 1341).map packedPrime = certificates.map Prod.fst := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem packedRows_ok :
    witnessRowsOk packedOrdinary packedDistinct packedPrimeAt packedWitnessRow = true := by
  decide +kernel

private theorem packedPrimeAt_sound (i : ℕ) : (packedPrimeAt i).Prime := by
  unfold packedPrimeAt
  split
  · rename_i hi
    apply prime_of_prattTableOk all_certificates_valid
    rw [← packedPrime_eq]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · exact Nat.prime_two

theorem packedVerifiedH1 : OMA.R_oeis_a238577_R1.H1 := by
  apply h1_of_witnessRowsOk (rows := packedWitnessRow) _ _ packedPrimeAt_sound packedRows_ok
  · intro i hi
    rw [packedLookup_eq_get packedOrdinary_eq (by omega : i < 301),
      ordinaryTable_correct i (by omega)]
    exact A238577.count_is_ordinary i 300 hi
  · intro i hi
    rw [packedLookup_eq_get packedDistinct_eq (by omega : i < 301),
      distinctTable_correct i (by omega)]
    exact A238577.count_is_distinct i 300 hi

end OMA.PartitionPrimes

theorem OMA.solution : OMA.R_oeis_a238577_R1.H1 := OMA.PartitionPrimes.packedVerifiedH1
