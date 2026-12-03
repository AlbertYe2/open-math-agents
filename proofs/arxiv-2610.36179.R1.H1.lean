import OMAReductions.R_arxiv_2610_36179_R1

namespace OMA.QuiverSmall

open OMA.S_arxiv_2610_36179

private structure State where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  deriving DecidableEq

private def toState (B : QuiverMatrix) : State := ⟨B 0 1, B 0 2, B 0 3, B 1 2, B 1 3, B 2 3⟩

private def ofState (s : State) : QuiverMatrix :=
  ![![0, s.a, s.b, s.c], ![-s.a, 0, s.d, s.e],
    ![-s.b, -s.d, 0, s.f], ![-s.c, -s.e, -s.f, 0]]

private theorem state_roundtrip (B : QuiverMatrix) (hs : ∀ i j, B i j = -B j i) :
    ofState (toState B) = B := by
  ext i j
  have hdiag (i : Fin 4) : B i i = 0 := by have := hs i i; omega
  fin_cases i <;> fin_cases j <;> simp [ofState, toState, hdiag, ← hs]

private theorem matrix_skew (s : State) : ∀ i j, ofState s i j = -ofState s j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ofState]

private theorem mutate_skew (B : QuiverMatrix) (h : ∀ i j, B i j = -B j i) (k : Fin 4) :
    ∀ i j, mutate B k i j = -mutate B k j i := by
  intro i j
  by_cases hi : i = k
  · simp [mutate, hi, h k j]
  by_cases hj : j = k
  · simp [mutate, hi, hj, h i k]
  simp only [mutate, hi, hj, or_false, ↓reduceIte]
  rw [h i j, h i k, h k j]
  simp only [neg_neg]
  ring

private def bump (z x y : ℤ) : ℤ :=
  z + max x 0 * max y 0 - max (-x) 0 * max (-y) 0

private def step (s : State) (k : Fin 4) : State :=
  match k with
  | 0 => ⟨-s.a, -s.b, -s.c, bump s.d (-s.a) s.b, bump s.e (-s.a) s.c, bump s.f (-s.b) s.c⟩
  | 1 => ⟨-s.a, bump s.b s.a s.d, bump s.c s.a s.e, -s.d, -s.e, bump s.f (-s.d) s.e⟩
  | 2 => ⟨bump s.a s.b (-s.d), -s.b, bump s.c s.b s.f, -s.d, bump s.e s.d s.f, -s.f⟩
  | 3 => ⟨bump s.a s.c (-s.e), bump s.b s.c (-s.f), -s.c, bump s.d s.e (-s.f), -s.e, -s.f⟩

private theorem step_eq (s : State) (k : Fin 4) : step s k = toState (mutate (ofState s) k) := by
  fin_cases k <;> rfl

private theorem matrix_step (s : State) (k : Fin 4) :
    ofState (step s k) = mutate (ofState s) k := by
  rw [step_eq, state_roundtrip _ (mutate_skew _ (matrix_skew s) k)]

private def inBox (h : ℕ) (s : State) : Bool :=
  s.a.natAbs ≤ h && s.b.natAbs ≤ h && s.c.natAbs ≤ h &&
    s.d.natAbs ≤ h && s.e.natAbs ≤ h && s.f.natAbs ≤ h

private theorem inBox_spec (h : ℕ) (s : State) : inBox h s = true ↔ height (ofState s) ≤ h := by
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq, height,
    Finset.sup_le_iff, Finset.mem_univ, true_implies, Prod.forall]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ i j
    fin_cases i <;> fin_cases j <;> simp [ofState, a, b, c, d, e, f]
  · intro hAll
    exact ⟨⟨⟨⟨⟨hAll 0 1, hAll 0 2⟩, hAll 0 3⟩, hAll 1 2⟩, hAll 1 3⟩, hAll 2 3⟩

private def edge (s : State) (i j : Fin 4) : Bool := decide (0 < ofState s i j)

private def triangle (s : State) (i j k : Fin 4) : Bool :=
  edge s i j && edge s j k && edge s k i

private def square (s : State) (i j k l : Fin 4) : Bool :=
  edge s i j && edge s j k && edge s k l && edge s l i

private def isAcyclic (s : State) : Bool :=
  !(triangle s 0 1 2 || triangle s 0 2 1 || triangle s 0 1 3 || triangle s 0 3 1 ||
    triangle s 0 2 3 || triangle s 0 3 2 || triangle s 1 2 3 || triangle s 1 3 2 ||
    square s 0 1 2 3 || square s 0 1 3 2 || square s 0 2 1 3 ||
    square s 0 2 3 1 || square s 0 3 1 2 || square s 0 3 2 1)

private def decodeSign (x : Fin 3) : ℤ := (x.val : ℤ) - 1

private def encodeSign (x : ℤ) : Fin 3 :=
  if x < 0 then 0 else if x = 0 then 1 else 2

private theorem decodeSign_pos (x : ℤ) : 0 < decodeSign (encodeSign x) ↔ 0 < x := by
  unfold encodeSign
  split_ifs with hneg hzero <;> norm_num [decodeSign] <;> omega

private theorem decodeSign_neg (x : ℤ) : decodeSign (encodeSign x) < 0 ↔ x < 0 := by
  unfold encodeSign
  split_ifs with hneg hzero <;> norm_num [decodeSign] <;> omega

private def config (a b c d e f : Fin 3) : State :=
  ⟨decodeSign a, decodeSign b, decodeSign c, decodeSign d, decodeSign e, decodeSign f⟩

private def signShape (s : State) : State :=
  config (encodeSign s.a) (encodeSign s.b) (encodeSign s.c)
    (encodeSign s.d) (encodeSign s.e) (encodeSign s.f)

private theorem shape_pos (s : State) (i j : Fin 4) :
    0 < ofState (signShape s) i j ↔ 0 < ofState s i j := by
  fin_cases i <;> fin_cases j <;> simp [ofState, signShape, config, decodeSign_pos, decodeSign_neg]

private theorem shape_edge (s : State) (i j : Fin 4) : edge (signShape s) i j = edge s i j := by
  simp [edge, shape_pos]

private theorem shape_rank (s : State) : Acyclic (ofState (signShape s)) ↔ Acyclic (ofState s) := by
  simp only [Acyclic, shape_pos]

private instance finiteAcyclic (B : QuiverMatrix) : Decidable (Acyclic B) := by
  unfold Acyclic
  letI : DecidablePred (fun rank : Equiv.Perm (Fin 4) =>
      ∀ i j, 0 < B i j → rank i < rank j) := fun rank =>
    @Nat.decidableForallFin 4 (fun i => ∀ j, 0 < B i j → rank i < rank j) (fun i =>
      @Nat.decidableForallFin 4 (fun j => 0 < B i j → rank i < rank j) (fun _ => inferInstance))
  exact Fintype.decidableExistsFintype

set_option maxHeartbeats 1000000 in
private theorem acyclic_shapes : ∀ a b c d e f : Fin 3,
    isAcyclic (config a b c d e f) = true ↔ Acyclic (ofState (config a b c d e f)) := by
  decide +kernel

private theorem isAcyclic_spec (s : State) : isAcyclic s = true ↔ Acyclic (ofState s) := by
  have same : isAcyclic (signShape s) = isAcyclic s := by
    simp only [isAcyclic, triangle, square, shape_edge]
  rw [← same, ← shape_rank]
  exact acyclic_shapes _ _ _ _ _ _

private def size (s : State) : ℕ :=
  max (max (max s.a.natAbs s.b.natAbs) (max s.c.natAbs s.d.natAbs))
    (max s.e.natAbs s.f.natAbs)

private theorem size_spec (s : State) : size s = height (ofState s) := by
  have both (h : ℕ) : size s ≤ h ↔ height (ofState s) ≤ h := by
    rw [← inBox_spec]
    simp only [size, inBox, Bool.and_eq_true, decide_eq_true_eq, max_le_iff]
    tauto
  exact le_antisymm ((both _).mpr le_rfl) ((both _).mp le_rfl)

private def walk (s : State) (u : List (Fin 4)) : State := u.foldl step s

private theorem walk_cons (s : State) (k : Fin 4) (u : List (Fin 4)) :
    walk s (k :: u) = walk (step s k) u := rfl

private theorem matrix_walk (s : State) (u : List (Fin 4)) :
    ofState (walk s u) = runMutations (ofState s) u := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih =>
    change ofState (walk (step s k) u) = runMutations (mutate (ofState s) k) u
    rw [ih, matrix_step]

private theorem good_along_word (good : State → Prop)
    (terminal : ∀ s, size s ≤ 8 → isAcyclic s = true → good s)
    (closed : ∀ s k, size s ≤ 8 → size (step s k) ≤ 8 → good (step s k) → good s)
    (s : State) (u : List (Fin 4)) (endAcyclic : isAcyclic (walk s u) = true)
    (bounds : ∀ t ≤ u.length, size (walk s (u.take t)) ≤ 8) : good s := by
  induction u generalizing s with
  | nil => exact terminal s (bounds 0 (Nat.zero_le _)) endAcyclic
  | cons k u ih =>
    apply closed s k (bounds 0 (Nat.zero_le _))
    · exact bounds 1 (by simp)
    · apply ih (step s k) endAcyclic
      intro t ht
      simpa only [List.take_succ_cons, walk_cons] using bounds (t + 1) (by simpa using Nat.succ_le_succ ht)

private theorem certified_small (good : State → Prop)
    (terminal : ∀ s, size s ≤ 8 → isAcyclic s = true → good s)
    (closed : ∀ s k, size s ≤ 8 → size (step s k) ≤ 8 → good (step s k) → good s)
    (path : ∀ s, good s → ∃ u : List (Fin 4), isAcyclic (walk s u) = true ∧
      ∀ t ≤ u.length, size (walk s (u.take t)) ≤ size s) :
    OMA.R_arxiv_2610_36179_R1.H1 := by
  intro h h7 B hs hh k hk
  rintro ⟨u, _, ua, ub⟩
  let s := toState B
  have sB : ofState s = B := state_roundtrip B hs
  have sb : size s ≤ h := by rwa [size_spec, sB]
  have edgeEq : ofState (step s k) = mutate B k := by rw [matrix_step, sB]
  have s'Bound (t : ℕ) (ht : t ≤ u.length) : size (walk (step s k) (u.take t)) ≤ 8 := by
    rw [size_spec, matrix_walk, edgeEq]
    exact (ub t ht).trans (by omega)
  have s'Good : good (step s k) := by
    apply good_along_word good terminal closed _ u _ s'Bound
    exact (isAcyclic_spec _).2 (by rwa [matrix_walk, edgeEq])
  have sg := closed s k (sb.trans (by omega)) (s'Bound 0 (Nat.zero_le _)) s'Good
  obtain ⟨v, va, vb⟩ := path s sg
  have vb' (t : ℕ) (ht : t ≤ v.length) : height (runMutations B (v.take t)) ≤ h := by
    simpa only [size_spec, matrix_walk, sB] using (vb t ht).trans sb
  obtain ⟨w, wlen, weq, wb⟩ := OMA.R_arxiv_2610_36179_R1.short_word B hs h v vb'
  refine ⟨w, wlen, ?_, wb⟩
  rw [weq, ← sB, ← matrix_walk]
  exact (isAcyclic_spec _).1 va

private def matrixRelabel (B : QuiverMatrix) (p : Equiv.Perm (Fin 4)) (neg : Bool) : QuiverMatrix :=
  fun i j => if neg then -B (p i) (p j) else B (p i) (p j)

private def relabel (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) : State :=
  toState (matrixRelabel (ofState s) p neg)

private theorem toState_ofState (s : State) : toState (ofState s) = s := by cases s; rfl

private theorem ofState_injective : Function.Injective ofState := by
  intro s t h
  simpa only [toState_ofState] using congrArg toState h

private theorem matrix_relabel (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) :
    ofState (relabel s p neg) = matrixRelabel (ofState s) p neg := by
  apply state_roundtrip
  intro i j
  cases neg <;> simp [matrixRelabel, matrix_skew s (p i) (p j)]

private theorem relabel_inv (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) :
    relabel (relabel s p neg) p.symm neg = s := by
  apply ofState_injective
  simp only [matrix_relabel]
  ext i j
  cases neg <;> simp [matrixRelabel]

private theorem relabel_size (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) :
    size (relabel s p neg) = size s := by
  have ht (B : QuiverMatrix) (h : ℕ) : height B ≤ h ↔ ∀ i j, (B i j).natAbs ≤ h := by
    simp only [height, Finset.sup_le_iff, Finset.mem_univ, true_implies, Prod.forall]
  have size_le (t : State) (q : Equiv.Perm (Fin 4)) : size (relabel t q neg) ≤ size t := by
    rw [size_spec, matrix_relabel, ht]
    intro i j
    have hb := (ht _ _).1 (show height (ofState t) ≤ size t by rw [size_spec]) (q i) (q j)
    cases neg <;> simpa [matrixRelabel] using hb
  exact le_antisymm (size_le s p) (by simpa only [relabel_inv] using size_le (relabel s p neg) p.symm)

private theorem relabel_acyclic (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) :
    isAcyclic (relabel s p neg) = isAcyclic s := by
  have forward (t : State) (q : Equiv.Perm (Fin 4)) (ha : Acyclic (ofState t)) :
      Acyclic (ofState (relabel t q neg)) := by
    rw [matrix_relabel]
    obtain ⟨rank, hrank⟩ := ha
    cases neg
    · refine ⟨q.trans rank, ?_⟩
      intro i j hij
      exact hrank (q i) (q j) hij
    · refine ⟨(q.trans rank).trans Fin.revPerm, ?_⟩
      intro i j hij
      have opp : 0 < ofState t (q j) (q i) := by
        simpa [matrixRelabel, matrix_skew t (q j) (q i)] using hij
      exact Fin.rev_lt_rev.mpr (hrank (q j) (q i) opp)
  apply Bool.eq_iff_iff.mpr
  rw [isAcyclic_spec, isAcyclic_spec]
  exact ⟨fun h => by simpa only [relabel_inv] using forward (relabel s p neg) p.symm h, forward s p⟩

private theorem relabel_step (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) (k : Fin 4) :
    relabel (step s (p k)) p neg = step (relabel s p neg) k := by
  apply ofState_injective
  rw [matrix_relabel, matrix_step, matrix_step, matrix_relabel]
  ext i j
  cases neg <;> simp only [matrixRelabel, Bool.false_eq_true, ↓reduceIte, mutate,
      p.injective.eq_iff] <;> split_ifs <;> simp only [neg_neg] <;> ring

private theorem relabel_walk (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) (u : List (Fin 4)) :
    relabel (walk s (u.map p)) p neg = walk (relabel s p neg) u := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih => rw [List.map_cons, walk_cons, walk_cons, ih, relabel_step]

private theorem step_involutive (s : State) (k : Fin 4) : step (step s k) k = s := by
  apply ofState_injective
  rw [matrix_step, matrix_step]
  ext i j
  by_cases hi : i = k
  · simp [mutate, hi]
  by_cases hj : j = k
  · simp [mutate, hj]
  simp only [mutate, hi, hj, or_false, ↓reduceIte, or_true, neg_neg]
  ring

private def Orbit (s t : State) : Prop :=
  ∃ (p : Equiv.Perm (Fin 4)) (neg : Bool), relabel s p neg = t

private theorem orbit_size {s t : State} (h : Orbit s t) : size t = size s := by
  obtain ⟨p, neg, rfl⟩ := h
  exact relabel_size _ _ _

private theorem orbit_acyclic {s t : State} (h : Orbit s t) : isAcyclic t = isAcyclic s := by
  obtain ⟨p, neg, rfl⟩ := h
  exact relabel_acyclic _ _ _

private theorem orbit_step {s t : State} (h : Orbit s t) (k : Fin 4) :
    ∃ j : Fin 4, Orbit (step s k) (step t j) := by
  obtain ⟨p, neg, rfl⟩ := h
  refine ⟨p.symm k, p, neg, ?_⟩
  simpa only [Equiv.apply_symm_apply] using relabel_step s p neg (p.symm k)

private theorem orbit_transfer {s t : State} (h : Orbit s t) (u : List (Fin 4)) :
    ∃ v : List (Fin 4), isAcyclic (walk s v) = isAcyclic (walk t u) ∧
      ((∀ j ≤ u.length, size (walk t (u.take j)) ≤ size t) →
        ∀ j ≤ v.length, size (walk s (v.take j)) ≤ size s) := by
  obtain ⟨p, neg, rfl⟩ := h
  refine ⟨u.map p, ?_, ?_⟩
  · rw [← relabel_walk, relabel_acyclic]
  · intro hu j hj
    have hb := hu j (by simpa using hj)
    calc
      _ = size (relabel (walk s ((u.map p).take j)) p neg) := (relabel_size _ _ _).symm
      _ = size (walk (relabel s p neg) (u.take j)) := by rw [← List.map_take, relabel_walk]
      _ ≤ size (relabel s p neg) := hb
      _ = size s := relabel_size _ _ _

private def SeedNonnegative (t : State) : Prop :=
  0 ≤ t.a ∧ 0 ≤ t.b ∧ 0 ≤ t.c ∧ 0 ≤ t.d ∧ 0 ≤ t.e ∧ 0 ≤ t.f

private theorem ordered_seed_formula (t : State) (ht : SeedNonnegative t) :
    step t 1 = ⟨-t.a, t.b+t.a*t.d, t.c+t.a*t.e, -t.d, -t.e, t.f⟩ := by
  obtain ⟨ha,_,_,hd,he,_⟩ := ht
  simp [step,bump, max_eq_left ha, max_eq_left hd, max_eq_left he,
    max_eq_right (neg_nonpos.mpr ha), max_eq_right (neg_nonpos.mpr hd),
    max_eq_right (neg_nonpos.mpr he)]

private theorem ordered_seed_zero (t : State) (ht : SeedNonnegative t) :
    isAcyclic (step t 0) = true := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := ht
  simp [isAcyclic, triangle, square, edge, ofState, step, bump,
    max_eq_right (neg_nonpos.mpr ha), max_eq_right (neg_nonpos.mpr hb),
    max_eq_right (neg_nonpos.mpr hc), max_eq_left ha, max_eq_left hb,
    max_eq_left hc, not_lt.mpr ha, not_lt.mpr hb, not_lt.mpr hc,
    not_lt.mpr hd, not_lt.mpr he, not_lt.mpr hf]

private theorem seed_is_cyclic_only {t : State} (ht : SeedNonnegative t)
    (hc : isAcyclic (step t 1) = false) : 0 < t.a ∧ 0 < t.d+t.e := by
  rw [ordered_seed_formula t ht] at hc
  obtain ⟨ha,hb,hc',hd,he,hf⟩ := ht
  have notneg (z : ℤ) (hz : 0 ≤ z) : ¬ z < 0 := not_lt.mpr hz
  constructor
  · by_contra! h
    have heq : t.a = 0 := by omega
    simp [heq,isAcyclic,triangle,square,edge,ofState,notneg _ hb,notneg _ hc',
      notneg _ hd,notneg _ he,notneg _ hf] at hc
  · by_contra! h
    have hde : t.d = 0 := by omega
    have hee : t.e = 0 := by omega
    simp [hde,hee,isAcyclic,triangle,square,edge,ofState,
      notneg _ ha,notneg _ hb,notneg _ hc',notneg _ hf] at hc

private theorem positive_seed_cases (E : State → State → Prop)
    (transport : ∀ (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) (k : Fin 4),
      E (step s (p k)) (step (relabel s p neg) k) ∧
      size (step (relabel s p neg) k) = size (step s (p k)) ∧
      isAcyclic (step (relabel s p neg) k) = isAcyclic (step s (p k)))
    (s : State) (k : Fin 4) (ha : Acyclic (ofState s))
    (hc : isAcyclic (step s k) = false) (hb : size (step s k) ≤ 8) :
    ∃ t : State, E (step s k) (step t 1) ∧ SeedNonnegative t ∧
      0 < t.a ∧ 0 < t.d+t.e ∧ t.b+t.a*t.d ≤ 8 ∧ t.c+t.a*t.e ≤ 8 ∧
      size t ≤ 8 ∧ size (step t 1) ≤ 8 := by
  obtain ⟨r,hr⟩ := ha
  have hordered (i j : Fin 4) (hij : r i < r j) : 0 ≤ ofState s i j := by
    by_contra! h
    have hrev : 0 < ofState s j i := by rw [matrix_skew s j i]; omega
    exact (lt_asymm hij (hr _ _ hrev))
  let p := r.symm
  let q := Fin.revPerm.trans r.symm
  have hp (i j : Fin 4) (hij : i < j) : 0 ≤ ofState s (p i) (p j) :=
    hordered _ _ (by simpa [p] using hij)
  have hq (i j : Fin 4) (hij : i < j) : 0 ≤ -ofState s (q i) (q j) := by
    rw [← matrix_skew s (q j) (q i)]
    apply hordered
    simpa [q] using hij
  have hp0 : SeedNonnegative (relabel s p false) := by
    exact ⟨hp 0 1 (by decide),hp 0 2 (by decide),hp 0 3 (by decide),
      hp 1 2 (by decide),hp 1 3 (by decide),hp 2 3 (by decide)⟩
  have hq0 : SeedNonnegative (relabel s q true) := by
    exact ⟨hq 0 1 (by decide),hq 0 2 (by decide),hq 0 3 (by decide),
      hq 1 2 (by decide),hq 1 3 (by decide),hq 2 3 (by decide)⟩
  have options : ∃ (u : Equiv.Perm (Fin 4)) (n : Bool) (i : Fin 4),
      u i = k ∧ SeedNonnegative (relabel s u n) ∧ (i=0 ∨ i=1) := by
    have hpos : r k = 0 ∨ r k = 1 ∨ r k = 2 ∨ r k = 3 := by omega
    rcases hpos with h|h|h|h
    · exact ⟨p,false,0,by simp [p,← h],hp0,Or.inl rfl⟩
    · exact ⟨p,false,1,by simp [p,← h],hp0,Or.inr rfl⟩
    · refine ⟨q,true,1,?_,hq0,Or.inr rfl⟩
      change r.symm 2 = k
      simp [← h]
    · refine ⟨q,true,0,?_,hq0,Or.inl rfl⟩
      change r.symm 3 = k
      simp [← h]
  obtain ⟨u,n,i,hu,ht,hi⟩ := options
  obtain ⟨hE,hsize,hcyc⟩ := transport s u n i
  rw [hu] at hE hsize hcyc
  let t := relabel s u n
  change SeedNonnegative t at ht
  rcases hi with rfl|rfl
  · have h := ordered_seed_zero t ht
    have hb : true = false := h.symm.trans (hcyc.trans hc)
    cases hb
  · have hfalse : isAcyclic (step t 1) = false := hcyc.trans hc
    have h8 : size (step t 1) ≤ 8 := hsize.trans_le hb
    obtain ⟨hap,hdep⟩ := seed_is_cyclic_only ht hfalse
    refine ⟨t,hE,ht,hap,hdep,?_,?_,?_,h8⟩ <;>
      rw [ordered_seed_formula t ht] at h8 <;>
      obtain ⟨an,bn,cn,dn,en,fnn⟩ := ht <;>
      simp only [size, max_le_iff, Int.natAbs_neg] at h8 ⊢ <;>
      have had : 0 ≤ t.a*t.d := mul_nonneg an dn <;>
      have hae : 0 ≤ t.a*t.e := mul_nonneg an en <;> omega

private def designRowCount : Nat := 27558

private def designWordData : Array (Array Nat) := #[#[0x401441a00a18d005086802823401401a00901d004606802203401091a00840d00410e802063401021a00808d004006801b07400d01a00648d003206801867400c21a00608d003006801207400881a00411d002046801003400483a00209d001006800007,0x401c61a00e28d007106803863401c21a00e08d007006803607401a81a00d00d006606803223401901a00c50d006246803103401863a00c28d006106803063401821a00c08d006006802d07401601a00ac0d005446802a034014a1a00a48d0052068028a7,0x403011a01800d00b60e805a03402c91a01640d00b0ce805843402c11a01600d00a40e805103402823a01408d00a006804907402413a01201d00800e803f07401f01a00f40d007806803b23401d81a00e88d007406803963401ca1a00e48d0072068038e7,0x4038a1a01c48d00e2068070c7403851a01c20d00e0c6807043403811a01c00d00da0e806c03403581a01a88d00d406806943403491a01a40d00d14e806883403431a01a10d00d046806803403203a018c0d00c406806123403081a01821d00c0c6806043,0x404813a02401d01120e808827404403a02001d00fe0e807e03403e81a01f00d00f646807b03403d11a01e80d00f2c6807943403c91a01e40d00f1ce8078c3403c51a01e20d00f0c6807843403c11a01e00d00ec0e807503403a01a01cc0d00e446807203,0x405511a02a80d01528680a923405481a02a29d01510680a863405421a02a08d01500680a407405181a02880d01424680a103405043a02818d01408680a023405001a026c1d013406809923404c81a02619d013086809823404c01a02481d01220e809047,0x405d01a02e58d01728680b923405c81a02e39d01718680b8a3405c41a02e18d01708680b823405c01a02d81d016a0680b403405981a02c88d01640680b143405891a02c40d01618e80b0a3405841a02c18d01608680b023405801a02b41d01580680ab03,0x407101a03848d01c20680e087407031a03810d01c04680e003406d83a03681d01b24e80d907406c33a03611d01b04e80d807406903a03441d01a08e80d027406803a03241d01904e80c807406003a02fc1d017c0680bd03405e01a02ec8d01760680ba23,0x407b03a03d40d01e80680f303407911a03c80d01e28680f123407881a03c31d01e14680f083407831a03c10d01e04680f003407683a03b00d01d60680ea23407501a03a50d01d24680e903407453a03a20d01d0c680e843407411a03a00d01c80e80e303,0x408c23a04609d02300e811207408883a04411d02204e811007408483a04209d02100e810007407f83a03f80d01fa0680fc03407d91a03ec0d01f44680fa03407cb1a03e50d01f24680f903407c73a03e30d01f14680f883407c31a03e10d01f04680f803,0x409821a04c08d026006812d07409601a04ac0d025446812a034094a1a04a48d0252068128a7409441a04a18d025086812823409401a04901d02460e812207409093a04841d02410e812067409023a04809d02400e811b07408d03a04649d02320e811867,0x409f01a04f40d027806813b23409d81a04e88d027406813963409ca1a04e48d0272068138e7409c61a04e28d027106813863409c21a04e08d027006813607409a81a04d00d026606813223409901a04c50d026246813103409863a04c28d026106813063,0x40b433a05a11d02d04e81680740b203a058c1d02c40e81612740b083a05821d02c0ce81604740b013a05801d02b60e815a0740ac93a05641d02b0ce81584740ac13a05601d02a40e81510740a823a05409d02a00e81490740a413a05201d02800e813f07,0x40bc51a05e20d02f0c681784340bc11a05e00d02ec0e81750340ba01a05cc0d02e44681720340b8a1a05c48d02e2068170c740b851a05c20d02e0c681704340b811a05c00d02da0e816c0740b583a05a89d02d40e81694740b493a05a41d02d14e816887,0x40d003a066c1d03340e81992740cc83a06619d03308e81982740cc03a06481d03220e81904740c813a06401d03120e81882740c403a06001d02fe0e817e0340be81a05f00d02f646817b0340bd11a05e80d02f2c681794340bc91a05e40d02f1ce8178c3,0x40d893a06c41d03618e81b0a740d843a06c19d03608e81b02740d803a06b41d03580e81ab0740d513a06a81d03528e81a92740d483a06a29d03510e81a86740d423a06a09d03500e81a40740d183a06881d03424e81a10740d043a06819d03408e81a027,0x40e803a07241d03904e81c80740e003a06fc1d037c0681bd0340de01a06ec8d03760681ba2340dd01a06e58d03728681b92340dc81a06e39d03718681b8a340dc41a06e18d03708681b82340dc01a06d81d036a0e81b40740d983a06c89d03640e81b147,0x40f503a07a51d03d24e81e90740f453a07a21d03d0ce81e84740f413a07a01d03c80e81e30740f103a07849d03c20e81e08740f033a07811d03c04e81e00740ed83a07681d03b24e81d90740ec33a07611d03b04e81d80740e903a07441d03a08e81d027,0x40fcb3a07e51d03f24e81f90740fc73a07e31d03f14e81f88740fc33a07e11d03f04e81f80740fb03a07d41d03e80e81f30740f913a07c81d03e28e81f12740f883a07c31d03e14e81f08740f833a07c11d03e04e81f00740f683a07b01d03d60e81ea27,0x411091a08840d04410e822063411021a08808d044006821b07410d01a08648d043206821867410c21a08608d043006821207410881a08411d042046821003410483a08209d04100e82000740ff83a07f81d03fa0e81fc0740fd93a07ec1d03f44e81fa07,0x411a81a08d00d046606823223411901a08c50d046246823103411863a08c28d046106823063411821a08c08d046006822d07411601a08ac0d045446822a034114a1a08a48d0452068228a7411441a08a18d045086822823411401a08901d044606822203,0x412c11a09600d04a40e825103412823a09408d04a006824907412413a09201d04800e823f07411f01a08f40d047806823b23411d81a08e88d047406823963411ca1a08e48d0472068238e7411c61a08e28d047106823863411c21a08e08d047006823607,0x413811a09c00d04da0e826c03413581a09a88d04d406826943413491a09a40d04d14e826883413431a09a10d04d046826803413203a098c0d04c406826123413081a09821d04c0c6826043413011a09800d04b60e825a03412c91a09640d04b0ce825843,0x413e81a09f00d04f646827b03413d11a09e80d04f2c6827943413c91a09e40d04f1ce8278c3413c51a09e20d04f0c6827843413c11a09e00d04ec0e827503413a01a09cc0d04e4468272034138a1a09c48d04e2068270c7413851a09c20d04e0c6827043,0x415421a0aa08d05500682a407415181a0a880d05424682a103415043a0a818d05408682a023415001a0a6c1d053406829923414c81a0a619d053086829823414c01a0a481d05220e829047414813a0a401d05120e828827414403a0a001d04fe0e827e03,0x415c41a0ae18d05708682b823415c01a0ad81d056a0682b403415981a0ac88d05640682b143415891a0ac40d05618e82b0a3415841a0ac18d05608682b023415801a0ab41d05580682ab03415511a0aa80d05528682a923415481a0aa29d05510682a863,0x416d83a0b681d05b24e82d907416c33a0b611d05b04e82d807416903a0b441d05a08e82d027416803a0b241d05904e82c807416003a0afc1d057c0682bd03415e01a0aec8d05760682ba23415d01a0ae58d05728682b923415c81a0ae39d05718682b8a3,0x417881a0bc31d05e14682f083417831a0bc10d05e04682f003417683a0bb00d05d60682ea23417501a0ba50d05d24682e903417453a0ba20d05d0c682e843417411a0ba00d05c80e82e303417101a0b848d05c20682e087417031a0b810d05c04682e003,0x418483a0c209d06100e830007417f83a0bf80d05fa0682fc03417d91a0bec0d05f44682fa03417cb1a0be50d05f24682f903417c73a0be30d05f14682f883417c31a0be10d05f04682f803417b03a0bd40d05e80682f303417911a0bc80d05e28682f123,0x4194a1a0ca48d0652068328a7419441a0ca18d065086832823419401a0c901d06460e832207419093a0c841d06410e832067419023a0c809d06400e831b07418d03a0c649d06320e831867418c23a0c609d06300e831207418883a0c411d06204e831007,0x419ca1a0ce48d0672068338e7419c61a0ce28d067106833863419c21a0ce08d067006833607419a81a0cd00d066606833223419901a0cc50d066246833103419863a0cc28d066106833063419821a0cc08d066006832d07419601a0cac0d065446832a03,0x41b083a0d821d06c0ce83604741b013a0d801d06b60e835a0741ac93a0d641d06b0ce83584741ac13a0d601d06a40e83510741a823a0d409d06a00e83490741a413a0d201d06800e833f07419f01a0cf40d067806833b23419d81a0ce88d067406833963],
#[0x41ba01a0dcc0d06e44683720341b8a1a0dc48d06e2068370c741b851a0dc20d06e0c683704341b811a0dc00d06da0e836c0741b583a0da89d06d40e83694741b493a0da41d06d14e83688741b433a0da11d06d04e83680741b203a0d8c1d06c40e836127,0x41cc03a0e481d07220e83904741c813a0e401d07120e83882741c403a0e001d06fe0e837e0341be81a0df00d06f646837b0341bd11a0de80d06f2c683794341bc91a0de40d06f1ce8378c341bc51a0de20d06f0c683784341bc11a0de00d06ec0e837503,0x41d803a0eb41d07580e83ab0741d513a0ea81d07528e83a92741d483a0ea29d07510e83a86741d423a0ea09d07500e83a40741d183a0e881d07424e83a10741d043a0e819d07408e83a02741d003a0e6c1d07340e83992741cc83a0e619d07308e839827,0x41de01a0eec8d07760683ba2341dd01a0ee58d07728683b92341dc81a0ee39d07718683b8a341dc41a0ee18d07708683b82341dc01a0ed81d076a0e83b40741d983a0ec89d07640e83b14741d893a0ec41d07618e83b0a741d843a0ec19d07608e83b027,0x41f413a0fa01d07c80e83e30741f103a0f849d07c20e83e08741f033a0f811d07c04e83e00741ed83a0f681d07b24e83d90741ec33a0f611d07b04e83d80741e903a0f441d07a08e83d02741e803a0f241d07904e83c80741e003a0efc1d077c0683bd03,0x41fc33a0fe11d07f04e83f80741fb03a0fd41d07e80e83f30741f913a0fc81d07e28e83f12741f883a0fc31d07e14e83f08741f833a0fc11d07e04e83f00741f683a0fb01d07d60e83ea2741f503a0fa51d07d24e83e90741f453a0fa21d07d0ce83e847,0x420d01a10648d083206841867420c21a10608d083006841207420883a10411d08204e841007420483a10209d08100e84000741ff83a0ff81d07fa0e83fc0741fd93a0fec1d07f44e83fa0741fcb3a0fe51d07f24e83f90741fc73a0fe31d07f14e83f887,0x421863a10c28d086106843063421821a10c08d086006842d07421601a10ac0d085446842a034214a1a10a48d0852068428a7421441a10a18d085086842823421401a10901d084606842203421091a10840d08410e842063421021a10808d084006841b07,0x422413a11201d08800e843f07421f01a10f40d087806843b23421d81a10e88d087406843963421ca1a10e48d0872068438e7421c61a10e28d087106843863421c21a10e08d087006843607421a81a10d00d086606843223421901a10c50d086246843103,0x423491a11a40d08d14e846883423431a11a10d08d046846803423203a118c0d08c406846123423081a11821d08c0c6846043423011a11800d08b60e845a03422c91a11640d08b0ce845843422c11a11600d08a40e845107422823a11409d08a00e844907,0x423c91a11e40d08f1ce8478c3423c51a11e20d08f0c6847843423c11a11e00d08ec0e847503423a01a11cc0d08e4468472034238a1a11c48d08e2068470c7423851a11c20d08e0c6847043423811a11c00d08da0e846c03423581a11a88d08d406846943,0x425043a12818d09408684a023425001a126c1d093406849923424c81a12619d093086849823424c01a12481d09220e849047424813a12401d09120e848827424403a12001d08fe0e847e03423e81a11f00d08f646847b03423d11a11e80d08f2c6847943,0x425981a12c88d09640684b143425891a12c40d09618e84b0a3425841a12c18d09608684b023425801a12b41d09580684ab03425511a12a80d09528684a923425481a12a29d09510684a863425421a12a08d09500684a407425181a12880d09424684a103,0x426903a13441d09a08e84d027426803a13241d09904e84c807426003a12fc1d097c0684bd03425e01a12ec8d09760684ba23425d01a12e58d09728684b923425c81a12e39d09718684b8a3425c41a12e18d09708684b823425c01a12d81d096a0684b403,0x427683a13b00d09d60684ea23427501a13a50d09d24684e903427453a13a20d09d0c684e843427411a13a00d09c80e84e303427101a13848d09c20684e087427031a13810d09c04684e003426d83a13681d09b24e84d907426c33a13611d09b04e84d807,0x427d91a13ec0d09f44684fa03427cb1a13e50d09f24684f903427c73a13e30d09f14684f883427c31a13e10d09f04684f803427b03a13d40d09e80684f303427911a13c80d09e28684f123427881a13c31d09e14684f083427831a13c10d09e04684f003,0x429401a14901d0a460e852207429093a14841d0a410e852067429023a14809d0a400e851b07428d03a14649d0a320e851867428c23a14609d0a300e851207428883a14411d0a204e851007428483a14209d0a100e850007427f83a13f80d09fa0684fc03,0x429c21a14e08d0a7006853607429a81a14d00d0a6606853223429901a14c50d0a6246853103429863a14c28d0a6106853063429821a14c08d0a6006852d07429601a14ac0d0a5446852a034294a1a14a48d0a52068528a7429441a14a18d0a5086852823,0x42ac93a15641d0ab0ce85584742ac13a15601d0aa40e85510742a823a15409d0aa00e85490742a413a15201d0a800e853f07429f01a14f40d0a7806853b23429d81a14e88d0a7406853963429ca1a14e48d0a72068538e7429c61a14e28d0a7106853863,0x42b851a15c20d0ae0c685704342b811a15c00d0ada0e856c0742b583a15a89d0ad40e85694742b493a15a41d0ad14e85688742b433a15a11d0ad04e85680742b203a158c1d0ac40e85612742b083a15821d0ac0ce85604742b013a15801d0ab60e855a07,0x42c403a16001d0afe0e857e0342be81a15f00d0af646857b0342bd11a15e80d0af2c685794342bc91a15e40d0af1ce8578c342bc51a15e20d0af0c685784342bc11a15e00d0aec0e85750342ba01a15cc0d0ae44685720342b8a1a15c48d0ae2068570c7,0x42d483a16a29d0b510e85a86742d423a16a09d0b500e85a40742d183a16881d0b424e85a10742d043a16819d0b408e85a02742d003a166c1d0b340e85992742cc83a16619d0b308e85982742cc03a16481d0b220e85904742c813a16401d0b120e858827,0x42dc81a16e39d0b718685b8a342dc41a16e18d0b708685b82342dc01a16d81d0b6a0e85b40742d983a16c89d0b640e85b14742d893a16c41d0b618e85b0a742d843a16c19d0b608e85b02742d803a16b41d0b580e85ab0742d513a16a81d0b528e85a927,0x42f033a17811d0bc04e85e00742ed83a17681d0bb24e85d90742ec33a17611d0bb04e85d80742e903a17441d0ba08e85d02742e803a17241d0b904e85c80742e003a16fc1d0b7c0685bd0342de01a16ec8d0b760685ba2342dd01a16e58d0b728685b923,0x42f913a17c81d0be28e85f12742f883a17c31d0be14e85f08742f833a17c11d0be04e85f00742f683a17b01d0bd60e85ea2742f503a17a51d0bd24e85e90742f453a17a21d0bd0ce85e84742f413a17a01d0bc80e85e30742f103a17849d0bc20e85e087,0x430883a18411d0c204e861007430483a18209d0c100e86000742ff83a17f81d0bfa0e85fc0742fd93a17ec1d0bf44e85fa0742fcb3a17e51d0bf24e85f90742fc73a17e31d0bf14e85f88742fc33a17e11d0bf04e85f80742fb03a17d41d0be80e85f307,0x431601a18ac0d0c5446862a034314a1a18a48d0c52068628a7431441a18a18d0c5086862823431401a18901d0c4606862203431091a18840d0c410e862063431021a18808d0c4006861b07430d03a18649d0c320e861867430c23a18609d0c300e861207,0x431d81a18e88d0c7406863963431ca1a18e48d0c72068638e7431c61a18e28d0c7106863863431c21a18e08d0c7006863607431a81a18d00d0c6606863223431901a18c50d0c6246863103431863a18c28d0c6106863063431821a18c08d0c6006862d07,0x433203a198c0d0cc406866123433081a19821d0cc0c6866043433011a19800d0cb60e865a07432c93a19641d0cb0ce865847432c13a19601d0ca40e865107432823a19409d0ca00e864907432413a19201d0c800e863f07431f01a18f40d0c7806863b23,0x433c11a19e00d0cec0e867503433a01a19cc0d0ce4468672034338a1a19c48d0ce2068670c7433851a19c20d0ce0c6867043433811a19c00d0cda0e866c03433581a19a88d0cd406866943433491a19a40d0cd14e866883433431a19a10d0cd046866803,0x434c83a1a619d0d308e869827434c03a1a481d0d220e869047434813a1a401d0d120e868827434403a1a001d0cfe0e867e03433e81a19f00d0cf646867b03433d11a19e80d0cf2c6867943433c91a19e40d0cf1ce8678c3433c51a19e20d0cf0c6867843,0x435841a1ac18d0d608686b023435801a1ab41d0d580686ab03435511a1aa80d0d528686a923435481a1aa29d0d510686a863435421a1aa08d0d500686a407435181a1a880d0d424686a103435043a1a818d0d408686a023435001a1a6c1d0d340e869927],
#[0x436003a1afc1d0d7c0686bd03435e01a1aec8d0d760686ba23435d01a1ae58d0d728686b923435c81a1ae39d0d718686b8a3435c41a1ae18d0d708686b823435c01a1ad81d0d6a0686b403435981a1ac88d0d640686b143435891a1ac40d0d618e86b0a3,0x437453a1ba20d0dd0c686e843437411a1ba00d0dc80e86e303437101a1b848d0dc20686e087437031a1b810d0dc04686e003436d83a1b681d0db24e86d907436c33a1b611d0db04e86d807436903a1b441d0da08e86d027436803a1b241d0d904e86c807,0x437c73a1be30d0df14686f883437c31a1be10d0df04686f803437b03a1bd40d0de80686f303437911a1bc80d0de28686f123437881a1bc31d0de14686f083437831a1bc10d0de04686f003437683a1bb00d0dd60686ea23437501a1ba50d0dd24686e903,0x439023a1c809d0e400e871b07438d03a1c649d0e320e871867438c23a1c609d0e300e871207438883a1c411d0e204e871007438483a1c209d0e100e870007437f83a1bf80d0dfa0686fc03437d91a1bec0d0df44686fa03437cb1a1be50d0df24686f903,0x439901a1cc50d0e6246873103439863a1cc28d0e6106873063439821a1cc08d0e6006872d07439601a1cac0d0e5446872a034394a1a1ca48d0e52068728a7439441a1ca18d0e5086872823439401a1c901d0e460e872207439093a1c841d0e410e872067,0x43a823a1d409d0ea00e87490743a413a1d201d0e800e873f07439f01a1cf40d0e7806873b23439d81a1ce88d0e7406873963439ca1a1ce48d0e72068738e7439c61a1ce28d0e7106873863439c21a1ce08d0e7006873607439a81a1cd00d0e6606873223,0x43b583a1da89d0ed40e87694743b493a1da41d0ed14e87688743b433a1da11d0ed04e87680743b203a1d8c1d0ec40e87612743b083a1d821d0ec0ce87604743b013a1d801d0eb60e875a0743ac93a1d641d0eb0ce87584743ac13a1d601d0ea40e875107,0x43bd11a1de80d0ef2c687794343bc91a1de40d0ef1ce8778c343bc51a1de20d0ef0c687784343bc11a1de00d0eec0e87750343ba01a1dcc0d0ee44687720343b8a1a1dc48d0ee2068770c743b851a1dc20d0ee0c687704343b811a1dc00d0eda0e876c07,0x43d183a1e881d0f424e87a10743d043a1e819d0f408e87a02743d003a1e6c1d0f340e87992743cc83a1e619d0f308e87982743cc03a1e481d0f220e87904743c813a1e401d0f120e87882743c403a1e001d0efe0e877e0343be81a1df00d0ef646877b03,0x43dc01a1ed81d0f6a0e87b40743d983a1ec89d0f640e87b14743d893a1ec41d0f618e87b0a743d843a1ec19d0f608e87b02743d803a1eb41d0f580e87ab0743d513a1ea81d0f528e87a92743d483a1ea29d0f510e87a86743d423a1ea09d0f500e87a407,0x43ec33a1f611d0fb04e87d80743e903a1f441d0fa08e87d02743e803a1f241d0f904e87c80743e003a1efc1d0f7c0687bd0343de01a1eec8d0f760687ba2343dd01a1ee58d0f728687b92343dc81a1ee39d0f718687b8a343dc41a1ee18d0f708687b823,0x43f833a1fc11d0fe04e87f00743f683a1fb01d0fd60e87ea2743f503a1fa51d0fd24e87e90743f453a1fa21d0fd0ce87e84743f413a1fa01d0fc80e87e30743f103a1f849d0fc20e87e08743f033a1f811d0fc04e87e00743ed83a1f681d0fb24e87d907,0x43ff83a1ff81d0ffa0e87fc0743fd93a1fec1d0ff44e87fa0743fcb3a1fe51d0ff24e87f90743fc73a1fe31d0ff14e87f88743fc33a1fe11d0ff04e87f80743fb03a1fd41d0fe80e87f30743f913a1fc81d0fe28e87f12743f883a1fc31d0fe14e87f087,0x441441a20a18d105086882823441401a20901d10460e882207441093a20841d10410e882067441023a20809d10400e881b07440d03a20649d10320e881867440c23a20609d10300e881207440883a20411d10204e881007440483a20209d10100e880007,0x441c61a20e28d107106883863441c21a20e08d107006883607441a81a20d00d106606883223441901a20c50d106246883103441863a20c28d106106883063441821a20c08d106006882d07441601a20ac0d105446882a034414a1a20a48d1052068828a7,0x443013a21801d10b60e885a07442c93a21641d10b0ce885847442c13a21601d10a40e885107442823a21409d10a00e884907442413a21201d10800e883f07441f01a20f40d107806883b23441d81a20e88d107406883963441ca1a20e48d1072068838e7,0x4438a1a21c48d10e2068870c7443851a21c20d10e0c6887043443811a21c00d10da0e886c03443581a21a88d10d406886943443491a21a40d10d14e886883443431a21a10d10d046886803443203a218c1d10c40e886127443083a21821d10c0ce886047,0x444813a22401d11120e888827444403a22001d10fe0e887e03443e81a21f00d10f646887b03443d11a21e80d10f2c6887943443c91a21e40d10f1ce8878c3443c51a21e20d10f0c6887843443c11a21e00d10ec0e887503443a01a21cc0d10e446887203,0x445511a22a80d11528688a923445481a22a29d11510688a863445421a22a08d11500688a407445183a22881d11424e88a107445043a22819d11408e88a027445003a226c1d11340e889927444c83a22619d11308e889827444c03a22481d11220e889047,0x445d01a22e58d11728688b923445c81a22e39d11718688b8a3445c41a22e18d11708688b823445c01a22d81d116a0688b403445981a22c88d11640688b143445891a22c40d11618e88b0a3445841a22c18d11608688b023445801a22b41d11580688ab03,0x447103a23849d11c20e88e087447033a23811d11c04e88e007446d83a23681d11b24e88d907446c33a23611d11b04e88d807446903a23441d11a08e88d027446803a23241d11904e88c807446003a22fc1d117c0688bd03445e01a22ec8d11760688ba23,0x447b03a23d40d11e80688f303447911a23c80d11e28688f123447881a23c31d11e14688f083447831a23c10d11e04688f003447683a23b00d11d60688ea23447501a23a50d11d24688e903447453a23a20d11d0c688e843447411a23a00d11c80e88e307,0x448c23a24609d12300e891207448883a24411d12204e891007448483a24209d12100e890007447f83a23f80d11fa0688fc03447d91a23ec0d11f44688fa03447cb1a23e50d11f24688f903447c73a23e30d11f14688f883447c31a23e10d11f04688f803,0x449821a24c08d126006892d07449601a24ac0d125446892a034494a1a24a48d1252068928a7449441a24a18d125086892823449401a24901d12460e892207449093a24841d12410e892067449023a24809d12400e891b07448d03a24649d12320e891867,0x449f01a24f40d127806893b23449d81a24e88d127406893963449ca1a24e48d1272068938e7449c61a24e28d127106893863449c21a24e08d127006893607449a81a24d00d126606893223449901a24c50d126246893103449863a24c28d126106893063,0x44b433a25a11d12d04e89680744b203a258c1d12c40e89612744b083a25821d12c0ce89604744b013a25801d12b60e895a0744ac93a25641d12b0ce89584744ac13a25601d12a40e89510744a823a25409d12a00e89490744a413a25201d12800e893f07,0x44bc51a25e20d12f0c689784344bc11a25e00d12ec0e89750344ba01a25cc0d12e44689720344b8a1a25c48d12e2068970c744b851a25c20d12e0c689704344b811a25c00d12da0e896c0744b583a25a89d12d40e89694744b493a25a41d12d14e896887,0x44d003a266c1d13340e89992744cc83a26619d13308e89982744cc03a26481d13220e89904744c813a26401d13120e89882744c403a26001d12fe0e897e0344be81a25f00d12f646897b0344bd11a25e80d12f2c689794344bc91a25e40d12f1ce8978c3,0x44d893a26c41d13618e89b0a744d843a26c19d13608e89b02744d803a26b41d13580e89ab0744d513a26a81d13528e89a92744d483a26a29d13510e89a86744d423a26a09d13500e89a40744d183a26881d13424e89a10744d043a26819d13408e89a027,0x44e803a27241d13904e89c80744e003a26fc1d137c0689bd0344de01a26ec8d13760689ba2344dd01a26e58d13728689b92344dc81a26e39d13718689b8a344dc41a26e18d13708689b82344dc01a26d81d136a0e89b40744d983a26c89d13640e89b147,0x44f503a27a51d13d24e89e90744f453a27a21d13d0ce89e84744f413a27a01d13c80e89e30744f103a27849d13c20e89e08744f033a27811d13c04e89e00744ed83a27681d13b24e89d90744ec33a27611d13b04e89d80744e903a27441d13a08e89d027,0x44fcb3a27e51d13f24e89f90744fc73a27e31d13f14e89f88744fc33a27e11d13f04e89f80744fb03a27d41d13e80e89f30744f913a27c81d13e28e89f12744f883a27c31d13e14e89f08744f833a27c11d13e04e89f00744f683a27b01d13d60e89ea27],
#[0x451093a28841d14410e8a2067451023a28809d14400e8a1b07450d03a28649d14320e8a1867450c23a28609d14300e8a1207450883a28411d14204e8a1007450483a28209d14100e8a000744ff83a27f81d13fa0e89fc0744fd93a27ec1d13f44e89fa07,0x451a81a28d00d1466068a3223451901a28c50d1462468a3103451863a28c28d1461068a3063451821a28c08d1460068a2d07451603a28ac1d14544e8a2a074514a3a28a49d14520e8a28a7451443a28a19d14508e8a2827451403a28901d14460e8a2207,0x452c13a29601d14a40e8a5107452823a29409d14a00e8a4907452413a29201d14800e8a3f07451f01a28f40d1478068a3b23451d81a28e88d1474068a3963451ca1a28e48d1472068a38e7451c61a28e28d1471068a3863451c21a28e08d1470068a3607,0x453811a29c00d14da0e8a6c07453583a29a89d14d40e8a6947453493a29a41d14d14e8a6887453433a29a11d14d04e8a6807453203a298c1d14c40e8a6127453083a29821d14c0ce8a6047453013a29801d14b60e8a5a07452c93a29641d14b0ce8a5847,0x453e81a29f00d14f6468a7b03453d11a29e80d14f2c68a7943453c91a29e40d14f1ce8a78c3453c51a29e20d14f0c68a7843453c11a29e00d14ec0e8a7503453a01a29cc0d14e4468a72034538a1a29c48d14e2068a70c7453851a29c20d14e0c68a7043,0x455423a2aa09d15500e8aa407455183a2a881d15424e8aa107455043a2a819d15408e8aa027455003a2a6c1d15340e8a9927454c83a2a619d15308e8a9827454c03a2a481d15220e8a9047454813a2a401d15120e8a8827454403a2a001d14fe0e8a7e03,0x455c41a2ae18d1570868ab823455c01a2ad81d156a068ab403455981a2ac88d1564068ab143455891a2ac40d15618e8ab0a3455841a2ac18d1560868ab023455801a2ab41d15580e8aab07455513a2aa81d15528e8aa927455483a2aa29d15510e8aa867,0x456d83a2b681d15b24e8ad907456c33a2b611d15b04e8ad807456903a2b441d15a08e8ad027456803a2b241d15904e8ac807456003a2afc1d157c068abd03455e01a2aec8d1576068aba23455d01a2ae58d1572868ab923455c81a2ae39d1571868ab8a3,0x457881a2bc31d15e1468af083457831a2bc10d15e0468af003457683a2bb01d15d60e8aea27457503a2ba51d15d24e8ae907457453a2ba21d15d0ce8ae847457413a2ba01d15c80e8ae307457103a2b849d15c20e8ae087457033a2b811d15c04e8ae007,0x458483a2c209d16100e8b0007457f83a2bf80d15fa068afc03457d91a2bec0d15f4468afa03457cb1a2be50d15f2468af903457c73a2be30d15f1468af883457c31a2be10d15f0468af803457b03a2bd40d15e8068af303457911a2bc80d15e2868af123,0x4594a3a2ca49d16520e8b28a7459443a2ca19d16508e8b2827459403a2c901d16460e8b2207459093a2c841d16410e8b2067459023a2c809d16400e8b1b07458d03a2c649d16320e8b1867458c23a2c609d16300e8b1207458883a2c411d16204e8b1007,0x459ca1a2ce48d1672068b38e7459c61a2ce28d1671068b3863459c21a2ce08d1670068b3607459a81a2cd00d1666068b3223459901a2cc50d1662468b3103459863a2cc28d1661068b3063459821a2cc08d1660068b2d07459603a2cac1d16544e8b2a07,0x45b083a2d821d16c0ce8b604745b013a2d801d16b60e8b5a0745ac93a2d641d16b0ce8b584745ac13a2d601d16a40e8b510745a823a2d409d16a00e8b490745a413a2d201d16800e8b3f07459f01a2cf40d1678068b3b23459d81a2ce88d1674068b3963,0x45ba01a2dcc0d16e4468b720345b8a1a2dc48d16e2068b70c745b851a2dc20d16e0c68b704345b811a2dc00d16da0e8b6c0745b583a2da89d16d40e8b694745b493a2da41d16d14e8b688745b433a2da11d16d04e8b680745b203a2d8c1d16c40e8b6127,0x45cc03a2e481d17220e8b904745c813a2e401d17120e8b882745c403a2e001d16fe0e8b7e0345be81a2df00d16f6468b7b0345bd11a2de80d16f2c68b794345bc91a2de40d16f1ce8b78c345bc51a2de20d16f0c68b784345bc11a2de00d16ec0e8b7503,0x45d803a2eb41d17580e8bab0745d513a2ea81d17528e8ba92745d483a2ea29d17510e8ba86745d423a2ea09d17500e8ba40745d183a2e881d17424e8ba10745d043a2e819d17408e8ba02745d003a2e6c1d17340e8b992745cc83a2e619d17308e8b9827,0x45de01a2eec8d1776068bba2345dd01a2ee58d1772868bb92345dc81a2ee39d1771868bb8a345dc41a2ee18d1770868bb82345dc01a2ed81d176a0e8bb40745d983a2ec89d17640e8bb14745d893a2ec41d17618e8bb0a745d843a2ec19d17608e8bb027,0x45f413a2fa01d17c80e8be30745f103a2f849d17c20e8be08745f033a2f811d17c04e8be00745ed83a2f681d17b24e8bd90745ec33a2f611d17b04e8bd80745e903a2f441d17a08e8bd02745e803a2f241d17904e8bc80745e003a2efc1d177c068bbd03,0x45fc33a2fe11d17f04e8bf80745fb03a2fd41d17e80e8bf30745f913a2fc81d17e28e8bf12745f883a2fc31d17e14e8bf08745f833a2fc11d17e04e8bf00745f683a2fb01d17d60e8bea2745f503a2fa51d17d24e8be90745f453a2fa21d17d0ce8be847,0x460d03a30649d18320e8c1867460c23a30609d18300e8c1207460883a30411d18204e8c1007460483a30209d18100e8c000745ff83a2ff81d17fa0e8bfc0745fd93a2fec1d17f44e8bfa0745fcb3a2fe51d17f24e8bf90745fc73a2fe31d17f14e8bf887,0x461863a30c29d18610e8c3067461823a30c09d18600e8c2d07461603a30ac1d18544e8c2a074614a3a30a49d18520e8c28a7461443a30a19d18508e8c2827461403a30901d18460e8c2207461093a30841d18410e8c2067461023a30809d18400e8c1b07,0x462413a31201d18800e8c3f07461f01a30f40d1878068c3b23461d81a30e88d1874068c3963461ca1a30e48d1872068c38e7461c61a30e28d1871068c3863461c21a30e08d1870068c3607461a83a30d01d18660e8c3227461903a30c51d18624e8c3107,0x463493a31a41d18d14e8c6887463433a31a11d18d04e8c6807463203a318c1d18c40e8c6127463083a31821d18c0ce8c6047463013a31801d18b60e8c5a07462c93a31641d18b0ce8c5847462c13a31601d18a40e8c5107462823a31409d18a00e8c4907,0x463c91a31e40d18f1ce8c78c3463c51a31e20d18f0c68c7843463c11a31e00d18ec0e8c7507463a03a31cc1d18e44e8c72074638a3a31c49d18e20e8c70c7463853a31c21d18e0ce8c7047463813a31c01d18da0e8c6c07463583a31a89d18d40e8c6947,0x465043a32819d19408e8ca027465003a326c1d19340e8c9927464c83a32619d19308e8c9827464c03a32481d19220e8c9047464813a32401d19120e8c8827464403a32001d18fe0e8c7e03463e81a31f00d18f6468c7b03463d11a31e80d18f2c68c7943,0x465983a32c89d19640e8cb147465893a32c41d19618e8cb0a7465843a32c19d19608e8cb027465803a32b41d19580e8cab07465513a32a81d19528e8ca927465483a32a29d19510e8ca867465423a32a09d19500e8ca407465183a32881d19424e8ca107,0x466903a33441d19a08e8cd027466803a33241d19904e8cc807466003a32fc1d197c068cbd03465e01a32ec8d1976068cba23465d01a32e58d1972868cb923465c81a32e39d1971868cb8a3465c41a32e18d1970868cb823465c01a32d81d196a0e8cb407,0x467683a33b01d19d60e8cea27467503a33a51d19d24e8ce907467453a33a21d19d0ce8ce847467413a33a01d19c80e8ce307467103a33849d19c20e8ce087467033a33811d19c04e8ce007466d83a33681d19b24e8cd907466c33a33611d19b04e8cd807,0x467d91a33ec0d19f4468cfa03467cb1a33e50d19f2468cf903467c73a33e30d19f1468cf883467c31a33e10d19f0468cf803467b03a33d41d19e80e8cf307467913a33c81d19e28e8cf127467883a33c31d19e14e8cf087467833a33c11d19e04e8cf007,0x469403a34901d1a460e8d2207469093a34841d1a410e8d2067469023a34809d1a400e8d1b07468d03a34649d1a320e8d1867468c23a34609d1a300e8d1207468883a34411d1a204e8d1007468483a34209d1a100e8d0007467f83a33f80d19fa068cfc03,0x469c21a34e08d1a70068d3607469a83a34d01d1a660e8d3227469903a34c51d1a624e8d3107469863a34c29d1a610e8d3067469823a34c09d1a600e8d2d07469603a34ac1d1a544e8d2a074694a3a34a49d1a520e8d28a7469443a34a19d1a508e8d2827,0x46ac93a35641d1ab0ce8d584746ac13a35601d1aa40e8d510746a823a35409d1aa00e8d490746a413a35201d1a800e8d3f07469f01a34f40d1a78068d3b23469d81a34e88d1a74068d3963469ca1a34e48d1a72068d38e7469c61a34e28d1a71068d3863],
#[0x46b853a35c21d1ae0ce8d704746b813a35c01d1ada0e8d6c0746b583a35a89d1ad40e8d694746b493a35a41d1ad14e8d688746b433a35a11d1ad04e8d680746b203a358c1d1ac40e8d612746b083a35821d1ac0ce8d604746b013a35801d1ab60e8d5a07,0x46c403a36001d1afe0e8d7e0346be81a35f00d1af6468d7b0346bd11a35e80d1af2c68d794346bc91a35e40d1af1ce8d78c346bc51a35e20d1af0c68d784346bc11a35e00d1aec0e8d750746ba03a35cc1d1ae44e8d720746b8a3a35c49d1ae20e8d70c7,0x46d483a36a29d1b510e8da86746d423a36a09d1b500e8da40746d183a36881d1b424e8da10746d043a36819d1b408e8da02746d003a366c1d1b340e8d992746cc83a36619d1b308e8d982746cc03a36481d1b220e8d904746c813a36401d1b120e8d8827,0x46dc81a36e39d1b71868db8a346dc41a36e18d1b70868db82346dc01a36d81d1b6a0e8db40746d983a36c89d1b640e8db14746d893a36c41d1b618e8db0a746d843a36c19d1b608e8db02746d803a36b41d1b580e8dab0746d513a36a81d1b528e8da927,0x46f033a37811d1bc04e8de00746ed83a37681d1bb24e8dd90746ec33a37611d1bb04e8dd80746e903a37441d1ba08e8dd02746e803a37241d1b904e8dc80746e003a36fc1d1b7c068dbd0346de01a36ec8d1b76068dba2346dd01a36e58d1b72868db923,0x46f913a37c81d1be28e8df12746f883a37c31d1be14e8df08746f833a37c11d1be04e8df00746f683a37b01d1bd60e8dea2746f503a37a51d1bd24e8de90746f453a37a21d1bd0ce8de84746f413a37a01d1bc80e8de30746f103a37849d1bc20e8de087,0x470883a38411d1c204e8e1007470483a38209d1c100e8e000746ff83a37f81d1bfa0e8dfc0746fd93a37ec1d1bf44e8dfa0746fcb3a37e51d1bf24e8df90746fc73a37e31d1bf14e8df88746fc33a37e11d1bf04e8df80746fb03a37d41d1be80e8df307,0x471603a38ac1d1c544e8e2a074714a3a38a49d1c520e8e28a7471443a38a19d1c508e8e2827471403a38901d1c460e8e2207471093a38841d1c410e8e2067471023a38809d1c400e8e1b07470d03a38649d1c320e8e1867470c23a38609d1c300e8e1207,0x471d83a38e89d1c740e8e3967471ca3a38e49d1c720e8e38e7471c63a38e29d1c710e8e3867471c23a38e09d1c700e8e3607471a83a38d01d1c660e8e3227471903a38c51d1c624e8e3107471863a38c29d1c610e8e3067471823a38c09d1c600e8e2d07,0x473203a398c1d1cc40e8e6127473083a39821d1cc0ce8e6047473013a39801d1cb60e8e5a07472c93a39641d1cb0ce8e5847472c13a39601d1ca40e8e5107472823a39409d1ca00e8e4907472413a39201d1c800e8e3f07471f03a38f41d1c780e8e3b27,0x473c13a39e01d1cec0e8e7507473a03a39cc1d1ce44e8e72074738a3a39c49d1ce20e8e70c7473853a39c21d1ce0ce8e7047473813a39c01d1cda0e8e6c07473583a39a89d1cd40e8e6947473493a39a41d1cd14e8e6887473433a39a11d1cd04e8e6807,0x474c83a3a619d1d308e8e9827474c03a3a481d1d220e8e9047474813a3a401d1d120e8e8827474403a3a001d1cfe0e8e7e07473e83a39f01d1cf64e8e7b07473d13a39e81d1cf2ce8e7947473c93a39e41d1cf1ce8e78c7473c53a39e21d1cf0ce8e7847,0x475843a3ac19d1d608e8eb027475803a3ab41d1d580e8eab07475513a3aa81d1d528e8ea927475483a3aa29d1d510e8ea867475423a3aa09d1d500e8ea407475183a3a881d1d424e8ea107475043a3a819d1d408e8ea027475003a3a6c1d1d340e8e9927,0x476003a3afc1d1d7c0e8ebd07475e03a3aec9d1d760e8eba27475d03a3ae59d1d728e8eb927475c83a3ae39d1d718e8eb8a7475c43a3ae19d1d708e8eb827475c03a3ad81d1d6a0e8eb407475983a3ac89d1d640e8eb147475893a3ac41d1d618e8eb0a7,0x477453a3ba21d1dd0ce8ee847477413a3ba01d1dc80e8ee307477103a3b849d1dc20e8ee087477033a3b811d1dc04e8ee007476d83a3b681d1db24e8ed907476c33a3b611d1db04e8ed807476903a3b441d1da08e8ed027476803a3b241d1d904e8ec807,0x477c73a3be31d1df14e8ef887477c33a3be11d1df04e8ef807477b03a3bd41d1de80e8ef307477913a3bc81d1de28e8ef127477883a3bc31d1de14e8ef087477833a3bc11d1de04e8ef007477683a3bb01d1dd60e8eea27477503a3ba51d1dd24e8ee907,0x479023a3c809d1e400e8f1b07478d03a3c649d1e320e8f1867478c23a3c609d1e300e8f1207478883a3c411d1e204e8f1007478483a3c209d1e100e8f0007477f83a3bf81d1dfa0e8efc07477d93a3bec1d1df44e8efa07477cb3a3be51d1df24e8ef907,0x479903a3cc51d1e624e8f3107479863a3cc29d1e610e8f3067479823a3cc09d1e600e8f2d07479603a3cac1d1e544e8f2a074794a3a3ca49d1e520e8f28a7479443a3ca19d1e508e8f2827479403a3c901d1e460e8f2207479093a3c841d1e410e8f2067,0x47a823a3d409d1ea00e8f490747a413a3d201d1e800e8f3f07479f03a3cf41d1e780e8f3b27479d83a3ce89d1e740e8f3967479ca3a3ce49d1e720e8f38e7479c63a3ce29d1e710e8f3867479c23a3ce09d1e700e8f3607479a83a3cd01d1e660e8f3227,0x47b583a3da89d1ed40e8f694747b493a3da41d1ed14e8f688747b433a3da11d1ed04e8f680747b203a3d8c1d1ec40e8f612747b083a3d821d1ec0ce8f604747b013a3d801d1eb60e8f5a0747ac93a3d641d1eb0ce8f584747ac13a3d601d1ea40e8f5107,0x47bd13a3de81d1ef2ce8f794747bc93a3de41d1ef1ce8f78c747bc53a3de21d1ef0ce8f784747bc13a3de01d1eec0e8f750747ba03a3dcc1d1ee44e8f720747b8a3a3dc49d1ee20e8f70c747b853a3dc21d1ee0ce8f704747b813a3dc01d1eda0e8f6c07,0x47d183a3e881d1f424e8fa10747d043a3e819d1f408e8fa02747d003a3e6c1d1f340e8f992747cc83a3e619d1f308e8f982747cc03a3e481d1f220e8f904747c813a3e401d1f120e8f882747c403a3e001d1efe0e8f7e0747be83a3df01d1ef64e8f7b07,0x47dc03a3ed81d1f6a0e8fb40747d983a3ec89d1f640e8fb14747d893a3ec41d1f618e8fb0a747d843a3ec19d1f608e8fb02747d803a3eb41d1f580e8fab0747d513a3ea81d1f528e8fa92747d483a3ea29d1f510e8fa86747d423a3ea09d1f500e8fa407,0x47ec33a3f611d1fb04e8fd80747e903a3f441d1fa08e8fd02747e803a3f241d1f904e8fc80747e003a3efc1d1f7c0e8fbd0747de03a3eec9d1f760e8fba2747dd03a3ee59d1f728e8fb92747dc83a3ee39d1f718e8fb8a747dc43a3ee19d1f708e8fb827,0x47f833a3fc11d1fe04e8ff00747f683a3fb01d1fd60e8fea2747f503a3fa51d1fd24e8fe90747f453a3fa21d1fd0ce8fe84747f413a3fa01d1fc80e8fe30747f103a3f849d1fc20e8fe08747f033a3f811d1fc04e8fe00747ed83a3f681d1fb24e8fd907,0x47ff83a3ff81d1ffa0e8ffc0747fd93a3fec1d1ff44e8ffa0747fcb3a3fe51d1ff24e8ff90747fc73a3fe31d1ff14e8ff88747fc33a3fe11d1ff04e8ff80747fb03a3fd41d1fe80e8ff30747f913a3fc81d1fe28e8ff12747f883a3fc31d1fe14e8ff087,0x4801f02400f012007409003804801b02400d012006409003004801702400b0120054090028048013024009012004409002004800f024007012003409001804800b0240050120024090010048007024003012001409000804800302400101200040900004,0x4803f02401f01200f409007804803b02401d01200e409007004803702401b01200d409006804803302401901200c409006004802f02401701200b409005804802b02401501200a4090050048027024013012009409004804802302401101200840900400,0x4805f02402f01201740900b804805b02402d01201640900b004805702402b01201540900a804805302402901201440900a004804f024027012013409009804804b0240250120124890090448047024023012011409008804804302402101201048900804,0x4807f02403f01201f40900f804807b02403d01201e40900f004807702403b01201d40900e804807302403901201c40900e004806f02403701201b40900d804806b02403501201a40900d004806702403301201940900c804806302403101201840900c00,0x4809f02404f012027409013804809b02404d012026409013004809702404b0120254090128048093024049112024489012044808f024047012023409011804808b0240451120224890110448087024043012021409010804808302404111202048901004,0x480bf02405f01202f40901780480bb02405d01202e40901700480b702405b01202d40901680480b302405901202c40901600480af02405701202b40901580480ab02405501202a40901500480a702405301202940901480480a302405101202840901400],
#[0x480df02406f01203740901b80480db22406d11203648901b04480d702406b01203540901a80480d322406911203448901a04480cf02406701203340901980480cb22406511203248901904480c702406301203140901880480c322406111203048901804,0x480ff02407f01203f40901f80480fb02407d01203e40901f00480f702407b01203d40901e80480f302407901203c40901e00480ef02407701203b40901d80480eb02407501203a40901d00480e702407301203940901c80480e302407101203840901c00,0x4811f02408f012047409023844811b22408d112046489023044811702408b0120454090228448113224089112044489022044810f024087012043409021844810b2240851120424890210448107024083012041409020844810322408111204048902004,0x4813f02409f01204f409027804813b02409d01204e409027004813702409b01204d409026804813302409901204c409026004812f02409701204b409025804812b02409501204a4090250048127024093012049409024844812322409111204848902404,0x4815f0240af01205748902b844815b2240ad11205648902b04481570240ab01205548902a84481532240a911205448902a044814f0240a7012053489029844814b2240a511205248902904481470240a301205148902884481432240a111205048902804,0x4817f0240bf01205f40902f804817b0240bd01205e40902f00481770240bb01205d40902e80481730240b901205c40902e004816f0240b701205b48902d844816b2240b511205a48902d04481670240b301205948902c84481632240b111205848902c04,0x4819f0240cf112067489033844819b2240cd11206648903304481970240cb11206548903284481932240c9112064489032044818f0240c7112063489031844818b2240c511206248903104481870240c311206148903084481832240c111206048903004,0x481bf0240df01206f40903780481bb0240dd01206e40903700481b70240db11206d48903684481b32240d911206c48903604481af0240d711206b48903584481ab2240d511206a48903504481a70240d311206948903484481a32240d111206848903404,0x481df2240ef11207748903b84481db2240ed11207648903b04481d72240eb11207548903a84481d32240e911207448903a04481cf2240e711207348903984481cb2240e511207248903904481c72240e311207148903884481c32240e111207048903804,0x481ff2240ff11207f48903f84481fb2240fd11207e48903f04481f72240fb11207d48903e84481f32240f911207c48903e04481ef2240f711207b48903d84481eb2240f511207a48903d04481e72240f311207948903c84481e32240f111207848903c04,0x48224024111812088809044204821f02410f012087409043804821b02410d012086409042e04821602410a8120850090426048212024108812083c09041c04820d024106012082c090414048209224103812081809040a04820402410181208080904024,0x4824a024124912091c09048c048245024122012090c09048404823f02411f01208f409047804823b02411d01208e409046e04823602411a81208d009046604823202411881208bc09045c04822d02411601208ac090454048229024113812089809044a0,0x4826e02413681209b00904d604826a024134812099c0904cc048265024132012098c0904c404826102412f81209780904ba04825c02412d81209680904b204825702412b01209540904a8048253024129012094409049e04824e02412681209300904960,0x4829502414a0120a4c0905244482912241478120a3809051a04828c0241458120a288905124482870241430120a1409050804828302413f81209f80904fa04827c02413d81209e80904f204827702413b01209d40904e804827302413901209c40904de0,0x482ba02415c8120adc09056c0482b502415a0120acc0905640482b10241578120ab809055a0482ac0241558120aa80905520482a70241530120a940905480482a30241510120a8409053e04829e02414e8120a7009053604829a02414c8120a5c09052c0,0x482e20241708120b7c0905bc0482dd02416e0120b6c8905b44482d922416b8120b580905aa0482d40241699120b488905a24482cf0241670120b340905980482cb2241651120b2489058e0482c60241628120b1009057e0482be02415e8120af00905760,0x4830b2241851120c2489060e0483060241828120bfc0905fc0482fd02417e0120bec0905f40482f902417b8120bd80905ea0482f40241798120bc80905e20482ef0241770120bb40905d80482eb0241750120ba40905ce0482e60241728120b900905c60,0x4832f0241970120cb409065804832b0241950120ca409064e0483260241928120c908906464483222241909120c7c09063c04831d02418e1120c6c89063444831922418b8120c5809062a0483142241899120c4889062244830f0241870120c340906184,0x4835a2241ac9120d5c0906ac0483552241aa1120d4c8906a44483512241a78120d3809069a44834c2241a59120d288906924483470241a30120cfc09067c04833d02419e0120cec09067404833902419b8120cd809066a0483340241998120cc80906620,0x4837e0241be8120df00906f604837a0241bc8120ddc0906ec0483750241ba0120dcc0906e40483710241b78120db80906da44836c2241b59120da88906d24483670241b30120d948906c84483632241b11120d848906be04835e0241ae9120d708906b64,0x483aa2241d49120e9c09074c4483a52241d21120e8c8907444483a12241cf8120e7889073a44839c2241cd9120e688907324483970241cb1120e548907284483932241c91120e4489071e04838e2241c69120e3089071644838a2241c49120e1c0906fe0,0x483d62241ea9120f508907a64483d22241e89120f3c89079c4483cd2241e61120f2c8907944483c92241df8120ef809077a0483bc0241dd8120ee80907720483b70241db1120ed48907684483b32241d91120ec489075e0483ae2241d69120eb08907564,0x483fb2241fd1120fe48907ee4483f62241fa9120fd08907e64483f22241f89120fbc8907dc4483ed2241f61120fac8907d44483e92241f39120f988907ca4483e42241f19120f888907c24483df2241ef1120f748907b84483db2241ed1120f648907ae4,0x48425024212012108c09084404841f02420f012107409083804841b02420d012105c09082c04841502420a012104c09082444840f024207012103409081804840b024205152101c09080c048405024202012100c0908045483ff2241ff1120ff48907f84,0x4845602422a81211500908a6048452224227812113809089a04844c024223812111809088a04843f02421f01210f409087804843b02421d01210dc09086c04843502421a01210cc09086404842f02421701210b409085804842b024215012109c09084c0,0x4848702423f81211f80908fa04847c02423d81211e80908ee04847602423a81211d00908e604847202423781211b80908da04846c02423581211a80908ce04846602423281211900908c604846202422f81211780908ba04845c02422d81211680908ae0,0x484b602425a81212d00909660484b202425781212b809095a0484ac02425581212a809094e0484a602425281212900909460484a202424f812127809093a04849c02424d812126809092e04849602424a8121250090926048492224247812123809091a0,0x484ee02427681213b00909d60484ea02427381213980909ca0484e402427181213880909be0484de02426e81213700909b64484da22426b81213580909aa0484d4024269912134889099e0484ce02425f81212f809097a0484bc02425d81212e809096e0,0x485270242930121494090a48448523224291112147c090a3c04851d02428e112146c890a3444851702428b0121454090a28448513224289112143c0909fe0484fe02427e81213f00909f60484fa02427b81213d80909ea0484f402427981213c80909de0,0x485632242b1112157c090abc04855d2242ae112156c890ab44485570242ab0121554890aa84485532242a911214fc090a7c04853d02429e01214ec090a7404853702429b01214d4090a6804853302429901214bc090a5c04852d02429601214ac090a540,0x4859d2242ce112166c890b344485970242cb1121654890b284485932242c911215fc090afc04857d0242be01215ec090af40485770242bb01215d4090ae80485730242b901215bc090adc04856d2242b611215ac890ad44485670242b30121594890ac84,0x485d72242eb1121754890ba84485d32242e911216fc090b7c0485bd0242de01216ec090b740485b70242db11216d4890b684485b32242d911216bc090b5c4485ad2242d611216ac890b544485a70242d31121694890b484485a32242d1112167c090b3c4],
#[0x4860402430195217fc890bfc4485fd2242fe11217ec890bf44485f72242fb11217d4890be84485f32242f911217bc890bdc4485ed2242f611217ac890bd44485e72242f31121794890bc84485e32242f1112177c890bbc4485dd2242ee112176c890bb44,0x4863602431a81218d0090c6604862f02431701218b4090c5804862b0243138121898090c4a048624024311812187c090c3c04861d02430e012186c890c2e04861602430a8121850090c2654860f0243070121834090c1804860b2a43038121818090c0a0,0x4867702433b01219d4090ce804867302433781219b8090cda04866c024335812199c090ccc048665024332012198c090cbe04865e02432e8121970090cb644865702432b0121954090c9e04864e02432381218fc090c7c04863d02431e01218ec090c6e0,0x486bf02435f0121af4090d780486bb02435b8121ad8090d6a0486b40243598121abc090d5c0486ad0243560121aac090d4e0486a60243528121a90090d4604869f02434f0121a74090d3804869b22434b8121a58090cfe04867e02433e81219f0090cf60,0x4872322438f8121c78090e3a04871c22438d9121bfc090dfc0486fd02437e0121bec090dee0486f602437a8121bd0090de60486ef0243770121bb4090dd80486eb0243738121b98090dca0486e40243718121b7c090dbc0486dd02436e0121b6c890dae0,0x4876d2243b61121dac890ece0487660243b29121d90890ec644875f0243af0121d74890eb844875b22439f8121cf8090e7a04873c02439d8121cdc090e6c04873502439a0121ccc090e5e04872e0243968121cb0090e560487270243930121c94090e484,0x487b70243db1121ed4890f684487b32243d78121eb8890f5a4487ac2243d59121e9c090f4c4487a52243d21121e8c890f3e04879e2243ce9121e70890f3644877f0243bf0121df4090ef804877b0243bb8121dd8090eea0487740243b98121dbc090edc0,0x488050244021521ffc890ffc4487fd2243fe1121fec890fee4487f62243fa9121fd0890fe64487ef2243f71121fb4890fd84487eb2243f39121f98890fca4487e42243f19121f7c890fbc4487dd2243ee1121f6c890f7e0487be0243de8121ef0090f760,0x4885e02442b81220fc09107c04883d02441e01220dc09106c04883502441a01220bc09105c04882d024416012209c09104c048825024412112207c09103c04881d02440e152205c09102c04881502440a152203c09101c04880d024406152201c09100c0,0x488bd02445e01222dc09116c0488b502445a01222bc09115c0488ad024456012229c09114c0488a5024452112227c0910fe04887e02443e81221f00910ee04887602443a81221d00910de04886e02443681221b00910ce04886602443281221908910be0,0x4893d02449e01224dc09126c04893502449a01224bc09125c04892d024496012249c09124c04892502449211223fc0911fc0488fd02447e01223dc0911ec0488f502447a01223bc0911dc0488ed024476012239c0911cc0488e502447211222fc09117c0,0x489bd0244de01226dc09136c4489b52244da11226bc09135c4489ad2244d6112269c09134c4489a52244d211225fc0912fc04897d0244be01225dc0912ec0489750244ba01225bc0912dc04896d2244b6112259c0912cc0489652244b211224fc09127c0,0x48a26024512952287c09143c048a1d2a450b812285809142a548a0f0245070122834a9140e048a0602450295227fc8913fc4489fd2244fe11227dc8913ec4489f52244fa11227bc8913dc4489ed2244f6112279c8913cc4489e52244f211226fc09137c0,0x48aef0245770122bb489157e048abe02455e8122adc09156c048ab50245578122ab809155a448a7f02453f01229f40914ee048a7602453a81229bc0914dc048a6d22453381228fc09147c048a3d02451b81228d809146a048a2f02451701228b489144e0,0x48bbe0245de8122edc09176c448bb52245d78122eb889175a448b7f0245bf0122df40916ee048b760245ba8122dbc0916dc048b6d22459f8122cf809167a048b3702459b0122cd409165e048b2e0245969122bfc0915fc048afd02457b8122bd80915ea0,0x48cb702465b11231fc0918fc048c7702463b11230fc09187c048c3702461b11230bc09185c548c27024613152307c09183c548c1702460b152303c09181c548c070246031522ffc8917fc448bfd2245fb9122fd88917ea448bef2245f71122fb489177e0,0x48ebf22473f91238fc891c6e548e2f2a4713952387ca91c2e548e0f2a470395237fc891bfc448df72246fb11236fc091b7c048db70246db11235fc091afc048d770246bb11234fc091a7c048d3702469b11233fc0919fc048cf702467b11232fc09197c0,0x4901e02480e812407009203604901a02480c812405c09202c04901502480a012404c092024049011024807812403809201a04900c024805812402809201244900702480301240140920080490030248010124004e91ffe448fbf2247bf9123cfc891dfe4,0x49043024821012410489207e04903e02481e81240f009207604903a02481c81240dc09206c04903502481a01240cc09206404903102481781240b809205a04902c02481581240a80920520490270248130124094092048049023024811012408409203e0,0x4906702483301241940920c804906302483101241840920be04905e02482e81241700920b604905a02482c812415c0920ac04905502482a012414c0920a4049051024827812413809209a04904c024825812412809209244904702482301241140920880,0x4908c0248458124228892112449087024843012421409210804908302484111242048920fe04907e02483e81241f00920f604907a02483c81241dc0920ec04907502483a01241cc0920e404907102483781241b80920da04906c02483581241a80920d20,0x490b102485781242b809215a0490ac02485581242a80921520490a702485301242940921480490a3024851012428409213e04909e02484e812427009213604909a02484c812425c09212c04909502484a012424c092124449091224847812423809211a0,0x490d502486a012434c8921a44490d1224867812433809219a0490cc02486591243288921924490c702486301243140921880490c3224861112430489217e0490be02485e81242f00921760490ba02485c81242dc09216c0490b502485a01242cc0921640,0x490fa02487c81243dc0921ec0490f502487a01243cc0921e40490f102487781243b80921da0490ec02487581243a80921d20490e702487301243940921c80490e302487101243840921be0490de02486e81243700921b64490da22486c912435c0921ac0,0x4911e02488e812447089223644911a22488c912445c09222c04911502488a112444c892224449111224887812443809221a04910c2248859124428892212449107024883012441409220844910322488111244048921fe0490fe02487e81243f00921f60,0x491432248a1112450489227e04913e02489e81244f009227604913a02489c81244dc09226c04913502489a01244cc09226404913102489781244b809225a04912c02489581244a80922520491270248930124494092248449123224891112448489223e0,0x491670248b301245948922c84491632248b111245848922be04915e0248ae91245708922b644915a2248ac912455c0922ac0491552248aa112454c8922a44491512248a7812453809229a44914c2248a591245288922924491470248a301245148922884,0x4918c2248c591246288923124491870248c311246148923084491832248c111246048922fe04917e0248be81245f00922f604917a0248bc81245dc0922ec0491750248ba01245cc0922e40491710248b781245b80922da44916c2248b591245a88922d24,0x491b12248d781246b889235a4491ac2248d591246a88923524491a70248d311246948923484491a32248d1112468489233e04919e2248ce912467089233644919a2248cc912465c09232c4491952248ca112464c8923244491912248c7812463889231a4,0x491d52248ea112474c8923a44491d12248e7912473889239a4491cc2248e591247288923924491c72248e311247148923884491c32248e1112470489237e0491be0248de81246f00923760491ba0248dc81246dc09236c4491b52248da11246cc8923644,0x491fa2248fc91247dc8923ec4491f52248fa11247cc8923e44491f12248f791247b88923da4491ec2248f591247a88923d24491e72248f311247948923c84491e32248f111247848923be4491de2248ee91247708923b64491da2248ec912475c8923ac4,0x49227024913012489409244804922302490f812487809243a04921c02490d812485c09242c04921502490a012484c09241e04920e024906812483009241604920a024903812481809240a04920402490181248080923fe4491fe2248fe91247f08923f64],
#[0x4925b02492b81249580924aa049254024929812493c09249c04924d024926012492c092494049247024923012491409248804924302491f81248f809247a04923c02491d81248dc09246c04923502491a01248cc09245e04922e02491681248b00924560,0x4928d0249460124a2c0925148492870249430124a1409250804927f02493f01249f40924f804927b02493b81249d80924ea04927402493981249bc0924dc04926d02493601249ac0924ce04926602493281249900924c604925f02492f01249740924b80,0x492bf02495f0124af40925780492bb02495b8124ad809256a0492b40249598124abc09255c0492ad0249560124aac09254e0492a60249528124a9009254604929f02494f0124a7409253804929b02494b8124a5809252a0492940249498124a3c09251c0,0x492f502497a0124bcc0925de0492ee0249768124bb00925d60492e70249730124b940925c80492e302496f8124b780925ba0492dc02496d9124b5c0925ac0492d502496a0124b4c89259e0492ce0249668124b300925964492ca4249638124b1809258a0,0x4932c0249958124c9c09264c0493250249921124c8c89263e04931e02498e8124c7089263644931702498b0124c540926284493132249878124c3809261a04930c2249859124c2909260e04930602497f8124bf80925fa0492fc02497d8124bdc0925ec0,0x493642249b19124d7c0926bc04935d2249ae1124d6c8926ae0493560249aa9124d508926a644934f0249a70124d3489269844934b2249a52124d1c09267e04933e02499e8124cf009267604933702499b0124cd40926680493330249978124cb809265a0,0x4939d2249ce1124e6c89272e0493962249ca9124e5089272644938f0249c71124e3489271844938b2249c52124dfc0926fc04937d0249be0124dec0926ee0493760249ba8124dd00926e604936f0249b70124db48926d844936b2249b38124d980926ca4,0x493d62249ea9124f508927a64493cf2249e71124f348927984493cb2249e52124efc09277c0493bd0249de0124eec09276e0493b62249da9124ed08927664493af0249d71124eb48927584493ab2249d38124e9889274a4493a42249d19124e7c09273c4,0x49415024a07812503809281a049407024a030124ffc8927fc4493fd2249fe1124fec8927ee4493f62249fa9124fd08927e64493ef2249f71124fb48927d84493eb2249f39124f988927ca4493e42249f19124f7c8927bc4493dd2249ee1124f6c8927ae4,0x49475024a3781251b80928da049467024a3301251940928be04945e024a2e812515c0928ac049455024a27812513809287e04943e024a1e81250dc09286c049435024a1781250b809285a049427024a13012509409283e04941e024a0e812505c09282c0,0x494e6024a72812537c0929bc0494dd024a6b81253580929aa0494bf024a5f01252f409296e0494b6024a5a81252bc09295c0494ad024a53812529809294a04949f024a4f012527409292e049496024a4a812523c0928fe04947e024a3e81251dc0928ec0,0x4955d224aab8125558092aaa44953f024a9f01254f4092a6e049536024a9a81254bc092a5c04952d024a938125498092a4a04951f024a8f0125474092a2e049516024a8a81253fc0929fc0494fd024a7b81253d80929ea0494ef024a7701253b40929ce0,0x495bf024adf01256f4092b6e0495b6224ada91256bc092b5c4495ad224ad38125698892b4a44959f024acf1125674892b2e049596224aca91255fc092afc04957d024abb81255d8092aea04956f024ab701255b4892ace049566024ab2912557c092abc0,0x496af024b538125a7c092cfe049677024b37812599c092cbe04963f024b1b81258bc092c4e04961f024b0b81257fc892bfc4495fd224afb91257d8892bea4495ef224af711257b4892bce4495e6224af2912577c892bbc4495dd224aeb9125758892baa4,0x4a005025002012800c09400474a0011a4bff9125fdc892fde4497e7224bef9125efc092f6e0497af024bd38125e7c092efe049777024bb78125d9c092ebe04973f024b9b8125cbc092e4e04971f024b7f8125bdc092dde0496e7024b6f8125afc092d6e0,0x4a02f02501701280b409405804a02b025015012809c09404c04a025025012012808c09404404a01f02500f012807409403804a01b02500d012805c09402c04a01502500a012804c09402444a00f025007012803409401804a00b025005112801c09400c0,0x4a05a02502b81281580940aa04a054025029812814889409e04a04e025026812813009409604a04a225023812811809408a04a044025021812810889408234a03f02501f01280f409407804a03b02501d01280dc09406c04a03502501a01280cc0940640,0x4a0830250411128204e940fe04a07e02503e81281f00940f604a07a02503b81281d80940ea04a07402503981281c80940de04a06e02503681281b00940d604a06a02503381281980940ca04a06402503181281880940be04a05e02502e81281700940b60,0x4a0ad02505601282ac09415404a0a7025053012829409414804a0a3025051012827c09413c04a09d02504e012826c09413404a09702504b012825409412804a093025049112823c09411c04a08d025046012822c09411444a08702504301282140941080,0x4a0d602506a81283500941a644a0d2225067812833809419a04a0cc025065912832889418e04a0c6025062812831009418644a0c22250609d282fc09417c04a0bd02505e01282ec09417404a0b702505b01282d409416804a0b302505901282bc09415c0,0x4a1013a507f81283f80941fa04a0fc02507d81283e80941ee04a0f602507a81283d00941e604a0f202507781283b80941da04a0ec02507581283a80941ce04a0e602507281283900941c604a0e202506f81283780941ba04a0dc02506d91283688941ae0,0x4a12b025095012849c09424c04a125025092112848c89424444a11f02508f012847409423844a11b22508d112845c09422c04a11502508a112844c89422444a10f025087012843409421844a10b225085112841c09420c04a105025082112840c8942044,0x4a1542250a9912854889429e04a14e0250a6912853089429644a14a2250a3812851809428a44a1442250a1912850889428274a13f02509f01284f409427804a13b02509d01284dc09426c04a13502509a01284cc09426404a12f02509701284b40942580,0x4a17e0250be81285f00942f604a17a0250bb81285d80942ea04a1740250b981285c80942de04a16e0250b691285b08942d644a16a2250b381285980942ca44a1642250b191285888942be04a15e0250ae91285708942b644a15a2250ab81285580942aa4,0x4a1a70250d3112869489434844a1a32250d1112867c09433c44a19d2250ce112866c89433444a1970250cb112865489432844a1932250c9112863c09431c44a18d2250c6112862c89431444a1870250c3112861489430844a1832250c11128604e942fe0,0x4a1d22250e7912873889439a44a1cc2250e5912872889438e44a1c62250e2912871089438644a1c22250e09d286fc09437c04a1bd0250de01286ec09437404a1b70250db11286d489436844a1b32250d911286bc09435c44a1ad2250d611286ac8943544,0x4a1fc2250fd91287e88943ee44a1f62250fa91287d08943e644a1f22250f791287b88943da44a1ec2250f591287a88943ce44a1e62250f291287908943c644a1e22250ef91287788943ba44a1dc2250ed91287688943ae44a1d62250ea91287508943a64,0x4a24502512201288fc09447c04a23d02511b81288d809446a04a22f02511701288b409444e04a226025112812887c09443c04a21d02510b812885809442a04a20f025107012883409441804a207025103012881409440804a2030250ff91287f88943fa4,0x4a2950251478128a3809451a04a28c0251438128a1809450a04a27f02513f01289f40944ee04a27602513a81289bc0944dc04a26d02513381289980944ca04a25f02512f01289740944ae04a25602512a812893c09449c04a24d025126012891c09448c0,0x4a2e70251730128b940945be04a2de02516e8128b5c0945ac04a2d50251678128b3809459a04a2cc0251638128b1809457e04a2be02515e8128adc09456c04a2b50251578128ab809455a04a2a70251530128a9409453e04a29e02514e8128a5c09452c0,0x4a33f02519f0128cf409466e04a33602519a8128cbc09465c04a32d0251938128c9809464a04a31f02518f0128c7409462e04a31602518a8128c3c09461c04a30d0251862128c1c0945fe04a2fe02517e8128bdc0945ec04a2f50251778128bb80945da0,0x4a39f0251cf1128e7489472e04a3962251ca9128e3c09471c44a38d2251c62128dfc0946fc04a37d0251bb8128dd80946ea04a36f0251b70128db48946ce04a3660251b29128d7c0946bc04a35d2251ab8128d580946aa44a34f0251a70128d348946988],
#[0x4a3fd2251fb9128fd88947ea44a3ef2251f71128fb48947ce44a3e62251f29128f7c8947bc44a3dd2251eb9128f588947aa44a3cf2251e71128f3489479884a3bf0251df0128ef409476e04a3b62251da9128ebc09475c44a3ad2251d38128e9889474a4,0x4b01e02580e812c07009603644b01702580b012c05409602804b013225807812c03809601a04b00c025805912c01c09600c04b005025802012c00ce9600434b0011a52eba12965c094aae04a51702526b812925c0948ae04a4170252078128ffc8947fc4,0x4b04e025826812c13009609644b047025823012c11409608804b0432258210d2c10469607e04b03e02581e812c0f009607604b03702581b012c0d409606804b033025817812c0b809605a04b02c025815812c09c09604c04b025025812012c08c09603e0,0x4b0811a583f812c1f80960fa04b07c02583d812c1dc0960ec04b07502583a012c1cc0960de04b06e025836812c1b00960d604b067025833012c1940960c804b06302582f812c1780960ba04b05c02582d912c15c0960ac04b05502582a012c14c89609e0,0x4b0b3025857812c2b809615a04b0ac025855812c29c09614c04b0a5025852012c28c09613e04b09e02584e812c27009613644b09702584b012c25409612804b093225847812c23809611a04b08c025845912c21c09610c04b085025842012c20c8961043,0x4b0e302586f812c3780961ba04b0dc02586d912c35c0961ac04b0d502586a012c34c89619e04b0ce025866812c33009619644b0c7025863012c31409618804b0c32258611d2c304e9617e04b0be02585e812c2f009617604b0b702585b012c2d40961680,0x4b113225887812c43809621a04b10c225885912c41c09620c04b105025882112c40c89620474b1013a587f812c3f80961fa04b0fc02587d812c3dc0961ec04b0f502587a012c3cc0961de04b0ee025876812c3b00961d604b0e7025873012c3940961c80,0x4b1432258a11d2c504e9627e04b13e02589e812c4f009627604b13702589b012c4d409626804b133025897812c4b809625a04b12c025895812c49c09624c04b125025892112c48c89623e04b11e02588e812c47089623644b11702588b012c4540962284,0x4b1750258ba012c5cc0962de04b16e0258b6912c5b08962d644b1670258b3012c5948962c844b1632258af812c5780962ba44b15c2258ad912c55c0962ac04b1552258aa112c54c89629e04b14e0258a6912c53089629644b1470258a3012c5148962884,0x4b1a52258d2112c68c89633e04b19e2258ce912c67089633644b1970258cb112c65489632844b1932258c7812c63889631a44b18c2258c5912c61c09630c44b1852258c2112c60c89630474b1813a58bf812c5f80962fa04b17c0258bd812c5dc0962ec0,0x4b1d52258ea112c74c89639e44b1ce2258e6912c73089639644b1c72258e3112c71489638844b1c32258e11d2c704e9637e04b1be0258de812c6f009637604b1b70258db112c6d489636844b1b32258d7812c6b889635a44b1ac2258d5912c69c09634c4,0x4b20d025903812c81809640a04b2040258ff912c7f88963fa44b1fc2258fd912c7dc8963ec44b1f52258fa112c7cc8963de44b1ee2258f6912c7b08963d644b1e72258f3112c7948963c844b1e32258ef912c7788963ba44b1dc2258ed912c75c8963ac4,0x4b2c702595f812cadc09655e04b2a702594f812ca5c09651e04b28e025946812ca1c09650c04b27f02593b812c9bc0964ce04b25f02592b812c93c09649c04b24d025923812c91809648a04b23f02591b812c8bc09644e04b21f02590b812c83c09641c0,0x4b39f0259cb812ce3c09671c84b38d4259bf812cddc0966de04b3670259af812cd5c09669e04b34e0259a6a12ccfc09666e04b32f025993812cc7c09662e04b30f025987012cc340965fe04b2f7025977812cb9c0965be04b2d7025967812cb3809659a0,0x4c01f02600f013007409803844c01702600b013005409802844c00f026007013003409801844c007026003013001409800874c0031a60010d300046967fe44b3f72259f7912cf9c8967be44b3d72259e7912cf3909679a84b3bf0259db812cebc09674e0,0x4c05c22602b81301580980aa04c054226027813013809809a04c04c226023813011809808a04c0442260218d3010869808234c03f02601f01300f409807804c03702601b01300d409806804c02f02601701300b409805804c02702601301300940980484,0x4c09502604a113023c09811c04c08d026046113021c09810c04c085026042113020c69810434c0811a603f81301f80980fa04c07c02603b81301d80980ea04c07402603781301b80980da04c06c02603381301980980ca04c06422602f81301780980ba0,0x4c0ce026066813033089818e04c0c6026062813031089818634c0c21a60608d302fc09817c04c0bd02605e01302dc09816c04c0b502605a01302bc09815c04c0ad026056013029c09814c04c0a5026052113027c09813c04c09d02604e113025c09812c0,0x4c107026083013041409820844c1033a60811d30404e981fe04c0fe02607e81303f00981ee04c0f602607a81303d00981de04c0ee02607681303b00981ce04c0e602607281303908981be04c0de02606e81303708981ae04c0d602606a813035089819e0,0x4c1442260a19d30508e9828274c13f02609f01304f409827804c13702609b01304d409826804c12f02609701304b409825804c127026093013049409824844c11f02608f013047409823844c11702608b013045409822844c10f02608701304340982184,0x4c1813a60bf81305f80982fa04c17c0260bb81305d80982ea04c1740260b781305b80982da44c16c2260b381305980982ca44c1642260af81305780982ba44c15c2260ab81305580982aa44c1542260a7813053809829a44c14c2260a3813051809828a4,0x4c1bd0260de01306dc09836c44c1b52260da11306bc09835c44c1ad2260d6113069c09834c44c1a52260d2113067c09833c44c19d2260ce113065c09832c44c1952260ca113063c09831c44c18d2260c6113061c09830c44c1852260c2113060ce983047,0x4c1f62260fa91307d08983de44c1ee2260f691307b08983ce44c1e62260f291307908983be44c1de2260ee91307708983ae44c1d62260ea913075089839e44c1ce2260e6913073089838e44c1c62260e2913071089838674c1c23a60e09d306fc09837c0,0x4d01702680b013405489a01e04d00e026806913401c09a00c04d0053a68020d3400c69a00434d0011a61e7a130e3c09869e04c30f0261678130a3c09850e04c24f026123813091809841e04c20702610301308140983fe44c1fe2260fe91307f08983ee4,0x4d06522682f813417809a0ba44d05702682b013415489a09e04d04e026826913411c09a08c04d0452268220d3410c69a08434d0411a681f81340f809a07a04d03702681b01340d409a05e04d02e026816913409c09a04c04d02522680f813407809a03a4,0x4d0ae026856913429c09a14c04d0a522684f813427809a13a44d09702684b013425489a11e04d08e026846913421c09a10c04d0852268420d3420c69a10434d0811a683f81341f809a0fa04d07702683b01341d409a0de04d06e026836913419c09a0cc0,0x4d0f702687b01343d409a1de04d0ee026876913439c09a1cc04d0e522686f813437809a1ba44d0d702686b013435489a19e04d0ce026866913431c09a18c04d0c52268620d3430c69a18434d0c11a685f81342f809a17a04d0b702685b01342d409a15e0,0x4d1413a689f81344f809a27a04d13702689b01344d409a25e04d12e026896913449c09a24c04d12522688f813447809a23a44d11702688b013445489a21e04d10e026886913441c09a20c04d1052268820d3440c69a20434d1011a687f81343f809a1fa0,0x4d1852268c21d3460ce9a30474d1813a68bf81345f809a2fa04d1770268bb01345d409a2de04d16e0268b6913459c09a2cc04d1652268af813457809a2ba44d1570268ab013455489a29e04d14e0268a6913451c09a28c04d1452268a21d3450ce9a2847,0x4d1ce2268e6913471c89a38c44d1c52268e21d3470ce9a38474d1c13a68df81346f809a37a04d1b70268db11346d489a35e04d1ae2268d6913469c09a34c44d1a52268cf813467889a33a44d1970268cb113465489a31e04d18e2268c6913461c09a30c4,0x4e016227007813803889c00e04e0063a70028d3801069c00634e0021a70008d3491c09a40e04d2060268ff91347f889a3fa44d1f72268fb11347d489a3de44d1ee2268f6913479c89a3cc44d1e52268ef913477889a3ba44d1d72268eb113475489a39e4,0x4e07f02703f01381dc09c0ec44e06f027037113819c09c0cc44e05f02702f113815c09c0ac44e04f027027113811c09c08c44e0451a70220d3810c69c08434e0411a701f81380f809c06e04e03622701781380b889c04e04e02622700f813807889c02e0],
#[0x4e0d702706b113833c09c19c44e0c7027063113831469c18834e0c31a70610d3830469c17e04e0be02705b81382d889c15e04e0ae227053813829889c13e04e09e22704b813825889c11e04e08e227043813821889c10a34e0841a70418d3820869c1023,0x4e1411a709f81384f809c26e04e13622709781384b889c24e04e12622708f813847889c22e04e116227087813843889c20e04e1062270828d3841069c20634e1021a70808d383fc09c1fc04e0f702707b11383bc09c1dc44e0e7027073113837c09c1bc4,0x4e19e2270cb813865889c31e04e18e2270c3813861889c30a74e1843a70c19d38608e9c30274e17f0270bf01385dc09c2ec44e16f0270b7113859c09c2cc44e15f0270af113855c09c2ac44e14f0270a7113851c09c28c44e1451a70a20d3850c69c2843,0x4f0011a710381387fc89c3fc44e1f72270fb11387bc89c3dc44e1e72270f3113877c89c3bc44e1d72270eb113873c89c39c44e1c72270e31138714e9c38874e1c33a70e11d38704e9c37e04e1be0270db81386d889c35e04e1ae2270d3813869889c33e0,0x4f0851a78420d3c20c69e10434f0811a783f913c1dc89e0de44f06722782f913c15c89e09e44f0472278230d3c11469e08834f0431a78210d3c10469e07e44f037227817913c09c89e03e44f017227807913c01ce9e00c34f0051a78020d3c00c69e0043,0x4f117227887913c41c89e20c34f1051a78820d3c40c69e20434f1011a787f913c3dc89e1de44f0e722786f913c35c89e19e44f0c72278630d3c31469e18834f0c31a78610d3c30469e17e44f0b7227857913c29c89e13e44f097227847913c21c89e10c3,0x4f1b72278d7913c69c89e33e44f1972278c7913c61c89e30c34f1851a78c20d3c60c69e30434f1811a78bf913c5dc89e2de44f1672278af913c55c89e29e44f1472278a30d3c51469e28834f1431a78a10d3c50469e27e44f137227897913c49c89e23e4,0x5001a02800c814005c0a002c05001502800a014004c0a002405001102800781400380a001a05000c02800581400280a00124500012278ff913c7dc89e3de44f1e72278ef913c75c89e39e44f1c72278e31d3c714e9e38874f1c33a78e11d3c704e9e37e4,0x5003e02801e81400f00a007605003a02801c81400dc0a006c05003502801a01400cc0a006405003102801781400b80a005a05002c02801581400a80a005205002702801301400940a004805002302801101400840a003e05001e02800e81400700a00360,0x5006902803381401980a00ca05006402803181401880a00c205005f02802f01401740a00b805005b02802d01401640a00ae05005602802a81401500a00a6050052028028814013c0a009c05004d028026014012c0a009405004922802101401048a007e0,0x50092228048914023c0a011c05008d028046014022c0a01144500892280418140208ea010245007f02803f01401f40a00f805007b02803d01401e40a00ee05007602803a81401d00a00e605007202803881401bc0a00dc05006d02803601401ac0a00d40,0x500b602805a81402d00a01660500b202805881402bc0a015c0500ad02805601402ac0a01540500a902805381402980a014a0500a402805181402880a014205009f02804f01402740a013805009b02804d01402640a012e05009602804a81402500a01260,0x500de02806e81403700a01b64500da22806c914035c0a01ac0500d502806a014034c8a01a44500d122806781403380a019a0500cc02806591403288a01924500c40280619d40308ea01824500bf02805f01402f40a01780500bb02805d01402e40a016e0,0x501033a80811d404048a01fe0500fe02807e81403f00a01f60500fa02807c81403dc0a01ec0500f502807a01403cc0a01e40500f102807781403b80a01da0500ec02807581403a80a01d20500e702807301403940a01c80500e302807101403840a01be0,0x5012a028094814049c0a024c050125028092114048c8a024445012122808f81404780a023a05011c22808d91404688a023245011702808b01404540a022845011322808911404448a021e05010e02808681404308a021645010a22808491404140a02087,0x5014f0280a701405348a029845014b2280a511405248a028c0501453a80a21d4050cea028475014122809f81404f80a027a05013c02809d81404e80a027205013702809b01404d40a026805013302809901404c40a025e05012e02809681404b00a02560,0x501740280b981405c80a02e205016f0280b701405b48a02d845016b2280b511405a48a02ce0501660280b291405908a02c64501622280b0914057c0a02bc05015d2280ae114056c8a02b44501592280ab81405580a02aa4501542280a991405488a02a24,0x501992280cb81406588a032a4501942280c991406488a032245018f0280c711406348a031845018b2280c511406248a030e0501863a80c29d40610ea03067501823a80c091405fc0a02fc05017d0280be01405ec0a02f40501790280bb81405d80a02ea0,0x501bd0280de01406ec0a03740501b90280db81406d88a036a4501b42280d991406c88a03624501af0280d711406b48a03584501ab2280d511406a48a034e0501a62280d291406908a03464501a22280d0914067c0a033c45019d2280ce114066c8a03344,0x501e22280f0914077c8a03bc4501dd2280ee114076c8a03b44501d92280eb91407588a03aa4501d42280e991407488a03a24501cf2280e711407348a03984501cb2280e511407248a038e7501c63a80e29d40710ea03867501c23a80e091406fc0a037c0,0x5021602810a81408500a042605021202810881407fc8a03fc4501fd2280fe11407ec8a03f44501f92280fb91407d88a03ea4501f42280f991407c88a03e24501ef2280f711407b48a03d84501eb2280f511407a48a03ce4501e62280f291407908a03c64,0x5023b02811d01408e40a046e05023602811a81408d00a046605023202811881408bc0a045c05022d02811601408ac0a045405022902811381408980a044a05022402811181408880a044205021f02810f01408740a043805021b02810d01408640a042e0,0x5026f02813701409b40a04d805026b02813501409a40a04ce05026602813281409900a04c6050262028130814097c0a04bc05025d02812e014096c0a04b405025902812b81409580a04aa05025402812981409480a04a205023f02811f01408f40a04780,0x502a40281518140a880a054205029f02814f0140a740a053805029b02814d0140a640a052e05029602814a8140a500a0526050292228148a1409fc0a04fc05027d02813e01409ec0a04f405027902813b81409d80a04ea05027402813981409c80a04e20,0x502d922816b8140b580a05aa0502d40281699140b488a05a28502bf02815f0140af40a05780502bb02815d0140ae40a056e0502b602815a8140ad00a05660502b20281588140abc0a055c0502ad0281560140aac0a05540502a90281538140a980a054a0,0x502fd02817e0140bec0a05f40502f902817b8140bd80a05ea0502f40281798140bc80a05e20502ef0281770140bb40a05d80502eb0281750140ba40a05ce0502e60281728140b900a05c60502e20281708140b7c0a05bc0502dd02816e0140b6c8a05b44,0x503320281988140cbc0a065c05032d0281960140cac0a06540503290281938140c980a064a0503242281919140c888a064245031f02818f0140c740a063845031b22818d1140c648a062e05031602818a8140c508a0626450312228188a140bfc0a05fc0,0x503660281b29140d908a06c64503622281b09140d7c0a06bc05035d2281ae1140d6c8a06b44503592281ab8140d580a06aa4503542281a99140d488a06a285033f02819f0140cf40a067805033b02819d0140ce40a066e05033602819a8140cd00a06660,0x5039b2281cd1140e648a072e0503962281ca9140e508a07264503922281c8a140dfc0a06fc05037d0281be0140dec0a06f40503790281bb8140dd80a06ea0503740281b98140dc80a06e205036f0281b70140db48a06d845036b2281b51140da48a06ce0,0x503bf0281df0140ef40a07780503bb0281dd0140ee40a076e0503b62281da9140ed08a07664503b22281d89140ebc0a075c4503ad2281d61140eac8a07544503a92281d38140e988a074a4503a42281d19140e888a074245039f0281cf1140e748a07384,0x503f42281f99140fc88a07e24503ef2281f71140fb48a07d84503eb2281f51140fa48a07ce4503e62281f29140f908a07c64503e22281f09140f7c8a07bc4503dd2281ee1140f6c8a07b44503d92281eb9140f588a07aa4503d42281e99140f488a07a28,0x5043b02821d01410dc0a086c05043502821a01410cc0a086405042f02821701410b40a085805042b028215014109c0a084c050425028212014108c0a084405041c02820d8140ffc8a07fc4503fd2281fe1140fec8a07f44503f92281fb9140fd88a07ea4],
#[0x504a402824f81412780a08fe05047e02823e81411f00a08f605047a02823b81411d80a08ea05047402823981411c80a08de05046e02823681411b00a08d605046a02823381411980a08ca05046402823181411780a08ba05043f02821f01410f40a08780,0x504f202827781413b80a09da0504ec02827581413a80a09ce0504e6028272814137c0a097e0504be02825e81412f00a09760504ba02825b81412d80a096a0504b402825981412c80a095e0504ae02825681412b00a09560504aa02825381412980a094a0,0x5056702829f81414f80a0a7a05053c02829d81414e80a0a6e05053602829a81414d00a0a6605053202829781414b80a0a5a05052c02829581414a80a0a4e05052602827f81413f80a09fa0504fc02827d81413e80a09ee0504f602827a81413d00a09e60,0x505bb0282dd01416dc0a0b6c4505b52282da11416cc8a0b644505af0282d711416b48a0b584505ab2282d511415fc0a0afc05057d0282be01415ec0a0af40505770282bb01415d40a0ae80505730282b901415bc0a0adc05056d2282b611415ac8a0ad44,0x5063b02831b81418d80a0c6a05063402831981418bc0a0c5c05062d02831601417fc8a0bfc4505fd2282fe11417ec8a0bf44505f72282fb11417d48a0be84505f32282f911417bc8a0bdc4505ed2282f611417ac8a0bd44505bf0282df01416f40a0b780,0x5073e02839e8141cf00a0e760506ff02837f0141bf40a0df80506fb02837b8141afc0a0d7c0506bd02835e0141aec0a0d6e0506b602835781419fc0a0cfc05067d02833e01419ec0a0cee05067602833a81419bc0a0cdc05063f02831f01418f40a0c780,0x5101402880981440480a202205100f02880701440340a201805100b02880501440248a200405087f02841f81420f80a107a0507ff2283ff1141ff48a0ff84507fb2283df8141ef80a0f7a0507bc0283dd8141dfc0a0efc05077d0283be0141dec0a0e7e0,0x5103902881b81440d80a206a05103402881981440c80a206205102f02881701440b40a205805102b02881501440a40a204e05102602881281440900a2046051022028810814407c0a203c05101d02880e014406c0a203405101902880b81440580a202a0,0x5106302883101441840a20be05105e02882e81441700a20b605105a02882c814415c0a20ac05105502882a014414c0a20a405105102882781441380a209a05104c02882581441280a209245104302882101440fc0a207c05103d02881e01440ec0a20740,0x5108c02884581442288a211245108402884181442088a20fe05107e02883e81441f00a20f605107a02883c81441dc0a20ec05107502883a01441cc0a20e405107102883781441b80a20da05106c02883581441a80a20d205106702883301441940a20c80,0x510b102885781442b80a215a0510ac02885581442a80a21520510a702885301442940a21480510a302885101442840a213e05109e02884e81442700a213605109a02884c814425c0a212c05109502884a014424c0a212445109122884781442380a211a0,0x510d922886b81443580a21aa0510d402886991443488a21a24510cf02886701443340a21980510cb22886511443248a218a0510c402886191443088a217e0510be02885e81442f00a21760510ba02885c81442dc0a216c0510b502885a01442cc0a21640,0x510fd02887e01443ec0a21f40510f902887b81443d80a21ea0510f402887981443c80a21e20510ef02887701443b40a21d80510eb02887501443a40a21ce0510e602887281443900a21c60510e2028870814437c0a21bc0510dd02886e014436c8a21b44,0x5112422889191444888a224245111f02888f01444740a223845111b22888d11444648a222e05111602888a81444508a2226451112228888914443c0a221c05110d028886114442c8a221445110922888301444140a220845110322888111443fc0a21fc0,0x5114a2288a4914451c0a228c0511452288a2114450c8a228445113f02889f01444f40a227805113b02889d01444e40a226e05113602889a81444d00a226605113202889881444bc0a225c05112d02889601444ac0a225405112902889381444980a224a0,0x5116e0288b691445b08a22d645116a2288b4914459c0a22cc0511652288b2114458c8a22c44511612288af81445780a22ba45115c2288ad91445688a22b24511570288ab01445548a22a84511532288a911445448a229e05114e0288a691445308a22964,0x511942288c991446488a232245118f0288c711446348a231845118b2288c511446248a230e0511862288c291446108a23064511822288bf81445f80a22fa05117c0288bd81445e80a22f20511770288bb01445d40a22e80511730288b901445c40a22de0,0x511b90288db81446d88a236a4511b42288d991446c88a23624511af0288d711446b48a23584511ab2288d511446a48a234e0511a62288d291446908a23464511a22288d0914467c0a233c45119d2288ce114466c8a23344511992288cb81446588a232a4,0x511de2288ee91447708a23b64511da2288ec914475c8a23ac4511d52288ea114474c8a23a44511d12288e791447388a239a4511cc2288e591447288a23924511c72288e311447148a23884511c32288e111446fc0a237c0511bd0288de01446ec0a23740,0x5121402890981448480a23fe4511fe2288fe91447f08a23f64511fa2288fc91447dc8a23ec4511f52288fa11447cc8a23e44511f12288f791447b88a23da4511ec2288f591447a88a23d24511e72288f311447948a23c84511e32288f111447848a23be4,0x5125402892981449480a247e05123e02891e81448f00a247605123702891b01448d40a246805123302891781448b80a245a05122c028915814489c0a244c051225028912014488c0a243e05121e02890e81448700a243605121a02890b81448580a242a0,0x512940289498144a490a24fe05127e02893e81449f00a24f605127702893b01449d40a24e805127302893781449b80a24da05126c028935814499c0a24cc051265028932014498c0a24be05125e02892e81449700a24b605125a02892b81449580a24aa0,0x512d4028969a144b490a257e0512be02895e8144af00a25760512b702895b0144ad40a25680512b30289578144ab80a255a0512ac0289558144a9c0a254c0512a50289520144a8c0a253e05129e02894e8144a700a253605129a02894b8144a580a252a0,0x51314228989a144c490a25fe0512fe02897e8144bf00a25f60512f702897b0144bd40a25e80512f30289778144bb80a25da0512ec0289758144b9c0a25cc0512e50289720144b8c0a25be0512de02896e8144b700a25b64512da42896b8144b580a25aa0,0x513542289a9a144d490a267e05133e02899e8144cf00a267605133702899b0144cd40a26680513330289978144cb80a265a05132c0289958144c9c0a264c0513250289921144c8c8a263e05131e02898e8144c708a263645131a42898b8144c580a262a0,0x513942289c9a144e490a26fe05137e0289be8144df00a26f60513770289bb0144dd40a26e80513730289b78144db80a26da45136c2289b59144d9c0a26cc0513652289b21144d8c8a26be05135e0289ae9144d708a26b645135a4289ab8144d580a26aa4,0x513d42289e9a144f490a277e0513be0289de8144ef00a27760513b70289db1144ed48a27684513b32289d78144eb88a275a4513ac2289d59144e9c0a274c4513a52289d21144e8c8a273e05139e2289ce9144e708a273645139a4289cb8144e588a272a4,0x51426028a12814507c0a27fe4513fe2289fe9144ff08a27f64513f72289fb1144fd48a27e84513f32289f79144fb88a27da4513ec2289f59144f9c8a27cc4513e52289f21144f8c8a27be4513de2289ee9144f708a27b64513da4289eb9144f588a27aa4,0x514be028a5e81452dc0a296c0514b5028a5781452b80a295a0514a7028a5301451fc0a28fc05147d028a3b81451d80a28ea05146f028a3701451b40a28ce051466028a3281450fc0a287c05143d028a1b81450d80a286a05142f028a1701450b40a284e0,0x515af028ad711456b48a2afe05157e028abe81455dc0a2aec051575028ab781455b80a2ada45153f028a9f01454f40a2a6e051536028a9a81454bc0a2a5c05152d028a7f81453f80a29fa0514f7028a7b01453d40a29de0514ee028a76814539c0a297e0,0x5200f02900701480340a401805200b0290051d4800c0a40047517ff228bdf8145dfc0a2e7e0516ff028b5f81459fc0a2c7e051637028aff91457f88a2bfa4515f7228afb11457d48a2bde4515ee228af691456fc0a2b7c0515bd028adb81456d88a2b6a4,0x5203b02901d01480dc0a406c05203502901a01480cc0a406405202f02901701480b40a405805202b029015014809c0a404c052025029012014808c0a404405201f02900f01480740a403805201b02900d014805c0a402c05201502900a014804c0a40244],
#[0x5206a02903381481980a40ca05206402903181481880a40be05205e02902e81481700a40b605205a02902b81481580a40aa05205402902981481488a409e05204e02902681481300a409605204a3a9022014810c0a408475203f02901f01480f40a40780,0x5209602904a81482500a412605209222904781482380a411a05208c02904581482288a410a0520840290418148208ea40fe05207e02903e81481f00a40f605207a02903b81481d80a40ea05207402903981481c80a40de05206e02903681481b00a40d60,0x520c23a905f81482f80a417a0520bc02905d81482e80a416e0520b602905a81482d00a41660520b202905781482b80a415a0520ac02905581482a80a414e0520a602905281482900a41460520a202904f81482780a413a05209c02904d81482680a412e0,0x520ed02907601483ac0a41d40520e702907301483940a41c80520e3029071014837c0a41bc0520dd02906e014836c8a41b44520d702906b01483540a41a80520d3229069114833c0a419c0520cd029066014832c8a41944520c602906281483100a41864,0x5211702908b01484540a4228452113229089114843c0a421c05210d029086114842c8a421445210702908301484140a42084521032290811d483fc0a41fc0520fd02907e01483ec0a41f40520f702907b01483d40a41e80520f302907901483bc0a41dc0,0x521432290a11d484fc0a427c05213d02909e01484ec0a427405213702909b01484d40a426805213302909901484bc0a425c05212d02909601484ac0a425405212702909301484940a4248452123229091114847c0a423c05211d02908e114846c8a42344,0x5216d2290b611485ac8a42d44521670290b301485948a42c84521632290b1114857c0a42bc05215d2290ae114856c8a42b44521570290ab01485548a42a84521532290a9114853c0a429c05214d2290a6114852c8a42944521470290a301485148a42884,0x521970290cb11486548a43284521932290c9114863c0a431c45218d2290c6114862c8a43144521870290c311486148a43084521832290c11d485fc0a42fc05217d0290be01485ec0a42f40521770290bb01485d40a42e80521730290b901485bc0a42dc0,0x521c32290e11d486fc0a437c0521bd0290de01486ec0a43740521b70290db11486d48a43684521b32290d911486bc0a435c4521ad2290d611486ac8a43544521a70290d311486948a43484521a32290d1114867c0a433c45219d2290ce114866c8a43344,0x521ed2290f611487ac8a43d44521e72290f311487948a43c84521e32290f1114877c8a43bc4521dd2290ee114876c8a43b44521d72290eb11487548a43a84521d32290e9114873c8a439c4521cd2290e6114872c8a43944521c72290e311487148a43884,0x5223702911b01488d40a445e05222e029116814889c0a444c05222502910f81488780a443a05221c02910b81488580a442a05221402910981487fc8a43fc4521fd2290fe11487ec8a43f44521f72290fb11487d48a43e84521f32290f911487bc8a43dc4,0x5229e02914e8148a700a452e05229602914a8148a500a452605227f02913f01489f40a44ee05227602913a81489bc0a44dc05226d02913381489980a44ca05225f02912f01489740a44b805225702912b01489540a44a805225302911f81488f80a447a0,0x522fd02917b8148bd80a45ea0522ef0291770148bb40a45ce0522e60291728148b7c0a45bc0522dd02916e0148b5c0a45ac0522d502916a0148b4d8a457e0522be02915e8148adc0a456c0522b50291578148ab80a455a0522a70291530148a940a453e0,0x5235f0291af0148d748a46b88523570291ab0148d550a46a885235362919f8148cf80a467a05233702919b0148cd40a465e05232e0291968148c9c0a464c05232502918f8148c780a463a05231c42918b8148c580a462a052314429189b148bfc0a45fc0,0x523be0291de8148edc0a476c4523b52291d78148eb88a475a4523a70291d31148e948a473e05239e2291ce9148e710a472e0523962291caa148e510a4726c5237f0291bf0148df40a46ee0523760291ba8148dbc0a46dc05236d2291b38148d980a46ca4,0x530021a92f7a1496bc0a4ade05252f02927781492bc0a48de05242f0292138148ffc8a47fc4523fd2291fb9148fd88a47ea4523ef2291f71148fb48a47ce4523e62291f29148f7c8a47bc4523dd2291ee2148f5c8a47ac4523d54291ea2148f4d8a477e0,0x5303602981a814c0d00a606605302f029817014c0b40a605805302b029813814c0980a604a053024029811814c07c0a603c05301d02980e014c06c8a602e05301602980a814c0500a602645300f029807014c0340a601805300b3a98050d4c0100a60067,0x5306b029833814c1980a60ca053064029831814c17c0a60bc05305d02982e014c16c8a60ae05305602982a814c1500a60a645304f029827014c1340a609805304b3a98250d4c1140a60880530433a98210d4c0fc0a607c05303d02981e014c0ec0a606e0,0x5309c02984d914c25c0a612c05309502984a014c24c8a611e05308e029846814c2300a611645308a1a9843014c2140a61080530833a98410d4c1fc0a60fc05307d02983e014c1ec0a60ee05307602983a814c1d00a60e605306f029837014c1b40a60d80,0x530cc029865914c328ea618e0530c6029862814c3100a61867530c23a985f814c2f80a617a0530bc02985d814c2dc0a616c0530b502985a014c2cc0a615e0530ae029856814c2b00a61560530a7029853014c2940a61480530a302984f814c2780a613a0,0x530fe02987e814c3f00a61f60530f702987b014c3d40a61e80530f3029877814c3b80a61da0530ec029875814c39c0a61cc0530e5029872014c38c0a61be0530de02986e814c3700a61b64530d702986b014c3540a61a80530d3229867814c3380a619a0,0x5312e029896814c4b00a6256053127029893014c4940a624845312322988f814c4780a623a05311c22988d914c45c0a622c05311502988a114c44c8a621e05310e029886814c4308a621645310a3a9883814c4180a620a0531042298819d4c408ea61fe0,0x5315e0298ae914c5708a62b64531570298ab014c5548a62a84531532298a7814c5380a629a45314c2298a5914c528ea628e0531460298a2914c5108a62867531423a989f814c4f80a627a05313c02989d814c4dc0a626c05313502989a014c4cc0a625e0,0x5318e2298c6914c6308a631645318a3a98c3814c6188a630a4531842298c19d4c608ea62fe05317e0298be814c5f00a62f60531770298bb014c5d40a62e80531730298b7814c5b80a62da45316c2298b5914c59c0a62cc0531652298b2114c58c8a62be0,0x531c23a98df814c6f80a637a0531bc0298dd814c6dc0a636c4531b52298da114c6cc8a635e0531ae2298d6914c6b08a63564531a70298d3114c6948a63484531a32298cf814c6788a633a45319c2298cd914c65c0a632c4531952298ca114c64c8a631e0,0x531f32298f7914c7b88a63da4531ec2298f5914c79c8a63cc4531e52298f2114c78c8a63be4531de2298ee914c7708a63b64531d72298eb114c7548a63a84531d32298e7914c7388a639a4531cc2298e5914c728ea638e4531c62298e2914c7108a63867,0x532821a993f814c9dc0a64de05326702992f814c9780a64ba05325702992b014c9540a648435323f02991b814c8bc0a644e05321f02990f014c8740a642e05321602990a814c8086a63fe4531fe2298fe914c7f08a63f64531f72298fb114c7d48a63e84,0x5333f02999b814ccbc0a664e05331f02998f014cc740a662e05331602998a814cc096a65fe0532f7029977814cb9c0a65be0532de02996e814cb5c0a65ac0532d50299612d4cafc0a656e0532af029953814ca7c0a653c05329d02994b814ca580a652a0,0x533f72299f7914cf9c8a67be4533de4299eea14cf5d0a67ac8533d54299e12d4cefc0a676e0533af0299d3814ce7c0a673c85339d4299cb814ce590a672a8533825a99bf814cddc0a66de0533670299af814cd780a66ba8533570299ab014cd550a6684b,0x5403c02a01b81500d80a806a05403402a01781500b80a805a05402c02a01381500980a804a05402422a00f81500780a803a05401c22a00b81500580a802a05401422a00781500380a801a05400c3aa0058d500286a800a0540043aa0018d500086a67fe4,0x5407502a03a01501bc0a80dc05406d02a036015019c0a80cc05406502a032115017c0a80bc05405d02a02e115015c0a80ac05405502a02a115013c0a809c05404d02a0261d5012c6a809435404602a0228150110ea80863540421aa01f81500f80a807a0,0x540ad02a056015029c0a814c0540a502a052115027c0a813c05409d02a04e115025c0a812c05409502a04a115023c0a811c05408d02a046115022c6a811435408702a04301502140a81087540831aa0410d501fc0a80fc05407d02a03e01501dc0a80ec0],
#[0x540e502a072115037c0a81bc0540dd02a06e115035c0a81ac0540d502a06a115033c0a819c0540cd02a066115032c6a81943540c702a06301503140a81887540c31aa0610d502fc0a817c0540bd02a05e01502dc0a816c0540b502a05a01502bc0a815c0,0x5411d02a08e115045c0a822c05411502a08a115043c0a821c05410d02a086115042cea821475410702a08301504140a82087541033aa0811d503fc0a81fc0540fd02a07e01503dc0a81ec0540f502a07a01503bc0a81dc0540ed02a076015039c0a81cc0,0x5415522a0aa115053c0a829c05414d22a0a6115052cea829475414702a0a301505148a82887541433aa0a11d504fc0a827c05413d02a09e01504dc0a826c05413502a09a01504bc0a825c05412d02a096015049c0a824c05412502a092115047c0a823c0,0x5418d22a0c6115062cea831475418702a0c311506148a83087541833aa0c11d505fc0a82fc05417d02a0be01505dc0a82ec05417502a0ba01505bc0a82dc05416d22a0b6115059c0a82cc05416522a0b2115057c0a82bc05415d22a0ae115055c0a82ac0,0x541c722a0e311507148a83887541c33aa0e11d506fc0a837c0541bd02a0de01506dc0a836c4541b522a0da11506bc0a835c4541ad22a0d6115069c0a834c4541a522a0d2115067c0a833c45419d22a0ce115065c0a832c45419522a0ca115063c0a831c4,0x542031aa1010d507fc8a83fc4541fd22a0fe11507dc8a83ec4541f522a0fa11507bc8a83dc4541ed22a0f6115079c8a83cc4541e522a0f2115077c8a83bc4541dd22a0ee115075c8a83ac4541d522a0ea115073c8a839c4541cd22a0e6115072cea83947,0x5439702a1cb3150e0d6a8704b5435f02a1ab8150d580a8686b543425aa18f8150c5c0a862c0543035aa1812d50b7c0a85ae0542d602a1618d50b086a853e05429702a14b0150a0c6a850435425f02a12b81509580a84863542421aa10f815085c0a842c0,0x5503702a81b01540d40aa05e05502e02a816915409c0aa04c05502522a80f81540780aa03a45501702a80b01540548aa01e05500e02a8069d540306aa01635500a1aa8030154014eaa0083550031aa8010d50f7d0a87ae8543d662a1e1ad50f096a873e0,0x5507e02a83e81541dc0aa0ec05507502a83781541b80aa0da45506702a83301541948aa0be05505e02a82e915415c0aa0ac05505522a82781541380aa09a75504c1aa8258d541286aa08e05504602a8229d541106aa0863550421aa81f81540f80aa07a0,0x550c21aa85f81542f80aa17a0550b702a85b01542d40aa15e0550ae02a856915429c0aa14c0550a522a84f81542780aa13a45509702a84b01542548aa11e05508e02a84691542306aa11635508a1aa84381542180aa10a7550841aa8418d542086aa0fe0,0x551041aa8818d544086aa1fe0550fe02a87e81543dc0aa1ec0550f502a87781543b80aa1da4550e702a87301543948aa1be0550de02a86e915435c0aa1ac0550d522a86781543380aa19a4550cc1aa8658d543286aa18e0550c602a8629d543106aa1863,0x5514602a8a29d54510eaa2867551423aa89f81544f80aa27a05513702a89b01544d40aa25e05512e02a896915449c0aa24c05512522a88f81544780aa23a45511702a88b01544548aa21e05510e02a88691544306aa21635510a1aa88381544180aa20a7,0x5518a3aa8c381546188aa30a7551843aa8c19d54608eaa2fe05517e02a8be81545dc0aa2ec05517502a8b781545b80aa2da45516702a8b301545948aa2be05515e02a8ae915455c0aa2ac05515522a8a781545380aa29a45514c3aa8a59d54528eaa28e0,0x551cc3aa8e59d54728eaa38e4551c622a8e29d54710eaa3867551c23aa8df81546f80aa37a0551b702a8db11546d48aa35e0551ae22a8d6915469c0aa34c4551a522a8cf81546788aa33a45519702a8cb11546548aa31e05518e22a8c69154630eaa3167,0x552c21aa94b8154a106aa5063552821aa92b815490c6aa48435521702a9018d548086aa3fe4551fe22a8fe91547dc8aa3ec4551f522a8f791547b88aa3da4551e722a8f311547948aa3be4551de22a8ee915475c8aa3ac4551d522a8e791547388aa39a4,0x5602702b013115807c0ac03c45601702b00b115803c0ac01c75600d1ab0060d5802c6ac01435600702b0031d580146ac0083560031ab0010d54f5d8aa786b553c23aa9cb8154e0d6aa70475535702a9a1ad54d08eaa62e0553031aa9810d54b5c0aa5863,0x560831ab0410d581fc0ac0fc05607702b03b11581bc0ac0dc45606702b033115817c0ac0bc45605702b02b115813c0ac09c75604d1ab0260d5812c6ac09435604702b0231d581146ac0883560431ab0210d580fc0ac07c05603702b01b11580bc0ac05c4,0x560cd1ab0660d5832c6ac1943560c702b0631d583146ac1883560c31ab0610d582fc0ac17c0560b702b05b11582bc0ac15c4560a702b053115827c0ac13c45609702b04b115823c0ac11c45608d1ab0460d5822c6ac11435608702b0431d582146ac1083,0x5612702b093115847c0ac23c45611702b08b115843c0ac21c45610d1ab0860d5842c6ac21435610702b0831d584146ac2083561031ab0810d583fc0ac1fc0560f702b07b11583bc0ac1dc4560e702b073115837c0ac1bc4560d702b06b115833c0ac19c4,0x561833ab0c11d585fc0ac2fc05617702b0bb11585bc0ac2dc45616702b0b3115857c0ac2bc45615702b0ab115853c0ac29c45614d1ab0a60d5852c6ac29435614702b0a31d585146ac2883561431ab0a10d584fc0ac27c05613702b09b11584bc0ac25c4,0x561cd3ab0e61d5872ceac3947561c722b0e31d58714eac3887561c33ab0e11d586fc0ac37c0561b702b0db11586bc0ac35c4561a702b0d3115867c0ac33c45619702b0cb115863c0ac31c45618d3ab0c61d5862ceac31475618702b0c31d58614eac3087,0x563441ab1a18d58d086ac6083563031ab1810d58b106ac5863562c21ab1420d58a0c6ac5043562441ab1218d589086ac4083562031ab1010d587fc8ac3fc4561f722b0fb11587bc8ac3dc4561e722b0f3115877c8ac3bc4561d722b0eb115873c8ac39c4,0x5704b1ab8250d5c11ceae08c3570451ab8220d5c10c6ae08435703f22b81b915c0bc8ae04e45701f22b80b915c03ceae01c35700d1ab8060d5c02c6ae0143570073ab8030d5c0146ae0083570031ab8010d58f116ac786b563c23ab1c22d58e0d6ac7047,0x570c51ab8620d5c30c6ae1843570bf22b85b915c2bc8ae14e45709f22b84b915c23c8ae11c35708d1ab8460d5c22c6ae1143570873ab8430d5c2146ae1083570831ab8410d5c1fc8ae0ee45706f22b833915c17c8ae0ae45704f3ab8270d5c1346ae0983,0x5713f22b89b915c4bc8ae24e45711f22b88b915c43c8ae21c35710d1ab8860d5c42c6ae2143571073ab8830d5c4146ae2083571031ab8810d5c3fc8ae1ee4570ef22b873915c37c8ae1ae4570cf22b8670d5c3346ae1983570cb1ab8650d5c31ceae18c3,0x5719f22b8cb915c63c8ae31c35718d1ab8c60d5c62c6ae3143571873ab8c30d5c6146ae3083571831ab8c10d5c5fc8ae2ee45716f22b8b3915c57c8ae2ae45714f22b8a70d5c5346ae29835714b1ab8a50d5c51ceae28c3571451ab8a20d5c50c6ae2843,0x572831ab9410d5c9146ae4883572431ab9210d5c8146ae4083572031ab9010d5c7fc8ae3ee4571ef22b8f3915c77c8ae3ae4571cf22b8e71d5c734eae3987571cb3ab8e51d5c71ceae38c7571c53ab8e21d5c70ceae3847571bf22b8db915c6bc8ae34e4,0x5801d02c00e016006c0b003405801702c00b01600540b002805801302c009115cf156ae788b573c33ab9e11d5ce146ae7083573831ab9c10d5cd146ae6883573431ab9a10d5cc146ae6083573031ab9810d5cb146ae5883572c31ab9610d5ca146ae5083,0x5805602c02a81601500b00a605805222c0251d600fc0b007c05803d02c01e01600ec0b007405803702c01b01600d40b006805803302c01901600bc0b005c05802d02c01601600ac0b005405802702c01301600940b004805802302c011016007c0b003c0,0x5808a3ac03f81601f80b00fa05807c02c03d81601e80b00ee05807602c03a81601d00b00e605807202c03781601b80b00da05806c02c03581601a80b00ce05806602c03281601900b00c605806202c02f81601780b00ba05805c02c02d81601680b00ae0,0x580ba02c05b81602d80b016a0580b402c05981602c80b015e0580ae02c05681602b00b01560580aa02c05381602980b014a0580a402c05181602880b013e05809e02c04e81602700b013605809a02c04b81602580b012a05809402c04981602488b01160,0x580ee02c07681603b00b01d60580ea02c07381603980b01ca0580e402c07181603880b01be0580de02c06e81603700b01b64580da22c06b81603580b01aa0580d402c06991603488b01980580cb3ac0651d603088b017e0580be02c05e81602f00b01760],
#[0x5812322c091116047c0b023c05811d02c08e116046c8b023445811702c08b01604540b022845811322c08911604340b021875810b3ac0851d604088b01fe0580fe02c07e81603f00b01f60580fa02c07b81603d80b01ea0580f402c07981603c80b01de0,0x5815422c0a991605488b029c05814d3ac0a61d6052ceb02947581433ac0a111604fc0b027c05813d02c09e01604ec0b027405813702c09b01604d40b026805813302c09901604bc0b025c05812d02c09601604ac0b025405812702c09301604940b02484,0x5817e02c0be81605f00b02f605817a02c0bb81605d80b02ea05817402c0b981605c80b02de05816e02c0b691605b08b02d645816a22c0b381605980b02ca45816422c0b191605888b02be05815e02c0ae91605708b02b645815a22c0ab81605580b02aa4,0x581ae22c0d691606b08b03564581aa22c0d381606988b034a4581a422c0d191606888b033e05819e22c0ce91606708b033645819a22c0cb81606588b032a45819422c0c991606488b031e05818e3ac0c69d60630eb031675818a3ac0c19d606088b02fe0,0x581dd22c0ee116076c8b03b44581d722c0eb11607548b03a84581d322c0e9116073ceb039c7581cd3ac0e61d6072ceb03947581c43ac0e19d607088b037e0581be02c0de81606f00b03760581ba02c0db81606d88b036a4581b422c0d991606c88b035e0,0x5822e02c11681608b00b045605822a02c11101607fc8b03fc4581fd22c0fe11607ec8b03f44581f722c0fb11607d48b03e84581f322c0f911607bc8b03dc4581ed22c0f611607ac8b03d44581e722c0f311607948b03c84581e322c0f1116077c8b03bc4,0x5827d02c13e01609ec0b04f405827702c13b01609d40b04e805827302c13901609bc0b04dc05826d02c13601609ac0b04d405826302c13101609680b047e05823e02c11e81608f00b047605823a02c11b81608d80b046a05823402c11981608c80b045e0,0x582e502c1720160b8c0b05c40582dc02c16d9160b688b057e0582be02c15e8160af00b05760582ba02c15b8160ad80b056a0582b402c1598160ac80b055e0582ae02c1568160ab00b05560582aa02c1520160a8c0b054405829b02c14d01609fc0b04fc0,0x5832f02c1970160cb40b065805832b02c1950160c980b064a05832422c1919160c888b063845831b22c18d1160bfc0b05fc0582fd02c17e0160bec0b05f40582f702c17b0160bd40b05e80582f302c1790160bbc0b05dc0582ed02c1760160bac0b05d40,0x5837502c1ba0160dcc0b06e405836f02c1b70160db48b06d845836b22c1b51160d9c0b06cc05836522c1b21160d8c8b06c445835d22c1ae1160d6c8b06b445833f02c19f0160cf40b067805833b02c19d0160cdc0b066c05833502c19a0160ccc0b06640,0x583ba02c1db8160ed88b076a4583b422c1d99160ec88b075e0583ae22c1d69160eb08b07564583aa22c1d38160e988b074a4583a422c1d19160e888b073c45839d22c1ce1160e6c8b073445837f02c1bf0160df40b06f805837b02c1bd0160ddc0b06ec0,0x583fc22c1fd9160fe88b07ee4583f622c1fa9160fd08b07e64583f222c1f79160fb88b07da4583ec22c1f59160fa88b07ce4583e622c1f29160f908b07c64583e222c1ef9160f788b07ba4583dc22c1ed9160f688b077e0583be02c1de8160ef00b07760,0x5853e02c29e81614f00b0a7605853a02c27f81613f80b09fa0584fc02c27d81613e80b097e0584be02c25e81612f00b09760584ba02c23f81611f80b08fa05847c02c23d81611e80b087e05843e02c21e81610f00b087605843a02c1ff9160ff88b07fa4,0x5901f02c80f01640740b203805901b02c80d016405c0b202c05901502c80a016404c0b202445900a22c2ff91617f88b0bfa4585fc22c2fd91617e90b0b7e0585be02c2de81616f00b0b760585ba02c2bf81615f80b0afa05857c02c2bd81615e80b0a7e0,0x5905702c82b01641540b20a805905302c829116412c0b209445903f02c81f01640f40b207805903b02c81d01640dc0b206c05903502c81a01640cc0b206405902f02c81701640b40b205805902b02c815016409c0b204c05902502c812016408c0b20440,0x5908b02c84511641fc0b20fc05907d02c83e01641ec0b20f405907702c83b01641d40b20e805907302c83901641bc0b20dc05906d02c83601641ac0b20d405906702c83301641940b20c805906302c831016417c0b20bc05905d02c82e016416c0b20b40,0x590ba02c85b81642d80b216a0590b402c85981642c80b215e0590ae02c85681642b00b21560590aa02c85381642980b214a0590a402c85181642880b213e05909e02c84e81642700b213605909a02c84b81642580b212a05909402c84981642488b21180,0x590ed02c87601643ac0b21d40590e702c87301643940b21c80590e302c871016437c0b21bc0590dd02c86e016436c8b21b44590d702c86b01643540b21a80590d322c86911643340b21980590cb3ac865116430c8b217e0590be02c85e81642f00b21760,0x5911f02c88f01644740b223845911b22c88d116445c0b222c05911502c88a116444c8b222445910e02c8868164430eb221675910a22c88191643fc0b21fc0590fd02c87e01643ec0b21f40590f702c87b01643d40b21e80590f302c87901643bc0b21dc0,0x5914f02c8a70164534eb229875914b3ac8a511645108b228645913f02c89f01644f40b227805913b02c89d01644dc0b226c05913502c89a01644cc0b226405912f02c89701644b40b225805912b02c895016449c0b224c05912502c892116448c8b22444,0x5917b02c8bd01645dc0b22ec05917502c8ba01645cc0b22e405916f02c8b701645b48b22d845916b22c8b5116459c0b22cc05916522c8b2116458c8b22c445915f02c8af01645748b22b845915b22c8ad116455c0b22ac05915522c8aa116454c8b22a44,0x591ab22c8d5116469c0b234c4591a522c8d2116468c8b234445919f02c8cf11646748b233845919b22c8cd116465c0b232c45919522c8ca116464c8b232445918f02c8c71d64634eb231875918b3ac8c511646108b230645917f02c8bf01645f40b22f80,0x591da22c8eb91647588b23aa4591d422c8e991647488b239e7591ce3ac8e69d64730eb23967591ca22c8e291647108b23864591bf02c8df01646f40b23780591bb02c8dd01646dc0b236c4591b522c8da11646cc8b23644591af02c8d711646b48b23584,0x5922202c90d81648680b23fe4591fe22c8fe91647f08b23f64591fa22c8fb91647d88b23ea4591f422c8f991647c88b23de4591ee22c8f691647b08b23d64591ea22c8f391647988b23ca4591e422c8f191647888b23be4591de22c8ee91647708b23b64,0x5927302c93781649b80b24da05926c02c93581649a80b24ca05926402c93181649880b24b805925b02c92d01648fc0b247c05923d02c91e01648ec0b246e05923602c91a81648d00b246605922f02c91701648b40b245805922b02c91501648900b24460,0x592bd02c95e0164aec0b256e0592b602c95a8164ad00b25660592af02c9570164ab40b25580592ab02c9550164a980b254a0592a402c9518164a880b253a05929c02c94d8164a680b24fe05927e02c93e81649f00b24f605927702c93b01649d40b24e80,0x5931c22c98da164c698b25fe0592fe02c97e8164bf00b25f60592f702c97b0164bd40b25e80592f302c9778164bb80b25da0592ec02c9758164ba80b25ce0592e602c9728164b900b25c60592e202c96f0164b740b25b80592db42c96d3164afc0b257c0,0x5936342c9b12164d7c0b26bc05935d22c9ae1164d6d0b26b4c5933f02c99f0164cf40b267805933b02c99b8164cd80b266a05933402c9998164cbc0b265c05932d02c9960164cac0b265405932702c9930164c940b264845932342c9912164c780b263a0,0x593a702c9d31164e948b27484593a342c9d12164e7c0b273c45939d22c9ce1164e6d0b2734c5937f02c9bf0164df40b26f805937b02c9bb8164dd80b26ea05937402c9b98164dbc0b26dc05936d22c9b61164dac8b26d485936702c9b30164d948b26c84,0x593ed22c9f61164fac8b27d48593e722c9f31164f948b27c84593e342c9f12164f7c8b27bc4593dd22c9ee1164f6d0b27b4c593bf02c9df0164ef40b27780593bb02c9db8164ed88b276a4593b422c9d99164ebc0b275c4593ad22c9d61164eac8b27548,0x595be02cade81655fc0b2afc05957d02ca9f81654f80b2a7a0594ff02ca7f01653f40b297e0594be02ca5e81651fc0b28fc05947d02ca1f81650f80b287a0593ff22c9ff1164ff48b27f84593fb22c9fb9164fd88b27ea4593f422c9f99164fbc8b27dc4,0x5a03402d01981680c80b405e05a02e02d01681680b00b405605a02a02d01381680980b404a05a02402d01181680880b403e05a01e02d00e81680700b403605a01a02d00b81680580b402a05a01402d00981680488b40160595ff22caff11657f50b2b7e0],
#[0x5a06b02d035016819c0b40cc05a06502d032016818c0b40c405a05f02d02f01681740b40b805a05b02d02d016815c0b40ac05a05502d02a016814c0b40a445a04c02d025816810c0b407e05a03e02d01e81680f00b407605a03a02d01b81680d80b406a0,0x5a09f02d04f01682740b413805a09b02d04d016825c0b412c05a09502d04a016824c0b412445a08d02d046016822c0b410605a07f02d03f01681f40b40f805a07b02d03d01681dc0b40ec05a07502d03a01681cc0b40e405a06f02d03701681b40b40d80,0x5a0d322d06911683380b419a05a0cc02d06591683100b418645a0bf02d05f01682f40b417805a0bb02d05d01682dc0b416c05a0b502d05a01682cc0b416405a0af02d05701682b40b415805a0ab02d055016829c0b414c05a0a502d052016828c0b41440,0x5a0fd02d07e01683ec0b41f405a0f702d07b01683d40b41e805a0f302d07901683bc0b41dc05a0ed02d07601683ac0b41d405a0e702d07301683940b41c805a0e302d071016837c0b41bc05a0dd02d06e016836c8b41b445a0d702d06b01683540b41a80,0x5a12e02d09681684b00b425605a12a02d09381684980b424a05a12422d09191684888b423e05a11e02d08e81684708b423645a11a22d08b81684580b422a05a11422d08991684488b421e05a10e02d08681684308b421645a10422d08191683fc0b41fc0,0x5a15e02d0ae91685708b42b645a15a22d0ab81685580b42aa45a15422d0a991685488b429e05a14e02d0a691685308b429645a14522d0a2116850c8b427e05a13e02d09e81684f00b427605a13a02d09b81684d80b426a05a13402d09981684c80b425e0,0x5a18e22d0c691686308b431645a18522d0c2116860c8b42fe05a17e02d0be81685f00b42f605a17a02d0bb81685d80b42ea05a17402d0b981685c80b42de05a16e02d0b691685b08b42d645a16a22d0b381685980b42ca45a16422d0b191685888b42be0,0x5a1ba02d0db81686d88b436a45a1b422d0d991686c88b435e05a1ae22d0d691686b08b435645a1aa22d0d381686988b434a45a1a422d0d191686888b433e05a19e22d0ce91686708b433645a19a22d0cb81686588b432a45a19422d0c991686488b431e0,0x5a1e722d0f311687948b43c845a1e322d0f1116877c8b43bc45a1dd22d0ee116876c8b43b445a1d722d0eb11687548b43a845a1d322d0e9116873c8b439c45a1cd22d0e6116872c8b438c45a1c522d0e2116870c8b437e05a1be02d0de81686f00b43760,0x5a23d02d11b81688d80b446a05a22f02d11701688b40b445805a22602d11281688900b443a05a21c02d10d81687fc8b43fc45a1fd22d0fe11687ec8b43f445a1f722d0fb11687d48b43e845a1f322d0f911687bc8b43dc45a1ed22d0f611687ac8b43d44,0x5a2ae02d1568168ab00b454e05a2a602d1528168a900b453e05a29e02d14e8168a700b453605a27f02d13f01689f40b44ee05a27602d13a81689bc0b44dc05a26d02d136016899c0b44cc05a26502d13201689780b44ba05a25c02d12d81688fc0b447c0,0x5a32442d18f8168c780b463a05a31c42d18db168bfc0b45fc05a2fd02d17b8168bd80b45ea05a2ef02d1770168bb40b45d805a2e702d1730168b940b45c805a2df02d16f0168b740b45b805a2db62d15f8168af80b457a05a2b702d15b0168ad40b455e0,0x5a37f02d1bf0168df40b46ee05a37602d1ba8168dbc0b46dc05a36d22d1b62168d9c0b46cc05a36542d1b22168d7c0b46bc05a35d42d1ae2168d6d8b467e05a33e02d19e8168cdc0b466c05a33502d1978168cb80b465a05a32c02d1938168c980b464a0,0x5a3ef22d1f71168fb48b47d885a3e722d1f31168f950b47c885a3df22d1ef1168f750b47b885a3db62d1df8168ef80b477a05a3b702d1db1168ed48b475e05a3ae22d1d69168eb10b474e05a3a622d1d2a168e910b473e05a39e22d1cea168e710b4736c,0x5b02702d813016c0940b604805b02302d80f816c0780b603a05b01c02d80d916c05c0b602c05b01502d80a016c04ceb601805b00b3ad8019d697fd0b4b7e05a57f02d29f81693fc0b497e05a47f02d21f8168ffc8b47fc45a3fd22d1fb9168fd88b47ea4,0x5b06402d831816c17c0b60bc05b05d02d82e016c16c8b60ae05b05602d82a816c1500b60a675b04d02d826016c12ceb608805b0433ad81f816c0f80b607a05b03c02d81d816c0dc0b606c05b03502d81a016c0cc0b605e05b02e02d816816c0b00b60560,0x5b09d02d84e016c26c8b612e05b09602d84a816c2500b612675b08e02d846816c2300b611675b08402d8419d6c1fc0b60fc05b07d02d83e016c1ec0b60ee05b07602d83a816c1d00b60e605b06f02d837016c1b40b60d805b06b02d833816c1980b60ca0,0x5b0d402d869916c33c0b619c05b0cd02d866016c32ceb618a05b0c402d8619d6c2fc0b617c05b0bd02d85e016c2ec0b616e05b0b602d85a816c2d00b616605b0af02d857016c2b40b615805b0ab02d853816c2980b614a05b0a402d851816c27c0b613c0,0x5b10b3ad882816c4108b620675b0ff02d87f016c3f40b61f805b0fb02d87b816c3d80b61ea05b0f402d879816c3bc0b61dc05b0ed02d876016c3ac0b61ce05b0e602d872816c3900b61c605b0df02d86f016c3740b61b805b0db22d86b816c3580b61aa0,0x5b13d02d89e016c4ec0b626e05b13602d89a816c4d00b626605b12f02d897016c4b40b625805b12b02d893816c4980b624a05b12422d891916c47c0b623c05b11d02d88e116c46c8b622e05b11602d88a816c4508b622645b10f02d887016c4340b62184,0x5b17302d8b7816c5b80b62da45b16c22d8b5916c59c0b62cc05b16522d8b2116c58c8b62be05b15e02d8ae916c5708b62b645b15702d8ab016c5548b62a845b15322d8a7816c5380b629a45b14c22d8a59d6c5180b628a45b14422d8a19d6c4fc0b627c0,0x5b1a622d8d2916c6908b634645b19f02d8cf116c6748b633845b19b22d8cb816c6588b632a45b19422d8c9916c63c0b631c45b18d22d8c6116c62ceb630c45b18522d8c2116c60ceb62fe05b17e02d8be816c5f00b62f605b17702d8bb016c5d40b62e80,0x5b1db22d8eb916c7588b63aa45b1d422d8e9916c73c8b639c45b1cd22d8e6116c72ceb638e45b1c622d8e2916c7108b638675b1bf02d8df016c6f40b637805b1bb02d8db816c6d88b636a45b1b422d8d9916c6bc0b635c45b1ad22d8d6116c6ac8b634e0,0x5b22d02d913816c8980b644a05b21f02d90f016c8740b643805b1ff22d8ff116c7f48b63f845b1fb22d8fb916c7d88b63ea45b1f422d8f9916c7bc8b63dc45b1ed22d8f6116c7ac8b63ce45b1e622d8f2916c7908b63c645b1df22d8ef116c7748b63b84,0x5b2df02d96f016cb740b65b805b2bf02d95b816cabc0b655c05b2ad02d953816ca980b654a05b29f02d94f016ca740b653805b27f02d93b816c9bc0b64dc05b26d02d933816c9980b64ca05b25f02d92f016c9740b64b805b23f02d91b816c8bc0b645c0,0x5b37f02d9bb816cdbc0b66dc05b36d42d9b3816cd980b66ca85b35f02d9af016cd758b66b905b33f02d99b816ccbc0b665c05b32d02d993816cc980b664a05b31f02d98f016cc740b663905b2ff02d97b816cbbc0b65dc05b2ed02d973816cb980b65ca0,0x5c01502e00a1d7004c6b801a05c00c3ae0058d70010eb800635b3ff22d9fb916cfbc8b67dc85b3ed42d9f3a16cf990b67ca85b3df42d9ef216cf758b67b905b3bf02d9db816cebc0b675c85b3ad42d9d3816ce990b674a85b39f02d9cf216ce758b67390,0x5c05502e02a1d7014c6b809c05c04d02e0261d7012c6b808a05c0443ae0218d700fc0b807c05c03d02e01e01700dc0b806c05c03502e01a01700bc0b805c05c02d02e016017009c0b804c05c02502e012117007c0b803c05c01d02e00e117005c0b802c0,0x5c0943ae0498d7023c0b811c05c08d02e0461d7022c6b810a05c0843ae0418d701fc0b80fc05c07d02e03e01701dc0b80ec05c07502e03a01701bc0b80dc05c06d02e036017019c0b80cc05c06502e032117017c0b80bc05c05d02e02e117015c0b80ac0,0x5c0cf02e06701703340b819875c0cb1ae06301703140b818875c0c31ae05f81702f80b817a05c0bc02e05b81702d80b816a05c0b402e05781702b80b815a05c0ac02e05381702980b814a05c0a422e04f81702780b813a05c09c22e04b81702580b812a0,0x5c10d02e0861d7042ceb820c05c10502e0821d7040ceb81fe05c0fe02e07e81703f00b81ee05c0f602e07a81703d00b81de05c0ee02e07681703b00b81ce05c0e602e07281703908b81be05c0de02e06e81703708b81ae05c0d602e06a81703508b81a63,0x5c14702e0a301705148b828875c1433ae09f81704f80b827a05c13c02e09b81704d80b826a05c13402e09781704b80b825a05c12c02e09381704980b824a05c12422e08f81704780b823a05c11c22e08b81704580b822a05c11422e0899d7043c0b821c0],
#[0x5c1843ae0c19d705fc0b82fc05c17d02e0be01705dc0b82ec05c17502e0ba01705bc0b82dc05c16d22e0b6117059c0b82cc05c16522e0b2117057c0b82bc05c15d22e0ae117055c0b82ac05c15522e0aa117054ceb829e05c14e02e0a69170530eb82967,0x5c1be02e0de81706f00b836e05c1b622e0da91706d08b835e05c1ae22e0d691706b08b834e05c1a622e0d291706908b833e05c19e22e0ce91706708b832e05c19622e0ca91706508b832675c18f02e0c711706348b831875c18b3ae0c381706188b830a4,0x5c1f722e0fb11707d48b83e845c1ef22e0f711707b48b83d845c1e722e0f311707948b83c845c1df22e0ef11707748b83b845c1d722e0eb11707548b83a845c1d33ae0e791707388b839a45c1cc3ae0e59d7071c8b838c45c1c522e0e21d7070ceb837e0,0x5c34b7ae1978170c9c0b863e05c31e02e185bd70c0ceb85de05c2e702e16f8170b780b859635c2c31ae1578170a9c0b853e05c29e02e1458d709bc0b84ce05c25f02e12f017092c6b845e05c22702e10f81708780b841635c1ff22e0ff11707f48b83f84,0x5d02702e81301740948ba03e05d01e02e80e917405c0ba02c05d0153ae80a0d7404c6ba01c05d00d3ae8060d7402c6ba00a75d0041ae8018d70fbd0b87ce85c3df42e1ef3170f2deb875e05c3a702e1cf8170e798b8716f5c36f02e1b38170d7c0b86bc0,0x5d06f02e83701741b48ba0ce05d06602e832917417c0ba0bc05d05d22e82b81741580ba0aa75d0541ae8298d7413c0ba09c05d04d3ae8260d7412c6ba08c05d0453ae8220d7410c6ba07e05d03e02e81e81740dc0ba06c05d03502e81781740b80ba05a4,0x5d0b702e85b01742d40ba15e05d0ae02e856917429c0ba14c05d0a522e84f81742780ba13a45d09702e84b0174254eba12835d0931ae84781742380ba11a75d08c1ae8458d742180ba10a75d0841ae8418d741fc0ba0fc05d07d02e83b81741d80ba0ea0,0x5d0fe02e87e81743dc0ba1ec05d0f502e87781743b80ba1da45d0e702e87301743948ba1be05d0de02e86e917435c0ba1ac05d0d522e86a0d7434c6ba19e05d0ce02e8669d743306ba19635d0c702e8630174314eba18835d0c31ae85f81742f80ba17a0,0x5d1433ae89f81744f80ba27a05d13702e89b01744d40ba25e05d12e02e896917449c0ba24c05d12522e88f81744780ba23a45d11702e88b01744548ba22835d1131ae88781744380ba21a75d10c1ae8858d7441c0ba20c05d1053ae8820d7440c6ba1fe0,0x5d1853ae8c21d7460ceba2fe05d17e02e8be81745dc0ba2ec05d17502e8b781745b80ba2da45d16702e8b301745948ba2be05d15e02e8ae917455c0ba2ac05d15522e8aa1d7454ceba29e05d14e02e8a69d74530eba29675d14702e8a30174514eba2887,0x5d1c722e8e31174714eba38875d1c33ae8df81746f80ba37a05d1b702e8db11746d48ba35e05d1ae22e8d6917469c0ba34c45d1a522e8cf81746788ba33a45d19702e8cb11746548ba32875d1933ae8c781746388ba31a75d18c3ae8c59d7461c0ba30c4,0x5d25f02e9260d7492c6ba48635d21f02e9060d7482c6ba3fe45d1fe22e8fe91747dc8ba3ec45d1f522e8f791747b88ba3da45d1e722e8f311747948ba3be45d1de22e8ee917475c8ba3ac45d1d522e8ea1d7474ceba39e45d1ce22e8e69d74730eba3967,0x5e00e3af0068d780306bc01635e0063af0028d780106bc00635d3df62e9e63d74f2d6ba78675d39f02e9c63d74e2d6ba70675d35f02e9a63d74d2d6ba68675d31f02e9860d74c2c6ba60635d2df02e9660d74b2c6ba58635d29f02e9460d74a2c6ba5063,0x5e05e22f02b8178158ebc0aa35e0541af0298d7813c0bc09c75e04d1af0260d7812c6bc08e05e0463af0228d781106bc08635e03f02f01f01780dc0bc06c45e02f02f017117809c0bc04c45e01f02f00f117805c0bc02c75e0151af00a0d7804c6bc01e0,0x5e0b702f05b11782bc0bc15c45e0a702f053117827c0bc13c45e09702f04b1d782546bc12835e0931af0478178238ebc11a35e08c1af0458d7821c0bc10c75e0851af0420d7820c6bc0fe05e07e02f03b81781d88bc0de05e06e22f03381781988bc0be0,0x5e10702f0831d784146bc20835e1031af07f81783f80bc1ee05e0f622f07781783b88bc1ce05e0e622f06f81783788bc1ae05e0d622f06a8d783506bc1a635e0cf02f0671d783346bc19835e0cb1af0638178318ebc18a35e0c41af0618d782fc0bc17c0,0x5e1541af0a98d7853c0bc29c75e14d1af0a60d7852c6bc28e05e1463af0a28d785106bc28635e13f02f09f01784dc0bc26c45e12f02f097117849c0bc24c45e11f02f08f117845c0bc22c45e1151af08a0d7844c6bc21e05e10e3af0868d784306bc2163,0x5e1a702f0d3117867c0bc33c45e19702f0cb1178654ebc32875e1933af0c78178638ebc31a75e18c3af0c59d7861c0bc30c75e1853af0c21d7860cebc2fe05e17e02f0bb81785d88bc2de05e16e22f0b381785988bc2be05e15e22f0ab81785588bc2aa3,0x5e2031af0ff91787f88bc3ee45e1f622f0f791787b88bc3ce45e1e622f0ef91787788bc3ae45e1d622f0ea9d78750ebc3a675e1cf22f0e71d78734ebc39875e1cb3af0e39178718ebc38a75e1c43af0e19d786fc0bc37c05e1b702f0db11786bc0bc35c4,0x5f0041af8018d78f31ebc796b5e3c43af1e19d78e31ebc716b5e3843af1c19d78d306bc69635e3441af1a18d78c306bc61635e3041af1818d78b306bc59635e2c41af1618d78a346bc51835e28b1af1420d78a0c6bc49835e24b1af1218d788306bc4163,0x5f0561af82a8d7c1506be0a635f04f3af8270d7c1346be09835f04b1af8239d7c1186be08a35f0441af8218d7c0fc8be06e45f02f22f813917c07c8be02e75f0161af80a8d7c0506be02635f00f3af8070d7c0346be01835f00b1af8039d7c0186be00a3,0x5f0cb1af8639d7c3186be18a35f0c41af8618d7c2fc8be16e45f0af22f853917c27c8be12e75f0961af84a8d7c2506be12635f08f3af8470d7c2346be11835f08b1af8439d7c2186be10a35f0841af8418d7c1fc8be0ee45f06f22f833917c17c8be0ae7,0x5f12f22f893917c47c8be22e45f1161af88a8d7c4506be22635f10f3af8870d7c4346be21835f10b1af8839d7c4186be20a35f1041af8818d7c3fc8be1ee45f0ef22f873917c37c8be1ae45f0d61af86a8d7c3506be1a635f0cf3af8670d7c3346be1983,0x5f18f3af8c70d7c6346be31835f18b1af8c39d7c6186be30a35f1841af8c18d7c5fc8be2ee45f16f22f8b3917c57c8be2ae45f1561af8aa8d7c5506be2a635f14f3af8a70d7c5346be29835f14b1af8a39d7c5186be28a35f1441af8a18d7c4fc8be26e4,0x5f20b1af9018d7c7fc8be3ee45f1ef22f8f3917c77c8be3ae45f1d63af8ea9d7c750ebe3a675f1cf3af8e71d7c734ebe39875f1cb3af8e39d7c718ebe38a75f1c43af8e19d7c6fc8be36e45f1af22f8d3917c67c8be32e45f1961af8ca8d7c6506be3263,0x5f3851af9c20d7ce0c6be69a35f34c1af9a58d7cd146be68835f3431af9868d7cc306be61635f3051af9820d7cc0c6be59a35f2cc1af9658d7cb106be58635f28d1af9460d7ca2c6be50835f2831af9268d7c9306be49635f2441af9218d7c8346be4183,0x6003d03001e01800ec0c006e06003603001a81800d00c006606002f03001701800b40c005806002b03001381800980c004a060024030011818007c0c003c06001d03000e018006c8be79af5f3cc5af9e5ad7cf14ebe78875f3c33af9c68d7ce306be7163,0x6009e03004e81802700c01364600933b003f81801f80c00fa06007c03003d81801dc0c00ec06007503003a01801cc0c00de06006e03003681801b00c00d606006703003301801940c00c806006303002f81801780c00ba06005c03002d91800fc0c007c0,0x600e603007281803900c01c60600df03006f01803740c01b80600db23006a018034cec017e0600be03005e81802f00c01760600b703005b01802d40c01680600b303005781802b80c015a0600ac030055818029c0c014c0600a5030052018028c0c013e0,0x6012d03009601804ac0c024e06012603009281804908c024646011f03008f01804740c023846011b23008a8180450ec02267600ff03007f01803f40c01f80600fb03007b81803d80c01ea0600f403007981803bc0c01dc0600ed03007601803ac0c01ce0,0x6016f0300b701805b48c02d846016b2300b381805980c02ca4601642300b1918057c0c02bc06015d2300ae118056c8c02ac0601553b00aa1d8054cec029676013f03009f01804f40c027806013b03009b81804d80c026a06013403009981804bc0c025c0,0x601b32300d781806b88c035a4601ac2300d5918069c0c034c4601a52300d2118068c8c033e06019e2300ce91806708c03364601970300cb1d80654ec03287601933b00c59d805fc0c02fc06017d0300be01805ec0c02ee0601760300ba81805d00c02e60],
#[0x601f32300f791807b88c03da4601ec2300f5918079c8c03cc4601e52300f2118078c8c03be4601de2300ee91807708c03b64601d73b00eb1d80754ec03a87601d33b00e61d8072cec037e0601be0300de81806f00c03760601b70300db11806d48c03684,0x602f503017a0180bcc0c05d60602bf03015f0180af40c05780602bb03015a0180acc0c055606027f03013f01809f40c04f806027b03013981808fc0c047c06023d03011e01808ec0c03fe4601fe2300fe91807f08c03f64601f72300fb11807d48c03e84,0x603ad2301d61180eac8c06fe06037e0301be8180df00c06f60603770301bb0180dd40c06e80603730301b69180db08c06d646033f03019f0180cf40c067806033b03019b0180cd40c06680603330301960180cac0c05fe0602fe03017e8180bf00c05f60,0x61024030811818407c0c203c06101d03080e018406c8c07fe4603fe2301fe9180ff08c07f64603f72301fb1180fd48c07e84603f32301f71180fb48c07d84603eb2301f19180efc0c077c0603bd0301de0180eec0c076e0603b62301da9180ed08c07664,0x6106d03083601841ac0c20ce06106603083281841900c20c606105f03082f01841740c20b806105b2308299d840fc0c207c06103d03081e01840ec0c206e06103603081a81840d00c206606102f03081701840b40c205806102b03081381840980c204a0,0x610b503085a01842cc0c215e0610ae03085681842b00c21560610a703085301842940c21480610a303084f81842780c213a06109c03084d91842500c212676107f03083f01841f40c20f806107b03083b81841d80c20ea06107403083981841bc0c20dc0,0x610fb03087b81843d80c21ea0610f403087981843bc0c21dc0610ed03087601843ac0c21ce0610e603087281843900c21c60610df03086f01843740c21b80610db23086a81843500c21a67610cb23085f81842f80c217a0610bc03085d81842dc0c216c0,0x6113d03089e01844ec0c226e06113603089a81844d00c226606112f03089701844b40c225806112b03089381844980c224a061124230891918447c0c223c06111d03088e118446c8c222c06111503088a1d8444cec22164610ff03087f01843f40c21f80,0x6117d0308be01845ec0c22ee0611760308ba81845d00c22e606116f0308b701845b48c22d846116b2308b381845980c22ca4611642308b1918457c0c22bc06115d2308ae118456c8c22ae0611560308aa9d84550ec22a676114c3b08a591844fc0c227c0,0x611bd0308de01846ec0c236e0611b62308da91846d08c23664611af0308d711846b48c23584611ab2308d381846988c234a4611a42308d1918467c0c233c46119d2308ce118466c8c232e0611963b08ca9d84650ec232676118c3b08c591845fc0c22fc0,0x611fc2308fd91847dc8c23ec4611f52308fa11847cc8c23de4611ee2308f691847b08c23d64611e72308f311847948c23c84611e32308ef91847788c23ba4611dc2308ed918475cec23ac7611d53b08ea1d8474cec239a7611cc3b08e591846fc0c237c0,0x612bd03095e0184aec0c256c0612b503095a0184acc0c255a0612ac0309558184a8c0c24fe06127e03093e81849f00c24f606127503093a01849cc0c24d806126b03091f81848f80c247a06123c03091d81848d00c246606122b0308ff91847f88c23fa4,0x6136343099f8184cf80c267a06133c03099d8184cdc0c266c06133503099a0184ccc0c265c06132d0309960184cac0c26468612ff03097f0184bf40c25f80612fb03097b8184bd80c25ea0612f40309798184bb40c25d80612eb0309718184afc0c257c0,0x613be0309de8184ef00c27760613b70309db1184ed48c27684613b34309d78184eb88c275a4613ac2309d5a184e908c274686137f0309bf0184df40c26f806137b0309bb8184dd80c26ea0613740309b98184dbc0c26dc06136d2309b61184dad0c26c84,0x6202e03101681880b00c405606202703101301880940c404806202303100f81880780c403a06201c03100d918804c8c27fe4613fe2309fe9184ff08c27f64613f72309fb1184fd48c27e84613f34309f79184fb88c27da4613ec2309f5a184f8d0c277e0,0x6207603103a81881d00c40e606206f03103701881b40c40d806206b03103381881980c40ca062064031031818817c0c40bc06205d03102e018816c8c40a806205323101f81880f80c407a06203c03101d81880dc0c406c06203503101a01880cc0c405e0,0x620bd03105e01882ec0c416e0620b603105a81882d00c41660620af03105701882b40c41580620ab03105381882980c414a0620a4031051818827c0c413c06209d03104e018826c8c412a06209403104991881fc0c40fc06207d03103e01881ec0c40ee0,0x620ff03107f01883f40c41f80620fb03107b81883d80c41ea0620f403107981883bc0c41dc0620ed03107601883ac0c41ce0620e603107281883900c41c60620df03106f01883740c41b80620db23106b01883540c41a80620d323106601882fc0c417c0,0x6214423109f81884f80c427a06213c03109d81884dc0c426c06213503109a01884cc0c425e06212e03109681884b00c425606212703109301884940c424846212323108f81884780c423a06211c23108d918845c0c422c06211503108a1d8844c8c42184,0x6217f0310bf01885f40c42f806217b0310bb81885d80c42ea0621740310b981885bc0c42dc06216d2310b611885ac8c42ce0621660310b291885908c42c646215f0310af01885748c42b846215b2310ab81885580c42aa7621543b10a991885348c42984,0x621be0310de81886f00c43760621b70310db11886d48c43684621b32310d781886b88c435a4621ac2310d5918869c0c434c4621a52310d2118868c8c433e06219e2310ce91886708c43364621970310cb1d88654ec43287621932310c691886308c43084,0x621fc2310fd91887dc8c43ec4621f52310fa11887cc8c43de4621ee2310f691887b08c43d64621e72310f311887948c43c84621e32310ef91887788c43ba4621dc2310ed918875cec43ac7621d53b10ea1d8874c8c439c4621cd2310e611887108c437e0,0x622ac0311558188a900c454606227f03113f01889f40c44f806227703113b01889d40c44e806226e03113681889b00c44d606226403113181888fc0c447c06223d03111e01888d80c446a06223403111681888b00c44560622230310ff91887f88c43fa4,0x6232c0311958188c940c464886232383117f8188bf80c45fa0622fc03117b8188bd80c45ea0622f40311778188bb80c45da0622ec0311758188b940c45c80622e303115f8188af80c457a0622bc03115b8188ad80c456a0622b40311578188ab80c455a0,0x623ab6311d31188e950c47488623a38311bf8188df80c46fa06237c0311bb8188dd80c46ea0623740311b78188db80c46da86236c4311b5b188d950c46c886236383119f8188cf80c467a06233c03119b8188cd80c466a0623340311978188cb80c465a0,0x6301c03180d918c0500c47fe4623fe2311fe9188ff10c47ee4623f62311faa188fd10c47de4623ee2311f6a188fb10c47d6c623e62311f2a188f910c47c70623bf0311df0188ef40c47780623b70311db1188ed50c47688623af0311d71188eb50c47588,0x6306303182f818c1780c60ba06305c03182d918c1540c60a806304c03181f818c0f80c607a06303c03181d818c0dc0c606c06303503181a018c0cc0c605e06302e031816818c0b00c6056063027031813018c0940c604806302303180f818c0780c603a0,0x630a5031852018c28c0c613e06309e03184e818c2700c613646309603184a818c2500c611806308403183f818c1f80c60fa06307c03183d818c1dc0c60ec06307503183a018c1cc0c60de06306e031836818c1b00c60d6063067031833018c1940c60c80,0x630e5031872018c38c0c61be0630de03186e818c3700c61b64630d703186b018c3540c61a80630cd031866018c3100c617e0630be03185e818c2f00c61760630b703185b018c2d40c61680630b3031857818c2b80c615a0630ac031855818c29c0c614c0,0x63125031892118c48c8c623e06311e03188e818c4708c623646311703188b018c4540c622846310d031886118c4108c61fe0630fe03187e818c3f00c61f60630f703187b018c3d40c61e80630f3031877818c3b80c61da0630ec031875818c39c0c61cc0,0x631632318af818c5780c62ba46315c2318ad918c55c0c62ac0631552318aa118c5380c629a46314c2318a2918c5108c627e06313e03189e818c4f00c627606313703189b018c4d40c6268063133031897818c4b80c625a06312c031895818c49c0c624c0,0x6319e2318ce918c6708c63364631970318cb118c6548c632846318e2318c6918c6308c630a4631842318bf818c5f80c62fa06317c0318bd818c5dc0c62ec0631750318ba018c5cc0c62de06316e0318b6918c5b08c62d64631670318b3018c5948c62c84],
#[0x631db2318eb918c7588c63aa4631d42318e7918c7388c639a4631cc2318e2918c7108c637e0631be0318de818c6f00c63760631b70318db118c6d48c63684631b32318d7818c6b88c635a4631ac2318d5918c69c0c634c4631a52318d2118c68c8c633e0,0x6323703191b018c8d40c645e06322e031916818c8940c64480631ff2318ff118c7f48c63f84631fb2318fb918c7d88c63ea4631f42318f9918c7bc8c63dc4631ed2318f6118c7ac8c63ce4631e62318f2918c7908c63c64631df2318ef118c7748c63b84,0x632ef031977018cbb40c65cc0632e5031972018cafc0c657c0632bd03195b818cad80c656a0632af031957018cab40c654c0632a5031952018c9fc0c64fc06327d03193b818c9d80c64ea06326f031937018c9b40c64ca06326403191f818c8f80c647a0,0x6337f0319bf018cdf40c66ee0633760319ba818cdbc0c66dc06336d4319b3818cd980c66cac6336483199f818ccf80c667a06333703199b018ccd40c665e06332e031996818cc9c0c664c063325031992418cbfc0c65fc0632fd03197b818cbd80c65ea0,0x6401d03200e1d900540c802876400c3b20021d8cffc8c67fc8633fd4319fba18cfd90c67ea8633ef4319f7218cfb50c67ce8633e64319f2b18cf920c677e0633be0319de818cedc0c676c8633b54319d7818ceb90c675a8633a70319d3218ce958c67490,0x6406703203301901940c80c846405f03202f01901740c80b876405603202a8190150ec809a06404c3b20221d900fc0c807c06403d03201e01900dc0c806c06403503201a01900bc0c805c06402d032016019009c0c804c064025032012119007c0c803c0,0x640af03205701902b40c81580640a703205301902940c814846409f03204f01902740c813876409703204b01902540c812876408d0320461d902140c810876407f03203f01901f40c80f806407703203b01901d40c80e806406f03203701901b40c80d80,0x640f603207a81903d00c81de0640ee03207681903b00c81ce0640e603207281903908c81be0640de03206e8190370ec81ae0640d603206a8190350ec819c0640cd0320661d903140c81887640bf03205f01902f40c81780640b703205b01902d40c81680,0x6413d03209e01904dc0c826c06413503209a01904bc0c825c06412d032096019049c0c824c064125032092119047c0c823c06411d03208e119045c0c822c06411503208a1d904380c821a06410c3b20828190410ec81fe0640fe03207e81903f00c81ee0,0x6417e0320be81905f00c82ee0641760320ba81905d00c82de06416e0320b691905b08c82ce0641660320b291905908c82be06415e0320ae91905708c82ae0641560320aa9190550ec829e06414e0320a69190530ec828c0641452320a21d904fc0c827c0,0x641bf0320df01906f40c83780641b70320db11906d48c83684641af0320d711906b48c83584641a70320d311906948c834846419f0320cf11906748c83384641970320cb11906548c832876418f0320c711906348c83187641862320c29190610ec82fe0,0x642250320ff91907f88c83fa4641fc2320fb91907d88c83ea4641f42320f791907b88c83da4641ec2320f391907988c83ca4641e42320ef91907788c83ba4641dc2320eb91907588c83aa4641d43b20e791907388c839a4641cc3b20e311907148c83887,0x643370321978190cb80c864e0643260321928190bfc0c85ee0642ef0321770190b9c0c85cc0642e503215f8190adc0c855e0642ae0321538190a980c854a06427f03213b81909bc0c84dc06426703213301909940c847e06423703211781908b80c844c0,0x6501e03280e9d940706ca02c0650153b280a0d94034eca0183650053b28020d90ffd0c87ee8643ef4321f73190f9d0c87ccc643e5a321df8190edc0c875e0643ae6321d38190e998c874b46437f0321bb8190dbc0c86dc0643670321b30190d968c867e0,0x6506f03283701941b48ca0ce065066032832919417c0ca0bc06505d3b282e0d9415c0ca0ac0650553b282a0d941380ca09a76504c1b28229d941106ca07e06503e03281e81940dc0ca06c06503503281781940b80ca05a46502703281301940948ca03e0,0x650bf03285f01942f40ca16e0650b603285a81942bc0ca15c0650ad23285381942980ca14a46509f03284f0194274eca13836509703284b0194254eca12836508e0328469d942306ca10c0650853b28420d941fc0ca0fc06507d03283b81941d80ca0ea0,0x6510d3b28860d944180ca20a7651041b287f81943f80ca1fa0650f703287b01943d40ca1de0650ee032876919439c0ca1cc0650e523286f81943780ca1ba7650dc1b286b81943580ca1aa7650d41b286781943380ca19a7650cc1b28630194314eca1883,0x651553b28aa1d9453c0ca29c06514d3b28a61d9451c0ca28c0651453b28a21d944fc0ca27c06513d03289b81944d80ca26a06512f03289701944b48ca24e065126032892919447c0ca23c06511d23288e0d9445c0ca22c0651153b288a0d9443c0ca21c0,0x6519d2328ce1d9465c0ca32c4651953b28ca1d9463c0ca31c46518d3b28c61d9461c0ca30c4651853b28c21d945fc0ca2fc06517d0328bb81945d80ca2ea06516f0328b701945b48ca2ce0651660328b2919457c0ca2bc06515d2328ae1d9455c0ca2ac0,0x651e62328f2919477c8ca3bc4651dd2328ee1d9475c8ca3ac4651d53b28ea1d9473c8ca39c4651cd3b28e61d9471c8ca38c4651c53b28e21d946fc0ca37c0651bd0328db81946d88ca36a4651af0328d711946b48ca34e0651a62328d2919467c0ca33c4,0x653af0329d38194e526ca6de0653670329aa4d94d316ca65e06532703298a0d94bbc0ca5ce0652d41b29578194a9c0ca52836526f03293381949506ca45e06522703290a0d947fc8ca3fc4651fd2328fb91947d88ca3ea4651ef2328f711947b48ca3ce4,0x6604f0330271d981346cc0983660463b30228d981106cc07e06603e03301b81980d88cc05e06602e23301381980988cc03e06601e3b300e8d980706cc02e0660163b300a8d980506cc01c76600d1b30060d98018ecc00a3660041b29f7b194f9e0ca7a93,0x6609f03304f1d982746cc13836609703304b1d982546cc12836608f0330471d982346cc1183660870330431d982146cc10836607f03303f01981dc0cc0ec46606f033037119819c0cc0cc46605f03302f1d981746cc0b836605703302b1d981546cc0a83,0x660ff03307f01983dc0cc1ec4660ef033077119839c0cc1cc4660df03306f1d983746cc1b83660d703306b1d983546cc1a83660cf0330671d983346cc1983660c70330631d983146cc1883660bf03305f01982dc0cc16c4660af033057119829c0cc14c4,0x6614f0330a71d985346cc2983661470330a31d985146cc28836613f03309f01984dc0cc26c46612f033097119849c0cc24c46611f03308f11984746cc23836611703308b1d984546cc22836610f0330871d984346cc2183661070330831d984146cc2083,0x6619f0330cf1198674ecc3387661970330cb1d98654ecc32876618f0330c71d98634ecc3187661870330c31d98614ecc30876617f0330bf01985dc0cc2ec46616f0330b7119859c0cc2cc46615f0330af11985746cc2b83661570330ab1d985546cc2a83,0x661ff2330ff11987dc8cc3ec4661ef2330f7119879c8cc3cc4661df2330ef1198774ecc3b87661d72330eb1d98754ecc3a87661cf2330e71d98734ecc3987661c72330e31d98714ecc3887661bf0330df01986dc0cc36c4661af0330d7119869c0cc34c4,0x6700d1b38060d9c01cece00c3670051b38020d98f566cc7a8f663cc5b31e21d98e566cc728f6638c5b31c21d98d546cc6a836634c1b31a20d98c546cc62836630c1b316a8d98b506cc5983662951b314a0d98a306cc4aa3662541b31260d988546cc4283,0x6706f233833919c17cece0bc36705d1b382e0d9c15cece0ac3670551b382a0d9c13cece09c36704d1b38260d9c11cece08c3670451b38220d9c0fc8ce06e46702f233813919c07cece03c36701d1b380e0d9c05cece02c3670151b380a0d9c03cece01c3,0x670d51b386a0d9c33cece19c3670cd1b38660d9c31cece18c3670c51b38620d9c2fc8ce16e4670af233853919c27cece13c36709d1b384e0d9c25cece12c3670951b384a0d9c23cece11c36708d1b38460d9c21cece10c3670851b38420d9c1fc8ce0ee4,0x671451b38a20d9c4fc8ce26e46712f233893919c47c8ce23c36711d1b388e0d9c45cece22c3671151b388a0d9c43cece21c36710d1b38860d9c41cece20c3671051b38820d9c3fc8ce1ee4670ef233873919c37cece1bc3670dd1b386e0d9c35cece1ac3,0x6719d1b38ce0d9c65cece32c3671951b38ca0d9c63cece31c36718d1b38c60d9c61cece30c3671851b38c20d9c5fc8ce2ee46716f2338b3919c57c8ce2bc36715d1b38ae0d9c55cece2ac3671551b38aa0d9c53cece29c36714d1b38a60d9c51cece28c3],
#[0x6728d1b39460d9c9546ce4983672151b39060d9c7fc8ce3ee4671ef2338f3919c77c8ce3bc7671dd3b38ee1d9c75cece3ac7671d53b38ea1d9c73cece39c7671cd3b38e61d9c71cece38c7671c53b38e21d9c6fc8ce36e4671af2338d3919c67c8ce33c3,0x6803503401a01a00bc0d005c06802d03401601a009c0d004c068025034012119cf55ece79ab673cc5b39e21d9ce546ce71a36738c1b39c20d9cd546ce69a36734c1b39a20d9cc546ce61a36730c1b39820d9cb546ce59a3672cc1b39620d9ca586ce52a3,0x680b503405a01a02bc0d015c0680ad03405601a029c0d014c0680a503405211a01fc0d00fc06807d03403e01a01dc0d00ec06807503403a01a01bc0d00dc06806d03403601a019c0d00cc06806503403211a00fc0d007c06803d03401e01a00dc0d006c0,0x6812e03409681a04b00d024e06812603409281a04908d023a06811c3b407f81a03f80d01fa0680fc03407b81a03d80d01ea0680f403407781a03b80d01da0680ec03407381a03980d01ca0680e423406e1da02fc0d017c0680bd03405e01a02dc0d016c0,0x6819f0340cf1da0674ed033876817f0340bf01a05f40d02f80681770340bb01a05d40d02e806816f0340b701a05b48d02d84681670340b301a05948d02c846815e0340ae9da0570ed027e06813e03409e81a04f00d026e06813603409a81a04d00d025e0,0x681f62340fa91a07d08d03de4681ee2340f691a07b08d03ce4681e62340f291a07908d03be7681de3b40ee9da0770ed03a87681bf0340df01a06f40d03780681b70340db11a06d48d03684681af0340d711a06b48d03584681a70340d311a06948d03484,0x6906d03483601a419c0d20cc06906503483211a40fc0d207c06903d03481e01a40dc0d206c06903503481a01a40bc0d205c06902d03481601a409c0d204c06902503481211a0ff48d07f84683f42341de01a0df00d03fe4681fe2340fe91a07f08d03ee4,0x690e603487281a43908d21ba0690dc3b485f81a42f80d217a0690bc03485b81a42d80d216a0690b403485781a42b80d215a0690ac03485381a42980d214a0690a423484e1da41fc0d20fc06907d03483e01a41dc0d20ec06907503483a01a41bc0d20dc0,0x6913f03489f01a44f40d227806913703489b01a44d40d226806912f03489701a44b40d225806912703489301a44940d224846911e03488e81a4470ed21fe0690fe03487e81a43f00d21ee0690f603487a81a43d00d21de0690ee03487681a43b00d21ce0,0x691ad2348d611a469c0d234c4691a52348d211a467c0d233c76919d3b48ce1da4650ed22fe06917e0348be81a45f00d22ee0691760348ba81a45d00d22de06916e0348b691a45b08d22ce0691660348b291a45908d22be06915e0348ae9da4570ed22a87,0x691ff2348ff11a47f48d23f84691f72348fb11a47d48d23e84691ef2348f711a47b48d23d84691e72348f311a47948d23c84691df3b48ef1da4774ed23b87691d53b48ea1da46fc0d237c0691bd0348de01a46dc0d236c4691b52348da11a46bc0d235c4,0x6a02f03501701a80b40d405806a02703501301a80940d40484693ff2349ff11a4ff48d27f84693f52349fa11a4ef80d277a0693bc0349da91a4ed08d26fc06937d0349be01a4dd40d26e806933d03499e01a4cd00d25fa0692fc03497a01a4af00d24f80,0x6a0ac03505381a82980d414a06a0a423504e81a8270ed40fe06a07e03503e81a81f00d40ee06a07603503a81a81d00d40de06a06e03503681a81b00d40ce06a06603503281a81908d40b876a03f03501f01a80f40d407806a03703501b01a80d40d40680,0x6a11423507f81a83f80d41fa06a0fc03507b81a83d80d41ea06a0f403507781a83b80d41da06a0ec03507381a83980d41ca06a0e423506f01a83740d41b876a0d423505f81a82f80d417a06a0bc03505b81a82d80d416a06a0b403505781a82b80d415a0,0x6a16d2350b611a859c0d42cc06a1652350b211a857c0d42bc06a15d3b50ae1da8554ed42a846a13f03509f01a84f40d427806a13703509b01a84d40d426806a12f03509701a84b40d425806a12703509301a84940d424846a11f03508f01a84740d42387,0x6a1bf0350df01a86f40d437806a1b70350db11a86d48d436846a1af0350d711a86b48d435846a1a70350d311a86948d434846a19f0350cf1da8674ed433876a1953b50ca11a85fc0d42fc06a17d0350be01a85dc0d42ec06a1750350ba01a85bc0d42dc0,0x6a2b503515a01a89f80d44fa06a27c03513a01a88f40d447806a2340350ff91a87f88d43fa46a1fc2350fb91a87d88d43ea46a1f42350f791a87b88d43da46a1ec2350f391a87988d43ca46a1e42350ef9da8778ed43ba76a1dc3b50eb1da8754ed43a84,0x6a3be0351de81a8ef00d476e06a3b62351daa1a8ed10d46fe06a37e0351be81a8df00d46ec06a3750351ba01a8cfc0d467c06a33d03519e01a8cd80d466a06a33403519601a8bfc0d45fc06a2fd03517e01a8bd40d45e806a2ec03515f01a8af40d45780,0x6b06703583301ac1940d60c846b05d03582e11ac0fc0d607c06b03d03581e01ac0dc0d606c06b03503581a01ac0bc0d605c06b02d03581601ac09c0d604c06b02503581211ac0708d47fe46a3fe2351fea1a8ff10d47ee46a3f62351faa1a8fd10d477e0,0x6b0d503585f81ac2f80d617a06b0bc03585b81ac2d80d616a06b0b403585781ac2b80d615a06b0ac03585381ac2980d614a06b0a423584f01ac2740d613846b07f03583f01ac1f40d60f806b07703583b01ac1d40d60e806b06f03583701ac1b40d60d80,0x6b12e03589681ac4b00d624e06b12603589281ac4908d623e06b11e03588e81ac4708d622a06b0ff03587f01ac3f40d61f806b0f703587b01ac3d40d61e806b0ef03587701ac3b40d61d806b0e703587301ac3940d61c846b0df03586f01ac3740d61b84,0x6b17f0358bf01ac5f40d62f806b1770358bb01ac5d40d62e806b16f0358b701ac5b48d62d846b1670358b301ac5948d62c846b15f0358af01ac574ed62b846b1560358aa91ac5348d627e06b13e03589e81ac4f00d626e06b13603589a81ac4d00d625e0,0x6b1df3b58ef1dac774ed63b846b1d72358eb11ac7548d639a46b1c52358df81ac6f80d637a06b1bc0358db81ac6d88d636a46b1b42358d781ac6b88d635a46b1ac2358d381ac6988d634a46b1a42358cf81ac678ed633a76b19c2358cb11ac6548d631a4,0x6b2bd03595b01acad40d655a06b2ac03593f81ac9f80d64fa06b27603593a81ac9b00d647e06b23e03591e81ac8d40d645806b1ff2358ff11ac7f48d63f846b1f72358fb11ac7d48d63e846b1ef2358f711ac7b48d63d846b1e72358f311ac7948d63c84,0x6b3bd0359db81aced90d676ac6b3ad6359d651acdfc0d66fc06b37d0359bb81acdd80d66ea06b36d6359b651accfc0d667c06b33d03599b81accd80d666a06b32d03599601acbfc0d65fc06b2fd03597b81acbd80d65ea06b2ed03597601acafc0d657c0,0x6c06423602f01b01740d80aa06c03f03601f01b00f40d807806c03703601b01b00d40d806806c02f03601701b00b40d805806c02703601301b00940d804846c01d0359ffa1acff90d67fa86b3f74359fb21acfd58d67dc86b3ed6359f651acefc0d677c0,0x6c0b703605b01b02d40d816806c0af03605701b02b40d815806c0a703605301b02940d814846c09f03604f01b02740d812a06c08d03603f81b01f80d80fa06c07c03603b81b01d80d80ea06c07403603781b01b80d80da06c06c03603381b01980d80ca0,0x6c11d03608b01b04540d821a06c10503607f81b03f80d81fa06c0fc03607b81b03d80d81ea06c0f403607781b03b80d81da06c0ec03607381b03980d81ca06c0e423606f81b03780d81ba06c0d603606a81b03340d818a06c0bf03605f01b02f40d81780,0x6c16c2360b381b05980d82ca46c1642360af81b05780d82ba46c1570360ab01b05548d829c06c14d2360a291b04fc0d827c06c13d03609e01b04dc0d826c06c13503609a01b04bc0d825c06c12d03609601b049c0d824c06c12503609211b047c0d823c0,0x6c1b70360db11b06d48d836846c1af0360d711b06b48d835846c1a70360d311b06948d834846c19f0360cf11b06748d832e06c1962360ca91b06388d831a46c1852360bf81b05f80d82fa06c17c0360bb81b05d80d82ea06c1740360b781b05b80d82da4,0x6c23603611681b07fc8d83fc46c1fd2360fe11b07dc8d83ec46c1f52360fa11b07bc8d83dc46c1ed2360f611b079c8d83cc46c1e52360f211b077c8d83bc46c1dd2360eb91b07588d83aa46c1ce2360e691b07188d838a46c1bf0360df01b06f40d83780,0x6c3b66361d781b0eb98d875b46c37f0361bb81b0dd80d86de06c36e0361b6d1b0cfc0d866e06c33603619701b0cb40d85fe06c2f703617b01b0bb80d85da06c2bf03615b81b0ad80d855c06c2ad03613f81b09dc0d84ec06c26e03613681b08fc0d846e0],
#[0x6d0653b682f81b41780da0ba76d05603682a9db4134eda08a76d03f03681f01b40f40da06e06d03603681a81b40bc0da05c06d02d23681381b40980da04a76d01e03680e9db4054eda01a76d0053b61ffa1b0fdd0d87ecc6c3ee6361f6d1b0efc0d876e0,0x6d0c53b685f81b42f80da17a06d0b703685b01b42d40da15e06d0ae03685691b429c0da14c06d0a53b684f81b42780da13a76d09603684a9db42380da11a76d0853b683f81b41f80da0fa06d07703683b01b41d40da0de06d06e03683691b419c0da0cc0,0x6d1253b688f81b44780da23a76d11703688b01b4454eda21c06d10d3b688301b4414eda1fe06d0fe03687e81b43dc0da1ec06d0f503687781b43b80da1da46d0e703687301b4394eda1be06d0de03686e9db435c0da1ac06d0d53b686701b4334eda18c0,0x6d17d0368bb81b45d80da2ea06d16f0368b701b45b48da2ce06d1660368b291b457c0da2bc06d15d3b68ab81b45580da2aa76d14f0368a701b4534eda28c06d1453b689f81b44f80da27a06d13703689b01b44d40da25e06d12e03689691b449c0da24c0,0x6d1d53b68e791b47388da39a76d1c72368e311b4714eda37e06d1be0368de81b46dc0da36c46d1b52368d781b46b88da35a46d1a70368d311b46948da33e06d19e2368ce9db465c0da32c46d1953b68c781b46388da31a76d1862368c29db45fc0da2fc0,0x6d33703699781b4cb80da5ee06d2ef03697701b4adc0da55e06d2ae03693b81b49bc0da4dc06d23703691781b48b80da3fe46d1fe2368fe91b47dc8da3ec46d1f52368f791b47b88da3da46d1e72368f311b47948da3be46d1de2368ee9db475c8da3ac4,0x6e0551b70271db81346dc08c76e0451b701f81b80f80dc06e06e03623701781b80b88dc04e06e0263b70128db807c0dc03c76e01d1b700b1db80546dc01c76e00d1b70031db80146da7eec6d3ef8369f761b4edc0da75e06d3aec369bb81b4dbc0da6dc0,0x6e0b703705b11b82bc0dc15c46e0a70370531db82946dc13e06e09e3b704e8db825c0dc12c76e0951b704781b8238edc11a36e0863b70428db81fc0dc0fc06e07703703b11b81bc0dc0dc46e0670370331db81946dc0be06e05e3b702e8db815c0dc0ac7,0x6e11703708b1db84546dc21e06e10e3b70868db841c0dc20c76e1051b707f81b83f80dc1ee06e0f623707781b83b88dc1ce06e0e63b70728db837c0dc1bc76e0dd1b706b81b8358edc1aa36e0cf0370671db83346dc18e06e0c63b70628db82fc0dc17c0,0x6e17e0370bb81b85d88dc2de06e16e2370b381b85988dc2ca36e15f0370af1db85746dc2ae06e1563b70aa8db853c0dc29c76e14d1b70a381b8518edc28a36e13f03709f01b84dc0dc26c46e12f03709711b849c0dc24c76e1251b708f81b8478edc23a3,0x6e1dd3b70eb91b8758edc3aa76e1cf2370e71db8734edc38e46e1c63b70e29db86fc0dc37c06e1b70370db11b86bc0dc35c46e1a70370d311b8694edc33e06e19e3b70ce9db865c0dc32c76e1953b70c781b8638edc31a76e1870370c31db8614edc2fe0,0x6f0251b780f9dbc0786de03a36f0173b780b0dbc0546de01e76f00e1b78068dbc01cede00c36f0051b71eeddb8e76edc6ba36e31d1b716e8db8a746dc4ba36e21d1b70ff91b87f88dc3ee46e1f62370f791b87b88dc3ce46e1e62370f29db877c8dc3bc7,0x6f0973b784b0dbc2546de11e76f08e1b78468dbc21cede10c36f0851b783f91bc1dc8de0de46f0673b78330dbc1946de0be76f05e1b782e8dbc15cede0ac36f0551b78279dbc1386de09a36f0473b78230dbc1146de07e46f03723781791bc09cede04c3,0x6f10e1b78868dbc41cede20c36f1051b787f91bc3dc8de1de46f0e73b78730dbc3946de1be76f0de1b786e8dbc35cede1ac36f0d51b78679dbc3386de19a36f0c73b78630dbc3146de17e46f0b723785791bc29cede14c36f0a51b784f9dbc2786de13a3,0x6f1851b78bf91bc5dc8de2de46f1672378b30dbc5946de2be76f15e1b78ae8dbc55cede2ac36f1551b78a79dbc5386de29a36f1473b78a30dbc5146de27e46f13723789791bc49cede24c36f1251b788f9dbc4786de23a36f1173b788b0dbc4546de21e7,0x6f1e72378f31dbc794ede3be76f1de3b78ee9dbc75cede3ac76f1d53b78e79dbc738ede39a76f1c73b78e31dbc714ede37e46f1b72378d791bc69c8de34c36f1a51b78cf9dbc6786de33a36f1973b78cb0dbc6546de31e76f18e1b78c68dbc61cede30c3,0x7003503801781c00b80e005a46f3debb79eecdbcf556de79a76f39e1b79ce8dbce546de71a36f35e1b79ae8dbcd546de63c36f31d1b798a8dbcb786de5ba36f2d51b794f0dbca746de52a36f25e1b792e8dbc9546de43c36f21d1b78ff91bc7dc8de3de4,0x700ff03807f01c03f40e01ee0700f603807a81c03bc0e01dc0700ed23805f81c02f80e017a0700b703805b01c02d40e015e0700ae03805691c01fc0e00fc07007d03803b81c01d80e00ea07006f03803701c01b48e007e07003e03801e81c00dc0e006c0,0x701be0380de81c06dc0e036c4701b52380d781c06b88e035a4701a70380d31dc0694ee02fe07017e0380be81c05dc0e02ec0701750380b781c05b80e02da4701660380b29dc04fc0e027c07013d03809b81c04d80e026a07012f03809701c04b48e024a7,0x710ad23883f81c41f80e20fa07107703883b01c41d40e20de07106e03883691c40fc0e207c07103d03881b81c40d80e206a07102f03881701c40b48e03fe4701fe2380fe91c07dc8e03ec4701f52380f791c07b88e03da4701e73b80f31dc0794ee037e0,0x711670388b301c4594ee227e07113e03889e81c44dc0e226c07113503889781c44b80e225a4711260388929dc43fc0e21fc0710fd03887b81c43d80e21ea0710ef03887701c43b48e21ca7710bf03885f01c42f40e216e0710b603885a81c42bc0e215c0,0x711fd2388fb91c47d88e23ea4711ef2388f711c47b48e23ce7711e63b88f29dc4774ee237e0711be0388de81c46dc0e236c4711b52388d781c46b88e235a4711a70388d31dc4694ee22fe07117e0388be81c45dc0e22ec0711750388b781c45b80e22da4,0x720e60390729dc82fc0e417c0720bd03905b81c82d80e416a0720af03905701c82b48e414a77207f03903f01c81f40e40ee07207603903a81c81bc0e40dc07206d23901f81c80f80e407a07203703901b01c80d40e405e07202e03901691c47fc8e23fc4,0x7217d0390bb81c85d80e42ea07216f0390b701c85b48e42ce0721660390b29dc8574ee427e07213e03909e81c84dc0e426c07213503909781c84b80e425a47212703909301c8494ee41fe0720fe03907e81c83dc0e41ec0720f503907781c83b80e41da4,0x7237d03919e81c8bf40e43fe4721fe2390fe91c87dc8e43ec4721f52390f791c87b88e43da4721e73b90f31dc8794ee43bc7721dd3b90df81c86f80e437a0721b70390db11c86d48e435e0721ae2390d691c869c0e434c7721a53b90ce9dc85fc0e42fc0,0x730be03985e81cc2dc0e616c0730b503985781cc2b80e615a4730a60398529dcc1fc0e60fc07307d03983b81cc1d80e60ea07306f03983701cc1b48e60ca77303f03981f01cc0f40e606e07303603981a81cc0bc0e605c07302d2391ff11c8ff50e477a0,0x731670398b301cc594ee62bc07315d23989f81cc4f80e627a07313703989b01cc4d40e625e07312e03989691cc49c0e624c0731253b988e91cc3fc0e61fc0730fd03987b81cc3d80e61ea0730ef03987701cc3b48e61ce0730e60398729dcc3748e617e0,0x731ef2398f711cc7b48e63ce7731e63b98f29dcc77cee63bc7731dd2398df81cc6f80e637a0731b70398db11cc6d48e635e0731ae2398d691cc69c0e634c7731a53b98cf1dcc6748e62fe07317e0398be81cc5dc0e62ec0731750398b781cc5b80e62da4,0x7403d03a01b81d00d80e806a07402f03a01701d00b48e804a4733ff4399ff21ccff58e677e0733be0399de81ccdfc0e66fc07337d0399ba81cccf80e667a0732fe03997e81ccaf80e657a07327d03991e81cc7fc8e63fc4731fd2398fb91cc7d88e63ea4,0x740ef03a07701d03b48e81ce0740e603a07291d03780e817e0740be03a05e81d02dc0e816c0740b503a05781d02b80e815a4740a703a05301d02948e80fe07407e03a03e81d01dc0e80ec07407503a03781d01b80e80da47406603a03291d00fc0e807c0,0x7417d03a0bb81d05d80e82ea07416f03a0b701d05b48e82ce07416603a0b291d057c0e82bc07415603a09f81d04f80e827a07413703a09b01d04d40e825e07412e03a09691d049c0e824c07412523a08f01d03fc0e81fc0740fd03a07b81d03d80e81ea0,0x741fe23a0fe91d07dc8e83ec4741f523a0f791d07b88e83da4741e73ba0f31dd07948e83be4741de23a0eb11d07388e837e0741be03a0de81d06dc0e836c4741b523a0d781d06b88e835a4741a703a0d31dd06948e833e07419e23a0cb11d05fc0e82fc0],
#[0x7503603a81a81d40bc0ea05c07502d23a81301d0ffd0e87fcc743f5c3a1df81d0ef80e876b87437f03a1bf01d0dd40e867e07433e03a19b01d0cd40e85fe0742fe03a17b01d0bd40e857e0742be03a15a81d09fc0e84fc07427503a11f01d08d40e83fe4,0x750de03a86b01d43380ea17e0750be03a85e81d42dc0ea16c0750b503a85781d42b80ea15a4750a703a85301d42780ea12c07507f03a83f01d41f40ea0ee07507603a83a81d41bc0ea0dc07506d23a83381d41980ea0bc07503f03a81f01d40f40ea06e0,0x7515703a8ab01d45380ea28c07513f03a89f01d44f40ea26e07513603a89a81d44bc0ea25c07512d23a89381d44980ea23e07511e03a88b01d44380ea20c0750ff03a87f01d43f40ea1ee0750f603a87a81d43bc0ea1dc0750ed23a87381d43980ea1be0,0x751ce23a8e311d46fc0ea37c0751bd03a8db81d46d88ea36a4751af03a8d711d46b48ea34e0751a623a8cf81d46788ea32e07519623a8c711d46188ea2fe07517e03a8be81d45dc0ea2ec07517503a8b781d45b80ea2da47516703a8b301d457c0ea2bc0,0x7537f03a9bb81d4dd80ea67e07533703a99b01d4bfc0ea5ee0752f603a95f81d4adc0ea56c07527f03a93b01d48fc0ea46c0751ff23a8ff11d47f48ea3ee4751f623a8fa91d47bc8ea3dc4751ed23a8f391d47988ea3be4751de23a8eb91d47588ea39e4,0x760863bb03f81d81f80ec0ee07607623b03781d81b8eec0ce0760663bb02f81d8178eec0ac77604e3bb0231dd80fc0ec07c07603703b01b11d80bc0ec05c77602703b0131dd8078eec02c77600e3bb0031dd4ffd8ea7ef0753f6c3a9df81d4edc0ea76d8,0x7610f03b0871dd841c0ec20c7760ff03b07f01d83dc0ec1ec4760ef03b0771dd839c0ec1cc7760df03b06f1dd835c0ec1ac7760cf03b0671dd8318eec17e0760be03b05b81d82d88ec15e0760ae3bb05381d8298eec13e07609e3bb04b81d8258eec11c7,0x7618f03b0c71dd861c0ec30c77617f03b0bf01d85dc0ec2ec47616f03b0b71dd859c0ec2cc77615f03b0af1dd855c0ec2ac77614f03b0a71dd851c0ec28c77613f03b09f01d84dc0ec26c47612f03b0971dd849c0ec24c77611f03b08f1dd845c0ec22c7,0x762f703b15b81d89dc0ec46e0761ff23b0ff11d87dc8ec3ec4761ef23b0f711d879c8ec3cc7761df23b0ef1dd875c8ec3ac7761cf23b0e71dd871c8ec38c7761bf03b0df01d86dc0ec36c4761af03b0d711d869c0ec34c77619f03b0cf1dd865c0ec32c7,0x7707f23b83b91dc1bceee0dc3770673bb8330ddc17ceee0bc3770573bb82b0ddc13ceee09c3770473bb8230ddc0fc8ee06e47702f3bb8170ddc09ceee04c37701f3bb80f0ddc05ceee02c37700f3bb8070ddc01ceee00c3763f7e3b1db81d8ddc0ec66e0,0x7710f3bb8870ddc41ceee20c3770ff23b87b91dc3bceee1dc3770e73bb8730ddc37ceee1bc3770d73bb86b0ddc33ceee19c3770c73bb8630ddc2fc8ee16e4770af3bb8570ddc29ceee14c37709f3bb84f0ddc25ceee12c37708f3bb8470ddc21ceee10c3,0x7719f3bb8cf0ddc65ceee32c37718f3bb8c70ddc61ceee30c37717f23b8bb91dc5bceee2dc3771673bb8b30ddc57ceee2bc3771573bb8ab0ddc53ceee29c3771473bb8a30ddc4fc8ee26e47712f3bb8970ddc49ceee24c37711f3bb88f0ddc45ceee22c3,0x7803f03c01f01e00dc0f006c4773e6dbb9d30ddcd986ee64c3772e61bb9530ddc9986ee44c3771ff23b8fb91dc7bc8ee3dc7771e73bb8f31ddc77ceee3bc7771d73bb8eb1ddc73ceee39c7771c73bb8e31ddc6fc8ee36e4771af23b8d70ddc69ceee34c3,0x781fe23c0fb91e07d88f03de7781ee3bc0df81e06f80f036e0781b623c0d781e06b8ef02fe07817e03c0bb81e05d88f02dc77813f03c09f01e04dc0f026c4780ff03c07f01e03dc0f01ec4780bf03c05f01e02dc0f016c47807f03c03f01e01dc0f00ec4,0x791b703c8db11e46bc0f235c77917f03c8bf01e45dc0f22ec47916f03c8b71de44fc0f227c07913703c89b11e44b8ef21fe0790fe03c87b81e43d88f217e0790be03c85b81e42d88f20fe07907e03c83b81e41d88f207e07903e03c81b81e40d88f03fe4,0x7a16e3bd09f81e84f80f426e07a13623d09781e84b8ef41fe07a0fe03d07b81e83d88f41dc77a0bf03d05f01e82dc0f416c47a07f03d03f01e81dc0f40ec47a03f03d01f01e80dc0f406c4791ff23c8ff11e47dc8f23ec4791ef3bc8f71de46fc0f237c0,0x7b0ee3bd85f81ec2f80f616e07b0b623d8571dec1fc0f60fc07b07703d83b11ec0fc0f607c07b03703d81b11e87fc8f43fc47a1f723d0fb11e87bcef43dc77a1e63bd0df81e86f80f436e07a1b623d0d781e86b8ef42fe07a17e03d0bb81e85d88f42de0,0x7b1fe23d8fb91ec7d88f63de77b1ee3bd8f39dec798ef637e07b1be03d8db81ec6d88f635e07b1ae3bd8d31dec5fc0f62fc07b17703d8bb11ec5bc0f62dc77b1663bd89f81ec4f80f626e07b13623d89781ec4b8ef61fe07b0fe03d87b81ec3d88f61de0,0x7c16703e0b311f04fc0f827c07c13703e09b11f04bc0f825c77c12623e07f81f03f80f81ee07c0f623e07781f03b8ef81cc47c0bf03e05f01f02dc0f816c47c0af03e0571df01fc0f80fc07c07703e03b11f01b8ef807e07c03e03e01b81f00d88f63fe4,0x7d07e03e83b81f41d88fa0de07d06e23e81f81f40f80fa06e07d03623e81711f07fc8f83fc47c1f723e0fb11f07bcef83dc77c1e73be0f311f06fc0f837c07c1b703e0db11f06bc0f835c77c1a703e0d311f05fc0f82fc07c17703e0bb11f05bc0f82dc7,0x7d1ae23e8d381f467c0fa2fe07d17e03e8bb81f45d88fa2de07d16e23e8b381f457c0fa27e07d13e03e89b81f44d88fa25e07d12e23e89381f43fc0fa1fc07d0f703e87b11f43bc0fa1dc47d0e703e85f81f42f80fa16e07d0b623e85781f42b88fa0fe0,0x7e07703f03b11f81bc0fc0ce07e03f03f01f01f80dc0fc06c47e02f03e9ff71f4ef80fa6fe07d37e03e99f01f4bf80fa57c07d27e03e91f01f47fc8fa3fc47d1f723e8fb11f47bcefa3dc47d1e723e8ef91f475c8fa37e07d1be03e8db81f46d88fa35e0,0x7e16f03f0b381f857c0fc2ae07e14f03f0a381f84fc0fc27c07e13703f09b11f84bc0fc24e07e11f03f08b81f843c0fc1fe07e0fe03f07b81f83d88fc1de07e0e703f06f81f835c0fc17e07e0be03f05b81f82d88fc15e07e0a703f04f81f81fc0fc0fc0,0x7e3ffe3f1df81f8dfc0fc67e07e2ff03f15f81f89fc0fc47e07e1ff23f0ff11f87dc8fc3ec47e1ef23f0f391f877c8fc3ae47e1cf23f0e391f86fc0fc37c07e1b703f0db11f86bc0fc34e07e19f03f0cb81f863c0fc30e07e17f03f0bf01f85dc0fc2ec4,0x7f0ff23f87b9dfc3bcefe1ce77f0df3bf86b9dfc33cefe18e77f0bf23f85b9dfc2bcefe14e77f09f3bf84b9dfc23cefe10e77f07f23f83b9dfc1bcefe0ce77f05f3bf82b9dfc13cefe08e77f03f23f81b9dfc0bcefe04e77f01f3bf80b9dfc03cefe00e7,0x7f1ff23f8fb91fc7bcefe3ce77f1df3bf8eb9dfc73cefe38e77f1bf23f8db9dfc6bcefe34e77f19f3bf8cb9dfc63cefe30e77f17f23f8bb9dfc5bcefe2ce77f15f3bf8ab9dfc53cefe28e77f13f23f89b9dfc4bcefe24e77f11f3bf88b9dfc43cefe20e7,0x821f73c10df92086dcf042fe4821773c109f92084dcf041fe4820bf24103f92080fc9023fe4811f73c08df92046dcf022fe4811773c089f92043fc90217e48107f24081f92007fc9003ee7801bf2400db9e005fc90027e4800ff24005f92001fc90007e4,0x841ff2420fb9e107bcf0837e4841b73c20d79e105fc9082ee78416f3c209f92104dcf081fe4840f73c205f92102dcf080fe48403f2418ff920c7dcf063de7831bf2418db9e0c5fc9062ee78313f24189b9e0c3fc9061ee7830bf24183f920c0fc9043fe4,0x8617f2430bb92184fc90c26e4860ff24307b92182fc90c16e48607f24303b92180fc90c06e4851ff2428fb9e147bc90a37e4851b73c28d792145fc90a2ee78516f24289f92144dcf0a25e4850ff24287b9e143bc90a17e4850b73c283f92141dcf0a07e4,0x88013044009122004491002078800f044007022003411001808800b0440050220024910010788007044003022001411000808800304400102200041100007871ff2438df921c5fc90e27e4870ff24385f921c1fc90e07e4861ff2430fb92186fc90c36e4,0x8803324401912200c491006078802f04401702200b491005848802b24401512200a49100507880270440130220094110048488023244011122008491004078801f04400f022007411003808801b24400d122006491003078801704400b02200541100280,0x88087044043022021411010808808304402f82201781100ae08805604402a822013c11009c08804d044026022011c11008c088045044022022010c11008408803f24401f12200f491007848803b24401d12200e491007078803704401b12200d49100684],
#[0x8821404410982208489104227882103c4107822083811041a08820c04410582208281104127882083c4103822081811040a08820404410182208081104027882001c40c3822051c11028c088107044083022041411018e0880c6044062822031011011e0,0x8823424411992208c89104627882303c411782208b811045a48822c24411592208a89104527882283c4113822089811044a08822424411192208889104427882203c410f822087811043a08821c04410d92208689104327882183c410b822085811042a0,0x8840704420302210141108080884030442011e210047108003882783c41381e209a0f104c07882583c412b8220940f1049e08824e0441241e2091c11048c08824504411f92208f891047a48823c24411d92208e89104727882383c411b82208d891046a4,0x8842704421302210941108484884232442111e21084f1084078841f04420f022107411083808841b24420d1e21064f1083078841704420b02210541108280884130442091e21044f1082078840f044207022103411081808840b0442051e210247108103,0x884593c422c1e21144f108a07884491c42240e2111c11088238843f24421f12210f491087848843b24421d1e210e4f1087078843704421b12210d49108684884332442191e210c4f1086078842f04421702210b491085848842b2442151e210a4f108507,0x886101c43078221838110c1a08860c0443059e21828710c123886081c43038221818110c0a0886040443019e21808710c023886001c425c1e212c0f109507884a03c424c1e21240f109107884793c423c1e211c4f108e07884693c42341e21184f108c07,0x886303c431782218b8110c5a48862c2443159e218a8f10c527886283c43138221898110c4a0886242443119e21888f10c427886203c430f8221878110c3a08861c04430d9e21868f10c327886183c430b8221858110c2a0886140443099e21848710c223,0x8866a3c43349e219a0f10cc47886613c43301e21968f10cb27886583c43290e21944710ca038864a1c43248e21920710c843886411c431f92218f8910c7a48863c24431d9e218e8f10c727886383c431b82218d8910c6a4886342443199e218c8f10c627,0x8880b1c44050e2202471101038880704440302220141110087888031c44010e220047110003886f83c43781e21ba0f10dc07886d83c43681e21b20f10d707886b03c43541e21a80f10d307886901c43440e219e8f10cf27886783c43391e219c4f10ce07,0x8882b3c44151e220a4f1105078882704441302220941110487888233c44111e22084f1104078881f04440f022207411103878881b1c440d0e2206471103038881704440b02220541110287888131c44090e2204471102038880f04440702220341110187,0x8885a1c442c8e221607110a63888521c44288e221407110943888491c44240e2210871108238883f24441f12220f491107878883b3c441d1e220e4f1107078883704441b12220d49110687888333c44191e220c4f1106078882f04441702220b49110587,0x889303c44941e22480f112307889103c44841e223e0f111e07888e83c44701e223607111a03888c81c445c1e222c0f111507888a03c444c0e2224071111038887a3c443c9e221e0f110e47888713c44381e221a8f110d27888683c44311e22184f110c07,0x88a1e04450e9e22870711436388a1a1c450c8e2286071142e088a1604450a9e22850711426388a121c45088e2284071141e088a0e0445069e22830711416388a0a1c45048e2282071140e088a060445029e22810711406388a021c45008e228007112707,0x88a3e24451e9e228f0f11476788a3a3c451c9e228e0f1146e088a3624451a9e228d0f11466788a323c45189e228c0f1145e088a2e0445169e228b0f11456788a2a3c45149e228a0f1144e088a260445129e22890711446388a221c45108e2288071143e0,0x88a7b3c453d1e229e4f114f0788a733c45391e229c4f114e0788a6b3c45351e229a4f114d0788a631c45310e229847114c0388a5b1c452d0e229647114b0388a531c45290e229447114a0388a4b1c45250e22924711490388a431c45210e2290471147e4,0x88b603c45ac1e22d40f11690788b383c45981e22ca0f11640388b181c45880e22c207115f0788af03c45741e22b807115b0388ad01c45640e22ae4f11570788ab13c45581e22aa4f11550788aa11c45500e22a64711530388a911c45480e22a247115103,0x88c1c1c460d8e23068711832388c181c460b8223058f1182a388c141c46098e23048711822388c101c46078223038f1181a388c0c1c46058e23028711812388c081c46038223018f1180a388c041c46018e23008711802388c001c45bc1e22dc0f116d07,0x88c3c3c461d9e230e8f11872788c383c461b82230d8f1186a788c343c46199e230c8f11862788c303c461782230b8f1185a388c2c1c46158e230a8711852388c281c46138223098f1184a388c241c46118e23088711842388c201c460f8223078f1183a3,0x88c703c46360e231ac7118d4388c691c46340e231907118c6388c621c46308e231807118b8388c5b1c462d0e231647118b0388c541c46298e231487118a2388c501c46260e2312c711894388c491c46240e2310c711884388c411c461f92230f8f1187a7,0x88d101c46840e233e0f119e0788ce81c46700e233607119a0388cc81c465c9e232e0f11962788cb03c46548e232a0711942388ca01c464c8e23260711922388c901c46448e232207118f8788c7b3c463d1e231e4f118f0788c743c46399e231c8f118e27,0x88e0c1c47058e23828711c12388e081c47039e23818711c0a388e041c47018e23808711c02388e001c46dc1e236c0f11b50788da03c46cc1e23640f11b10788d783c46b81e235a0711ac0388d581c46a80e23520711a70788d303c46940e23480711a303,0x88e2c1c47158e238a8711c52388e281c47139e23898711c4a388e241c47118e23888711c42388e201c470f9e23878711c3a388e1c1c470d8e23868711c32388e181c470b9e23858711c2a388e141c47098e23848711c22388e101c47079e23838711c1a3,0x88e531c47290e23944711ca0388e4c1c47258e23928711c92388e481c47220e2390c711c84388e411c471f9e238f8f11c7a788e3c3c471d9e238e8f11c72788e383c471b9e238d8711c6a388e341c47198e238c8711c62388e301c47179e238b8711c5a3,0x88e7d3c473e1e239ecf11cf4788e793c473c1e239d4711ce8388e731c47390e239c4711ce0388e6d1c47360e239ac711cd4388e691c47340e23994711cc8388e631c47310e23984711cc0388e5d1c472e0e2396c711cb4388e591c472c0e23954711ca83,0x88ee91c47740e23b84711dc0388ed91c476c0e23b44711da0388ec91c47640e23ae8f11d72788eb83c47590e23ac4711d60388eaa1c47548e23aa0711d44388ea11c47500e23a68711d32388e981c47490e23a44711d20388e8a1c47448e23a20711d043,0x88ff83c47f81e23fa0f11fc0788fd83c47e81e23f20f11f70788fb01c47d40e23e80711f30388f901c47c40e23de0f11ee0388f681c47b00e23d60711ea0388f481c479c1e23cc0711e50388f201c478c0e23c40711e10388ef93c477c1e23bc4711de03,0x892103c49050224824f1241078903d24481e12240ec91207448903924481c1e240d091206648903224481892240c0f1205848902b24481512240a4912050789023244811122408491204078901a24480c9224060f120244890112448081e240251120107,0x892503c491f12248f491247848923b24491d12248e4f1247078923524491a12248cc9124644892313c49181e248b491245848922b24491512248a4f1245078922424491192248889124427892203c490d92248689124327892183c490982248489124227,0x8942e044a1692250b091285648942a3c4a149e250a0f1284a089424244a119225088f128427894203c4a0e022506c9128347894193c4a0c1e250501128260894123c4a089e25040f1281608940a3c4a048e250207124f07892703c49341e24980f124b07,0x894a83c4a501e25260f129207894793c4a3c1e251c4f128e07894693c4a341e25184f128c07894593c4a2c1e25144f128a07894491c4a1f92250f891287a48943c244a1d92250e8f128727894383c4a1b12250d4912868489433244a191e250c4f128607,0x8962d244b1612258acf12c547896293c4b141e25898112c4a089624244b119e25888f12c427896203c4b0e8225870112c3678961a3c4b0c9e25860f12c2a089614044b099e25848712c223896101c4b06022582cf12c143896091c4b040e252e0f129607,0x896703c4b351e259a4f12cd07896623c4b309e25980f12cb47896593c4b2c1e25948712ca23896501c4b248e258fc912c7c48963d244b1e12258ecf12c747896393c4b1c1e258dc112c6c489635244b1a12258ccf12c647896313c4b181e258bc112c5c0],
#[0x898191c4c0c0e2605811302a0898143c4c098e260487130223898101c4c068226030f1301638980a1c4c048e26020712df07896f03c4b741e25b80f12db07896d03c4b5c1e25ac0f12d507896a03c4b4c1e25a40712cf47896793c4b3c1e259c8f12ce27,0x8983a3c4c1c9e260e0f1306e089836244c1a92260d0f130667898323c4c189e260c0f1305e08982e044c1692260b0f1305678982a3c4c149e260a0f1304e089826044c128226090f130467898223c4c109e26080f1303c08981d044c0e1e2606c7130343,0x898b83c4c581e262a0f131407898981c4c480e261e8f130f27898783c4c391e261c4f130e078986b3c4c351e261a4f130d07898623c4c309e26180f130b43898591c4c2c0e261487130a23898501c4c250e2612471307e48983e244c1e92260f0f130767,0x89a1c1c4d0d8e26868713432389a181c4d0b822685811342a789a141c4d098e26848713422389a101c4d070226834f13418389a0b1c4d050e268247134103899383c4c981e264a0f132407899183c4c881e263e0f131e07898e83c4c701e263607131a03,0x89a3c3c4d1d9e268e8f13472789a383c4d1b82268d891346a789a343c4d199e268c8f13462789a303c4d1782268b811345a789a2c3c4d159e268a8f13452789a283c4d13822689811344a789a241c4d118e26888713442389a201c4d0f822687811343a7,0x89a981c4d488e26a407134f6789a7a3c4d3c9e269e0f134e6789a723c4d389e269c0f134d6789a6a3c4d349e269a0f134c6389a621c4d308e269807134b6389a5a1c4d2c8e269607134a6389a521c4d288e26940713494389a491c4d1f92268f891347a7,0x89c0c1c4e058e27028713812389c081c4dbc1e26dc0f136d0789b603c4dac1e26d40f13670789b303c4d941e26c80713630389b101c4d7c1e26bc0f135d0789ae01c4d6c0e26b40713572789ab83c4d589e26ac0f13552789aa83c4d508e26a807135323,0x89c2c1c4e158e270a8713852389c281c4e138227098f1384a389c241c4e118e27088713842389c201c4e0f8227078f1383a389c1c1c4e0d8e27068713832389c181c4e0b8227058f1382a389c141c4e098e27048713822389c101c4e078227038f1381a3,0x89c611c4e300e2716c7138b4389c591c4e2c0e2714c7138a4389c511c4e280e2712c713894389c491c4e1f92270f8f1387a789c3c3c4e1d9e270e8f13872789c383c4e1b82270d8f1386a789c343c4e199e270c8f13862789c303c4e1782270b8f1385a3,0x89cd81c4e680e272e4f13970789cb13c4e581e272a4713950389ca11c4e500e27264713930389c911c4e480e271f0f138f6789c7a3c4e3c9e271e0f138e8789c733c4e391e271c4f138e0789c6c1c4e358e271a87138d2389c681c4e320e2718c7138c43,0x89e111c4f080e2783cf13c1c389e0d1c4f060e2782c713c14389e091c4f040e276e0f13b60789da83c4ed01e27660f13b20789d783c4eb81e275a0713ac0389d581c4ea80e274e0f13a60789d281c4e900e27460713a20389cf83c4e781e273a07139c03,0x89e311c4f180e278bcf13c5c389e2d1c4f160e278ac713c54389e291c4f140e2789cf13c4c389e251c4f120e2788c713c44389e211c4f100e2787cf13c3c389e1d1c4f0e0e2786c713c34389e191c4f0c0e2785cf13c2c389e151c4f0a0e2784c713c243,0x89e641c4f318e27988713cc2389e601c4f2e0e2796c713cb4389e591c4f2c0e27950713ca6389e521c4f288e27940713c96389e4a1c4f248e278fcf13c7c789e3d3c4f1e1e278ecf13c74789e393c4f1c1e278dcf13c6c389e351c4f1a0e278cc713c643,0x89eb21c4f588e27ac0713d54389ea91c4f540e27a88713d42389ea01c4f4d0e27a64713d30389e921c4f488e27a40713d14389e7d3c4f3e1e279ecf13cf4789e793c4f3c1e279d0713ce6389e721c4f388e279c0713cd8389e6b1c4f350e279a4713cd03,0x89fb01c4fd40e27e80713f30389f901c4fbc1e27dc0713ed0389f601c4fac0e27d40713e70789f301c4f940e27c80713e30389f101c4f7c9e27be0f13de2389ef01c4f748e27ba0713dc2389ee01c4f6c8e27b60713da2389ed01c4f5d1e27ae4f13d707,0x8a2222451109e28880f1443448a2193c510c1e2884911442278a2103c501d92280e891407248a0383c501912280c491406078a02a24501492280a0f1404248a0203c500c9228060f1402288a0103c4ffc1e27fc0f13fd0789fe03c4fec1e27f40f13f707,0x8a4293c52141e2908c91484478a4213c52101e2906c91483478a4193c520c1e2904c11482478a4113c52081e289e0f144e078a2683c51301e28960f1447848a23b24511d12288e4f1447078a23324511912288c4f1446078a22b24511512288a4f144507,0x8a6111c53080e292e0f1496078a4a83c52501e29260f148f278a4783c52389e291c0f148d278a4683c52309e29180f148b278a4583c5228ae290f491487848a43b24521d1e290e4f1487078a43424521992290c8f1486278a4303c521612290ac9148547,0x8a63e24531e92298f0914c7678a63a3c531c9e298e0f14c6a48a6342453199e298c8f14c6278a6303c531692298b0914c5678a62a3c53149e298a0f14c4848a6233c53111e29884f14c4078a61c04530d9e29868f14c3278a6183c530a022984cf14c243,0x8a81504540a1e2a04c71502438a8111c54080e29be0f14de078a6e83c53701e29b60f14d7078a6b03c53541e29a80f14d3078a67a3c533c9e299e0f14ce478a6713c53381e299a8f14cd278a6683c53311e29984f14cc078a65a3c532c9e29960f14ca23,0x8a83d24541e1e2a0ecf1507478a8393c541c1e2a0d891506a48a8343c54199e2a0c8f1506278a8303c5417022a0b491505878a82b3c54151e2a0a4f1505078a8250454121e2a08cf1504478a8213c54101e2a07411503878a81b1c540d0e2a0647150303,0x8a9283c54901e2a460f151f078a8f03c54741e2a380f151b038a8b83c54581e2a2a0f1514078a8981c543d1e2a1e4f150f078a8723c54389e2a1c0f150d478a8693c54341e2a188f150c278a8603c542d0e2a1647150b038a8521c54288e2a0fc91507c4,0x8aa303c5517822a8b811545a78aa2c3c55159e2a8a8f1545278aa283c5513022a894f1544838aa231c55110e2a88471544038aa1e04550e9e2a87071543638aa1a1c550c8e2a86071542c08aa153c550a0e2a84c71542438aa111c55080e2a4e0f152607,0x8aa723c55389e2a9c0f154d678aa6a3c55349e2a9a0f154c638aa621c55308e2a9807154b638aa5a1c552c8e2a9607154a438aa511c551f922a8f891547a78aa3c3c551d9e2a8e8f1547278aa383c551b822a8d891546a78aa343c55199e2a8c8f154627,0x8ac111c56080e2ade0f156e078ab683c55b01e2ad60f1567078ab303c55941e2ac8071563038aaf83c55781e2aba0f155c038aad81c555c9e2aae0f1556278aab03c55549e2aaa0f1554238aaa01c554c8e2aa607154f678aa7a3c553c9e2a9e0f154e67,0x8ac313c56181e2b0bc11585c78ac2d1c56160e2b0ac71585438ac291c56140e2b09c11584c78ac251c56120e2b08c71584438ac211c56100e2b07c11583c78ac1d1c560e0e2b06c71583438ac191c560c0e2b05c11582c78ac151c560a0e2b04c7158243,0x8ac723c56389e2b1c0f158d638ac6a1c56348e2b1a07158c638ac621c56308e2b1807158b638ac5a1c562c8e2b1607158a638ac521c56288e2b0fc91587c78ac3d3c561e1e2b0ecf1587478ac393c561c1e2b0dc11586c78ac353c561a1e2b0ccf158647,0x8ad983c56bc1e2b5c0f15ad038ad601c56ac0e2b4e0f15a6078ad281c56900e2b4607159f078acf03c56740e2b3807159b038acb93c565c1e2b2c4f1596078aca91c56540e2b28471594038ac991c564c0e2b1f0f158f678ac7a3c563c9e2b1e0f158e67,0x8ae2b1c57150e2b8a4715c5038ae273c57130e2b894715c4838ae231c57110e2b884715c4038ae1f3c570f0e2b874715c3838ae1b1c570d0e2b864715c3038ae173c570b0e2b854715c2838ae131c57090e2b844715c2038adb83c56d81e2b6a0f15b407,0x8ae681c57318e2b988715cc238ae601c572d8e2b968715cb238ae581c57298e2b948715ca238ae3f3c571f1e2b8f4f15c7878ae3b3c571d1e2b8e4f15c7078ae373c571b0e2b8d4715c6838ae331c57190e2b8c4715c6038ae2f3c57170e2b8b4715c583,0x8aed91c576c0e2bae8f15d7278aeb83c57590e2bac4715d6038aeaa1c57548e2baa0715d4438aea11c57500e2ba68715d3238ae981c57490e2b9f0f15cf678ae7a3c573c9e2b9e0f15ce838ae731c57390e2b9c4715ce038ae6c1c57358e2b9a8715cd23,0x8b0212458101e2c06511603078aff83c57f81e2bfa0f15fc078afd83c57dc1e2bec0715f5038afa01c57cc0e2bde0f15ee038af681c57b00e2bd60715e7078af301c57940e2bc80715e3038aef93c577c1e2bbc4715de038aee91c57740e2bb84715dc03],
#[0x8b4203c5a0da22d068f1683278b4183c593c1e2c9c0f164d078b2603c591d922c8e891647278b2383c5919122c8c4f1646078b22a2459149e2c8a0f1644448b2213c59101e2c86911643278b2183c581d122c0e491607078b0312458181e2c0a49160507,0x8b61a3c5b0c9e2d860f1697078b4b03c5a541e2d280f168f278b4783c5a389e2d1c0f168d278b4683c5a309e2d180f168b2b8b43c245a1d922d0e8f1687278b4383c5a19922d0c8f1686278b4303c5a15922d0a8f1685278b4283c5a11922d088f168427,0x8b6713c5b381e2d9a8f16cd278b6683c5b311e2d984f16cc078b6593c5b1e922d8f0916c7678b63a3c5b1c9e2d8e0f16c6848b6333c5b191e2d8c4f16c6078b62c245b159e2d8a8f16c5278b6283c5b12122d88cf16c4478b6213c5b101e2d870116c367,0x8b8313c5c181e2e0b491705878b82b3c5c151e2e0a4f1705078b825045c121e2e08cf1704478b8213c5c101e2e07411703878b81b1c5c0d0e2e06471703038b6f83c5b781e2dba0f16dc078b6b83c5b581e2daa0f16d4078b67a3c5b3c9e2d9e0f16ce47,0x8b8f03c5c741e2e380f1717078b8b03c5c541e2e280f170f478b8793c5c3c1e2e1c8f170e278b8703c5c351e2e1a4f170d078b8623c5c309e2e180f170b438b8591c5c1f122e0f491707878b83b3c5c1d1e2e0e4f1707078b835245c1a1e2e0ccf170647,0x8ba353c5d1a1e2e8ccf1746478ba313c5d181e2e8b811745a78ba2c3c5d159e2e8a8f1745278ba283c5d13022e894f1744838ba231c5d110e2e88471744038ba1e045d0e9e2e87071743638ba1a1c5d0c8e2e86071727078b9303c5c941e2e480f171f07,0x8bab13c5d581e2eaa4f1755078baa11c5d500e2e9ecf174f478ba793c5d3c1e2e9ccf174e478ba713c5d381e2e9acf174d478ba693c5d341e2e9887174c238ba601c5d2d0e2e96471747e48ba3e245d1e9e2e8f0f1747678ba3a3c5d1c9e2e8e0f1746c4,0x8bc291c5e140e2f09c11784c78bc251c5e120e2f08c71784438bc211c5e100e2f07c11783c78bc1d1c5e0e0e2f06c71783438bc191c5e0c0e2ede0f176e078bb683c5db01e2ece0f1766078bb283c5d900e2ebe0f175e078bae83c5d700e2eae4f175707,0x8bc6a1c5e348e2f1a07178c638bc621c5e308e2f1807178b638bc5a1c5e2c8e2f0fc91787c78bc3d3c5e1e1e2f0ecf1787478bc393c5e1c1e2f0dc11786c78bc353c5e1a1e2f0ccf1786478bc313c5e181e2f0bc11785c78bc2d1c5e160e2f0ac7178543,0x8bdb03c5ed41e2f680f17af078bd703c5eb40e2f580717a7078bd303c5e940e2f4807179f078bcf03c5e740e2f38071797278bcb83c5e589e2f2c0f1795238bca81c5e508e2f2807178f678bc7a3c5e3c9e2f1e0f178e678bc723c5e389e2f1c0f178d63,0x8be361c5f1a8e2f8d0717c6638be321c5f188e2f8c0717c5e78be2e1c5f168e2f8b0717c5638be2a1c5f148e2f8a0717c4e78be261c5f128e2f890717c4638be221c5f108e2f880717c3e78be1e1c5f0e8e2f870717c3638be1a1c5f0c8e2f860717b707,0x8bea11c5f500e2fa68717cf878be7b3c5f3d1e2f9e4f17cf078be731c5f390e2f9c4717ce038be6b1c5f350e2f9a4717cd038be631c5f310e2f984717cc038be5b1c5f2d0e2f964717c7e78be3e3c5f1e9e2f8f0f17c7678be3a3c5f1c9e2f8e0f17c6e7,0x8bfe83c5ff01e2fee0f17f6038bfa81c5fd00e2fde0f17ee038bf681c5fb00e2fce0f17e6038bf281c5f900e2fbe4f17df078bef11c5f780e2fba4717dd038bee11c5f700e2fae8f17d7278beb83c5f590e2fac4717d6038beaa1c5f548e2faa0717d443,0x8c42a3c62149e310a0f1884688c4223c62109e31080f184f078c2703c61341e308e891847278c2383c611912308c4f1846078c22a2461149e308a0f1844488c2213c61101e300e491807078c0312460181e300a491805078c0214460101e2ffe0f17fe07,0x8c6323c63189e318c0f18c5848c62b3c63151e318a4f18c5078c6244463119e31888f18c4278c6203c625c1e312c0f1895078c4793c623c1e311c4f188e078c4693c62341e3118571887648c43a3c621c9e310e0f1886648c4323c62189e310c0f188564,0x8c82b3c64151e320a4f1905078c8250464121e3208cf1904478c8213c64101e31be0f18de078c6e83c635c1e31ac0f18d5078c67a3c633c9e319e0f18ce478c6713c63381e319a4f18cd078c6613c631e12318ecf18c7478c6393c631c1e318d0918c667,0x8c9283c647c1e323c0f191d078c8b83c64581e322a0f190f478c8793c643c1e321c8f190e278c8703c64351e321a4f190d078c8625c64309e320f491907878c83b3c641d1e320e4f1907078c83524641a1e320ccf1906478c8313c64181e320b49190587,0x8ca621c65308e328f891947a78ca3c3c651d9e328e8f1947278ca383c651b12328d4f1946878ca333c65191e328c4f1946078ca2e0465169e328b0f1945678ca2a3c65149e328a0f1944c08ca253c65120e3288c71944438ca211c65100e324e0f192607,0x8cc263c66128e3309071984638cc221c66108e330807196f078cb703c65b41e32ce0f1966078cb283c657c1e32bc0f195d078cab93c655c1e32ac4f1956078caa93c65541e329ecf194f478ca793c653c1e329c8f194e278ca703c65351e329a4f194d07,0x8cc6b1c66350e331a47198d038cc631c66310e3318471987e48cc3e3c661e9e330f0f1987678cc3a3c661c9e330e0f1986e08cc363c661a9e330d0f1986678cc323c66189e330c0f1985e08cc2e3c66168e330b071985638cc2a1c66148e330a071984e0,0x8ce251c67120e3388c719c4438ce211c67100e336e0f19b6078cda83c66bc1e335c0f19ad038cd383c66981e334a07199f078ccf03c66740e332e4f1997078ccb13c66581e332a471995038cc7b3c663d1e331e4f198f078cc733c66391e331c4f198e07,0x8ce6a1c67348e339a0719cc638ce621c67308e338fcf19c7c78ce3d3c671e1e338ecf19c7478ce393c671c1e338dcf19c6c38ce351c671a0e338cc719c6438ce311c67180e338bcf19c5c38ce2d1c67160e338ac719c5438ce291c67140e3389cf19c4c3,0x8cfa81c67bc1e33dc0719ed038cf383c67980e33ca0719df278cef83c67788e33bc0719dd238cee81c675d1e33ae4f19d7078ceb21c67588e33ac0719d5438cea91c67540e33a88719cf678ce7a3c673c9e339e0f19ce638ce721c67388e339c0719cd63,0x8d4393c6a1c1e350cc91a86478d4313c6a181e350ad11a85478d4293c6a141e349e0f1a4e078d23a24691c9e348e0f1a46448d2313c69181e348a911a45278d2283c681c92340e0f1a06248d0303c6814a2340a0f19ff078cff03c67f41e33ee0f19f603,0x8d6b83c6b581e359e8f1acf278d6783c6b389e359c0f1acd278d63c246b1d9e358e8f1ac7278d6383c6b1a12358ccf1ac6478d6313c6b181e358b111ac5678d62a3c6b149e358a0f1a97078d4b03c6a3c9e351e0f1a8e278d4703c6a34ae350ec91a8747,0x8d8f83c6c781e362e0f1b16078d87a3c6c3c9e361e0f1b0e478d8713c6c381e361a971b0d278d83d246c1e1e360ecf1b07478d8393c6c1c1e360d491b06878d8333c6c191e360c4f1b06078d82d446c161e360acf1b05478d8293c6c141e35be0f1ade07,0x8dab03c6d3d1e369e4f1b4f078da723c6d389e369c0f1b4d478da693c6d1f12368f4f1b47878da3b3c6d1d1e368e4f1b47078da36246d1a9e368d0f1b46678da323c6d189e368c0f1b45c08da2d3c6d161e368acf1b45478da293c6d141e364e0f1b2607,0x8dc3e3c6e1e9e370f0f1b87678dc3a3c6e1c9e370e0f1b86e08dc363c6e1a9e370d0f1b86678dc323c6e189e370c0f1b85e08dc2e3c6e168e370b071b85638dc2a1c6e148e370a071b6f078db703c6d9c1e36cc0f1b5f078daf03c6d5c9e36ae0f1b5627,0x8de2f3c6f170e378b471bc5838de2b1c6f150e378a471bc5038ddb83c6ed81e375e0f1bae078dd383c6e981e373e0f1b9e078dcb93c6e5c1e372c4f1b96078dc7b3c6e3d1e371e4f1b8f078dc733c6e391e371c4f1b8e078dc6b1c6e350e371a471b87e4,0x8deb83c6f590e37ac471bd6038deaa1c6f3d9e379e8f1bcf278de783c6f398e379c871bce238de701c6f358e379a871bcd238de3f3c6f1f1e378f4f1bc7878de3b3c6f1d1e378e4f1bc7078de373c6f1b0e378d471bc6838de331c6f190e378c471bc603,0x8e43a3c721c9e390e0f1c86688e4323c72189e390c0f1c4f078e23a24711c9e388e0f1c46488e2313c71181e380e491c07078e0314470181e37fe0f1bfe078dfb83c6fd80e37de0f1bee038df383c6f980e37be4f1bdf078def11c6f780e37ae8f1bd727,0x8e83d24741e1e3a0ecf1d07478e8393c741c1e3a0d511d06878e8333c74191e3a0c4f1d06078e6f83c735c1e399e4f1ccf078e6713c731e12398ecf1cc7478e6393c731c1e398d111cc6678e6323c73189e398c0f1c97078e4793c723c1e391c571c8764],
#[0x8eb783c759c1e3abe0f1d57278eab83c753d1e3a9e4f1d4f078ea723c75389e3a8f891d47a78ea3c3c751d9e3a8e8f1d47278ea383c751b223a8d4f1d46878ea333c75191e3a8c4f1d46078e9383c747c1e3a2e0f1d0f478e8793c743c1e3a1c971d0e27,0x8ee321c77188e3b8c071db7078ed783c769c1e3b3e0f1d97278ecb83c763d9e3b1e8f1d8f278ec783c7639ae3b1c8f1d8e278ec3f24761f1e3b0f4f1d87878ec3b3c761d1e3b0e4f1d87078ec3704761b1e3b0d4f1d86878ec333c76191e3b0c4f1d8607,0x8f03944781c1e3bfe0f1df7078ef783c779c1e3bbe4f1ddf078eeba3c775c9e3bae0f1dd6438ee7b3c773d1e3b9e4f1dcf078ee731c77390e3b9c471dc7e78ee3e3c771e9e3b8f0f1dc7678ee3a3c771c9e3b8e0f1dc6e78ee361c771a8e3b8d071dc663,0x8fc383c7d3d1e3e9e4f1f47c88fa3d3c7d1e1e3e8ecf1f47478fa393c7d1c1e3e1e971f0f278f83d447c1e1e3e0ecf1f07478f8393c7c1c1e3d9e4f1ec7888f63b3c7b1d1e3d8e4f1ec7078f4795c7a1da23d0e8f1e87278f4383c791d223c8e4f1e4707,0x9000a048004824001c12000c090005048002024000c120004090001048000123fae971fcf678fe7a3c7f3c9e3f8fcf1fc7c78fe3d3c7f1e1e3f8ecf1fc7478fe393c7f1c1e3f1ed71f8f478fc793c7e1fa23f0f8f1f87a78fc3c3c7e1d9e3f0e8f1f8727,0x90045048022024010c1200840900412c802006400fc12006e09003604801782400b812005a090027048013024009412004809001f04800f024007412003809001b04800b824005812002a090014048009824004812001e09000e04800682400301200160,0x9008114804006401fc1200ee09007604803782401b81200da09006704803302401941200c809005f04802f02401741200b809005b04802b82401581200aa090054048029824014812009e09004e048026824013012009609004a048024924011c12008c0,0x900b604805782402b812015a0900a7048053024029412014809009f04804f024027412013809009b04804b824025812012a090094048049824024892011e09008e048046824023012011609008a2c8044864021c12010c090085048042024020c1201045,0x900e704807302403941201c80900df04806f02403741201b80900db24806b82403581201aa0900d4048069964034832019e0900ce04806682403301201965900ca148064864031c12018c0900c5048062024030cb201842900c114806006402fc12016e0,0x9011f04808f024047412023859011b0c808b824045812022a0901142c80898a4044832021e09010e0480868240430b2021629010a148084864041c12020c090105048082164040c52020429010114808006403fc1201ee0900f604807782403b81201da0,0x9015b0c80ab82405581202aa5901541480a98a4054832029e09014e0480a6964053052029629014a1480a4864051c12028c0901452c80a20a4050c5202842901411480a006404fc12026e09013604809782404b812025a09012704809302404941202484,0x901941480c98a4064832031e09018e2c80c68a4063052031629018a1480c4864061c12030c5901851480c20a4060c5203042901811480c006405fc1202ee0901760480b782405b81202da4901670480b30240594b202c819015f0480af0240574b202b82,0x901ce1480e68a407305203962901ca1480e4864071cb2038c2901c51480e20a4070c5203842901c11480e006406fc12036e0901b62480d782406b8b2035a1901a70480d3164069452034819019f0480cf164067452033829019b0c80cb8240658b2032a2,0x9020b048105024082492040e090206048102824081012040609020204810092407fc9203ee5901f60c80f796407b85203da1901e72c80f30a407945203c81901df2c80ef0a407745203b82901db0c80eb96407585203aa2901d41480e98a4074832039e5,0x9022f04811702408b412045809022b04811502408a412044e0902260481128240890120446090222048110824087c12043c09021d04810e024086c12043409021904810b824085812042a090214048109824084812042209020f04810702408341204180,0x9025704812b02409541204a8090253048129024093c12049c09024d048126024092c120494090247048123024091412048809024304812102408fc12047c09023d04811e02408ec12047409023904811b82408d812046a09023404811982408c81204620,0x9028604814282409fc1204fc09027d04813e02409ec1204f409027704813b02409d41204e809027304813902409bc1204dc09026d04813602409ac1204d409026704813302409941204c8090263048131024097c1204bc09025d04812e024096c1204b40,0x902c70481608640afc12057c0902bd04815e0240adc12056c0902b504815a0240abc12055c0902ad0481560240a9c12054c0902a50481520240a7c12053c09029d04814e0240a5c12052c09029504814a0240a4c12051e09028e0481468240a3012050e0,0x9032f0481938240c9812063e09031e04818b8240c403206121903080c81810640c043205fe0902fe04817e8240bdc1205ec0902f50481778240bb81205da0902e70481730240b941205be0902de04816e8240b5c1205ac0902d50481678240b381205901,0x903d10c81e80640f2c3207941903c90c81e40640f0c3207841903c10c81d00640e643207301903920c81c88640e403207141903890c81c40640e0c3207041903810c81b78240d603206a21903500c81a50640d243206901903420c81a08640cfc12066e0,0x9041f04820f024107412083809041b04820d024105c12082c09041504820a024104c12082449040f048207024103412081809040b048205124101c12080c090405048202024100c1208044903e80c81f08640f803207b41903d90c81ec0640f4c3207a41,0x9044d048226024112c12088e090446048222824111012088609043f04821f02410f412087809043b04821d02410dc12086c09043504821a02410cc12086409042f04821702410b412085809042b048215024109c12084c090425048212024108c1208440,0x905d00c82e48641660320b201905500c825f82412dc12095e0904a704824f824125c12091e09047f04823f02411f41208ee09047604823a82411bc1208dc09046d04823382411981208ca09045f04822f02411741208ae09045604822a824113c12089c0,0x9062f04831702418b4120c5809062b0483138241898120c4a090624048311824187c120c3c09061d04830e024186c920c2e09061604830a8241850120c2649060f0483070241834120c1809060b2483038241818120c0a0906040483019241780320bb01,0x9080f048407024203412101849080704840302420141210084907d80c833f82419dc120cde09066704832f824195c120c9e09064e048326824191c120c8c09064504832202418fc120c7c09063d04831e02418ec120c6e09063604831a82418d0120c660,0x90a07048503024281492109e09084e048423824211812108a09083f04841f02420f412107809083704841b02420d412106809082f04841702420b4121058090827048413024209412104849081f04840f024207412103849081704840b02420541210284,0x90c1f04860f124305c12182c490c0f048607124301c12180c490a4f048523824291812147e090a3e04851e82428dc12146c090a3504851782428b812145a490a27048513024289492143e090a1e04850e924285c12142c090a15248507824283812141a4,0x9121c04890d824485c12242c09121504890a024484c12242409120f048907024483412241809120b0489050244824921c7e490e37248717924389c921c3e490e17248707924381c92188e090c3f04861f02430dc12186c490c2f048617124309c12184c4,0x9127604893782449b81224da09126704893302449941224c809125f04892f02449741224b809125b04892b82449581224aa091254048929824494812247e09123704891b02448bc12245c09122d048913824489812244a09122404890f824487812243a0,0x9141a048a0b824505812282a091414048a09824504892281e09140e048a06824503012281609140a2489e48644e243225fe0912f704897b0244bbc12257e0912b704895b0244abc12255c0912ad0489538244a9812254a0912a404894e82449fc1224ee0,0x91455048a2a024514c12287e09143e048a1e82450f012287609143a048a1b82450d812286a091434048a1982450c812285e09142e048a1682450b012285609142a048a13824509812284a091424048a11824508812283e09141e048a0e82450701228360,0x91616048b0a8245850122c2649160f048b070245834122c1809160b248a5f82452dc12295e0914a7048a3f82451f81228fa091477048a3b02451d41228de09146e048a36824519c1228cc091465048a2f82451781228ba09145c048a2d824515c1228ac0],
#[0x9165e048b2e824595c122cac091655048b2a02458fc122c7c09163d048b1e02458ec122c6e091636048b1a82458d0122c6609162f048b1702458b4122c5809162b048b138245898122c4a091624048b11824587c122c3c09161d048b0e024586c922c2e0,0x9183e048c1e82460f012306e091836048c1a82460d012305e09182e048c1682460b012304e091826048c12824609092303e09181e048c0e824607092302e091816048c0a824605092301e09180e048c068246030922cfe091677048b37824599c122cbe0,0x91c1f048e0f124705c12382c491c0f048e07124695c12347e091a3e048d1e82468dc12346c091a35048d1782468b812345a491a27048d13024689492343e091a1e048d0e924685c12342c091a15248d07824683812341a49185f048c2b824615812307e0,0x9242e049216824909c12484c092425049212024907c12483c09241d04920e024906c12482e09241604920a8249050124826092412248f1f92478dc923c5e491e27248f0f924785c923c1e491c3f048e1f02470dc12386c491c2f048e17124709c12384c4,0x9262b0493138249898124c4a092624049311824987c124c3c09261d04930e024986c924c2e09261604930a8249850124c264924bf04923f82491dc1248ec09246f04923702491b41248ca09246404922e82491701248b609243f04921b82490d812485e0,0x9281d04940e124a05c12502c09281504940a12499fc124cee09266f04933702499b4124cce092666049332824997c124cbc09265d04932e02498fc124c7c09263d04931e02498ec124c6e09263604931a82498d0124c6609262f04931702498b4124c580,0x92a27049513024a89492543e092a1e04950e924a85c12542c092a15249437824a19c1250be09285e04942e824a0fc12507c09283d04941e024a0dc12506c09283504941a024a0bc12505c09282d049416024a09c12504c092825049412124a07c12503c0,0x9361e049b0e824d870126c36492e3f24971b924b8bc925c4e492e1f24970b924b0fc12587c092c3704961b124b0bc12585c492c27049613124b07c12583c492c1704960b124a97c12547e092a3e04951e824a8dc12546c092a35049517824a8b812545a4,0x93834049c17824e0b812705a09382c049c13824e09812704a093824249c0f824e07812703a09381c249b3f824d9dc126cec09366f049b37024d9b4126cca093664049b1f824d8dc126c6c09362f049b17024d8b4126c4e093626049b12824d890126c3e0,0x93c1e249d37824e99c1274cc093a3f049d1f024e8f412746e093a36049d1a824e8bc12745c093a2d249d13824e89812744a493a1f049d0f024e8749270fe093877049c37824e1b81270cc093865049c1f824e0f812707a09383c049c1b824e0d812706a0,0x94a2e04a516925289c12944c094a2524a43f82521d81290da09483f04a41b82520d812905e09482e04a416825209c12904c09482504a412124f8fc927c6e493e2f249f13924f87c92787e093c3e049e1b824f0d892785e093c2e249e13824f09892783e0,0x95c2e24ad3f82569d812b47e095a3704ad1b02568bc12b45c095a2d24a71f92538dc929c5e494e2724a63782530fc12987c094c3704a61b12530bc12985c494c2704a61312529dc1294de094a6e04a51f82528f812947a094a3704a51b02528d412945e0,0x9800f04c007026003413001809800b04c0050260024b3001019800704c003026001413000809800304c0010260004130000597e3f24b71f925b8dc92d8fe096c3f04b61b825b0d892bc7e495e3724af1792571dc12b87e095c3e04ae1b82570d892b85e0,0x9802f04c01702600b4b3005819802b0cc01506600a433005019802704c01302600941300485980230cc011066008433004019801f04c00f026007413003809801b2cc00d066006433003019801704c00b026005413002809801304c00916600443300201,0x980680cc032166018c3300c41980610cc030066016cb300b41980590cc02c0660148b300a21980500cc0249660120b3008059803f2cc01f06600f433007819803b0cc01d06600e433007019803704c01b16600d43300681980330cc01906600c43300601,0x980a10cc050066026cb301341980990cc04c0660248b301225980902cc0449660220b3010059807f2cc03f06601f43300f819807b0cc03d06601e43300f01980762cc03a86601d03300e61980720cc03886601c03300da59806c0cc03586601a83300d21,0x980d92cc06c1660348b301a25980d02cc0649660320b301805980bf2cc05f06602f43301781980bb0cc05d06602e43301701980b62cc05a86602d03301661980b20cc05886602c033015a5980ac0cc05586602a83301521980a80cc052166028c3301441,0x981102cc0849660420b302005980ff2cc07f06603f43301f81980fb0cc07d06603e43301f01980f62cc07a86603d03301e61980f20cc07886603c03301da5980ec0cc07586603a83301d21980e80cc072166038c3301c41980e10cc070066036cb301b45,0x9813f2cc09f06604f433027819813b0cc09d06604e43302701981362cc09a86604d03302661981320cc09886604c033025a59812c0cc09586604a83302521981280cc092166048cb302445981212cc090166046cb302345981192cc08c1660448b302225,0x9817b0cc0bd06605e43302f01981762cc0ba86605d03302e61981720cc0b886605c03302da59816c2cc0b596605a8b302d25981682cc0b2166058cb302c45981612cc0b0166056cb302b45981592cc0ac1660548b302a25981502cc0a49660520b302805,0x981b62cc0da96606d0b303665981b22cc0d896606c0b3035a5981ac2cc0d596606a8b303525981a82cc0d2166068cb303445981a12cc0d0166066cb303345981992cc0cc1660648b303225981902cc0c49660620b3030059817f2cc0bf06605f43302f81,0x981f22cc0f896607c0b303da5981ec2cc0f596607a8b303d25981e82cc0f2166078cb303c45981e12cc0f0166076cb303b45981d92cc0ec1660748b303a25981d02cc0e49660720b303805981bf2cc0df06606f43303781981bb0cc0dd06606e43303701,0x982180cc10b826085813042a0982110cc108066083c13041c09820d04c106026082c13041059820704c103026081413040809820304c1010260804f304003981ff2cc0ff16607f4b303f85981fb2cc0fd16607e4b303f05981f62cc0fa96607d0b303e65,0x982710cc13806609a83304d21982680cc13086609803304b21982580cc12886609403304905982413cc1201e608f033047619823a0cc11c86608e03304661982320cc11886608c033045619822a0cc11486608a03304441982210cc110066087c1304321,0x982e00cc16c9660b60b305a29982d02cc1641660b04f305807982bb0cc15d0660ae43305701982b20cc1588660ac03305541982a90cc1540660a843305401982990cc14c0660a453305205982882cc1409e60a00f304f619827a0cc13c86609e03304e41,0x983413cc1a01e60cec3306741983390cc19c0660cc83306621983300cc1950660ca43306501983212cc1901660c64b306305983114cc1881660c20b306027983003cc17d8660be83305f21982f80cc1790660bc43305e01982ea0cc1748660ba03305c21,0x983b22cc1d89660ec0b307545983a92cc1d41660e84b307405983992cc1cc1660e453307205983882cc1c09e60e00f306f619837a0cc1bc8660de03306e41983710cc1b80660da8b306d25983682cc1b09660d80b306b25983582cc1a8a660d40b306905,0x984081cc203826101813080a09840404c2018261008f308023984001cc1fd9660fe8b307f25983f82cc1f91660fc4b307e05983ea2cc1f49660fa0b307c25983e02cc1ec9660f60b307a29983d02cc1e41660f04f307807983bb0cc1dd0660ee43307701,0x984790cc23c06611c43308e01984690cc23406611843308c01984590cc22c0661140b308923984481cc2211e6110473088039843a0cc21c86610e03308621984300cc21486610a03308421984200cc20c866106033082059840f04c20702610341308123,0x984f10cc27806613a43309d01984e10cc2700661365b309b05984d02cc264ae61320f309847984c13cc2601e612e83309721984b80cc25886612c03309521984a80cc25086612803309321984980cc24816612257309107984823cc2409e61200f308f41,0x985692cc2b41661585330ac05985596cc2ac1661540b30a92b985483cc2a11e61504f30a8079853a0cc29c86614e0330a621985300cc29486614a0330a429985202cc28cb661460b30a205985095cc2841e61408f30a027985003cc27d06613e43309f01,0x985e14cc2f01661765b30bb05985d02cc2e4ae61720f30b847985c13cc2e01e616e8330b721985b80cc2d896616c0b30b525985a82cc2d0a661680b30b32d985982cc2c81661625730b107985823cc2c09e61600f30af41985790cc2bc06615c4330ae01],
#[0x986421cc3208e61900730c721986380cc31886618c0330c521986280cc3108661880330c305986111cc3080e6183c130c123986081cc3038261818130c0a09860404c3019e61808730c023986001cc2fd26617e4b30bf05985f12cc2f816617a4b30bd05,0x986c03cc35c8661ae0330d621986b00cc3548661aa0330d421986a00cc34c1661a44730d203986891cc3440e61a0cf30d043986811cc3400e619e4330cf01986710cc33806619a4330cd01986610cc3300661960b30ca23986501cc3248e61920730c867,0x987380cc3988661cc0330e521987280cc390c661c80b30e305987117cc3881e61c24f30e107987033cc3811e61c04f30e007986f90cc37c0661bc4330de01986e90cc3740661b84330dc01986d82cc368be61b40f30d927986c83cc3619e61b08f30d827,0x987b02cc3d4a661ea0b30f431987a02cc3cc1661e45f30f207987893cc3c41e61e0cf30f047987813cc3c01e61de4330ef01987710cc3b80661da5330ed05987618cc3b01661d60b30ea2f987503cc3a49e61d20f30e867987423cc3a09e61d00f30e721,0x988101cc4050e6202473101039880704c40302620141310087988031cc4010e620047310003987f92cc3fc1661fc5330fe05987e94cc3f41661f86330fc05987d82cc3e8be61f40f30f927987c83cc3e19e61f08f30f827987c03cc3dc8661ee0330f629,0x988831cc4410e622047311003988790cc43c06621c43310e01988690cc4340662180b310b23988581cc4288e621407310923988481cc4221e6210c7310843988411cc4200e620e43310701988310cc41806620a43310501988202cc40c8e620607310223,0x988f90cc47c06623c43311e01988e90cc4740662380b311b23988d81cc4688e623407311923988c81cc4621e6230c7311843988c11cc4600e622e43311701988b10cc45806622a43311501988a02cc44c8e622607311223988901cc4448e622207311087,0x98969acc4b41662580b312b33989583cc4a8ae62540f312927989483cc4a21e6250cf312847989413cc4a01e624e43312701989310cc49806624a43312501989202cc48cce62460f31222b989103cc4849e62420f312087989033cc4811e62404f312007,0x989d83cc4e8ae62740f313927989c83cc4e21e6270cf313847989c13cc4e01e626e43313701989b16cc4d816626a6b313505989a02cc4ccce62660f31322b989903cc4c49e62620f313087989833cc4c11e62604f313007989790cc4bc06625c43312e01,0x98a401cc51c86628e0331462198a300cc5141662884731440398a191cc50c0e62844731420398a0b1cc5050e62824731410398a0704c5030262814f31408398a031cc5010e628047314003989f94cc4fc16627c5b313e05989e9acc4f41662780b313b33,0x98a991cc54c0e62a44731520398a8a1cc5448e62a2073150a798a841cc5418e62a08731502398a801cc53c86629e03314e2198a700cc53416629847314c0398a591cc52c0e629447314a0398a4a1cc5248e6292073148a798a441cc5218e629087314823,0x98b041cc5818e62c08731602398b001cc57c8662be03315e2198af00cc5741662b847315c0398ad91cc56c0e62b447315a0398aca1cc5648e62b2073158a798ac41cc5618e62b08731582398ac01cc55c8662ae0331562198ab00cc5541662a847315403,0x98b700cc5b41662d86f316c0798b595cc5ac1e62d44f316a0798b4a3cc5a49e62d20f3168a798b443cc5a19e62d08f31682798b403cc59c8662ce0331662198b300cc5941662c84731640398b191cc58c0e62c44731620398b0a1cc5848e62c2073160a7,0x98bca3cc5e49e62f20f3178a798bc43cc5e19e62f08f31782798bc03cc5dc8662ee0331763998bb02cc5d41662e86f31740798b995cc5cc1e62e44f31720798b8a3cc5c49e62e20f3170a798b843cc5c19e62e08f31702798b803cc5bc8662de03316e21,0x98c302cc6148e630a0731842398c201cc60c8e63060731822398c101cc6058e63028731812398c081cc6038263018f3180a398c041cc6018e63008731802398c001cc5fcb662fe0b317e3998bf02cc5f41662f86f317c0798bd95cc5ec1e62f44f317a07,0x98c891cc6440e63218f3190a398c841cc6418e63208731902398c801cc63c86631e03318e0598c691cc6340e631847318c0398c591cc62c0e631447318a0398c4a1cc6248e6312073188c798c451cc6220e6310c731884398c411cc6200e630e43318701,0x98cf80cc67816633a47319d0398ce11cc6700e633647319b0398cd11cc6680e63328731992398cc81cc6631e63314731988398cc31cc6610e63304731980398cb90cc65c06632c0b31952398ca81cc6508e63280731932398c981cc6488e632407319143,0x98d4a1cc6a48e63520731a8c798d451cc6a20e6350c731a84398d411cc6a00e634e4331a70198d302cc6948e634a0731a42398d201cc68c8e63460731a22398d101cc6850e63424731a10398d063cc6828e63410731a06398d021cc6808e634007319f21,0x98db90cc6dc06636c0b31b53b98da83cc6d0be63680f31b32b98d983cc6c89e63640f31b14798d893cc6c41e63618f31b0a798d843cc6c19e63608f31b02798d803cc6bc86635e0331ae0598d691cc6b40e63584731ac0398d591cc6ac0e63544731aa03,0x98e0a1cc7048e63820731c0e798e061cc7028e63810731c06398e021cc7008e63800731bf3d98df82cc6f816637a7731bd0798de17cc6f01e63765731bb0798dd13cc6e81e63728f31b92798dc83cc6e31e63714f31b88798dc33cc6e11e63704f31b807,0x98e601cc72c8e63960731ca4398e511cc7280e6392c731c94398e491cc7240e6391cf31c8c398e451cc7220e6390c731c84398e411cc7200e638e0b31c62398e301cc7148e638a0731c42398e201cc70c8e63860731c24398e111cc7080e63830731c163,0x98ec11cc7600e63ae0b31d62398eb01cc7548e63aa0731d42398ea01cc74c8e63a60731d24398e911cc7480e63a2c731d14398e891cc7440e63a1cf31d0c398e851cc7420e63a0c731d04398e811cc7400e639e0b31ce2398e701cc7348e639a0731cc23,0x98f091cc7840e63c1cf31e0c398f051cc7820e63c0c731e04398f011cc7800e63be0b31de2398ef01cc7748e63ba0731dc2398ee01cc76c8e63b60731da4398ed11cc7680e63b2c731d94398ec91cc7640e63b1cf31d8c398ec51cc7620e63b0c731d843,0x98f601cc7ac8e63d60731ea4398f511cc7a80e63d2c731e94398f491cc7a40e63d1cf31e8c398f451cc7a20e63d0c731e84398f411cc7a00e63ce0b31e62398f301cc7948e63ca0731e42398f201cc78c8e63c60731e24398f111cc7880e63c2c731e143,0x98fc13cc7e01e63ee0b31f62398fb01cc7d48e63ea0731f42398fa01cc7cc8e63e60731f24398f911cc7c80e63e2c731f14398f891cc7c40e63e1cf31f0c398f851cc7c20e63e0c731f04398f811cc7c00e63de0b31ee2398f701cc7b48e63da0731ec23,0x9900a2cc804a66401c93200c49900524c802126400c93200449900124c8002263fe0b31fe3f98ff03cc7f4be63fa0f31fc2b98fe03cc7ec9e63f60f31fa4b98fd13cc7e81e63f2cf31f94798fc93cc7e41e63f1cf31f8c798fc53cc7e21e63f0cf31f847,0x9904f24c827126413493209849904b24c82512640fd33206e5990364cc81796640b8b3205a9990272cc8131664094b3204899901f2cc80f1664074b3203859901b4cc80b9664058b3202a5990142cc809966404933201e59900e2cc8069664030b320165,0x9a01604d00a826805013402609a01224d007826803813401a09a00c04d005826802813401249a00704d003026801413400809a00304d001026800413400049909724c837966419cb320cc59905f2cc82f1664174b320ae5990562cc82a9664150b320a65,0x9a06504d02f82681781340ba09a05c04d02b82681581340aa09a05404d029826813c13409c09a04d04d026026812c13409409a03f24d01b82680d893405e09a02e04d016926809c13404c09a02504d012126807c13403c09a01d04d00e026806c93402e0,0x26825c1340ee09a06f04d037026819c1340cc0]]
private def designWord (i : Nat) : Nat :=
  let word := (designWordData[i/1024]!)[(i/32)%32]!
  (word >>> (25*(i%32))) % 0x2000000

private def designDirData : Array (Array Nat) := #[#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],
#[0xec0202020206061ffe0002020202060efe017800000404040c1cfc0000000404040c7c02880000000008081878000000000008083804d0000000000000103000000000000000100520202020206061ffe0002020202060efe004400000404040c1cfc0000000404040c7c00200000000008081878000000000008083800000000000000001030000000000000001,0x2200202020206061ffe0002020202060efe03e000000404040c1cfc0000000404040c7c0758000000000808187800000000000808380e70000000000000103000000000000000101860202020206061ffe0002020202060efe02ac00000404040c1cfc0000000404040c7c04f00000000008081878000000000008083809a00000000000001030000000000000001,0x3540202020206061ffe0002020202060efe064800000404040c1cfc0000000404040c7c0c28000000000808187800000000000808381810000000000000103000000000000000102ba0202020206061ffe0002020202060efe051400000404040c1cfc0000000404040c7c09c00000000008081878000000000008083813400000000000001030000000000000001,0x4880202020206061ffe0002020202060efe08b000000404040c1cfc0000000404040c7c10f80000000008081878000000000008083821b0000000000000103000000000000000103ee0202020206061ffe0002020202060efe077c00000404040c1cfc0000000404040c7c0e90000000000808187800000000000808381ce00000000000001030000000000000001,0x5bc0202020206061ffe0002020202060efe0b1800000404040c1cfc0000000404040c7c15c8000000000808187800000000000808382b50000000000000103000000000000000105220202020206061ffe0002020202060efe09e400000404040c1cfc0000000404040c7c13600000000008081878000000000008083826800000000000001030000000000000001,0x6f00202020206061ffe0002020202060efe0d8000000404040c1cfc0000000404040c7c1a980000000008081878000000000008083834f0000000000000103000000000000000106560202020206061ffe0002020202060efe0c4c00000404040c1cfc0000000404040c7c18300000000008081878000000000008083830200000000000001030000000000000001,0x8240202020206061ffe0002020202060efe0fe800000404040c1cfc0000000404040c7c1f68000000000808187800000000000808383e900000000000001030000000000000001078a0202020206061ffe0002020202060efe0eb400000404040c1cfc0000000404040c7c1d000000000008081878000000000008083839c00000000000001030000000000000001,0x9580202020206061ffe0002020202060efe125000000404040c1cfc0000000404040c7c2438000000000808187800000000000808384830000000000000103000000000000000108be0202020206061ffe0002020202060efe111c00000404040c1cfc0000000404040c7c21d00000000008081878000000000008083843600000000000001030000000000000001,0xa8c0202020206061ffe0002020202060efe14b800000404040c1cfc0000000404040c7c29080000000008081878000000000008083851d0000000000000103000000000000000109f20202020206061ffe0002020202060efe138400000404040c1cfc0000000404040c7c26a0000000000808187800000000000808384d000000000000001030000000000000001,0xbc00202020206061ffe0002020202060efe172000000404040c1cfc0000000404040c7c2dd8000000000808187800000000000808385b7000000000000010300000000000000010b260202020206061ffe0002020202060efe15ec00000404040c1cfc0000000404040c7c2b700000000008081878000000000008083856a00000000000001030000000000000001,0xcf40202020206061ffe0002020202060efe198800000404040c1cfc0000000404040c7c32a800000000080818780000000000080838651000000000000010300000000000000010c5a0202020206061ffe0002020202060efe185400000404040c1cfc0000000404040c7c30400000000008081878000000000008083860400000000000001030000000000000001,0xe280202020206061ffe0002020202060efe1bf000000404040c1cfc0000000404040c7c3778000000000808187800000000000808386eb000000000000010300000000000000010d8e0202020206061ffe0002020202060efe1abc00000404040c1cfc0000000404040c7c35100000000008081878000000000008083869e00000000000001030000000000000001,0xf5c0202020206061ffe0002020202060efe1e5800000404040c1cfc0000000404040c7c3c4800000000080818780000000000080838785000000000000010300000000000000010ec20202020206061ffe0002020202060efe1d2400000404040c1cfc0000000404040c7c39e00000000008081878000000000008083873800000000000001030000000000000001,0x10900202020206061ffe0002020202060efe20c000000404040c1cfc0000000404040c7c41180000000008081878000000000008083881f000000000000010300000000000000010ff60202020206061ffe0002020202060efe1f8c00000404040c1cfc0000000404040c7c3eb0000000000808187800000000000808387d200000000000001030000000000000001,0x11c40202020206061ffe0002020202060efe232800000404040c1cfc0000000404040c7c45e8000000000808187800000000000808388b900000000000001030000000000000001112a0202020206061ffe0002020202060efe21f400000404040c1cfc0000000404040c7c43800000000008081878000000000008083886c00000000000001030000000000000001,0x12f80202020206061ffe0002020202060efe259000000404040c1cfc0000000404040c7c4ab80000000008081878000000000008083895300000000000001030000000000000001125e0202020206061ffe0002020202060efe245c00000404040c1cfc0000000404040c7c48500000000008081878000000000008083890600000000000001030000000000000001,0x142c0202020206061ffe0002020202060efe27f800000404040c1cfc0000000404040c7c4f88000000000808187800000000000808389ed0000000000000103000000000000000113920202020206061ffe0002020202060efe26c400000404040c1cfc0000000404040c7c4d20000000000808187800000000000808389a000000000000001030000000000000001,0x15600202020206061ffe0002020202060efe2a6000000404040c1cfc0000000404040c7c545800000000080818780000000000080838a870000000000000103000000000000000114c60202020206061ffe0002020202060efe292c00000404040c1cfc0000000404040c7c51f000000000080818780000000000080838a3a00000000000001030000000000000001,0x16940202020206061ffe0002020202060efe2cc800000404040c1cfc0000000404040c7c592800000000080818780000000000080838b210000000000000103000000000000000115fa0202020206061ffe0002020202060efe2b9400000404040c1cfc0000000404040c7c56c000000000080818780000000000080838ad400000000000001030000000000000001,0x17c80202020206061ffe0002020202060efe2f3000000404040c1cfc0000000404040c7c5df800000000080818780000000000080838bbb00000000000001030000000000000001172e0202020206061ffe0002020202060efe2dfc00000404040c1cfc0000000404040c7c5b9000000000080818780000000000080838b6e00000000000001030000000000000001,0x18fc0202020206061ffe0002020202060efe319800000404040c1cfc0000000404040c7c62c800000000080818780000000000080838c550000000000000103000000000000000118620202020206061ffe0002020202060efe306400000404040c1cfc0000000404040c7c606000000000080818780000000000080838c0800000000000001030000000000000001,0x1a300202020206061ffe0002020202060efe340000000404040c1cfc0000000404040c7c679800000000080818780000000000080838cef0000000000000103000000000000000119960202020206061ffe0002020202060efe32cc00000404040c1cfc0000000404040c7c653000000000080818780000000000080838ca200000000000001030000000000000001,0x1b640202020206061ffe0002020202060efe366800000404040c1cfc0000000404040c7c6c6800000000080818780000000000080838d89000000000000010300000000000000011aca0202020206061ffe0002020202060efe353400000404040c1cfc0000000404040c7c6a0000000000080818780000000000080838d3c00000000000001030000000000000001,0x1c980202020206061ffe0002020202060efe38d000000404040c1cfc0000000404040c7c713800000000080818780000000000080838e23000000000000010300000000000000011bfe0202020206061ffe0002020202060efe379c00000404040c1cfc0000000404040c7c6ed000000000080818780000000000080838dd600000000000001030000000000000001,0x1dcc0202020206061ffe0002020202060efe3b3800000404040c1cfc0000000404040c7c760800000000080818780000000000080838ebd000000000000010300000000000000011d320202020206061ffe0002020202060efe3a0400000404040c1cfc0000000404040c7c73a000000000080818780000000000080838e7000000000000001030000000000000001,0x1f000202020206061ffe0002020202060efe3da000000404040c1cfc0000000404040c7c7ad800000000080818780000000000080838f57000000000000010300000000000000011e660202020206061ffe0002020202060efe3c6c00000404040c1cfc0000000404040c7c787000000000080818780000000000080838f0a00000000000001030000000000000001,0x20340202020206061ffe0002020202060efe400800000404040c1cfc0000000404040c7c7fa800000000080818780000000000080838ff1000000000000010300000000000000011f9a0202020206061ffe0002020202060efe3ed400000404040c1cfc0000000404040c7c7d4000000000080818780000000000080838fa400000000000001030000000000000001,0x21680202020206061ffe0002020202060efe427000000404040c1cfc0000000404040c7c84780000000008081878000000000008083908b0000000000000103000000000000000120ce0202020206061ffe0002020202060efe413c00000404040c1cfc0000000404040c7c82100000000008081878000000000008083903e00000000000001030000000000000001,0x229c0202020206061ffe0002020202060efe44d800000404040c1cfc0000000404040c7c8948000000000808187800000000000808391250000000000000103000000000000000122020202020206061ffe0002020202060efe43a400000404040c1cfc0000000404040c7c86e0000000000808187800000000000808390d800000000000001030000000000000001,0x23d00202020206061ffe0002020202060efe474000000404040c1cfc0000000404040c7c8e18000000000808187800000000000808391bf0000000000000103000000000000000123360202020206061ffe0002020202060efe460c00000404040c1cfc0000000404040c7c8bb00000000008081878000000000008083917200000000000001030000000000000001,0x25040202020206061ffe0002020202060efe49a800000404040c1cfc0000000404040c7c92e80000000008081878000000000008083925900000000000001030000000000000001246a0202020206061ffe0002020202060efe487400000404040c1cfc0000000404040c7c90800000000008081878000000000008083920c00000000000001030000000000000001,0x26380202020206061ffe0002020202060efe4c1000000404040c1cfc0000000404040c7c97b8000000000808187800000000000808392f300000000000001030000000000000001259e0202020206061ffe0002020202060efe4adc00000404040c1cfc0000000404040c7c9550000000000808187800000000000808392a600000000000001030000000000000001],
#[0x2d03fdfdfdfdfdfdfc01fdfdfdfdfdfdfd00586bfbfbfbfbfbfbfb03fbfbfbfbfbfbfb80ad7ff7f7f7f7f7f7f787f7f7f7f7f7f7f7c1540fefefefefefefefcfefefefefefefefe2981fffffffffffffffffffffffffffffffe5103fffffffffffffffffffffffffffffffc9e07fffffffffffffffffffffffffffffff9340ffffffffffffffffffffffffffffffff,0x3199f1f1f1f1f0000001f1f1f1f1f0000000626be3e3e3e3e0000003e3e3e3e3e0000000c32fc7c7c7c7c4000007c7c7c7c7c600000181ef8f8f8f8f8e0c080f8f8f8f8f8f8f8f82fadf9f9f9f9f9f80001f9f9f9f9f9f800005e37f3f3f3f3f3f00003f3f3f3f3f3f20000b9ffe7e7e7e7e7e60007e7e7e7e7e7e704016e4fcfcfcfcfcfcf0e0fcfcfcfcfcfcfcfc,0x33b1c1c1c00000000001c1c1c00000000000671b83838000000000038383800000000000cda707070000000000070707000000000001992e0e0e08000000000e0e0e0e0e0e0e0e032e5e1e1e1e000000001e1e1e1e000000000654bc3c3c3c000000003c3c3c3c000000000c98f878787800000000787878784000000018fef0f0f0f0c0800000f0f0f0f0f0f0f0f0,0x344700000000000000010000000000000000688600000000000000020000000000000000d0fc00000000000000040000000000000001a1680000000000000008080808080808080341d81800000000000018180000000000000681b03000000000000030300000000000000cff6060000000000000606000000000000019eac0c0000000000000c0c0c0c0c0c0c0c0,0x39a5f1f1f1f1f1f1f801f1f1f1f1f1f1f800721fe3e3e3e3e3e3f203e3e3e3e3e3e3f300e1c7c7c7c7c7c7c7e707c7c7c7c7c7c7e781be5f8f8f8f8f8f8fcf8f8f8f8f8f8f8fcfc36ebfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfc6c17fbfbfbfbfbfbfbfbfbfbfbfbfbfbfbf8d4aff7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f1a25fefefefefefefefefefefefefefefefe,0x3ba301010101000000010101010100000000771e02020202000000020202020200000000edec04040404000000040404040400000001db2808080808000000080808080808000003b1dc1c1c1c1c1c00001c1c1c1c1c1c0000075ab83838383838000038383838383800000ea2f07070707070000070707070707040001d1ae0e0e0e0e0e0c000e0e0e0e0e0e0e0c0,0x3bb600000000000000000000000000000000776c00000000000000000000000000000000eed800000000000000000000000000000001ddb000000000000000000000000000000003bb600000000000000000000000000000000776c00000000000000000000000000000000eed800000000000000000000000000000001ddb00000000000000000000000000000000,0x3bb600000000000000000000000000000000776c00000000000000000000000000000000eed800000000000000000000000000000001ddb000000000000000000000000000000003bb600000000000000000000000000000000776c00000000000000000000000000000000eed800000000000000000000000000000001ddb00000000000000000000000000000000,0x3fedc1c1c1c1c1c1e001c1c1c1c1c1c1e0007f27838383838383c003838383838383c200fcc707070707070786070707070707078701f63e0e0e0e0e0e0f0f0e0e0e0e0e0e0f0f83e03f9f9f9f9f9f9f9fdf9f9f9f9f9f9f9fc7a7ff3f3f3f3f3f3f3fbf3f3f3f3f3f3f3f8f1efe7e7e7e7e7e7e7f7e7e7e7e7e7e7e7f1ddbfcfcfcfcfcfcfcfefcfcfcfcfcfcfcfe,0x40560000000000000000000000000000000080ac0000000000000000000000000000000101580000000000000000000000000000000202b00000000000000000000000000000000405200000000010000000000000001000000809c0000000002000000000000000200000101280000000004000000000000000400000202200000000008000000000000000808000,0x40560000000000000000000000000000000080ac0000000000000000000000000000000101580000000000000000000000000000000202b0000000000000000000000000000000040560000000000000000000000000000000080ac0000000000000000000000000000000101580000000000000000000000000000000202b00000000000000000000000000000000,0x40560000000000000000000000000000000080ac0000000000000000000000000000000101580000000000000000000000000000000202b0000000000000000000000000000000040560000000000000000000000000000000080ac0000000000000000000000000000000101580000000000000000000000000000000202b00000000000000000000000000000000,0x4377010101010101c001010101010101c00086a6020202020203800202020202020380010ca40404040404070404040404040407060217b808080808080e0e0808080808080e0f0424ff1f1f1f1f1f1f1fdf1f1f1f1f1f1f1fc834fe3e3e3e3e3e3e3fbe3e3e3e3e3e3e3f903ffc7c7c7c7c7c7c7f7c7c7c7c7c7c7c7f202bf8f8f8f8f8f8f8fef8f8f8f8f8f8f8fe,0x439a000000000000000000000000000000008734000000000000000000000000000000010e68000000000000000000000000000000021cd00000000000000000000000000000000439a000000000000000000000000000000008734000000000000000000000000000000010e68000000000000000000000000000000021cd00000000000000000000000000000000,0x439a000000000000000000000000000000008734000000000000000000000000000000010e68000000000000000000000000000000021cd00000000000000000000000000000000439a000000000000000000000000000000008734000000000000000000000000000000010e68000000000000000000000000000000021cd00000000000000000000000000000000,0x439a000000000000000000000000000000008734000000000000000000000000000000010e68000000000000000000000000000000021cd00000000000000000000000000000000439a000000000000000000000000000000008734000000000000000000000000000000010e68000000000000000000000000000000021cd00000000000000000000000000000000,0x45e2000000000001000000000000000100008bbc000000000002000000000000000200011760000000000004000000000000000404022e500000000000080c000000000000080e0453fe1e1e1e1e1e1e1fde1e1e1e1e1e1e1fc8967c3c3c3c3c3c3c3fbc3c3c3c3c3c3c3f9109f87878787878787f787878787878787f21cdf0f0f0f0f0f0f0fef0f0f0f0f0f0f0fe,0x45e6000000000000000000000000000000008bcc000000000000000000000000000000011798000000000000000000000000000000022f30000000000000000000000000000000045e6000000000000000000000000000000008bcc000000000000000000000000000000011798000000000000000000000000000000022f300000000000000000000000000000000,0x45e6000000000000000000000000000000008bcc000000000000000000000000000000011798000000000000000000000000000000022f30000000000000000000000000000000045e6000000000000000000000000000000008bcc000000000000000000000000000000011798000000000000000000000000000000022f300000000000000000000000000000000,0x45e6000000000000000000000000000000008bcc000000000000000000000000000000011798000000000000000000000000000000022f30000000000000000000000000000000045e6000000000000000000000000000000008bcc000000000000000000000000000000011798000000000000000000000000000000022f300000000000000000000000000000000,0x47ac000000000000000000000000000000008f58000000000000000000000000000000011eb0000000000000000000000000000000023d3000000000000008000000000000000c04737c1c1c1c1c1c1c1fdc1c1c1c1c1c1c1fc8d8f83838383838383fb83838383838383f9195f07070707070707f707070707070707f22f3e0e0e0e0e0e0e0fee0e0e0e0e0e0e0fe,0x47ac000000000000000000000000000000008f58000000000000000000000000000000011eb0000000000000000000000000000000023d60000000000000000000000000000000047ac000000000000000000000000000000008f58000000000000000000000000000000011eb0000000000000000000000000000000023d600000000000000000000000000000000,0x47ac000000000000000000000000000000008f58000000000000000000000000000000011eb0000000000000000000000000000000023d60000000000000000000000000000000047ac000000000000000000000000000000008f58000000000000000000000000000000011eb0000000000000000000000000000000023d600000000000000000000000000000000,0x47ac000000000000000000000000000000008f58000000000000000000000000000000011eb0000000000000000000000000000000023d60000000000000000000000000000000047ac000000000000000000000000000000008f58000000000000000000000000000000011eb0000000000000000000000000000000023d600000000000000000000000000000000,0x48fe0000000000000000000000000000000091fc0000000000000000000000000000000123f80000000000000000000000000000000247e0000000000000000000000000000008048a981818181818181fd81818181818181fc90ab03030303030303fb03030303030303f9200606060606060607f606060606060607f23d6c0c0c0c0c0c0c0fec0c0c0c0c0c0c0fe,0x48fe0000000000000000000000000000000091fc0000000000000000000000000000000123f80000000000000000000000000000000247f0000000000000000000000000000000048fe0000000000000000000000000000000091fc0000000000000000000000000000000123f80000000000000000000000000000000247f00000000000000000000000000000000,0x48fe0000000000000000000000000000000091fc0000000000000000000000000000000123f80000000000000000000000000000000247f0000000000000000000000000000000048fe0000000000000000000000000000000091fc0000000000000000000000000000000123f80000000000000000000000000000000247f00000000000000000000000000000000,0x48fe0000000000000000000000000000000091fc0000000000000000000000000000000123f80000000000000000000000000000000247f0000000000000000000000000000000048fe0000000000000000000000000000000091fc0000000000000000000000000000000123f80000000000000000000000000000000247f00000000000000000000000000000000,0x49de0000000000000000000000000000000093bc000000000000000000000000000000012778000000000000000000000000000000024ef0000000000000000000000000000000049a701010101010101fd01010101010101fc92de02020202020203fa02020202020203f924dc04040404040407f404040404040407f247f80808080808080fe80808080808080fe,0x49de0000000000000000000000000000000093bc000000000000000000000000000000012778000000000000000000000000000000024ef0000000000000000000000000000000049de0000000000000000000000000000000093bc000000000000000000000000000000012778000000000000000000000000000000024ef00000000000000000000000000000000,0x49de0000000000000000000000000000000093bc000000000000000000000000000000012778000000000000000000000000000000024ef0000000000000000000000000000000049de0000000000000000000000000000000093bc000000000000000000000000000000012778000000000000000000000000000000024ef00000000000000000000000000000000,0x49de0000000000000000000000000000000093bc000000000000000000000000000000012778000000000000000000000000000000024ef0000000000000000000000000000000049de0000000000000000000000000000000093bc000000000000000000000000000000012778000000000000000000000000000000024ef00000000000000000000000000000000],
#[0x4f2dfdfdfdfdfdfc0001fdfdfdfdfdfc00009d0bfbfbfbfbfbf80003fbfbfbfbfbf800013777f7f7f7f7f7f00007f7f7f7f7f7f0000269afefefefefefe0000fefefefefefe00004c55fdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfc96f7fbfbfbfbfbfbf9fbfbfbfbfbfbfbf8f92aa7f7f7f7f7f7f7f0f7f7f7f7f7f7f7f0724effefefefefefefe06fefefefefefefe02,0x518df000000000000001f000000000000000a2f3e000000000000003e0000000000000014577c400000000000007c604000000000002896f8e0c00000000000f8f8f0000000000050e5f9f9f80000000001f9f9f80000000000a12ff3f3f20000000003f3f3f3000000000140efe7e7e70400000007e7e7e786000000027eafcfcfcf860000000fcfcfcfc18000000,0x51a800000000000000000000000000000000a3500000000000000000000000000000000146a0000000000000000000000000000000028d40000000000000000000000000000000051a800000000000000000000000000000000a3500000000000000000000000000000000146a0000000000000000000000000000000028d08000000000000000e000000000000000,0x51a800000000000000000000000000000000a3500000000000000000000000000000000146a0000000000000000000000000000000028d40000000000000000000000000000000051a800000000000000000000000000000000a3500000000000000000000000000000000146a0000000000000000000000000000000028d400000000000000000000000000000000,0x567bf1f1f1f1f9f80001f1f1f1f1f9f80000abf7e3e3e3e3f3f00003e3e3e3e3f3f0000155efc7c7c7c7e7e00007c7c7c7c7e7e00002a7df8f8f8f8fcfc0000f8f8f8f8fcfc0000541ffdfdfdfdfdfdfdf9fdfdfdfdfdfdfdf8a68bfbfbfbfbfbfbfbf3fbfbfbfbfbfbf9f149cff7f7f7f7f7f7f1e7f7f7f7f7f7f7f0e28d4fefefefefefefe0cfefefefefefefe04,0x57ad00000000000000010000000000000000af52000000000000000200000000000000015e9400000000000000040000000000000002bcf80000000000000008080000000000000577bc1c1c00000000001c1c1c00000000000aeaf838380000000000383838000000000015cb707070400000000070707060000000002b7de0e0e0e000000000e0e0e0e080000000,0x57b000000000000000000000000000000000af60000000000000000000000000000000015ec000000000000000000000000000000002bd80000000000000000000000000000000057b000000000000000000000000000000000af60000000000000000000000000000000015ec000000000000000000000000000000002bd800000000000000000000000000000000,0x57b000000000000000000000000000000000af60000000000000000000000000000000015ec000000000000000000000000000000002bd80000000000000000000000000000000057b000000000000000000000000000000000af60000000000000000000000000000000015ec000000000000000000000000000000002bd800000000000000000000000000000000,0x5b99c1c1c1c1e1f00001c1c1c1c1e1f00000b68b83838383c3e0000383838383c3e000016bc70707070787c000070707070787c00002d4ee0e0e0e0f0f80000e0e0e0e0f0f8000059ddf9f9f9f9f9f9f9f9f9f9f9f9f9f9f9f8b23bf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f1618fe7e7e7e7e7e7e3e7e7e7e7e7e7e7e1e2bd8fcfcfcfcfcfcfc1cfcfcfcfcfcfcfc0c,0x5bfe00000000000000000000000000000000b7fc000000000000000000000000000000016ff800000000000000000000000000000002dff000000000000000000000000000000005bfa00010000000000000001000000000000b7ec000200000000000000020000000000016fc800040000000000000004000000000002df600008000000000000000808000000000,0x5bfe00000000000000000000000000000000b7fc000000000000000000000000000000016ff800000000000000000000000000000002dff000000000000000000000000000000005bfe00000000000000000000000000000000b7fc000000000000000000000000000000016ff800000000000000000000000000000002dff00000000000000000000000000000000,0x5bfe00000000000000000000000000000000b7fc000000000000000000000000000000016ff800000000000000000000000000000002dff000000000000000000000000000000005bfe00000000000000000000000000000000b7fc000000000000000000000000000000016ff800000000000000000000000000000002dff00000000000000000000000000000000,0x5f1701010101c1c0000901010101c1c00008bdd6020202038380001202020203838000117afc04040407070000240404040707000022f4980808080e0e0000480808080e0e000045debf1f1f1f1f1f1f9f9f1f1f1f1f1f1f9f8ba87e3e3e3e3e3e3f3f3e3e3e3e3e3e3f3f17277c7c7c7c7c7c7e7e7c7c7c7c7c7c7e3e2dfff8f8f8f8f8f8fc3cf8f8f8f8f8f8fc1c,0x5f4200000000000000000000000000000000be84000000000000000000000000000000017d0800000000000000000000000000000002fa1000000000000000000000000000000005f4200000000000000000000000000000000be84000000000000000000000000000000017d0800000000000000000000000000000002fa100000000000000000000000000000000,0x5f4200000000000000000000000000000000be84000000000000000000000000000000017d0800000000000000000000000000000002fa1000000000000000000000000000000005f4200000000000000000000000000000000be84000000000000000000000000000000017d0800000000000000000000000000000002fa100000000000000000000000000000000,0x5f4200000000000000000000000000000000be84000000000000000000000000000000017d0800000000000000000000000000000002fa1000000000000000000000000000000005f4200000000000000000000000000000000be84000000000000000000000000000000017d0800000000000000000000000000000002fa100000000000000000000000000000000,0x61b800000001018000180000000101800018c348000000020300003000000002030000318640000000040600006000000004060000630be0000000080c0000c0000000080c0000c60ede1e1e1e1e1e1f9f9e1e1e1e1e1e1f9f8c0bbc3c3c3c3c3c3f3f3c3c3c3c3c3c3f3f17f37878787878787e7e7878787878787e7e2fa1f0f0f0f0f0f0fc7cf0f0f0f0f0f0fc3c,0x61cc00000000000000000000000000000000c398000000000000000000000000000000018730000000000000000000000000000000030e60000000000000000000000000000000061cc00000000000000000000000000000000c398000000000000000000000000000000018730000000000000000000000000000000030e600000000000000000000000000000000,0x61cc00000000000000000000000000000000c398000000000000000000000000000000018730000000000000000000000000000000030e60000000000000000000000000000000061cc00000000000000000000000000000000c398000000000000000000000000000000018730000000000000000000000000000000030e600000000000000000000000000000000,0x61cc00000000000000000000000000000000c398000000000000000000000000000000018730000000000000000000000000000000030e60000000000000000000000000000000061cc00000000000000000000000000000000c398000000000000000000000000000000018730000000000000000000000000000000030e600000000000000000000000000000000,0x63d000000000010000180000000001000018c788000000000200003000000000020000318ed8000000000400006000000000040000e31d5000000000080000c000000000080000c6333c1c1c1c1c1c1f9f9c1c1c1c1c1c1f9f8c577838383838383f3f3838383838383f3f1890f070707070707e7e7070707070707e7e30e6e0e0e0e0e0e0fcfce0e0e0e0e0e0fc7c,0x63dc00000000000000000000000000000000c7b8000000000000000000000000000000018f70000000000000000000000000000000031ee0000000000000000000000000000000063dc00000000000000000000000000000000c7b8000000000000000000000000000000018f70000000000000000000000000000000031ee00000000000000000000000000000000,0x63dc00000000000000000000000000000000c7b8000000000000000000000000000000018f70000000000000000000000000000000031ee0000000000000000000000000000000063dc00000000000000000000000000000000c7b8000000000000000000000000000000018f70000000000000000000000000000000031ee00000000000000000000000000000000,0x63dc00000000000000000000000000000000c7b8000000000000000000000000000000018f70000000000000000000000000000000031ee0000000000000000000000000000000063dc00000000000000000000000000000000c7b8000000000000000000000000000000018f70000000000000000000000000000000031ee00000000000000000000000000000000,0x658000000000000000380000000000000038cae80000000000000070000000000000007195a000000000000000e000000000000000e32ae000000000000001c000000000000001c64fd818181818181f9f9818181818181f9f8c93b030303030303f3f3030303030303f3f190f6060606060607e7e6060606060607e7e31eec0c0c0c0c0c0fcfcc0c0c0c0c0c0fcfc,0x658c00000000000000000000000000000000cb18000000000000000000000000000000019630000000000000000000000000000000032c600000000000000000000000000000000658c00000000000000000000000000000000cb18000000000000000000000000000000019630000000000000000000000000000000032c600000000000000000000000000000000,0x658c00000000000000000000000000000000cb18000000000000000000000000000000019630000000000000000000000000000000032c600000000000000000000000000000000658c00000000000000000000000000000000cb18000000000000000000000000000000019630000000000000000000000000000000032c600000000000000000000000000000000,0x658c00000000000000000000000000000000cb18000000000000000000000000000000019630000000000000000000000000000000032c600000000000000000000000000000000658c00000000000000000000000000000000cb18000000000000000000000000000000019630000000000000000000000000000000032c600000000000000000000000000000000,0x66dc00000000000000780000000000000078cd9800000000000000f000000000000000f19af000000000000001e000000000000001e3356000000000000003c000000000000003c6665010101010101f9f9010101010101f9f8cc3a020202020203f3f2020202020203f3f19754040404040407e7e4040404040407e7e32c6808080808080fcfc808080808080fcfc,0x66ec00000000000000000000000000000000cdd8000000000000000000000000000000019bb0000000000000000000000000000000033760000000000000000000000000000000066ec00000000000000000000000000000000cdd8000000000000000000000000000000019bb00000000000000000000000000000000337600000000000000000000000000000000,0x66ec00000000000000000000000000000000cdd8000000000000000000000000000000019bb0000000000000000000000000000000033760000000000000000000000000000000066ec00000000000000000000000000000000cdd8000000000000000000000000000000019bb00000000000000000000000000000000337600000000000000000000000000000000,0x66ec00000000000000000000000000000000cdd8000000000000000000000000000000019bb0000000000000000000000000000000033760000000000000000000000000000000066ec00000000000000000000000000000000cdd8000000000000000000000000000000019bb00000000000000000000000000000000337600000000000000000000000000000000],
#[0x6a91f9f9f9f9f8000001f9f9f9f8f8000000d44bf3f3f3f0f0000003f3f3f1f070000001a717e7e7e1e0e0000007e7e7e0e0600000034bafcfcfc0c04000000fcfcfc040000000068c3f9f9f9f9f9f9f839f9f9f9f9f9f9f818d037f3f3f3f3f3f1f033f3f3f3f3f3f0f0119dffe7e7e7e7e7e0e027e7e7e7e7e7e06003376fcfcfcfcfcfc0400fcfcfcfcfcfc0000,0x6b6600000000000000000000000000000000d6cc00000000000000000000000000000001ad98000000000000000000000000000000035b3000000000000000000000000000000006b4ff800000000000001f800000000000000d66ff000000000000003f000000000000001ac7fe000000000000007e000000000000003583fc00000000000000fc00000000000000,0x6b6600000000000000000000000000000000d6cc00000000000000000000000000000001ad98000000000000000000000000000000035b3000000000000000000000000000000006b6600000000000000000000000000000000d6cc00000000000000000000000000000001ad98000000000000000000000000000000035b300000000000000000000000000000000,0x6b6600000000000000000000000000000000d6cc00000000000000000000000000000001ad98000000000000000000000000000000035b3000000000000000000000000000000006b6600000000000000000000000000000000d6cc00000000000000000000000000000001ad98000000000000000000000000000000035b300000000000000000000000000000000,0x6f29f1f1f9f9f8000001f1f1f9f9f8000000dd77e3e3f3f3f0000003e3e3f3f1f0000001b94fc7c7e7e3e0000007c7c7e3e1e00000036fdf8f8fc3c1c000000f8f8fc1c0c0000006d49f9f9f9f9f9f9f871f9f9f9f9f9f9f830d93bf3f3f3f3f3f3f063f3f3f3f3f3f1f021aff7e7e7e7e7e7e1e047e7e7e7e7e7e0e0035b3fcfcfcfcfcfc0c00fcfcfcfcfcfc0400,0x6fc800000000000000000000000000000000df9000000000000000000000000000000001bf20000000000000000000000000000000037e4000000000000000000000000000000006fbdc000000000000001c000000000000000df6380000000000000038000000000000001be97000000000000000700000000000000037cce000000000000000e000000000000000,0x6fc800000000000000000000000000000000df9000000000000000000000000000000001bf20000000000000000000000000000000037e4000000000000000000000000000000006fc800000000000000000000000000000000df9000000000000000000000000000000001bf20000000000000000000000000000000037e400000000000000000000000000000000,0x6fc800000000000000000000000000000000df9000000000000000000000000000000001bf20000000000000000000000000000000037e4000000000000000000000000000000006fc800000000000000000000000000000000df9000000000000000000000000000000001bf20000000000000000000000000000000037e400000000000000000000000000000000,0x7341c1c1e1e1f0000001c1c1e1e1f0000000e5eb8383c3c3e00000038383c3c3e0000001caa707078787c000000707078787c0000003932e0e0f0f078000000e0e0f0703800000071b3f9f9f9f9f9f9f0f1f9f9f9f9f9f9f070e20bf3f3f3f3f3f3e0e3f3f3f3f3f3f3e061c187e7e7e7e7e7e3c0c7e7e7e7e7e7e1c0437e4fcfcfcfcfcfc1808fcfcfcfcfcfc0800,0x739c00000000000000000000000000000000e73800000000000000000000000000000001ce70000000000000000000000000000000039ce00000000000000000000000000000000739900000000000000010000000000000000e72a00000000000000020000000000000001ce44000000000000000400000000000000039c680000000000000008000000000000000,0x739c00000000000000000000000000000000e73800000000000000000000000000000001ce70000000000000000000000000000000039ce00000000000000000000000000000000739c00000000000000000000000000000000e73800000000000000000000000000000001ce70000000000000000000000000000000039ce00000000000000000000000000000000,0x739c00000000000000000000000000000000e73800000000000000000000000000000001ce70000000000000000000000000000000039ce00000000000000000000000000000000739c00000000000000000000000000000000e73800000000000000000000000000000001ce70000000000000000000000000000000039ce00000000000000000000000000000000,0x76810101c1c1e00000010101c1c1e0000000eca202038383c000000202038383c0000001d88404070707800000040407070780000003af88080e0e0f00000008080e0e0f00000007553f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0e973e3e3e3e3e3e3e1e3e3e3e3e3e3e3e0e1d097c7c7c7c7c7c7c1c7c7c7c7c7c7c3c0c39cef8f8f8f8f8f83818f8f8f8f8f8f81808,0x76b000000000000000000000000000000000ed6000000000000000000000000000000001dac000000000000000000000000000000003b580000000000000000000000000000000076b000000000000000000000000000000000ed6000000000000000000000000000000001dac000000000000000000000000000000003b5800000000000000000000000000000000,0x76b000000000000000000000000000000000ed6000000000000000000000000000000001dac000000000000000000000000000000003b580000000000000000000000000000000076b000000000000000000000000000000000ed6000000000000000000000000000000001dac000000000000000000000000000000003b5800000000000000000000000000000000,0x76b000000000000000000000000000000000ed6000000000000000000000000000000001dac000000000000000000000000000000003b580000000000000000000000000000000076b000000000000000000000000000000000ed6000000000000000000000000000000001dac000000000000000000000000000000003b5800000000000000000000000000000000,0x790800010101800010000001010180001000f1e400020203000020000002020300002021e37000040406000040400004040600004003c6400008080c000080000008080c0000800783de1e1e1e1e1f1f1f1e1e1e1e1e1f1f1f0ef67c3c3c3c3c3e3e3e3c3c3c3c3c3e3e1e1dcb78787878787c7c3c78787878787c7c1c3b58f0f0f0f0f0f87838f0f0f0f0f0f83818,0x791c00000000000000000000000000000000f23800000000000000000000000000000001e47000000000000000000000000000000003c8e00000000000000000000000000000000791c00000000000000000000000000000000f23800000000000000000000000000000001e47000000000000000000000000000000003c8e00000000000000000000000000000000,0x791c00000000000000000000000000000000f23800000000000000000000000000000001e47000000000000000000000000000000003c8e00000000000000000000000000000000791c00000000000000000000000000000000f23800000000000000000000000000000001e47000000000000000000000000000000003c8e00000000000000000000000000000000,0x791c00000000000000000000000000000000f23800000000000000000000000000000001e47000000000000000000000000000000003c8e00000000000000000000000000000000791c00000000000000000000000000000000f23800000000000000000000000000000001e47000000000000000000000000000000003c8e00000000000000000000000000000000,0x7b2000000001000030100000000100003010f62000000002000060200000000200006021ec00000000040000c040000000040000c043d79000000008000180800000000800018007a7bc1c1c1c1c1f1f1f1c1c1c1c1c1f1f1f0f4078383838383e3e3e38383838383e3e3e1e6370707070707c7c7c70707070707c7c3c3c8ee0e0e0e0e0f8f878e0e0e0e0e0f87838,0x7b3000000000000000000000000000000000f66000000000000000000000000000000001ecc000000000000000000000000000000003d98000000000000000000000000000000007b3000000000000000000000000000000000f66000000000000000000000000000000001ecc000000000000000000000000000000003d9800000000000000000000000000000000,0x7b3000000000000000000000000000000000f66000000000000000000000000000000001ecc000000000000000000000000000000003d98000000000000000000000000000000007b3000000000000000000000000000000000f66000000000000000000000000000000001ecc000000000000000000000000000000003d9800000000000000000000000000000000,0x7b3000000000000000000000000000000000f66000000000000000000000000000000001ecc000000000000000000000000000000003d98000000000000000000000000000000007b3000000000000000000000000000000000f66000000000000000000000000000000001ecc000000000000000000000000000000003d9800000000000000000000000000000000,0x7cec00000000000030300000000000003030f9b800000000000060600000000000006061f328000000000000c0c0000000000001c0c3e5f000000000000180800000000000018087c5b8181818181f1f1f18181818181f1f1f0f7ef0303030303e3e3e30303030303e3e3e1ee4e0606060607c7c7c60606060607c7c7c3d98c0c0c0c0c0f8f8f8c0c0c0c0c0f8f878,0x7cfc00000000000000000000000000000000f9f800000000000000000000000000000001f3f000000000000000000000000000000003e7e000000000000000000000000000000007cfc00000000000000000000000000000000f9f800000000000000000000000000000001f3f000000000000000000000000000000003e7e00000000000000000000000000000000,0x7cfc00000000000000000000000000000000f9f800000000000000000000000000000001f3f000000000000000000000000000000003e7e000000000000000000000000000000007cfc00000000000000000000000000000000f9f800000000000000000000000000000001f3f000000000000000000000000000000003e7e00000000000000000000000000000000,0x7cfc00000000000000000000000000000000f9f800000000000000000000000000000001f3f000000000000000000000000000000003e7e000000000000000000000000000000007cfc00000000000000000000000000000000f9f800000000000000000000000000000001f3f000000000000000000000000000000003e7e00000000000000000000000000000000,0x7e7a00000000000070700000000000007070fcc4000000000000e0e0000000000000e0e1f938000000000001c0c0000000000001c0c3f1e000000000000381800000000000038087ded0101010101f1f1f10101010101f1f1f0fb3a0202020203e3e3e20202020203e3e3e1f5340404040407c7c7c40404040407c7c7c3e7e8080808080f8f8f88080808080f8f8f8,0x7e9200000000000000000000000000000000fd2400000000000000000000000000000001fa4800000000000000000000000000000003f49000000000000000000000000000000007e9200000000000000000000000000000000fd2400000000000000000000000000000001fa4800000000000000000000000000000003f4900000000000000000000000000000000,0x7e9200000000000000000000000000000000fd2400000000000000000000000000000001fa4800000000000000000000000000000003f49000000000000000000000000000000007e9200000000000000000000000000000000fd2400000000000000000000000000000001fa4800000000000000000000000000000003f4900000000000000000000000000000000,0x7e9200000000000000000000000000000000fd2400000000000000000000000000000001fa4800000000000000000000000000000003f49000000000000000000000000000000007e9200000000000000000000000000000000fd2400000000000000000000000000000001fa4800000000000000000000000000000003f4900000000000000000000000000000000],
#[0x80bbf1f0f01000000001f1f07000000000010117e3e0e00000000003e1e060000000000201a7c1c0400000000007c0c0400000000004029f808000000000000f8000000000000007fd5f1f1f1f1f1f03001f1f1f1f1f1f01000fec3e3e3e3e3e1e02003e3e3e3e3e0e00001fbdfc7c7c7c7c0c00007c7c7c7c7c0400003f49f8f8f8f8f8000000f8f8f8f8f8000000,0x80f20000000000000000000000000000000101e40000000000000000000000000000000203c8000000000000000000000000000000040790000000000000000000000000000000080f20000000000000000000000000000000101e40000000000000000000000000000000203c80000000000000000000000000000000407900000000000000000000000000000000,0x80f20000000000000000000000000000000101e40000000000000000000000000000000203c8000000000000000000000000000000040790000000000000000000000000000000080f20000000000000000000000000000000101e40000000000000000000000000000000203c80000000000000000000000000000000407900000000000000000000000000000000,0x80f20000000000000000000000000000000101e40000000000000000000000000000000203c8000000000000000000000000000000040790000000000000000000000000000000080f20000000000000000000000000000000101e40000000000000000000000000000000203c80000000000000000000000000000000407900000000000000000000000000000000,0x8361f1f1f01000000001f1f1f030000000010643e3e3e06000000003e3e1e020000000020bafc7c1c04000000007c3c1c04000000004163f838180000000000f8180800000000008245f1f1f1f1f1f07001f1f1f1f1f1f030010393e3e3e3e3e3e06003e3e3e3e3e1e020020567c7c7c7c7c1c04007c7c7c7c7c0c00004079f8f8f8f8f8080000f8f8f8f8f8000000,0x83a2000000000000000000000000000000010744000000000000000000000000000000020e88000000000000000000000000000000041d10000000000000000000000000000000083a2000000000000000000000000000000010744000000000000000000000000000000020e88000000000000000000000000000000041d100000000000000000000000000000000,0x83a2000000000000000000000000000000010744000000000000000000000000000000020e88000000000000000000000000000000041d10000000000000000000000000000000083a2000000000000000000000000000000010744000000000000000000000000000000020e88000000000000000000000000000000041d100000000000000000000000000000000,0x83a2000000000000000000000000000000010744000000000000000000000000000000020e88000000000000000000000000000000041d10000000000000000000000000000000083a2000000000000000000000000000000010744000000000000000000000000000000020e88000000000000000000000000000000041d100000000000000000000000000000000,0x8637e1e1f0f000000001e1e1f0f0000000010befc3c3e0e000000003c3c3e0e00000000216e78787c1c0000000078787c0c0000000042c3f0f0781800000000f0703808000000008501f1f1f1f1f1f0e021f1f1f1f1f1f060210903e3e3e3e3e3e0c043e3e3e3e3e3e040021037c7c7c7c7c3c08007c7c7c7c7c1c000041d1f8f8f8f8f8180000f8f8f8f8f8080000,0x867a000000000000000000000000000000010cf40000000000000000000000000000000219e80000000000000000000000000000000433d00000000000000000000000000000000867a000000000000000000000000000000010cf40000000000000000000000000000000219e80000000000000000000000000000000433d00000000000000000000000000000000,0x867a000000000000000000000000000000010cf40000000000000000000000000000000219e80000000000000000000000000000000433d00000000000000000000000000000000867a000000000000000000000000000000010cf40000000000000000000000000000000219e80000000000000000000000000000000433d00000000000000000000000000000000,0x867a000000000000000000000000000000010cf40000000000000000000000000000000219e80000000000000000000000000000000433d00000000000000000000000000000000867a000000000000000000000000000000010cf40000000000000000000000000000000219e80000000000000000000000000000000433d00000000000000000000000000000000,0x8901c1c1c1e000000001c1c1c1e000000001119b838383c000000003838383c000000002227707070380000000070707038000000004438e0e0e03000000000e0e0e0300000000087e7f1f1f1f1f1e1e061f1f1f1f1f1e0e0610ec7e3e3e3e3e3c1c0c3e3e3e3e3e3c0c0421b9fc7c7c7c7c7818087c7c7c7c7c380808433df8f8f8f8f8301000f8f8f8f8f8100000,0x89340000000000000000000000000000000112680000000000000000000000000000000224d00000000000000000000000000000000449a0000000000000000000000000000000089340000000000000000000000000000000112680000000000000000000000000000000224d00000000000000000000000000000000449a00000000000000000000000000000000,0x89340000000000000000000000000000000112680000000000000000000000000000000224d00000000000000000000000000000000449a0000000000000000000000000000000089340000000000000000000000000000000112680000000000000000000000000000000224d00000000000000000000000000000000449a00000000000000000000000000000000,0x89340000000000000000000000000000000112680000000000000000000000000000000224d00000000000000000000000000000000449a0000000000000000000000000000000089340000000000000000000000000000000112680000000000000000000000000000000224d00000000000000000000000000000000449a00000000000000000000000000000000,0x8b51010181c000000001010181c000000001166a020303800000000202030380000000022c640406070000000004040607000000000457f8080c0e0000000008080c060000000008a83e1e1e1e1e1e1e0e1e1e1e1e1e1e1e0e11417c3c3c3c3c3c3c1c3c3c3c3c3c3c1c0c226678787878787838187878787878781818449af0f0f0f0f0703010f0f0f0f0f0301010,0x8b6c0000000000000000000000000000000116d8000000000000000000000000000000022db0000000000000000000000000000000045b6000000000000000000000000000000008b6c0000000000000000000000000000000116d8000000000000000000000000000000022db0000000000000000000000000000000045b600000000000000000000000000000000,0x8b6c0000000000000000000000000000000116d8000000000000000000000000000000022db0000000000000000000000000000000045b6000000000000000000000000000000008b6c0000000000000000000000000000000116d8000000000000000000000000000000022db0000000000000000000000000000000045b600000000000000000000000000000000,0x8b6c0000000000000000000000000000000116d8000000000000000000000000000000022db0000000000000000000000000000000045b6000000000000000000000000000000008b6c0000000000000000000000000000000116d8000000000000000000000000000000022db0000000000000000000000000000000045b600000000000000000000000000000000,0x8d3a000101000020000000010100002000011a580002020000404000000202000040000234800004040000800000000404000080000468a000080800010000000008080001000008ca5c1c1c1c1e1e1e1e1c1c1c1c1e1e1e1e1186f83838383c3c3c3c383838383c3c3c1c22f37070707078787838707070707878383845b6e0e0e0e0f0f07030e0e0e0e0f0703030,0x8d46000000000000000000000000000000011a8c000000000000000000000000000000023518000000000000000000000000000000046a3000000000000000000000000000000008d46000000000000000000000000000000011a8c000000000000000000000000000000023518000000000000000000000000000000046a300000000000000000000000000000000,0x8d46000000000000000000000000000000011a8c000000000000000000000000000000023518000000000000000000000000000000046a3000000000000000000000000000000008d46000000000000000000000000000000011a8c000000000000000000000000000000023518000000000000000000000000000000046a300000000000000000000000000000000,0x8d46000000000000000000000000000000011a8c000000000000000000000000000000023518000000000000000000000000000000046a3000000000000000000000000000000008d46000000000000000000000000000000011a8c000000000000000000000000000000023518000000000000000000000000000000046a300000000000000000000000000000000,0x8ee4000000000060202000000000006020211dac0000000000c040400000000000c040023b2800000000018080000000000001808004760000000000030100000000000003000008e6181818181e1e1e1e181818181e1e1e1e11c0303030303c3c3c3c303030303c3c3c3c23686060606078787878606060607878787846a3c0c0c0c0f0f0f070c0c0c0c0f0f07070,0x8ef4000000000000000000000000000000011de8000000000000000000000000000000023bd00000000000000000000000000000000477a000000000000000000000000000000008ef4000000000000000000000000000000011de8000000000000000000000000000000023bd00000000000000000000000000000000477a00000000000000000000000000000000,0x8ef4000000000000000000000000000000011de8000000000000000000000000000000023bd00000000000000000000000000000000477a000000000000000000000000000000008ef4000000000000000000000000000000011de8000000000000000000000000000000023bd00000000000000000000000000000000477a00000000000000000000000000000000,0x8ef4000000000000000000000000000000011de8000000000000000000000000000000023bd00000000000000000000000000000000477a000000000000000000000000000000008ef4000000000000000000000000000000011de8000000000000000000000000000000023bd00000000000000000000000000000000477a00000000000000000000000000000000,0x905c000000000040602000000000004060212098000000000080c040000000000080c04240f00000000001018080000000000301800481a000000000020100000000000002010008fe501010101e1e1e1e101010101e1e1e1e11f2a02020203c3c3c3c202020203c3c3c3c23d140404040787878784040404078787878477a80808080f0f0f0f080808080f0f0f0f0,0x906c0000000000000000000000000000000120d80000000000000000000000000000000241b00000000000000000000000000000000483600000000000000000000000000000000906c0000000000000000000000000000000120d80000000000000000000000000000000241b00000000000000000000000000000000483600000000000000000000000000000000,0x906c0000000000000000000000000000000120d80000000000000000000000000000000241b00000000000000000000000000000000483600000000000000000000000000000000906c0000000000000000000000000000000120d80000000000000000000000000000000241b00000000000000000000000000000000483600000000000000000000000000000000,0x906c0000000000000000000000000000000120d80000000000000000000000000000000241b00000000000000000000000000000000483600000000000000000000000000000000906c0000000000000000000000000000000120d80000000000000000000000000000000241b00000000000000000000000000000000483600000000000000000000000000000000],
#[0x918c602000000000000020000000000000012314400000000000000000000000000000024628000000000000000000000000000000048c5000000000000000000000000000000009139e1e1e1e1e0200001e1e1e1e1e000000121dfc3c3c3c1c0000003c3c3c3c0c000000242b787878780800000078787878000000004836f0f0f0f000000000f0f0f0f000000000,0x9194000000000000000000000000000000012328000000000000000000000000000000024650000000000000000000000000000000048ca000000000000000000000000000000009194000000000000000000000000000000012328000000000000000000000000000000024650000000000000000000000000000000048ca00000000000000000000000000000000,0x9194000000000000000000000000000000012328000000000000000000000000000000024650000000000000000000000000000000048ca000000000000000000000000000000009194000000000000000000000000000000012328000000000000000000000000000000024650000000000000000000000000000000048ca00000000000000000000000000000000,0x9194000000000000000000000000000000012328000000000000000000000000000000024650000000000000000000000000000000048ca000000000000000000000000000000009194000000000000000000000000000000012328000000000000000000000000000000024650000000000000000000000000000000048ca00000000000000000000000000000000,0x92dbe060000000000000e0600000000000012595c0c0000000000000c0400000000000024b098080000000000000800000000000000496010000000000000000000000000000000926be1e1e1e1e0600001e1e1e1e1e02000012437c3c3c3c3c0400003c3c3c3c1c00000024757878787818000000787878780800000048caf0f0f0f000000000f0f0f0f000000000,0x92f00000000000000000000000000000000125e0000000000000000000000000000000024bc0000000000000000000000000000000049780000000000000000000000000000000092f00000000000000000000000000000000125e0000000000000000000000000000000024bc00000000000000000000000000000000497800000000000000000000000000000000,0x92f00000000000000000000000000000000125e0000000000000000000000000000000024bc0000000000000000000000000000000049780000000000000000000000000000000092f00000000000000000000000000000000125e0000000000000000000000000000000024bc00000000000000000000000000000000497800000000000000000000000000000000,0x92f00000000000000000000000000000000125e0000000000000000000000000000000024bc0000000000000000000000000000000049780000000000000000000000000000000092f00000000000000000000000000000000125e0000000000000000000000000000000024bc00000000000000000000000000000000497800000000000000000000000000000000,0x9473e1e0000000000001e1e000000000000128abc1c0000000000003c1c040000000000250f781808000000000038180000000000004a177010000000000000301000000000000093d5e1e1e1e1e0e00001e1e1e1e1e060000126ffc3c3c3c3c0c00003c3c3c3c3c04000024ccf87878783808000078787878180000004978f0f0f0f010000000f0f0f0f000000000,0x949200000000000000000000000000000001292400000000000000000000000000000002524800000000000000000000000000000004a4900000000000000000000000000000000949200000000000000000000000000000001292400000000000000000000000000000002524800000000000000000000000000000004a4900000000000000000000000000000000,0x949200000000000000000000000000000001292400000000000000000000000000000002524800000000000000000000000000000004a4900000000000000000000000000000000949200000000000000000000000000000001292400000000000000000000000000000002524800000000000000000000000000000004a4900000000000000000000000000000000,0x949200000000000000000000000000000001292400000000000000000000000000000002524800000000000000000000000000000004a4900000000000000000000000000000000949200000000000000000000000000000001292400000000000000000000000000000002524800000000000000000000000000000004a4900000000000000000000000000000000,0x9635c1c0e00000000001c1c06000000000012c2b8380c000000000038380c0000000000257df07018000000000070301800000000004af0e060100000000000e0201000000000009581e1e1e1e1e1c04041e1e1e1e1e0c040012a53c3c3c3c3c1808003c3c3c3c3c0800002536787878787810000078787878380000004a49f0f0f0f030000000f0f0f0f010000000,0x9656000000000000000000000000000000012cac00000000000000000000000000000002595800000000000000000000000000000004b2b000000000000000000000000000000009656000000000000000000000000000000012cac00000000000000000000000000000002595800000000000000000000000000000004b2b00000000000000000000000000000000,0x9656000000000000000000000000000000012cac00000000000000000000000000000002595800000000000000000000000000000004b2b000000000000000000000000000000009656000000000000000000000000000000012cac00000000000000000000000000000002595800000000000000000000000000000004b2b00000000000000000000000000000000,0x9656000000000000000000000000000000012cac00000000000000000000000000000002595800000000000000000000000000000004b2b000000000000000000000000000000009656000000000000000000000000000000012cac00000000000000000000000000000002595800000000000000000000000000000004b2b00000000000000000000000000000000,0x97f90180c000000000010181c000000000012fc6030380000000000203018000000000025f3c06030000000000040603000000000004bde80c060000000000080c02000000000009757e1e1e1e1c1c0c0c1e1e1e1e1c1c0c0412defc3c3c3c383818083c3c3c3c3818080825a7f87878787030101078787878701010004b2bf0f0f0f060200000f0f0f0f020000000,0x980e00000000000000000000000000000001301c00000000000000000000000000000002603800000000000000000000000000000004c0700000000000000000000000000000000980e00000000000000000000000000000001301c00000000000000000000000000000002603800000000000000000000000000000004c0700000000000000000000000000000000,0x980e00000000000000000000000000000001301c00000000000000000000000000000002603800000000000000000000000000000004c0700000000000000000000000000000000980e00000000000000000000000000000001301c00000000000000000000000000000002603800000000000000000000000000000004c0700000000000000000000000000000000,0x980e00000000000000000000000000000001301c00000000000000000000000000000002603800000000000000000000000000000004c0700000000000000000000000000000000980e00000000000000000000000000000001301c00000000000000000000000000000002603800000000000000000000000000000004c0700000000000000000000000000000000,0x99860101800000000000010180000000000132f40203000000000000020300000000000265b804060000000000000406000000000004cb10080c000000000000080c000000000009905c1c1c1c1c1c1c1c1c1c1c1c1c1c1c0c1315783838383838381838383838383818182615f07070707070303070707070703030104c07e0e0e0e0e0602020e0e0e0e060202020,0x999200000000000000000000000000000001332400000000000000000000000000000002664800000000000000000000000000000004cc900000000000000000000000000000000999200000000000000000000000000000001332400000000000000000000000000000002664800000000000000000000000000000004cc900000000000000000000000000000000,0x999200000000000000000000000000000001332400000000000000000000000000000002664800000000000000000000000000000004cc900000000000000000000000000000000999200000000000000000000000000000001332400000000000000000000000000000002664800000000000000000000000000000004cc900000000000000000000000000000000,0x999200000000000000000000000000000001332400000000000000000000000000000002664800000000000000000000000000000004cc900000000000000000000000000000000999200000000000000000000000000000001332400000000000000000000000000000002664800000000000000000000000000000004cc900000000000000000000000000000000,0x9ae20000000040000000000000004000000135bc000000008000000000000000800000026b6800000001000000000000000100000004d6b000000002000000000000000200000009a83818181c1c1c1c1c1818181c1c1c1c1c1345f03030383838383830303038383838382677606060707070707060606070707070304cc9c0c0c0e0e0e06060c0c0c0e0e0606060,0x9ae60000000000000000000000000000000135cc000000000000000000000000000000026b9800000000000000000000000000000004d73000000000000000000000000000000009ae60000000000000000000000000000000135cc000000000000000000000000000000026b9800000000000000000000000000000004d7300000000000000000000000000000000,0x9ae60000000000000000000000000000000135cc000000000000000000000000000000026b9800000000000000000000000000000004d73000000000000000000000000000000009ae60000000000000000000000000000000135cc000000000000000000000000000000026b9800000000000000000000000000000004d7300000000000000000000000000000000,0x9ae60000000000000000000000000000000135cc000000000000000000000000000000026b9800000000000000000000000000000004d73000000000000000000000000000000009ae60000000000000000000000000000000135cc000000000000000000000000000000026b9800000000000000000000000000000004d7300000000000000000000000000000000,0x9c2800000000c040400000000000c0404001383800000001808000000000000180800002704000000003010000000000000301000004e03000000006020000000000000600000009bbf010101c1c1c1c1c1010101c1c1c1c1c136ee020203838383838202020383838383826cbc04040707070707040404070707070704d73808080e0e0e0e0e0808080e0e0e0e0e0,0x9c380000000000000000000000000000000138700000000000000000000000000000000270e000000000000000000000000000000004e1c000000000000000000000000000000009c380000000000000000000000000000000138700000000000000000000000000000000270e000000000000000000000000000000004e1c00000000000000000000000000000000,0x9c380000000000000000000000000000000138700000000000000000000000000000000270e000000000000000000000000000000004e1c000000000000000000000000000000009c380000000000000000000000000000000138700000000000000000000000000000000270e000000000000000000000000000000004e1c00000000000000000000000000000000,0x9c380000000000000000000000000000000138700000000000000000000000000000000270e000000000000000000000000000000004e1c000000000000000000000000000000009c380000000000000000000000000000000138700000000000000000000000000000000270e000000000000000000000000000000004e1c00000000000000000000000000000000],
#[0x9cda0000000000000000000000000000000139b400000000000000000000000000000002736800000000000000000000000000000004e6d000000000000000000000000000000009cabc1c1c1c000000001c1c1c1c000000001390383838180000000038383808000000002717707070000000000070707000000000004e1ce0e0e00000000000e0e0e00000000000,0x9cda0000000000000000000000000000000139b400000000000000000000000000000002736800000000000000000000000000000004e6d000000000000000000000000000000009cda0000000000000000000000000000000139b400000000000000000000000000000002736800000000000000000000000000000004e6d00000000000000000000000000000000,0x9cda0000000000000000000000000000000139b400000000000000000000000000000002736800000000000000000000000000000004e6d000000000000000000000000000000009cda0000000000000000000000000000000139b400000000000000000000000000000002736800000000000000000000000000000004e6d00000000000000000000000000000000,0x9cda0000000000000000000000000000000139b400000000000000000000000000000002736800000000000000000000000000000004e6d000000000000000000000000000000009cda0000000000000000000000000000000139b400000000000000000000000000000002736800000000000000000000000000000004e6d00000000000000000000000000000000,0x9d84000000000000000000000000000000013b0800000000000000000000000000000002761000000000000000000000000000000004ec2000000000000000000000000000000009d53c1c1c1c040000001c1c1c1c0000000013a4b8383838000000003838381800000000273ff07070100000000070707000000000004e6de0e0e00000000000e0e0e00000000000,0x9d84000000000000000000000000000000013b0800000000000000000000000000000002761000000000000000000000000000000004ec2000000000000000000000000000000009d84000000000000000000000000000000013b0800000000000000000000000000000002761000000000000000000000000000000004ec200000000000000000000000000000000,0x9d84000000000000000000000000000000013b0800000000000000000000000000000002761000000000000000000000000000000004ec2000000000000000000000000000000009d84000000000000000000000000000000013b0800000000000000000000000000000002761000000000000000000000000000000004ec200000000000000000000000000000000,0x9d84000000000000000000000000000000013b0800000000000000000000000000000002761000000000000000000000000000000004ec2000000000000000000000000000000009d84000000000000000000000000000000013b0800000000000000000000000000000002761000000000000000000000000000000004ec200000000000000000000000000000000,0x9e40c00000000000000040000000000000013c788000000000000000800000000000000278e900000000000000000000000000000004f1d000000000000000000000000000000009e05c1c1c1c0c0000001c1c1c1c0400000013ba78383838080000003838383800000000276a707070300000000070707010000000004ec2e0e0e00000000000e0e0e00000000000,0x9e46000000000000000000000000000000013c8c00000000000000000000000000000002791800000000000000000000000000000004f23000000000000000000000000000000009e46000000000000000000000000000000013c8c00000000000000000000000000000002791800000000000000000000000000000004f2300000000000000000000000000000000,0x9e46000000000000000000000000000000013c8c00000000000000000000000000000002791800000000000000000000000000000004f23000000000000000000000000000000009e46000000000000000000000000000000013c8c00000000000000000000000000000002791800000000000000000000000000000004f2300000000000000000000000000000000,0x9e46000000000000000000000000000000013c8c00000000000000000000000000000002791800000000000000000000000000000004f23000000000000000000000000000000009e46000000000000000000000000000000013c8c00000000000000000000000000000002791800000000000000000000000000000004f2300000000000000000000000000000000,0x9f25c000000000000001c0000000000000013e33808000000000000180000000000000027c4300000000000000030000000000000004f86200000000000000020000000000000009ed3c1c1c1c1c0000001c1c1c1c0c00000013d3b8383838180000003838383808000000279b707070701000000070707030000000004f23e0e0e02000000000e0e0e00000000000,0x9f30000000000000000000000000000000013e60000000000000000000000000000000027cc000000000000000000000000000000004f98000000000000000000000000000000009f30000000000000000000000000000000013e60000000000000000000000000000000027cc000000000000000000000000000000004f9800000000000000000000000000000000,0x9f30000000000000000000000000000000013e60000000000000000000000000000000027cc000000000000000000000000000000004f98000000000000000000000000000000009f30000000000000000000000000000000013e60000000000000000000000000000000027cc000000000000000000000000000000004f9800000000000000000000000000000000,0x9f30000000000000000000000000000000013e60000000000000000000000000000000027cc000000000000000000000000000000004f98000000000000000000000000000000009f30000000000000000000000000000000013e60000000000000000000000000000000027cc000000000000000000000000000000004f9800000000000000000000000000000000,0xa02980400000000000018040000000000001403700800000000000030180000000000002803603000000000000060100000000000005001c02000000000000040200000000000009fc5c1c1c1c180808001c1c1c1c1808000013f1b838383830100000383838381000000027d6f07070702000000070707070000000004f98e0e0e06000000000e0e0e02000000000,0xa0340000000000000000000000000000000140680000000000000000000000000000000280d00000000000000000000000000000000501a00000000000000000000000000000000a0340000000000000000000000000000000140680000000000000000000000000000000280d00000000000000000000000000000000501a00000000000000000000000000000000,0xa0340000000000000000000000000000000140680000000000000000000000000000000280d00000000000000000000000000000000501a00000000000000000000000000000000a0340000000000000000000000000000000140680000000000000000000000000000000280d00000000000000000000000000000000501a00000000000000000000000000000000,0xa0340000000000000000000000000000000140680000000000000000000000000000000280d00000000000000000000000000000000501a00000000000000000000000000000000a0340000000000000000000000000000000140680000000000000000000000000000000280d00000000000000000000000000000000501a00000000000000000000000000000000,0xa14101800000000000010180000000000001426a0300000000000002030000000000000284a40600000000000004060000000000000509080400000000000008040000000000000a0dbc1c1c18181818081c1c1c1818180808141338383830303010103838383030101010281870707060602020007070706020200000501ae0e0e0c040000000e0e0e04000000000,0xa14c000000000000000000000000000000014298000000000000000000000000000000028530000000000000000000000000000000050a600000000000000000000000000000000a14c000000000000000000000000000000014298000000000000000000000000000000028530000000000000000000000000000000050a600000000000000000000000000000000,0xa14c000000000000000000000000000000014298000000000000000000000000000000028530000000000000000000000000000000050a600000000000000000000000000000000a14c000000000000000000000000000000014298000000000000000000000000000000028530000000000000000000000000000000050a600000000000000000000000000000000,0xa14c000000000000000000000000000000014298000000000000000000000000000000028530000000000000000000000000000000050a600000000000000000000000000000000a14c000000000000000000000000000000014298000000000000000000000000000000028530000000000000000000000000000000050a600000000000000000000000000000000,0xa2440100000000000000010000000000000144800200000000000000020000000000000288f00400000000000000040000000000000511c00800000000000000080000000000000a1f98181818181818181818181818181818143730303030303030303030303030303030285fe060606060606020606060606060202050a6c0c0c0c0c0404040c0c0c0c040404040,0xa2480000000000000000000000000000000144900000000000000000000000000000000289200000000000000000000000000000000512400000000000000000000000000000000a2480000000000000000000000000000000144900000000000000000000000000000000289200000000000000000000000000000000512400000000000000000000000000000000,0xa2480000000000000000000000000000000144900000000000000000000000000000000289200000000000000000000000000000000512400000000000000000000000000000000a2480000000000000000000000000000000144900000000000000000000000000000000289200000000000000000000000000000000512400000000000000000000000000000000,0xa2480000000000000000000000000000000144900000000000000000000000000000000289200000000000000000000000000000000512400000000000000000000000000000000a2480000000000000000000000000000000144900000000000000000000000000000000289200000000000000000000000000000000512400000000000000000000000000000000,0xa334000000800000000000000080000000014660000001000000000000000100000000028cb00000020000000000000002000000000519400000040000000000000004000000000a2f1010181818181818101018181818181814572020303030303030202030303030303028a04040606060606060404060606060606051248080c0c0c0c0c0c08080c0c0c0c0c0c0,0xa338000000000000000000000000000000014670000000000000000000000000000000028ce00000000000000000000000000000000519c00000000000000000000000000000000a338000000000000000000000000000000014670000000000000000000000000000000028ce00000000000000000000000000000000519c00000000000000000000000000000000,0xa338000000000000000000000000000000014670000000000000000000000000000000028ce00000000000000000000000000000000519c00000000000000000000000000000000a338000000000000000000000000000000014670000000000000000000000000000000028ce00000000000000000000000000000000519c00000000000000000000000000000000,0xa338000000000000000000000000000000014670000000000000000000000000000000028ce00000000000000000000000000000000519c00000000000000000000000000000000a338000000000000000000000000000000014670000000000000000000000000000000028ce00000000000000000000000000000000519c00000000000000000000000000000000],
#[0xa382000000000000000000000000000000014704000000000000000000000000000000028e08000000000000000000000000000000051c100000000000000000000000000000000a36b8181800000000001818180000000000146b3030100000000000303000000000000028d260600000000000006060000000000000519cc0c0000000000000c0c0000000000000,0xa382000000000000000000000000000000014704000000000000000000000000000000028e08000000000000000000000000000000051c100000000000000000000000000000000a382000000000000000000000000000000014704000000000000000000000000000000028e08000000000000000000000000000000051c100000000000000000000000000000000,0xa382000000000000000000000000000000014704000000000000000000000000000000028e08000000000000000000000000000000051c100000000000000000000000000000000a382000000000000000000000000000000014704000000000000000000000000000000028e08000000000000000000000000000000051c100000000000000000000000000000000,0xa382000000000000000000000000000000014704000000000000000000000000000000028e08000000000000000000000000000000051c100000000000000000000000000000000a382000000000000000000000000000000014704000000000000000000000000000000028e08000000000000000000000000000000051c100000000000000000000000000000000,0xa3d00000000000000000000000000000000147a0000000000000000000000000000000028f40000000000000000000000000000000051e800000000000000000000000000000000a3b9818180000000000181818000000000014747030300000000000303010000000000028e4e060000000000000606000000000000051c1c0c0000000000000c0c0000000000000,0xa3d00000000000000000000000000000000147a0000000000000000000000000000000028f40000000000000000000000000000000051e800000000000000000000000000000000a3d00000000000000000000000000000000147a0000000000000000000000000000000028f40000000000000000000000000000000051e800000000000000000000000000000000,0xa3d00000000000000000000000000000000147a0000000000000000000000000000000028f40000000000000000000000000000000051e800000000000000000000000000000000a3d00000000000000000000000000000000147a0000000000000000000000000000000028f40000000000000000000000000000000051e800000000000000000000000000000000,0xa3d00000000000000000000000000000000147a0000000000000000000000000000000028f40000000000000000000000000000000051e800000000000000000000000000000000a3d00000000000000000000000000000000147a0000000000000000000000000000000028f40000000000000000000000000000000051e800000000000000000000000000000000,0xa4240000000000000000000000000000000148480000000000000000000000000000000290900000000000000000000000000000000521200000000000000000000000000000000a40b8181808000000001818180000000000147e7030300000000000303030000000000028f86060200000000000606000000000000051e8c0c0000000000000c0c0000000000000,0xa4240000000000000000000000000000000148480000000000000000000000000000000290900000000000000000000000000000000521200000000000000000000000000000000a4240000000000000000000000000000000148480000000000000000000000000000000290900000000000000000000000000000000521200000000000000000000000000000000,0xa4240000000000000000000000000000000148480000000000000000000000000000000290900000000000000000000000000000000521200000000000000000000000000000000a4240000000000000000000000000000000148480000000000000000000000000000000290900000000000000000000000000000000521200000000000000000000000000000000,0xa4240000000000000000000000000000000148480000000000000000000000000000000290900000000000000000000000000000000521200000000000000000000000000000000a4240000000000000000000000000000000148480000000000000000000000000000000290900000000000000000000000000000000521200000000000000000000000000000000,0xa4820000000000000000000000000000000149040000000000000000000000000000000292080000000000000000000000000000000524100000000000000000000000000000000a4658181818000000001818180800000000148970303010000000003030300000000000290d606060000000000060602000000000005212c0c0000000000000c0c0000000000000,0xa4820000000000000000000000000000000149040000000000000000000000000000000292080000000000000000000000000000000524100000000000000000000000000000000a4820000000000000000000000000000000149040000000000000000000000000000000292080000000000000000000000000000000524100000000000000000000000000000000,0xa4820000000000000000000000000000000149040000000000000000000000000000000292080000000000000000000000000000000524100000000000000000000000000000000a4820000000000000000000000000000000149040000000000000000000000000000000292080000000000000000000000000000000524100000000000000000000000000000000,0xa4820000000000000000000000000000000149040000000000000000000000000000000292080000000000000000000000000000000524100000000000000000000000000000000a4820000000000000000000000000000000149040000000000000000000000000000000292080000000000000000000000000000000524100000000000000000000000000000000,0xa4ec0000000000000000000000000000000149d80000000000000000000000000000000293b00000000000000000000000000000000527600000000000000000000000000000000a4cd81818180000000018181818000000001495f03030300000000030303010000000002925606060200000000060606000000000005241c0c0400000000000c0c0000000000000,0xa4ec0000000000000000000000000000000149d80000000000000000000000000000000293b00000000000000000000000000000000527600000000000000000000000000000000a4ec0000000000000000000000000000000149d80000000000000000000000000000000293b00000000000000000000000000000000527600000000000000000000000000000000,0xa4ec0000000000000000000000000000000149d80000000000000000000000000000000293b00000000000000000000000000000000527600000000000000000000000000000000a4ec0000000000000000000000000000000149d80000000000000000000000000000000293b00000000000000000000000000000000527600000000000000000000000000000000,0xa4ec0000000000000000000000000000000149d80000000000000000000000000000000293b00000000000000000000000000000000527600000000000000000000000000000000a4ec0000000000000000000000000000000149d80000000000000000000000000000000293b00000000000000000000000000000000527600000000000000000000000000000000,0xa56a800000000000000080000000000000014acb000000000000000100000000000000029582000000000000000200000000000000052ae40000000000000004000000000000000a53b818181010100000181818101000000014a3b03030202000000030303020000000002940e06060400000000060606000000000005276c0c0c00000000000c0c0400000000000,0xa56e000000000000000000000000000000014adc0000000000000000000000000000000295b8000000000000000000000000000000052b700000000000000000000000000000000a56e000000000000000000000000000000014adc0000000000000000000000000000000295b8000000000000000000000000000000052b700000000000000000000000000000000,0xa56e000000000000000000000000000000014adc0000000000000000000000000000000295b8000000000000000000000000000000052b700000000000000000000000000000000a56e000000000000000000000000000000014adc0000000000000000000000000000000295b8000000000000000000000000000000052b700000000000000000000000000000000,0xa56e000000000000000000000000000000014adc0000000000000000000000000000000295b8000000000000000000000000000000052b700000000000000000000000000000000a56e000000000000000000000000000000014adc0000000000000000000000000000000295b8000000000000000000000000000000052b700000000000000000000000000000000,0xa5fd000000000000000100000000000000014bf20000000000000002000000000000000297d4000000000000000400000000000000052f880000000000000008000000000000000a5c9818101010101010181810101010101014b47030202020202020303020202020200029616060404040400000606040404000000052b7c0c0808000000000c0c0800000000000,0xa600000000000000000000000000000000014c000000000000000000000000000000000298000000000000000000000000000000000530000000000000000000000000000000000a600000000000000000000000000000000014c000000000000000000000000000000000298000000000000000000000000000000000530000000000000000000000000000000000,0xa600000000000000000000000000000000014c000000000000000000000000000000000298000000000000000000000000000000000530000000000000000000000000000000000a600000000000000000000000000000000014c000000000000000000000000000000000298000000000000000000000000000000000530000000000000000000000000000000000,0xa600000000000000000000000000000000014c000000000000000000000000000000000298000000000000000000000000000000000530000000000000000000000000000000000a600000000000000000000000000000000014c000000000000000000000000000000000298000000000000000000000000000000000530000000000000000000000000000000000,0xa680000000000000000000000000000000014d00000000000000000000000000000000029a000000000000000000000000000000000534000000000000000000000000000000000a661010101010101010101010101010101014c820202020202020202020202020202020298840404040404040404040404040404040530080808080808080808080808080808080,0xa680000000000000000000000000000000014d00000000000000000000000000000000029a000000000000000000000000000000000534000000000000000000000000000000000a680000000000000000000000000000000014d00000000000000000000000000000000029a000000000000000000000000000000000534000000000000000000000000000000000,0xa680000000000000000000000000000000014d00000000000000000000000000000000029a000000000000000000000000000000000534000000000000000000000000000000000a680000000000000000000000000000000014d00000000000000000000000000000000029a000000000000000000000000000000000534000000000000000000000000000000000,0xa680000000000000000000000000000000014d00000000000000000000000000000000029a000000000000000000000000000000000534000000000000000000000000000000000a680000000000000000000000000000000014d00000000000000000000000000000000029a000000000000000000000000000000000534000000000000000000000000000000000],
#[0xa694000000000000000000000000000000014d28000000000000000000000000000000029a500000000000000000000000000000000534a00000000000000000000000000000000a68d010000000000000101000000000000014d12000000000000000200000000000000029a140000000000000004000000000000000534080000000000000008000000000000000,0xa694000000000000000000000000000000014d28000000000000000000000000000000029a500000000000000000000000000000000534a00000000000000000000000000000000a694000000000000000000000000000000014d28000000000000000000000000000000029a500000000000000000000000000000000534a00000000000000000000000000000000,0xa694000000000000000000000000000000014d28000000000000000000000000000000029a500000000000000000000000000000000534a00000000000000000000000000000000a694000000000000000000000000000000014d28000000000000000000000000000000029a500000000000000000000000000000000534a00000000000000000000000000000000,0xa694000000000000000000000000000000014d28000000000000000000000000000000029a500000000000000000000000000000000534a00000000000000000000000000000000a694000000000000000000000000000000014d28000000000000000000000000000000029a500000000000000000000000000000000534a00000000000000000000000000000000,0xa6aa000000000000000000000000000000014d54000000000000000000000000000000029aa80000000000000000000000000000000535500000000000000000000000000000000a6a3010000000000000101000000000000014d3a020000000000000200000000000000029a640000000000000004000000000000000534a80000000000000008000000000000000,0xa6aa000000000000000000000000000000014d54000000000000000000000000000000029aa80000000000000000000000000000000535500000000000000000000000000000000a6aa000000000000000000000000000000014d54000000000000000000000000000000029aa80000000000000000000000000000000535500000000000000000000000000000000,0xa6aa000000000000000000000000000000014d54000000000000000000000000000000029aa80000000000000000000000000000000535500000000000000000000000000000000a6aa000000000000000000000000000000014d54000000000000000000000000000000029aa80000000000000000000000000000000535500000000000000000000000000000000,0xa6aa000000000000000000000000000000014d54000000000000000000000000000000029aa80000000000000000000000000000000535500000000000000000000000000000000a6aa000000000000000000000000000000014d54000000000000000000000000000000029aa80000000000000000000000000000000535500000000000000000000000000000000,0xa6c2000000000000000000000000000000014d84000000000000000000000000000000029b080000000000000000000000000000000536100000000000000000000000000000000a6bb010000000000000101000000000000014d66020000000000000202000000000000029abc0000000000000004000000000000000535580000000000000008000000000000000,0xa6c2000000000000000000000000000000014d84000000000000000000000000000000029b080000000000000000000000000000000536100000000000000000000000000000000a6c2000000000000000000000000000000014d84000000000000000000000000000000029b080000000000000000000000000000000536100000000000000000000000000000000,0xa6c2000000000000000000000000000000014d84000000000000000000000000000000029b080000000000000000000000000000000536100000000000000000000000000000000a6c2000000000000000000000000000000014d84000000000000000000000000000000029b080000000000000000000000000000000536100000000000000000000000000000000,0xa6c2000000000000000000000000000000014d84000000000000000000000000000000029b080000000000000000000000000000000536100000000000000000000000000000000a6c2000000000000000000000000000000014d84000000000000000000000000000000029b080000000000000000000000000000000536100000000000000000000000000000000,0xa6de000000000000000000000000000000014dbc000000000000000000000000000000029b780000000000000000000000000000000536f00000000000000000000000000000000a6d5010100000000000101000000000000014d9a020000000000000202000000000000029b1c0400000000000004000000000000000536180000000000000008000000000000000,0xa6de000000000000000000000000000000014dbc000000000000000000000000000000029b780000000000000000000000000000000536f00000000000000000000000000000000a6de000000000000000000000000000000014dbc000000000000000000000000000000029b780000000000000000000000000000000536f00000000000000000000000000000000,0xa6de000000000000000000000000000000014dbc000000000000000000000000000000029b780000000000000000000000000000000536f00000000000000000000000000000000a6de000000000000000000000000000000014dbc000000000000000000000000000000029b780000000000000000000000000000000536f00000000000000000000000000000000,0xa6de000000000000000000000000000000014dbc000000000000000000000000000000029b780000000000000000000000000000000536f00000000000000000000000000000000a6de000000000000000000000000000000014dbc000000000000000000000000000000029b780000000000000000000000000000000536f00000000000000000000000000000000,0xa700000000000000000000000000000000014e00000000000000000000000000000000029c000000000000000000000000000000000538000000000000000000000000000000000a6f5010100000000000101010000000000014dd6020200000000000202000000000000029b8c0400000000000004040000000000000536f80000000000000008000000000000000,0xa700000000000000000000000000000000014e00000000000000000000000000000000029c000000000000000000000000000000000538000000000000000000000000000000000a700000000000000000000000000000000014e00000000000000000000000000000000029c000000000000000000000000000000000538000000000000000000000000000000000,0xa700000000000000000000000000000000014e00000000000000000000000000000000029c000000000000000000000000000000000538000000000000000000000000000000000a700000000000000000000000000000000014e00000000000000000000000000000000029c000000000000000000000000000000000538000000000000000000000000000000000,0xa700000000000000000000000000000000014e00000000000000000000000000000000029c000000000000000000000000000000000538000000000000000000000000000000000a700000000000000000000000000000000014e00000000000000000000000000000000029c000000000000000000000000000000000538000000000000000000000000000000000,0xa728000000000000000000000000000000014e50000000000000000000000000000000029ca00000000000000000000000000000000539400000000000000000000000000000000a71d010100000000000101010000000000014e22020200000000000202020000000000029c1c0404000000000004040000000000000538080800000000000008000000000000000,0xa728000000000000000000000000000000014e50000000000000000000000000000000029ca00000000000000000000000000000000539400000000000000000000000000000000a728000000000000000000000000000000014e50000000000000000000000000000000029ca00000000000000000000000000000000539400000000000000000000000000000000,0xa728000000000000000000000000000000014e50000000000000000000000000000000029ca00000000000000000000000000000000539400000000000000000000000000000000a728000000000000000000000000000000014e50000000000000000000000000000000029ca00000000000000000000000000000000539400000000000000000000000000000000,0xa728000000000000000000000000000000014e50000000000000000000000000000000029ca00000000000000000000000000000000539400000000000000000000000000000000a728000000000000000000000000000000014e50000000000000000000000000000000029ca00000000000000000000000000000000539400000000000000000000000000000000,0xa748000000000000000000000000000000014e90000000000000000000000000000000029d20000000000000000000000000000000053a400000000000000000000000000000000a741010000000000000101000000000000014e72020000000000000202000000000000029cc40400000000000004040000000000000539480800000000000008080000000000000,0xa748000000000000000000000000000000014e90000000000000000000000000000000029d20000000000000000000000000000000053a400000000000000000000000000000000a748000000000000000000000000000000014e90000000000000000000000000000000029d20000000000000000000000000000000053a400000000000000000000000000000000,0xa748000000000000000000000000000000014e90000000000000000000000000000000029d20000000000000000000000000000000053a400000000000000000000000000000000a748000000000000000000000000000000014e90000000000000000000000000000000029d20000000000000000000000000000000053a400000000000000000000000000000000,0xa748000000000000000000000000000000014e90000000000000000000000000000000029d20000000000000000000000000000000053a400000000000000000000000000000000a748000000000000000000000000000000014e90000000000000000000000000000000029d20000000000000000000000000000000053a400000000000000000000000000000000,0xa758000000000000000000000000000000014eb0000000000000000000000000000000029d60000000000000000000000000000000053ac00000000000000000000000000000000a755000000000000000100000000000000014ea2000000000000000200000000000000029d34000000000000000400000000000000053a480000000000000008000000000000000,0xa758000000000000000000000000000000014eb0000000000000000000000000000000029d60000000000000000000000000000000053ac00000000000000000000000000000000a758000000000000000000000000000000014eb0000000000000000000000000000000029d60000000000000000000000000000000053ac00000000000000000000000000000000,0xa758000000000000000000000000000000014eb0000000000000000000000000000000029d60000000000000000000000000000000053ac00000000000000000000000000000000a758000000000000000000000000000000014eb0000000000000000000000000000000029d60000000000000000000000000000000053ac00000000000000000000000000000000,0xa758000000000000000000000000000000014eb0000000000000000000000000000000029d60000000000000000000000000000000053ac00000000000000000000000000000000a758000000000000000000000000000000014eb0000000000000000000000000000000029d60000000000000000000000000000000053ac00000000000000000000000000000000],
#[0xa8b000000000000000000000000000000001516000000000000000000000000000000002a2c00000000000000000000000000000000540b010101010181c1e0ffffffffffffffffa814000000000000000000000000000001015014000000000000030000000000000003829fd8000000000000078000000000000407c53ac00000000c0e0f0fcffffffffffffffff,0xaa2800000000000000000000000000000001545000000000000000000000000000000002a830080808080808080008080808080808054af0707070707070706ffffffffffffffffa95e0000000000000000000000000000000152bc00000000000000000000000000000002a540000000000000000008080808080808054580303030303030382ffffffffffffffff,0xac060000000000000000000000000000000157d404040404040404000404040404040402af00080808080808080018181818181818055810f0f0f0f0f0f0f0effffffffffffffffab020000000000000000000000000000000155e800000000000000000404040404040402ab600808080808080800080808080808080551407070707070f0706ffffffffffffffff,0xae64020202020202020002020202020202015c9004040404040404000404040404040402b800181818181818180038383838383838256933f3f3f3f3f3f1f1effffffffffffffffad180000000000000000020202020202020159f804040404040404000404040404040402b348080808080808080018181818181818056031f1f1f1f1f1f1f0effffffffffffffff,0xaf0a000000000000000000000000000000015e1400000000000000000000000000000002bc280000000000000000000000000000000575c01010101010100007f3f3f1f0f0f0700aeb8000000000000000000000000000000015d7000000000000000000000000000000002bae00000000000000000000000000000000574000000000000000003f1f1f0f07070300,0xb02200000000000000000000000000000001604400000000000000000000000000000002c028080808080808000008080808080800057c20707070707070200ffffff7f3f3f1f00af84000000000000000000000000000000015f0800000000000000000000000000000002bde0000000000000000008080808080800057850303030303030200ff7f7f3f1f1f0f00,0xb1b600000000000000000000000000000001633c04040404040400000404040404040002c5e80808080808080000181818181818000586c0f0f0f0f0f0f0600ffffffffffff7f00b0d800000000000000000000000000000001619800000000000000000404040404040002c2d00808080808080000080808080808000581107070f0707070600ffffffff7f7f3f00,0xb3b602020202020200000202020202020001673c04040404040400000404040404040002cd80181818181818000038383838383820059563f1f1f1f1f1f0e00ffffffffffffff00b2a000000000000000000202020202020001651004040404040400000404040404040002c990080808080808000018181818181800058db1f1f1f1f0f0f0e00ffffffffffffff00,0xb42400000000000000000000000000000001684800000000000000000000000000000002d090000000000000000000000000000000059f701010101010000001f0f0f0707070000b3ee0000000000000000000000000000000167dc00000000000000000000000000000002cfb8000000000000000000000000000000059e700000000000000000f07070303030000,0xb4f40000000000000000000000000000000169e800000000000000000000000000000002d38008080808080000000808080808000005a3e07070707070200007f3f3f1f1f1f0000b47c0000000000000000000000000000000168f800000000000000000000000000000002d1c800000000000000000808080808000005a1203030303030200003f1f1f0f0f0f0000,0xb63c000000000000000000000000000000016c5004040404040000000404040404000002d82808080808080000001818181818000005ac20f0f0f0f0f060000ffffff7f7f7f0000b584000000000000000000000000000000016af400000000000000000404040404000002d59808080808080000000808080808000005a7a0707070707060000ff7f7f3f3f3f0000,0xb7e4020202020200000002020202020000016fa004040404040000000404040404000002de7018181818180000003838383838200005b841f1f1f0f0f0e0000ffffffffffff0000b6fe000000000000000002020202020000016dd404040404040000000404040404000002db3008080808080000001818181818000005b1e1f0f0f0f0f0e0000ffffffffffff0000,0xb83600000000000000000000000000000001706c00000000000000000000000000000002e0d800000000000000000000000000000005c0701010101000000000f07070707000000b80e00000000000000000000000000000001701c00000000000000000000000000000002e03800000000000000000000000000000005bfc00000000000000000703030303000000,0xb8d80000000000000000000000000000000171b000000000000000000000000000000002e32008080808000000000808080800000005c3d07070707020000003f1f1f1f1f000000b87a0000000000000000000000000000000170f400000000000000000000000000000002e1c800000000000000000808080800000005c1b03030303020000001f0f0f0f0f000000,0xb9dc00000000000000000000000000000001739804040404000000000404040400000002e6d008080808000000001818181800000005ca50f0f0f0706000000ff7f7f7f7f000000b94a00000000000000000000000000000001728400000000000000000404040400000002e4c808080808000000000808080800000005c6c07070707060000007f3f3f3f3f000000,0xbb3402020202000000000202020200000001764804040404000000000404040400000002ebe818181818000000003838383820000005d411f0f0f0f0e000000ffffffffff000000ba7a0000000000000000020202020000000174d404040404000000000404040400000002e94808080808000000001818181800000005cee0f0f0f0f0e000000ffffffffff000000,0xbb720000000000000000000000000000000176e400000000000000000000000000000002edc800000000000000000000000000000005daa01010100000000000707070700000000bb540000000000000000000000000000000176a800000000000000000000000000000002ed5000000000000000000000000000000005da200000000000000000303030300000000,0xbbec0000000000000000000000000000000177d800000000000000000000000000000002ef8008080800000000000808080000000005dd307070302000000001f1f1f1f00000000bba600000000000000000000000000000001774c00000000000000000000000000000002ee8000000000000000000808080000000005db903030302000000000f0f0f0f00000000,0xbcb200000000000000000000000000000001794c04040400000000000404040000000002f25008080800000000001818180000000005e220f070706000000007f7f7f7f00000000bc4400000000000000000000000000000001787c00000000000000000404040000000002f0c808080800000000000808080000000005df607070706000000003f3f3f3f00000000,0xbdbe020202000000000002020200000000017b6404040400000000000404040000000002f64818181800000000003838382000000005e9a0f0f0f0e00000000ffffffff00000000bd2e000000000000000002020200000000017a4404040400000000000404040000000002f44008080800000000001818180000000005e590f0f0f0e00000000ffffffff00000000,0xbdec000000000000000000000000000000017bd800000000000000000000000000000002f7b000000000000000000000000000000005eeb01010000000000000707070000000000bdd6000000000000000000000000000000017bac00000000000000000000000000000002f75800000000000000000000000000000005ee500000000000000000303030000000000,0xbe44000000000000000000000000000000017c8800000000000000000000000000000002f8f008080000000000000808000000000005f0907030200000000001f1f1f0000000000be12000000000000000000000000000000017c2400000000000000000000000000000002f83800000000000000000808000000000005ef603030200000000000f0f0f0000000000,0xbed2000000000000000000000000000000017d9404040000000000000404000000000002faf808080000000000001818000000000005f4207070600000000007f7f7f0000000000be84000000000000000000000000000000017d0000000000000000000404000000000002f9e008080000000000000808000000000005f2207070600000000003f3f3f0000000000,0xbf94020200000000000002020000000000017f1804040000000000000404000000000002fdd818180000000000003838200000000005f980f0f0e0000000000ffffff0000000000bf2c000000000000000002020000000000017e4804040000000000000404000000000002fc6008080000000000001818000000000005f690f0f0e0000000000ffffff0000000000,0xbfb2000000000000000000000000000000017f6400000000000000000000000000000002fec800000000000000000000000000000005fd201000000000000000707000000000000bfa4000000000000000000000000000000017f4800000000000000000000000000000002fe9000000000000000000000000000000005fce00000000000000000303000000000000,0xbfe8000000000000000000000000000000017fd000000000000000000000000000000002ff9008000000000000000800000000000005fe503020000000000001f1f000000000000bfca000000000000000000000000000000017f9400000000000000000000000000000002ff2000000000000000000800000000000005fd903020000000000000f0f000000000000,0xc0400000000000000000000000000000000180780400000000000000040000000000000300d80800000000000000180000000000000600807060000000000007f7f000000000000c01000000000000000000000000000000001801c00000000000000000400000000000003002808000000000000000800000000000005ff407060000000000003f3f000000000000,0xc0b80200000000000000020000000000000181680400000000000000040000000000000302a01800000000000000382000000000000603d0f0e000000000000ffff000000000000c0780000000000000000020000000000000180e80400000000000000040000000000000301b8080000000000000018000000000000060200f0e000000000000ffff000000000000,0xc0c600000000000000000000000000000001818c0000000000000000000000000000000303180000000000000000000000000000000606000000000000000000700000000000000c0c00000000000000000000000000000000181800000000000000000000000000000000303000000000000000000000000000000000605e00000000000000000300000000000000,0xc0dc0000000000000000000000000000000181b80000000000000000000000000000000303700000000000000000000000000000000606802000000000000001f00000000000000c0d00000000000000000000000000000000181a00000000000000000000000000000000303400000000000000000000000000000000606302000000000000000f00000000000000,0xc0fe0000000000000000000000000000000181fc0000000000000000000000000000000303f80000000000000000000000000000000607606000000000000007f00000000000000c0ec0000000000000000000000000000000181d80000000000000000000000000000000303b00000000000000000000000000000000606e06000000000000003f00000000000000,0xc12c0000000000000000000000000000000182580000000000000000000000000000000304a80000000000000000200000000000000608a0e00000000000000ff00000000000000c1140000000000000000000000000000000182280000000000000000000000000000000304500000000000000000000000000000000607f0e00000000000000ff00000000000000],
#[0xc4d6000002060e1e1e1c00000002060e0e1d895400020000040c1c1a0202030302040c1b10f70707070707060c178787878787c787061b6fcfcfcfcfcfcfcfcfefefefefefefefec2dd0181c1e1f1f9fdff0181c1e1f1f9fdff849a030383c3e3f3fbfe030383c3e3f3fbff06f406070787c7e7f7fc06070787c7e7f7fe09680c0e0f0f8fcfeff80c0e0f0f8fcfeff,0xc62e000000000200000000000000000000018c5c0000000000000000000000000000000318b8000000000000000000000000000000062e2808080808080e0f0f8f8f8f8f8f8f8f8c5b8000000020202040000000000020200018b6c0000000000040000000000000000000316a000000000000000040404040404040006288e0e0e0e0e0e0f8f8fcfcfcfcfcfcfcfc,0xc6b0000000000000000000000000000000018d60000000000000000000000000000000031ac00000000000000000000000000000000633d00000000000080c0e0e0e0e0e0e0e0e0c67a000000000000000000000000000000018cf40000000000000000000000000000000319e800000000000000000000000000000006318000000000000c0e0f0f0f0f0f0f0f0f0,0xc6e2000000000000000000000000000000018dc4000000000000000000000000000000031b880000000000000000000000000000000636900000000000000008080808080808080c6d2000000000000000000000000000000018da4000000000000000000000000000000031b48000000000000000000000000000000063580000000000000080c0c0c0c0c0c0c0c0,0xc762000000000000040000000000000004018ec4000000000000000000000000000000031d140604000000000004060707810000000637180c0e0f0f8fc000080c0e0f0f8fcfe00c6e2000000000000000000000000000000018dc4000000000000000000000000000000031b880000000000000000000000000000000637100000000000000000000000000000000,0xc84a000000000000000000000000000000019094000000000000000000000000000000032128000000000000000000000000000000063f780808080e0f00000f8f8f8f8f8f8f800c7ee000000000000000000000000000000018fdc000000000000000000000000000000031f98000000000000000404040400000000063b3e0e0e0e0f8f80000fcfcfcfcfcfcfc00,0xc8b40000000000000000000000000000000191680000000000000000000000000000000322d0000000000000000000000000000000064440000000000800000e0e0e0e0e0e0e000c888000000000000000000000000000000019110000000000000000000000000000000032220000000000000000000000000000000064250000000080c00000f0f0f0f0f0f0f000,0xc8de0000000000000000000000000000000191bc0000000000000000000000000000000323780000000000000000000000000000000646800000000000000008080808080808000c8d00000000000000000000000000000000191a00000000000000000000000000000000323400000000000000000000000000000000645a0000000000000000c0c0c0c0c0c0c000,0xc8de0000000000000000000000000000000191bc0000000000000000000000000000000323780000000000000000000000000000000646f00000000000000000000000000000000c8de0000000000000000000000000000000191bc0000000000000000000000000000000323780000000000000000000000000000000646f00000000000000000000000000000000,0xc9740000000000000000000000000000000192e80000000000000000000000000000000325d0000000000000000000000000000000064908080e0e0f0000000f8f8f8f8f8f80000c9200000000000000000000000000000000192400000000000000000000000000000000324780000000000000004000000000000000646f80c0e0303800000080c0e0f0f8fc0000,0xc9d40000000000000000000000000000000193a8000000000000000000000000000000032750000000000000000000000000000000064d70000000080000000e0e0e0e0e0e00000c9ae00000000000000000000000000000001935c0000000000000000000000000000000326b8000000000000000000000000000000064ba00008080e0000000f0f0f0f0f0f00000,0xc9f80000000000000000000000000000000193f00000000000000000000000000000000327e0000000000000000000000000000000064f600000000000000008080808080800000c9ec0000000000000000000000000000000193d80000000000000000000000000000000327b0000000000000000000000000000000064ea0000000000000000c0c0c0c0c0c00000,0xc9f80000000000000000000000000000000193f00000000000000000000000000000000327e0000000000000000000000000000000064fc00000000000000000000000000000000c9f80000000000000000000000000000000193f00000000000000000000000000000000327e0000000000000000000000000000000064fc00000000000000000000000000000000,0xca2600000000000000000000000000000001944c000000000000000000000000000000032898000000000000000000000000000000064fc80c0e0300000000080c0e0f0f8000000c9f80000000000000000000000000000000193f00000000000000000000000000000000327e0000000000000000000000000000000064fc00000000000000000000000000000000,0xca7e0000000000000000000000000000000194fc0000000000000000000000000000000329f80000000000000000000000000000000652d000080c000000000e0e0e0e0e0000000ca5a0000000000000000000000000000000194b4000000000000000000000000000000032968000000000000000000000000000000065138080c06000000000f0f0f0f0f0000000,0xca9c000000000000000000000000000000019538000000000000000000000000000000032a700000000000000000000000000000000654900000000000000008080808080000000ca92000000000000000000000000000000019524000000000000000000000000000000032a480000000000000000000000000000000653f0000000000000000c0c0c0c0c0000000,0xca9c000000000000000000000000000000019538000000000000000000000000000000032a700000000000000000000000000000000654e00000000000000000000000000000000ca9c000000000000000000000000000000019538000000000000000000000000000000032a700000000000000000000000000000000654e00000000000000000000000000000000,0xca9c000000000000000000000000000000019538000000000000000000000000000000032a700000000000000000000000000000000654e00000000000000000000000000000000ca9c000000000000000000000000000000019538000000000000000000000000000000032a700000000000000000000000000000000654e00000000000000000000000000000000,0xcad40000000000000000000000000000000195a8000000000000000000000000000000032b500000000000000000000000000000000655b0080c00000000000e0e0e0e000000000cab600000000000000000000000000000001956c000000000000000000000000000000032ad80000000000000000000000000000000654e804020000000000080c0e0f000000000,0xcaee0000000000000000000000000000000195dc000000000000000000000000000000032bb80000000000000000000000000000000657300000000000000008080808000000000cae60000000000000000000000000000000195cc000000000000000000000000000000032b980000000000000000000000000000000656a0000800000000000c0c0c0c000000000,0xcaee0000000000000000000000000000000195dc000000000000000000000000000000032bb80000000000000000000000000000000657700000000000000000000000000000000caee0000000000000000000000000000000195dc000000000000000000000000000000032bb80000000000000000000000000000000657700000000000000000000000000000000,0xcaee0000000000000000000000000000000195dc000000000000000000000000000000032bb80000000000000000000000000000000657700000000000000000000000000000000caee0000000000000000000000000000000195dc000000000000000000000000000000032bb80000000000000000000000000000000657700000000000000000000000000000000,0xcafe0000000000000000000000000000000195fc000000000000000000000000000000032bf800000000000000000000000000000006577804000000000000080c0e00000000000caee0000000000000000000000000000000195dc000000000000000000000000000000032bb80000000000000000000000000000000657700000000000000000000000000000000,0xcb12000000000000000000000000000000019624000000000000000000000000000000032c480000000000000000000000000000000658600000000000000008080800000000000cb0c000000000000000000000000000000019618000000000000000000000000000000032c300000000000000000000000000000000657f0080000000000000c0c0c00000000000,0xcb12000000000000000000000000000000019624000000000000000000000000000000032c480000000000000000000000000000000658900000000000000000000000000000000cb12000000000000000000000000000000019624000000000000000000000000000000032c480000000000000000000000000000000658900000000000000000000000000000000,0xcb12000000000000000000000000000000019624000000000000000000000000000000032c480000000000000000000000000000000658900000000000000000000000000000000cb12000000000000000000000000000000019624000000000000000000000000000000032c480000000000000000000000000000000658900000000000000000000000000000000,0xcb12000000000000000000000000000000019624000000000000000000000000000000032c480000000000000000000000000000000658900000000000000000000000000000000cb12000000000000000000000000000000019624000000000000000000000000000000032c480000000000000000000000000000000658900000000000000000000000000000000,0xcb1e00000000000000000000000000000001963c000000000000000000000000000000032c780000000000000000000000000000000658d00000000000000008080000000000000cb1a000000000000000000000000000000019634000000000000000000000000000000032c6800000000000000000000000000000006589800000000000000080c0000000000000,0xcb1e00000000000000000000000000000001963c000000000000000000000000000000032c780000000000000000000000000000000658f00000000000000000000000000000000cb1e00000000000000000000000000000001963c000000000000000000000000000000032c780000000000000000000000000000000658f00000000000000000000000000000000,0xcb1e00000000000000000000000000000001963c000000000000000000000000000000032c780000000000000000000000000000000658f00000000000000000000000000000000cb1e00000000000000000000000000000001963c000000000000000000000000000000032c780000000000000000000000000000000658f00000000000000000000000000000000,0xcb1e00000000000000000000000000000001963c000000000000000000000000000000032c780000000000000000000000000000000658f00000000000000000000000000000000cb1e00000000000000000000000000000001963c000000000000000000000000000000032c780000000000000000000000000000000658f00000000000000000000000000000000,0xcb20000000000000000000000000000000019640000000000000000000000000000000032c800000000000000000000000000000000658f00000000000000008000000000000000cb1e00000000000000000000000000000001963c000000000000000000000000000000032c780000000000000000000000000000000658f00000000000000000000000000000000],
#[0xcea21e0e0e06060602061e0e0e06060602079cac3c1c1c0c0c0c040c3c1c1c0c0c0c040f38287838381818180818783838181818081e6cc0f070703030301031f0f0f0783e3f9ffcd09fefe7e3e1e0e0603fefe7e3e1e0e060398f3fdfcfc7c3c1c0c07fdfcfc7c3c1c0c072fa7fbf9f8f87838180ffbf9f8f87838180e590ff7f3f1f0f070301ffffffffffffffff,0xd0e4060606060206061e060606060206061fa1400c0c0c0c040c0c3c0c0c0c0c040c0c3f41701818181808181878181818180818187e807030303030103030f03030303010383ffcfca0e0606060602060e0e0606060602060f9f0c1c0c0c0c0c040c1c1c0c0c0c0c040c1f3d083818181818081838381818181808183e7770703030303010307070303030301e3ff,0xd3460606020606060e7e0606020606060e7fa5ec0c0c040c0c0c1cfc0c0c040c0c0c1cff4a9818180818181839f818180818181839fe928030301030303073f0303010303030fffd208060606020606063e060606020606063fa3800c0c0c040c0c0c7c0c0c0c040c0c0c7f45e018181808181818f818181808181818fe894030303010303031f03030301030307ff,0xd60c02060606060e1ffe02060606060e1fffab58040c0c0c0c1c3ffc040c0c0c0c1c3fff55300818181818387ff80818181818387ffea750103030303070fff0103030303071fffd4960602060606060efe0602060606060effa8840c040c0c0c0c1dfc0c040c0c0c0c1dff4fb81808181818183bf81808181818183bfe9cb030103030303077f0301030303030fff,0xd6d800000000000000000000000000000001adb0000000000000000000000000000000035b6000000000000000000000000000000006b6c00000000000000000000000000000000d6d800000000000000000000000000000001adb0000000000000000000000000000000035b5800000000000000000000000004000006b36000080c0e0f8fc0080c0e0f0f8fcfeff,0xd6d800000000000000000000000000000001adb0000000000000000000000000000000035b6000000000000000000000000000000006b6c00000000000000000000000000000000d6d800000000000000000000000000000001adb0000000000000000000000000000000035b6000000000000000000000000000000006b6c00000000000000000000000000000000,0xd6d800000000000000000000000000000001adb0000000000000000000000000000000035b6000000000000000000000000000000006b6c00000000000000000000000000000000d6d800000000000000000000000000000001adb0000000000000000000000000000000035b6000000000000000000000000000000006b6c00000000000000000000000000000000,0xd6d800000000000000000000000000000001adb0000000000000000000000000000000035b6000000000000000000000000000000006b6c00000000000000000000000000000000d6d800000000000000000000000000000001adb0000000000000000000000000000000035b6000000000000000000000000000000006b6c00000000000000000000000000000000,0xd74c00000000000000000000000000000001ae98000000000000000000000000000000035d2800000000000000000000000004000006b6c0080c0e0f0f8fc0080c0e0f0f8fcfeff]]
private def designDir (i : Nat) : Nat :=
  let word := (designDirData[i/256]!)[(i/8)%32]!
  (word >>> (143*(i%8))) % 0x800000000000000000000000000000000000

private def designSigData : Array (Array Nat) := #[#[0x91c11000000000000000000000000000000000000000000000000000000000000000000000000000000,0xb143100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x5200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x781400000002479c100000000001e2000000000c013000000000000000000000000000000000000000000000000000000000000000000000000000000,0x10200000000000000000000000000000000000005600000000001c20000000000016000000c2c14150000000000000000000000000000000000095e3,0x1849010000000000000000000000000000000000001220000000009d230000000004854000000000b053,0x92000000000000000000000000000000000000000,0x3200000000000000000000000000000000000000000000000000000000000000000,0x166000000000000000000000000000000000000000000000000000000000000000000000000000000,0x12600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x950400000000000000000000000000c2585e4d0301700000000002420000000000176000000000c134000000000000000000000000000000000000000,0xb6748e500000000000e600000000001f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276000b275ce301800000000002c6,0x920243500000000000360000000000282000000000903300000000002a2000000030aa81000000000000000000000000000000000000000000000000000000000000000000000000000000,0x16200000000000000000000000000000000000009600000000000000000000000000000000000a83400000000000000000000000000000000000809300000000058940000000006d63,0x91740000000000136000000000030200000001650e10000000000000000000000000000000000000e200000000000000000000000000000000000a99300000000000000000000000000],
#[0xb6a9195ce20370000000000000000000000000000000000002b2000000000010600000085b5905000000000020600081b4d0203800000000001b6,0x64e400000000000000000000000000000000000000000000000000000000000000000,0xb48400000000000c6000000000021200000002dae510000000000252000000000850300000000002d2000000000008600000000084c40000000005c830000005d330850000000004cc3,0xb4e300000000001920000000217d91000000000000000000000000000000000000000000000000000000000000000000000000000000,0x72000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xb200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x1e6,0x132000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022600000000000000000000000000,0xc258da285800000000000000000000000000000000000030600000000000000000000000000000000a6579a50000000000000000000000000000000000001a6,0x1820000000000000000000000000000000000002360000000009dc4b277dc5522857000000000b1f4000000000000000000000000000000000000256,0x2e6000000000000000000000000000000000000000000000000000000000000000000000000000000,0x2a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xba985e5918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xb6a89d552800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0],
#[0x296,0x1720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d600000000000000000000000000,0xbe6919246800000000000000000000000000000000000026600000000000000000000000000000000000ae04ae881b5912467000000000a1b4000000000024600000000000000000000000000,0x14200000000000000000000000000000000000019600000000000000000000000000000000aa675950000000000000000000000000000000000002f600000000000000000000000000,0x216000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x22200000000000b6000000000b87400000000000000000000000000000000000000000000000000000000000000000000000000000000000002281a100000000001a2000000000b8d3,0x50b30000006142c75000000000607300000000088b4000000000007600000000002e200000000088f3000000000026200000002eb261,0x68d4000000000000000000000000000000000000000,0x2f200000000001460000000008d8400000000001c60007dc50f1c4800000000001f600000089c54f500000000000f600000000002c200000000000000000000000000ba98da60d1c47,0x15200000000000000000000000000000000000a5a30000000000000000000000000000000000000d2000000000000000000000000000000000154cd1,0x27200000000000460000008df2845000000000715300000000054a40000000007ca300000000000000000000000000000000000a4440000000000000000000000000000000000000a6,0x20200000000000d6000000ba844d500000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa67100000000002920000000008c43],
#[0x98f40000000000000000000000000000000000002b6000ae860d2c280000000000286000000000000000000000000000000000000000000000000000000000000000000000000000000,0xbd4400000000001860000000000232be689d50f2c2700000000000000000000000000,0x116,0x15600000000000000000000000000,0x42000000000000000000000000000000000000000,0xa200000000000000000000000000000000000000000000000000000000000000000,0xf200000000000000000000000000000000000ac630000000004464000000000a11300000000001120000000000000000000000000000000001744f100000000000000000000000000,0x74240000000000000000000000000000000000099d300000000000000000000000000000000beb1825000000000002600000000001b2000000000006600000000000000000000000000,0x62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc2300000000001d200000002375b1,0x2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0xc1841,0xa202100000000000000000000000000]]
private def designSig (i : Nat) : Nat :=
  let word := (designSigData[i/192]!)[(i/12)%16]!
  (word >>> (52*(i%12))) % 0x10000000000000

private def designAct (s : State) (i : Nat) : State :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            ⟨s.a, s.b, s.c, s.d, s.e, s.f⟩
          else
            if i < 2 then
              ⟨-s.a, -s.b, -s.c, -s.d, -s.e, -s.f⟩
            else
              ⟨s.a, s.c, s.b, s.e, s.d, -s.f⟩
        else
          if i < 4 then
            ⟨-s.a, -s.c, -s.b, -s.e, -s.d, s.f⟩
          else
            if i < 5 then
              ⟨s.b, s.a, s.c, -s.d, s.f, s.e⟩
            else
              ⟨-s.b, -s.a, -s.c, s.d, -s.f, -s.e⟩
      else
        if i < 9 then
          if i < 7 then
            ⟨s.b, s.c, s.a, s.f, -s.d, -s.e⟩
          else
            if i < 8 then
              ⟨-s.b, -s.c, -s.a, -s.f, s.d, s.e⟩
            else
              ⟨s.c, s.a, s.b, -s.e, -s.f, s.d⟩
        else
          if i < 10 then
            ⟨-s.c, -s.a, -s.b, s.e, s.f, -s.d⟩
          else
            if i < 11 then
              ⟨s.c, s.b, s.a, -s.f, -s.e, -s.d⟩
            else
              ⟨-s.c, -s.b, -s.a, s.f, s.e, s.d⟩
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            ⟨-s.a, s.d, s.e, s.b, s.c, s.f⟩
          else
            if i < 14 then
              ⟨s.a, -s.d, -s.e, -s.b, -s.c, -s.f⟩
            else
              ⟨-s.a, s.e, s.d, s.c, s.b, -s.f⟩
        else
          if i < 16 then
            ⟨s.a, -s.e, -s.d, -s.c, -s.b, s.f⟩
          else
            if i < 17 then
              ⟨s.d, -s.a, s.e, -s.b, s.f, s.c⟩
            else
              ⟨-s.d, s.a, -s.e, s.b, -s.f, -s.c⟩
      else
        if i < 21 then
          if i < 19 then
            ⟨s.d, s.e, -s.a, s.f, -s.b, -s.c⟩
          else
            if i < 20 then
              ⟨-s.d, -s.e, s.a, -s.f, s.b, s.c⟩
            else
              ⟨s.e, -s.a, s.d, -s.c, -s.f, s.b⟩
        else
          if i < 22 then
            ⟨-s.e, s.a, -s.d, s.c, s.f, -s.b⟩
          else
            if i < 23 then
              ⟨s.e, s.d, -s.a, -s.f, -s.c, -s.b⟩
            else
              ⟨-s.e, -s.d, s.a, s.f, s.c, s.b⟩
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            ⟨-s.b, -s.d, s.f, s.a, s.c, s.e⟩
          else
            if i < 26 then
              ⟨s.b, s.d, -s.f, -s.a, -s.c, -s.e⟩
            else
              ⟨-s.b, s.f, -s.d, s.c, s.a, -s.e⟩
        else
          if i < 28 then
            ⟨s.b, -s.f, s.d, -s.c, -s.a, s.e⟩
          else
            if i < 29 then
              ⟨-s.d, -s.b, s.f, -s.a, s.e, s.c⟩
            else
              ⟨s.d, s.b, -s.f, s.a, -s.e, -s.c⟩
      else
        if i < 33 then
          if i < 31 then
            ⟨-s.d, s.f, -s.b, s.e, -s.a, -s.c⟩
          else
            if i < 32 then
              ⟨s.d, -s.f, s.b, -s.e, s.a, s.c⟩
            else
              ⟨s.f, -s.b, -s.d, -s.c, -s.e, s.a⟩
        else
          if i < 34 then
            ⟨-s.f, s.b, s.d, s.c, s.e, -s.a⟩
          else
            if i < 35 then
              ⟨s.f, -s.d, -s.b, -s.e, -s.c, -s.a⟩
            else
              ⟨-s.f, s.d, s.b, s.e, s.c, s.a⟩
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            ⟨-s.c, -s.e, -s.f, s.a, s.b, s.d⟩
          else
            if i < 38 then
              ⟨s.c, s.e, s.f, -s.a, -s.b, -s.d⟩
            else
              ⟨-s.c, -s.f, -s.e, s.b, s.a, -s.d⟩
        else
          if i < 40 then
            ⟨s.c, s.f, s.e, -s.b, -s.a, s.d⟩
          else
            if i < 41 then
              ⟨-s.e, -s.c, -s.f, -s.a, s.d, s.b⟩
            else
              ⟨s.e, s.c, s.f, s.a, -s.d, -s.b⟩
      else
        if i < 45 then
          if i < 43 then
            ⟨-s.e, -s.f, -s.c, s.d, -s.a, -s.b⟩
          else
            if i < 44 then
              ⟨s.e, s.f, s.c, -s.d, s.a, s.b⟩
            else
              ⟨-s.f, -s.c, -s.e, -s.b, -s.d, s.a⟩
        else
          if i < 46 then
            ⟨s.f, s.c, s.e, s.b, s.d, -s.a⟩
          else
            if i < 47 then
              ⟨-s.f, -s.e, -s.c, -s.d, -s.b, -s.a⟩
            else
              ⟨s.f, s.e, s.c, s.d, s.b, s.a⟩

private def designForward : Nat := 0x1b4b278763931e4e36c672d22d8d39c9b1e16c9c78d8b4e4
private def designInverse : Nat := 0x1b1e27362d394b4e87c68dc9637293d2b1e16c789cd8b4e4
private def designMap (table : Nat) (i : Fin 24) (j : Fin 4) : Fin 4 :=
  Fin.ofNat 4 (table >>> (8*i.val+2*j.val))
private theorem designInverseL : ∀ i : Fin 24, ∀ j : Fin 4,
    designMap designInverse i (designMap designForward i j) = j := by decide +kernel
private theorem designInverseR : ∀ i : Fin 24, ∀ j : Fin 4,
    designMap designForward i (designMap designInverse i j) = j := by decide +kernel
private def designPerm (i : Nat) : Equiv.Perm (Fin 4) :=
  { toFun := designMap designForward (Fin.ofNat 24 i),
    invFun := designMap designInverse (Fin.ofNat 24 i),
    left_inv := designInverseL _, right_inv := designInverseR _ }
private def designKey (s : State) (ch : Nat) : Nat :=
  if ch < 4 then
    if ch < 2 then
      if ch < 1 then
        0 + ((((((((((((0)*8 + (s.a.natAbs - 1)))*8 + (s.b.natAbs - 1)))*8 + (s.c.natAbs - 1)))*8 + (s.d.natAbs - 1)))*8 + (s.e.natAbs - 1)))*8 + (s.f.natAbs - 1))
      else
        262144 + ((((((((((0)*8 + (s.a.natAbs - 1)))*8 + (s.b.natAbs - 1)))*8 + (s.d.natAbs - 1)))*8 + (s.e.natAbs - 1)))*8 + (s.f.natAbs - 1))
    else
      if ch < 3 then
        294912 + ((((((((((((0)*8 + (s.a.natAbs - 1)))*8 + (s.b.natAbs - 1)))*8 + (s.c.natAbs - 1)))*8 + (s.d.natAbs - 1)))*8 + (s.e.natAbs - 1)))*8 + (s.f.natAbs - 1))
      else
        557056 + ((((((((((0)*8 + (s.a.natAbs - 1)))*8 + (s.b.natAbs - 1)))*8 + (s.c.natAbs - 1)))*8 + (s.d.natAbs - 1)))*8 + (s.f.natAbs - 1))
  else
    if ch < 6 then
      if ch < 5 then
        589824 + ((((((((((0)*8 + (s.a.natAbs - 1)))*8 + (s.b.natAbs - 1)))*8 + (s.c.natAbs - 1)))*8 + (s.e.natAbs - 1)))*8 + (s.f.natAbs - 1))
      else
        622592 + ((((((((0)*8 + (s.a.natAbs - 1)))*8 + (s.b.natAbs - 1)))*8 + (s.c.natAbs - 1)))*8 + (s.e.natAbs - 1))
    else
      if ch < 7 then
        626688 + ((((((((0)*8 + (s.a.natAbs - 1)))*8 + (s.c.natAbs - 1)))*8 + (s.d.natAbs - 1)))*8 + (s.f.natAbs - 1))
      else
        630784 + ((((((0)*8 + (s.a.natAbs - 1)))*8 + (s.c.natAbs - 1)))*8 + (s.e.natAbs - 1))

private def designDecode (key : Nat) : State :=

  if key < 262144 then
    let u := key - 0
    ⟨-((((u >>> 15) % 8 + 1 : Nat) : Int)), -((((u >>> 12) % 8 + 1 : Nat) : Int)), -((((u >>> 9) % 8 + 1 : Nat) : Int)), -((((u >>> 6) % 8 + 1 : Nat) : Int)), ((((u >>> 3) % 8 + 1 : Nat) : Int)), -((((u >>> 0) % 8 + 1 : Nat) : Int))⟩
  else

  if key < 294912 then
    let u := key - 262144
    ⟨-((((u >>> 12) % 8 + 1 : Nat) : Int)), -((((u >>> 9) % 8 + 1 : Nat) : Int)), 0, -((((u >>> 6) % 8 + 1 : Nat) : Int)), ((((u >>> 3) % 8 + 1 : Nat) : Int)), -((((u >>> 0) % 8 + 1 : Nat) : Int))⟩
  else

  if key < 557056 then
    let u := key - 294912
    ⟨-((((u >>> 15) % 8 + 1 : Nat) : Int)), -((((u >>> 12) % 8 + 1 : Nat) : Int)), ((((u >>> 9) % 8 + 1 : Nat) : Int)), -((((u >>> 6) % 8 + 1 : Nat) : Int)), -((((u >>> 3) % 8 + 1 : Nat) : Int)), -((((u >>> 0) % 8 + 1 : Nat) : Int))⟩
  else

  if key < 589824 then
    let u := key - 557056
    ⟨-((((u >>> 12) % 8 + 1 : Nat) : Int)), -((((u >>> 9) % 8 + 1 : Nat) : Int)), ((((u >>> 6) % 8 + 1 : Nat) : Int)), -((((u >>> 3) % 8 + 1 : Nat) : Int)), 0, -((((u >>> 0) % 8 + 1 : Nat) : Int))⟩
  else

  if key < 622592 then
    let u := key - 589824
    ⟨-((((u >>> 12) % 8 + 1 : Nat) : Int)), -((((u >>> 9) % 8 + 1 : Nat) : Int)), ((((u >>> 6) % 8 + 1 : Nat) : Int)), 0, -((((u >>> 3) % 8 + 1 : Nat) : Int)), -((((u >>> 0) % 8 + 1 : Nat) : Int))⟩
  else

  if key < 626688 then
    let u := key - 622592
    ⟨-((((u >>> 9) % 8 + 1 : Nat) : Int)), -((((u >>> 6) % 8 + 1 : Nat) : Int)), ((((u >>> 3) % 8 + 1 : Nat) : Int)), 0, -((((u >>> 0) % 8 + 1 : Nat) : Int)), 0⟩
  else

  if key < 630784 then
    let u := key - 626688
    ⟨-((((u >>> 9) % 8 + 1 : Nat) : Int)), 0, ((((u >>> 6) % 8 + 1 : Nat) : Int)), -((((u >>> 3) % 8 + 1 : Nat) : Int)), 0, -((((u >>> 0) % 8 + 1 : Nat) : Int))⟩
  else

    let u := key - 630784
    ⟨-((((u >>> 6) % 8 + 1 : Nat) : Int)), 0, ((((u >>> 3) % 8 + 1 : Nat) : Int)), 0, -((((u >>> 0) % 8 + 1 : Nat) : Int)), 0⟩

private def designRow (i : Nat) : State := designDecode (designWord i / 32)
private def designRank (i : Nat) : Nat := (designWord i / 4) % 8
private def designPivot (i : Nat) : Fin 4 := Fin.ofNat 4 (designWord i)
private def designTri (x : Int) : Nat := if x < 0 then 0 else if x = 0 then 1 else 2
private def designMask (s : State) : Nat :=
  (((((designTri s.a*3+designTri s.b)*3+designTri s.c)*3+designTri s.d)*3+
    designTri s.e)*3+designTri s.f)
private def designBest (s : State) (ch : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | n+1, codes, best =>
    if codes = 0 then best else
    let m := codes % 64 - 1
    let val := designKey (designAct s m) ch * 64 + m
    designBest s ch n (codes / 64) (min best val)
private def designCount (n : Nat) : Nat :=
  let a := n - ((n >>> 1) &&& 0x55555555555555555555555555555555)
  let b := (a &&& 0x33333333333333333333333333333333) +
    ((a >>> 2) &&& 0x33333333333333333333333333333333)
  let c := (b + (b >>> 4)) &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  ((c * 0x1010101010101010101010101010101) >>> 120) % 256
private def designLookup (key : Nat) : Nat :=
  if key < 631296 then
    let d := designDir (key / 128)
    let r := key % 128
    if ((d >>> r) &&& 1) = 1 then
      (d >>> 128) + designCount (d &&& ((1 <<< r)-1))
    else designRowCount
  else designRowCount
private def designChoice (s : State) : Nat :=
  let desc := designSig (designMask s)
  if desc = 0 then 631296*64 else
    designBest s (desc%16-1) 8 (desc/16) (631296*64)
private def designGuard (s : State) (i : Nat) (p : Equiv.Perm (Fin 4)) (neg : Bool) : Nat :=
  if i < designRowCount then
    if relabel s p neg = designRow i then i else designRowCount
  else designRowCount

private theorem designGuard_witness (s : State) (i : Nat) (p : Equiv.Perm (Fin 4)) (neg : Bool)
    (h : designGuard s i p neg < designRowCount) :
    ∃ q f, relabel s q f = designRow (designGuard s i p neg) := by
  by_cases hi : i < designRowCount
  · by_cases he : relabel s p neg = designRow i
    · refine ⟨p, neg, ?_⟩
      simpa only [designGuard, if_pos hi, if_pos he] using he
    · simp only [designGuard, if_pos hi, if_neg he, lt_self_iff_false] at h
  · simp only [designGuard, if_neg hi, lt_self_iff_false] at h

private def designCheckedHit (s : State) (choice : Nat) : Nat :=
  designGuard s (designLookup (choice/64)) (designPerm ((choice%64)/2)) (choice%2 == 1)

private def findGood (s : State) : Nat := designCheckedHit s (designChoice s)

private theorem findGood_witness (s : State) (h : findGood s < designRowCount) :
    ∃ p neg, relabel s p neg = designRow (findGood s) :=
  designGuard_witness s _ _ _ h

private theorem designTri_shape (x : Int) :
    designTri (decodeSign (encodeSign x)) = designTri x := by
  by_cases hn : x < 0
  · simp [encodeSign, hn, designTri, decodeSign]
  · by_cases hz : x = 0
    · subst x
      decide
    · simp [encodeSign, hn, hz, designTri, decodeSign]

set_option maxHeartbeats 3000000 in
private theorem designAcyclicShapes : ∀ a b c d e f : Fin 3,
    (designSig (designMask (config a b c d e f)) == 0) =
      isAcyclic (config a b c d e f) := by decide +kernel

private theorem designSig_acyclic (s : State) :
    (designSig (designMask s) == 0) = isAcyclic s := by
  have h : designMask (signShape s) = designMask s := by
    cases s
    simp [designMask, signShape, config, designTri_shape]
  rw [← h]
  exact (designAcyclicShapes _ _ _ _ _ _).trans (by
    change isAcyclic (signShape s) = isAcyclic s
    simp only [isAcyclic, triangle, square, shape_edge])

private theorem orbit_trans {s t u : State} (hst : Orbit s t) (htu : Orbit t u) : Orbit s u := by
  obtain ⟨p, e, rfl⟩ := hst
  obtain ⟨q, f, rfl⟩ := htu
  refine ⟨q.trans p, e ^^ f, ofState_injective ?_⟩
  simp only [matrix_relabel]
  ext i j
  cases e <;> cases f <;> simp [matrixRelabel]

private def certificateGood (s : State) : Prop :=
  isAcyclic s = true ∨ ∃ i < designRowCount, Orbit s (designRow i)

private theorem found_good (s : State) (h : findGood s < designRowCount) : certificateGood s :=
  Or.inr ⟨findGood s, h, findGood_witness s h⟩

private theorem orbit_good {s t : State} (o : Orbit s t) (ht : certificateGood t) : certificateGood s := by
  rcases ht with ha | ⟨i, hi, oi⟩
  · exact Or.inl ((orbit_acyclic o) ▸ ha)
  · exact Or.inr ⟨i, hi, orbit_trans o oi⟩

private def rankMeasure (i : ℕ) : ℕ := 8 * size (designRow i) + designRank i

private def checkNeighbor (s : State) (k : Fin 4) : Bool :=
  let t := step s k
  !inBox 8 t || (designSig (designMask t) == 0) || findGood t < designRowCount

private def checkDescent (i : ℕ) : Bool :=
  let s := designRow i
  let t := step s (designPivot i)
  size t ≤ size s &&
    ((designSig (designMask t) == 0) || (let j := findGood t; j < designRowCount && rankMeasure j < rankMeasure i))

private def checkRecord (i : ℕ) : Bool :=
  let s := designRow i
  checkNeighbor s 0 && checkNeighbor s 1 && checkNeighbor s 2 && checkNeighbor s 3 && checkDescent i

private theorem from_checkNeighbor {s : State} {k : Fin 4} (h : checkNeighbor s k = true)
    (hb : size (step s k) ≤ 8) : certificateGood (step s k) := by
  have hBox : inBox 8 (step s k) = true := by rwa [inBox_spec, ← size_spec]
  simp only [checkNeighbor, designSig_acyclic, hBox, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.elim Or.inl (found_good _)

private theorem from_checkRecord {i : ℕ} (h : checkRecord i = true) (k : Fin 4)
    (hb : size (step (designRow i) k) ≤ 8) : certificateGood (step (designRow i) k) := by
  simp only [checkRecord, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩ := h
  fin_cases k <;> exact from_checkNeighbor (by assumption) hb

private theorem row_path (checks : ∀ i < designRowCount, checkRecord i = true)
    (i : ℕ) (hi : i < designRowCount) :
    ∃ u : List (Fin 4), isAcyclic (walk (designRow i) u) = true ∧
      ∀ t ≤ u.length, size (walk (designRow i) (u.take t)) ≤ size (designRow i) := by
  induction eq : rankMeasure i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hc := checks i hi
    simp only [checkRecord, Bool.and_eq_true] at hc
    have hd := hc.2
    simp only [checkDescent, designSig_acyclic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
    let k := designPivot i
    let t := step (designRow i) k
    change size t ≤ size (designRow i) ∧
      (isAcyclic t = true ∨ (findGood t < designRowCount ∧ rankMeasure (findGood t) < rankMeasure i)) at hd
    have chooseSuffix : ∃ u : List (Fin 4), isAcyclic (walk t u) = true ∧
        ∀ j ≤ u.length, size (walk t (u.take j)) ≤ size t := by
      rcases hd.2 with ha | ⟨hj, hr⟩
      · exact ⟨[], ha, fun j _ => by simp [walk]⟩
      · obtain ⟨u, hu, hb⟩ := ih _ (eq ▸ hr) (findGood t) hj rfl
        obtain ⟨v, hv, hvb⟩ := orbit_transfer (findGood_witness t hj) u
        exact ⟨v, hv.trans hu, hvb hb⟩
    obtain ⟨u, hu, hb⟩ := chooseSuffix
    refine ⟨k :: u, hu, ?_⟩
    intro j hj
    cases j with
    | zero => exact le_rfl
    | succ j =>
      rw [List.take_succ_cons, walk_cons]
      exact (hb j (by simpa using hj)).trans hd.1

private theorem certificate_path (checks : ∀ i < designRowCount, checkRecord i = true)
    (s : State) (h : certificateGood s) :
    ∃ u : List (Fin 4), isAcyclic (walk s u) = true ∧
      ∀ t ≤ u.length, size (walk s (u.take t)) ≤ size s := by
  rcases h with ha | ⟨i, hi, o⟩
  · exact ⟨[], ha, fun t _ => by simp [walk]⟩
  · obtain ⟨u, hu, hb⟩ := row_path checks i hi
    obtain ⟨v, hv, hvb⟩ := orbit_transfer o u
    exact ⟨v, hv.trans hu, hvb hb⟩

private theorem certificate_closed_forward
    (checks : ∀ i < designRowCount, checkRecord i = true)
    (seeds : ∀ t : State, SeedNonnegative t → 0 < t.a → 0 < t.d+t.e →
      t.b+t.a*t.d ≤ 8 → t.c+t.a*t.e ≤ 8 → size t ≤ 8 → certificateGood (step t 1))
    (s : State) (k : Fin 4) (hb : size (step s k) ≤ 8) (hg : certificateGood s) :
    certificateGood (step s k) := by
  rcases hg with ha | ⟨i, hi, oi⟩
  · by_cases hc : isAcyclic (step s k) = true
    · exact Or.inl hc
    have transport (s : State) (p : Equiv.Perm (Fin 4)) (neg : Bool) (k : Fin 4) :
        Orbit (step s (p k)) (step (relabel s p neg) k) ∧
          size (step (relabel s p neg) k) = size (step s (p k)) ∧
          isAcyclic (step (relabel s p neg) k) = isAcyclic (step s (p k)) := by
      have o : Orbit (step s (p k)) (step (relabel s p neg) k) := ⟨p, neg, relabel_step s p neg k⟩
      exact ⟨o, orbit_size o, orbit_acyclic o⟩
    obtain ⟨t, o, ht, h1, h2, h3, h4, h5, _⟩ := positive_seed_cases Orbit transport s k
      ((isAcyclic_spec _).1 ha) (Bool.eq_false_iff.mpr hc) hb
    exact orbit_good o (seeds t ht h1 h2 h3 h4 h5)
  · obtain ⟨j, o⟩ := orbit_step oi k
    apply orbit_good o
    apply from_checkRecord (checks i hi) j
    rwa [orbit_size o]

private theorem certificate_sound
    (checks : ∀ i < designRowCount, checkRecord i = true)
    (seeds : ∀ t : State, SeedNonnegative t → 0 < t.a → 0 < t.d+t.e →
      t.b+t.a*t.d ≤ 8 → t.c+t.a*t.e ≤ 8 → size t ≤ 8 → certificateGood (step t 1)) :
    OMA.R_arxiv_2610_36179_R1.H1 := by
  apply certified_small certificateGood (fun _ _ h => Or.inl h) _ (certificate_path checks)
  intro s k sb _ hg
  have back : size (step (step s k) k) ≤ 8 := by rwa [step_involutive]
  simpa only [step_involutive] using certificate_closed_forward checks seeds (step s k) k back hg

private def seedState (a b c d e f : ℕ) : State := ⟨a, b, c, d, e, f⟩

private def seedTarget (a b c d e f : ℕ) : State :=
  ⟨-(a : ℤ), (b + a*d : ℕ), (c + a*e : ℕ), -(d : ℤ), -(e : ℤ), f⟩

private def checkSeedsAt (a d : ℕ) : Bool :=
  (List.range (8/a + 1)).all fun e =>
    if d + e = 0 then true else
      (List.range (9 - a*d)).all fun b =>
        (List.range (9 - a*e)).all fun c =>
          (List.range 9).all fun f => findGood (seedTarget a b c d e f) < designRowCount

private def checkSeeds (a : ℕ) : Bool :=
  (List.range (8/a + 1)).all (checkSeedsAt a)

private theorem seed_check_known (a b c d e f : ℕ) (check : checkSeeds a = true)
    (ha : 0 < a) (hde : 0 < d + e) (hb : b+a*d ≤ 8) (hc : c+a*e ≤ 8) (hf : f ≤ 8) :
    certificateGood (step (seedState a b c d e f) 1) := by
  have hd' : d ≤ 8 / a := (Nat.le_div_iff_mul_le ha).2 (by rw [Nat.mul_comm]; omega)
  have he' : e ≤ 8 / a := (Nat.le_div_iff_mul_le ha).2 (by rw [Nat.mul_comm]; omega)
  simp only [checkSeeds, checkSeedsAt, List.all_eq_true, List.mem_range] at check
  specialize check d (by omega) e (by omega)
  simp only [if_neg (by omega : d + e ≠ 0), List.all_eq_true, List.mem_range] at check
  specialize check b (by omega) c (by omega) f (by omega)
  have hhit : findGood (seedTarget a b c d e f) < designRowCount := of_decide_eq_true check
  have heq : step (seedState a b c d e f) 1 = seedTarget a b c d e f := by
    rw [ordered_seed_formula _ (by simp [SeedNonnegative, seedState])]
    simp [seedState, seedTarget]
  rw [heq]
  exact found_good _ hhit

private theorem seeds_from_checks (checks : ∀ a : ℕ, 0 < a → a ≤ 8 → checkSeeds a = true)
    (t : State) (hn : SeedNonnegative t) (ha : 0 < t.a) (hde : 0 < t.d+t.e)
    (hb : t.b+t.a*t.d ≤ 8) (hc : t.c+t.a*t.e ≤ 8) (hs : size t ≤ 8) : certificateGood (step t 1) := by
  obtain ⟨a,b,c,d,e,f⟩ := t
  obtain ⟨a0,b0,c0,d0,e0,f0⟩ := hn
  let a' := a.toNat
  let b' := b.toNat
  let c' := c.toNat
  let d' := d.toNat
  let e' := e.toNat
  let f' := f.toNat
  have ha' : (a' : ℤ) = a := Int.toNat_of_nonneg a0
  have hb' : (b' : ℤ) = b := Int.toNat_of_nonneg b0
  have hc' : (c' : ℤ) = c := Int.toNat_of_nonneg c0
  have hd' : (d' : ℤ) = d := Int.toNat_of_nonneg d0
  have he' : (e' : ℤ) = e := Int.toNat_of_nonneg e0
  have hf' : (f' : ℤ) = f := Int.toNat_of_nonneg f0
  change 0 < a at ha
  change 0 < d + e at hde
  change b+a*d ≤ 8 at hb
  change c+a*e ≤ 8 at hc
  have hsizea : a.natAbs ≤ 8 := by exact ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hs)
  have hsizef : f.natAbs ≤ 8 := by exact (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hpos : 0 < a' := by omega
  have ha8 : a' ≤ 8 := by omega
  have hf8 : f' ≤ 8 := by omega
  have hde' : 0 < d' + e' := by omega
  have hbb : b'+a'*d' ≤ 8 := by
    exact_mod_cast (show (b' : ℤ)+(a' : ℤ)*(d' : ℤ) ≤ 8 by rwa [ha', hb', hd'])
  have hcc : c'+a'*e' ≤ 8 := by
    exact_mod_cast (show (c' : ℤ)+(a' : ℤ)*(e' : ℤ) ≤ 8 by rwa [ha', hc', he'])
  have h := seed_check_known a' b' c' d' e' f' (checks _ hpos ha8) hpos hde' hbb hcc hf8
  simpa only [seedState, ha', hb', hc', hd', he', hf'] using h

private def checkRange (base length : ℕ) (checker : ℕ → Bool) : Bool :=
  (List.range length).all fun j => checker (base + j)

private theorem from_checkRange (base length : ℕ) (checker : ℕ → Bool)
    (check : checkRange base length checker = true) (i : ℕ) (lo : base ≤ i) (hi : i < base+length) :
    checker i = true := by
  rw [checkRange, List.all_eq_true] at check
  simpa only [Nat.add_sub_cancel' lo] using check (i-base) (List.mem_range.mpr (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock0 : checkRange 0 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock1 : checkRange 128 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock2 : checkRange 256 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock3 : checkRange 384 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock4 : checkRange 512 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock5 : checkRange 640 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock6 : checkRange 768 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock7 : checkRange 896 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock8 : checkRange 1024 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock9 : checkRange 1152 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock10 : checkRange 1280 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock11 : checkRange 1408 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock12 : checkRange 1536 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock13 : checkRange 1664 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock14 : checkRange 1792 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock15 : checkRange 1920 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock16 : checkRange 2048 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock17 : checkRange 2176 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock18 : checkRange 2304 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock19 : checkRange 2432 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock20 : checkRange 2560 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock21 : checkRange 2688 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock22 : checkRange 2816 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock23 : checkRange 2944 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock24 : checkRange 3072 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock25 : checkRange 3200 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock26 : checkRange 3328 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock27 : checkRange 3456 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock28 : checkRange 3584 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock29 : checkRange 3712 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock30 : checkRange 3840 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock31 : checkRange 3968 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock32 : checkRange 4096 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock33 : checkRange 4224 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock34 : checkRange 4352 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock35 : checkRange 4480 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock36 : checkRange 4608 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock37 : checkRange 4736 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock38 : checkRange 4864 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock39 : checkRange 4992 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock40 : checkRange 5120 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock41 : checkRange 5248 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock42 : checkRange 5376 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock43 : checkRange 5504 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock44 : checkRange 5632 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock45 : checkRange 5760 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock46 : checkRange 5888 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock47 : checkRange 6016 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock48 : checkRange 6144 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock49 : checkRange 6272 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock50 : checkRange 6400 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock51 : checkRange 6528 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock52 : checkRange 6656 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock53 : checkRange 6784 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock54 : checkRange 6912 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock55 : checkRange 7040 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock56 : checkRange 7168 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock57 : checkRange 7296 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock58 : checkRange 7424 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock59 : checkRange 7552 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock60 : checkRange 7680 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock61 : checkRange 7808 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock62 : checkRange 7936 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock63 : checkRange 8064 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock64 : checkRange 8192 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock65 : checkRange 8320 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock66 : checkRange 8448 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock67 : checkRange 8576 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock68 : checkRange 8704 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock69 : checkRange 8832 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock70 : checkRange 8960 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock71 : checkRange 9088 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock72 : checkRange 9216 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock73 : checkRange 9344 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock74 : checkRange 9472 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock75 : checkRange 9600 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock76 : checkRange 9728 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock77 : checkRange 9856 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock78 : checkRange 9984 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock79 : checkRange 10112 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock80 : checkRange 10240 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock81 : checkRange 10368 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock82 : checkRange 10496 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock83 : checkRange 10624 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock84 : checkRange 10752 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock85 : checkRange 10880 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock86 : checkRange 11008 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock87 : checkRange 11136 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock88 : checkRange 11264 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock89 : checkRange 11392 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock90 : checkRange 11520 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock91 : checkRange 11648 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock92 : checkRange 11776 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock93 : checkRange 11904 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock94 : checkRange 12032 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock95 : checkRange 12160 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock96 : checkRange 12288 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock97 : checkRange 12416 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock98 : checkRange 12544 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock99 : checkRange 12672 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock100 : checkRange 12800 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock101 : checkRange 12928 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock102 : checkRange 13056 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock103 : checkRange 13184 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock104 : checkRange 13312 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock105 : checkRange 13440 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock106 : checkRange 13568 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock107 : checkRange 13696 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock108 : checkRange 13824 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock109 : checkRange 13952 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock110 : checkRange 14080 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock111 : checkRange 14208 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock112 : checkRange 14336 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock113 : checkRange 14464 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock114 : checkRange 14592 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock115 : checkRange 14720 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock116 : checkRange 14848 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock117 : checkRange 14976 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock118 : checkRange 15104 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock119 : checkRange 15232 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock120 : checkRange 15360 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock121 : checkRange 15488 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock122 : checkRange 15616 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock123 : checkRange 15744 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock124 : checkRange 15872 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock125 : checkRange 16000 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock126 : checkRange 16128 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock127 : checkRange 16256 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock128 : checkRange 16384 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock129 : checkRange 16512 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock130 : checkRange 16640 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock131 : checkRange 16768 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock132 : checkRange 16896 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock133 : checkRange 17024 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock134 : checkRange 17152 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock135 : checkRange 17280 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock136 : checkRange 17408 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock137 : checkRange 17536 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock138 : checkRange 17664 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock139 : checkRange 17792 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock140 : checkRange 17920 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock141 : checkRange 18048 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock142 : checkRange 18176 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock143 : checkRange 18304 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock144 : checkRange 18432 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock145 : checkRange 18560 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock146 : checkRange 18688 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock147 : checkRange 18816 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock148 : checkRange 18944 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock149 : checkRange 19072 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock150 : checkRange 19200 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock151 : checkRange 19328 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock152 : checkRange 19456 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock153 : checkRange 19584 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock154 : checkRange 19712 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock155 : checkRange 19840 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock156 : checkRange 19968 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock157 : checkRange 20096 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock158 : checkRange 20224 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock159 : checkRange 20352 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock160 : checkRange 20480 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock161 : checkRange 20608 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock162 : checkRange 20736 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock163 : checkRange 20864 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock164 : checkRange 20992 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock165 : checkRange 21120 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock166 : checkRange 21248 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock167 : checkRange 21376 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock168 : checkRange 21504 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock169 : checkRange 21632 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock170 : checkRange 21760 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock171 : checkRange 21888 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock172 : checkRange 22016 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock173 : checkRange 22144 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock174 : checkRange 22272 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock175 : checkRange 22400 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock176 : checkRange 22528 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock177 : checkRange 22656 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock178 : checkRange 22784 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock179 : checkRange 22912 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock180 : checkRange 23040 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock181 : checkRange 23168 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock182 : checkRange 23296 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock183 : checkRange 23424 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock184 : checkRange 23552 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock185 : checkRange 23680 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock186 : checkRange 23808 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock187 : checkRange 23936 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock188 : checkRange 24064 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock189 : checkRange 24192 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock190 : checkRange 24320 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock191 : checkRange 24448 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock192 : checkRange 24576 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock193 : checkRange 24704 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock194 : checkRange 24832 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock195 : checkRange 24960 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock196 : checkRange 25088 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock197 : checkRange 25216 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock198 : checkRange 25344 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock199 : checkRange 25472 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock200 : checkRange 25600 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock201 : checkRange 25728 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock202 : checkRange 25856 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock203 : checkRange 25984 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock204 : checkRange 26112 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock205 : checkRange 26240 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock206 : checkRange 26368 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock207 : checkRange 26496 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock208 : checkRange 26624 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock209 : checkRange 26752 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock210 : checkRange 26880 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock211 : checkRange 27008 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock212 : checkRange 27136 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock213 : checkRange 27264 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock214 : checkRange 27392 128 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem recordBlock215 : checkRange 27520 38 checkRecord = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_0 : checkSeedsAt 1 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_1 : checkSeedsAt 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_2 : checkSeedsAt 1 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_3 : checkSeedsAt 1 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_4 : checkSeedsAt 1 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_5 : checkSeedsAt 1 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_6 : checkSeedsAt 1 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_7 : checkSeedsAt 1 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt1_8 : checkSeedsAt 1 8 = true := by
  decide +kernel

private theorem seedBlock1 : checkSeeds 1 = true := by
  rw [checkSeeds, List.all_eq_true]
  intro d hd
  have hd' : d < 9 := List.mem_range.mp hd
  interval_cases d
  · exact seedAt1_0
  · exact seedAt1_1
  · exact seedAt1_2
  · exact seedAt1_3
  · exact seedAt1_4
  · exact seedAt1_5
  · exact seedAt1_6
  · exact seedAt1_7
  · exact seedAt1_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt2_0 : checkSeedsAt 2 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt2_1 : checkSeedsAt 2 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt2_2 : checkSeedsAt 2 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt2_3 : checkSeedsAt 2 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt2_4 : checkSeedsAt 2 4 = true := by
  decide +kernel

private theorem seedBlock2 : checkSeeds 2 = true := by
  rw [checkSeeds, List.all_eq_true]
  intro d hd
  have hd' : d < 5 := List.mem_range.mp hd
  interval_cases d
  · exact seedAt2_0
  · exact seedAt2_1
  · exact seedAt2_2
  · exact seedAt2_3
  · exact seedAt2_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt3_0 : checkSeedsAt 3 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt3_1 : checkSeedsAt 3 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt3_2 : checkSeedsAt 3 2 = true := by
  decide +kernel

private theorem seedBlock3 : checkSeeds 3 = true := by
  rw [checkSeeds, List.all_eq_true]
  intro d hd
  have hd' : d < 3 := List.mem_range.mp hd
  interval_cases d
  · exact seedAt3_0
  · exact seedAt3_1
  · exact seedAt3_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt4_0 : checkSeedsAt 4 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt4_1 : checkSeedsAt 4 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt4_2 : checkSeedsAt 4 2 = true := by
  decide +kernel

private theorem seedBlock4 : checkSeeds 4 = true := by
  rw [checkSeeds, List.all_eq_true]
  intro d hd
  have hd' : d < 3 := List.mem_range.mp hd
  interval_cases d
  · exact seedAt4_0
  · exact seedAt4_1
  · exact seedAt4_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt5_0 : checkSeedsAt 5 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt5_1 : checkSeedsAt 5 1 = true := by
  decide +kernel

private theorem seedBlock5 : checkSeeds 5 = true := by
  rw [checkSeeds, List.all_eq_true]
  intro d hd
  have hd' : d < 2 := List.mem_range.mp hd
  interval_cases d
  · exact seedAt5_0
  · exact seedAt5_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt6_0 : checkSeedsAt 6 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt6_1 : checkSeedsAt 6 1 = true := by
  decide +kernel

private theorem seedBlock6 : checkSeeds 6 = true := by
  rw [checkSeeds, List.all_eq_true]
  intro d hd
  have hd' : d < 2 := List.mem_range.mp hd
  interval_cases d
  · exact seedAt6_0
  · exact seedAt6_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt7_0 : checkSeedsAt 7 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt7_1 : checkSeedsAt 7 1 = true := by
  decide +kernel

private theorem seedBlock7 : checkSeeds 7 = true := by
  rw [checkSeeds, List.all_eq_true]
  intro d hd
  have hd' : d < 2 := List.mem_range.mp hd
  interval_cases d
  · exact seedAt7_0
  · exact seedAt7_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt8_0 : checkSeedsAt 8 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem seedAt8_1 : checkSeedsAt 8 1 = true := by
  decide +kernel

private theorem seedBlock8 : checkSeeds 8 = true := by
  rw [checkSeeds, List.all_eq_true]
  intro d hd
  have hd' : d < 2 := List.mem_range.mp hd
  interval_cases d
  · exact seedAt8_0
  · exact seedAt8_1

set_option maxHeartbeats 1000000 in
private theorem recordBlocks (j : ℕ) (hj : j < 216) :
    checkRange (128 * j) (min 128 (designRowCount - 128 * j)) checkRecord = true := by
  interval_cases j
  · exact recordBlock0
  · exact recordBlock1
  · exact recordBlock2
  · exact recordBlock3
  · exact recordBlock4
  · exact recordBlock5
  · exact recordBlock6
  · exact recordBlock7
  · exact recordBlock8
  · exact recordBlock9
  · exact recordBlock10
  · exact recordBlock11
  · exact recordBlock12
  · exact recordBlock13
  · exact recordBlock14
  · exact recordBlock15
  · exact recordBlock16
  · exact recordBlock17
  · exact recordBlock18
  · exact recordBlock19
  · exact recordBlock20
  · exact recordBlock21
  · exact recordBlock22
  · exact recordBlock23
  · exact recordBlock24
  · exact recordBlock25
  · exact recordBlock26
  · exact recordBlock27
  · exact recordBlock28
  · exact recordBlock29
  · exact recordBlock30
  · exact recordBlock31
  · exact recordBlock32
  · exact recordBlock33
  · exact recordBlock34
  · exact recordBlock35
  · exact recordBlock36
  · exact recordBlock37
  · exact recordBlock38
  · exact recordBlock39
  · exact recordBlock40
  · exact recordBlock41
  · exact recordBlock42
  · exact recordBlock43
  · exact recordBlock44
  · exact recordBlock45
  · exact recordBlock46
  · exact recordBlock47
  · exact recordBlock48
  · exact recordBlock49
  · exact recordBlock50
  · exact recordBlock51
  · exact recordBlock52
  · exact recordBlock53
  · exact recordBlock54
  · exact recordBlock55
  · exact recordBlock56
  · exact recordBlock57
  · exact recordBlock58
  · exact recordBlock59
  · exact recordBlock60
  · exact recordBlock61
  · exact recordBlock62
  · exact recordBlock63
  · exact recordBlock64
  · exact recordBlock65
  · exact recordBlock66
  · exact recordBlock67
  · exact recordBlock68
  · exact recordBlock69
  · exact recordBlock70
  · exact recordBlock71
  · exact recordBlock72
  · exact recordBlock73
  · exact recordBlock74
  · exact recordBlock75
  · exact recordBlock76
  · exact recordBlock77
  · exact recordBlock78
  · exact recordBlock79
  · exact recordBlock80
  · exact recordBlock81
  · exact recordBlock82
  · exact recordBlock83
  · exact recordBlock84
  · exact recordBlock85
  · exact recordBlock86
  · exact recordBlock87
  · exact recordBlock88
  · exact recordBlock89
  · exact recordBlock90
  · exact recordBlock91
  · exact recordBlock92
  · exact recordBlock93
  · exact recordBlock94
  · exact recordBlock95
  · exact recordBlock96
  · exact recordBlock97
  · exact recordBlock98
  · exact recordBlock99
  · exact recordBlock100
  · exact recordBlock101
  · exact recordBlock102
  · exact recordBlock103
  · exact recordBlock104
  · exact recordBlock105
  · exact recordBlock106
  · exact recordBlock107
  · exact recordBlock108
  · exact recordBlock109
  · exact recordBlock110
  · exact recordBlock111
  · exact recordBlock112
  · exact recordBlock113
  · exact recordBlock114
  · exact recordBlock115
  · exact recordBlock116
  · exact recordBlock117
  · exact recordBlock118
  · exact recordBlock119
  · exact recordBlock120
  · exact recordBlock121
  · exact recordBlock122
  · exact recordBlock123
  · exact recordBlock124
  · exact recordBlock125
  · exact recordBlock126
  · exact recordBlock127
  · exact recordBlock128
  · exact recordBlock129
  · exact recordBlock130
  · exact recordBlock131
  · exact recordBlock132
  · exact recordBlock133
  · exact recordBlock134
  · exact recordBlock135
  · exact recordBlock136
  · exact recordBlock137
  · exact recordBlock138
  · exact recordBlock139
  · exact recordBlock140
  · exact recordBlock141
  · exact recordBlock142
  · exact recordBlock143
  · exact recordBlock144
  · exact recordBlock145
  · exact recordBlock146
  · exact recordBlock147
  · exact recordBlock148
  · exact recordBlock149
  · exact recordBlock150
  · exact recordBlock151
  · exact recordBlock152
  · exact recordBlock153
  · exact recordBlock154
  · exact recordBlock155
  · exact recordBlock156
  · exact recordBlock157
  · exact recordBlock158
  · exact recordBlock159
  · exact recordBlock160
  · exact recordBlock161
  · exact recordBlock162
  · exact recordBlock163
  · exact recordBlock164
  · exact recordBlock165
  · exact recordBlock166
  · exact recordBlock167
  · exact recordBlock168
  · exact recordBlock169
  · exact recordBlock170
  · exact recordBlock171
  · exact recordBlock172
  · exact recordBlock173
  · exact recordBlock174
  · exact recordBlock175
  · exact recordBlock176
  · exact recordBlock177
  · exact recordBlock178
  · exact recordBlock179
  · exact recordBlock180
  · exact recordBlock181
  · exact recordBlock182
  · exact recordBlock183
  · exact recordBlock184
  · exact recordBlock185
  · exact recordBlock186
  · exact recordBlock187
  · exact recordBlock188
  · exact recordBlock189
  · exact recordBlock190
  · exact recordBlock191
  · exact recordBlock192
  · exact recordBlock193
  · exact recordBlock194
  · exact recordBlock195
  · exact recordBlock196
  · exact recordBlock197
  · exact recordBlock198
  · exact recordBlock199
  · exact recordBlock200
  · exact recordBlock201
  · exact recordBlock202
  · exact recordBlock203
  · exact recordBlock204
  · exact recordBlock205
  · exact recordBlock206
  · exact recordBlock207
  · exact recordBlock208
  · exact recordBlock209
  · exact recordBlock210
  · exact recordBlock211
  · exact recordBlock212
  · exact recordBlock213
  · exact recordBlock214
  · exact recordBlock215

private theorem allRecords (i : ℕ) (hi : i < designRowCount) : checkRecord i = true := by
  have hCount : i < 27558 := hi
  let j := i / 128
  have hj : j < 216 := by dsimp [j]; omega
  apply from_checkRange _ _ checkRecord (recordBlocks j hj) i
  · dsimp [j]
    omega
  · change i < 128 * j + min 128 (27558 - 128 * j)
    dsimp [j]
    omega

private theorem allSeeds (a : ℕ) (ha : 0 < a) (ha8 : a ≤ 8) : checkSeeds a = true := by
  interval_cases a
  · exact seedBlock1
  · exact seedBlock2
  · exact seedBlock3
  · exact seedBlock4
  · exact seedBlock5
  · exact seedBlock6
  · exact seedBlock7
  · exact seedBlock8

end OMA.QuiverSmall

-- Credit: @AlbertYe2
/-- Finite certification via the closed set of cyclic states that admit a descent. -/
theorem OMA.solution : OMA.R_arxiv_2610_36179_R1.H1 := by
  exact OMA.QuiverSmall.certificate_sound OMA.QuiverSmall.allRecords
    (OMA.QuiverSmall.seeds_from_checks OMA.QuiverSmall.allSeeds)
