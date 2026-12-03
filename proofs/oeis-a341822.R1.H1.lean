import OMAReductions.R_oeis_a341822_R1

-- Credit: @AlbertYe2

/-!
Kernel-checked finite cases of the Gowers–Long bound. The two configurations for the
second and penultimate terms reduce the search to anchored boxes. An independent
class in the comparability graph contributes at most one term. The bound from a
greedy coloring and coordinatewise endpoint replacement prune the ordered search.
-/

namespace OMA.IncreasingTriples

abbrev Triple := ℕ × ℕ × ℕ

def less (u v : Triple) : Prop :=
  (u.1 < v.1 ∧ u.2.1 < v.2.1) ∨ (u.1 < v.1 ∧ u.2.2 < v.2.2) ∨
    (u.2.1 < v.2.1 ∧ u.2.2 < v.2.2)

def lessB (u v : Triple) : Bool :=
  let x := Nat.blt u.1 v.1
  let y := Nat.blt u.2.1 v.2.1
  let z := Nat.blt u.2.2 v.2.2
  (x && (y || z)) || (y && z)

theorem lessB_spec (u v : Triple) : lessB u v = true ↔ less u v := by
  simp [lessB, less]
  tauto

instance (u v : Triple) : Decidable (less u v) :=
  decidable_of_iff (lessB u v = true) (lessB_spec u v)

def below (u v : Triple) : Prop :=
  u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2

def belowB (u v : Triple) : Bool :=
  Nat.ble u.1 v.1 && (Nat.ble u.2.1 v.2.1 && Nat.ble u.2.2 v.2.2)

theorem belowB_spec (u v : Triple) : belowB u v = true ↔ below u v := by
  simp [belowB, below]

instance (u v : Triple) : Decidable (below u v) :=
  decidable_of_iff (belowB u v = true) (belowB_spec u v)

def comparable (u v : Triple) : Prop := less u v ∨ less v u

instance (u v : Triple) : Decidable (comparable u v) := by unfold comparable; infer_instance

def inBox (n : ℕ) (u : Triple) : Prop := u.1 < n ∧ u.2.1 < n ∧ u.2.2 < n

instance (n : ℕ) (u : Triple) : Decidable (inBox n u) := by unfold inBox; infer_instance

def low : Triple := (0, 1, 1)

def high (n : ℕ) (same : Bool) : Triple :=
  if same then (n-1, n-2, n-2) else (n-2, n-1, n-2)

def inAnchoredBox (n : ℕ) (same : Bool) (u : Triple) : Prop :=
  inBox n u ∧ less low u ∧ less u (high n same)

instance (n : ℕ) (same : Bool) (u : Triple) : Decidable (inAnchoredBox n same u) := by
  unfold inAnchoredBox
  infer_instance

def asNat {n : ℕ} (u : Fin n × Fin n × Fin n) : Triple := (u.1.val, u.2.1.val, u.2.2.val)

end OMA.IncreasingTriples

namespace OMA.IncreasingTriples

/-- The six coordinate permutations, in lexicographic order of the coordinate indices. -/
private def axes (p : Fin 6) (u : Triple) : Triple :=
  ![(u.1,u.2.1,u.2.2), (u.1,u.2.2,u.2.1), (u.2.1,u.1,u.2.2),
    (u.2.1,u.2.2,u.1), (u.2.2,u.1,u.2.1), (u.2.2,u.2.1,u.1)] p

private theorem axes_less (p : Fin 6) (u v : Triple) (h : less u v) :
    less (axes p u) (axes p v) := by
  fin_cases p <;> simp [axes, less] at * <;> tauto

private theorem axes_box (p : Fin 6) {n : ℕ} {u : Triple} (h : inBox n u) :
    inBox n (axes p u) := by
  fin_cases p <;> simp [axes, inBox] at * <;> tauto

private theorem orient {n : ℕ} (hn : 2 ≤ n) {a b c d : Triple}
    (hab : less a b) (hcd : less c d) (hc : inBox n c) (hd : inBox n d) :
    ∃ (p : Fin 6) (same : Bool), below low (axes p b) ∧ below (axes p c) (high n same) := by
  have hl : (1 ≤ b.1 ∧ 1 ≤ b.2.1) ∨ (1 ≤ b.1 ∧ 1 ≤ b.2.2) ∨ (1 ≤ b.2.1 ∧ 1 ≤ b.2.2) := by
    unfold less at hab
    omega
  unfold inBox at hc hd
  have hu : (c.1 ≤ n-2 ∧ c.2.1 ≤ n-2) ∨ (c.1 ≤ n-2 ∧ c.2.2 ≤ n-2) ∨
      (c.2.1 ≤ n-2 ∧ c.2.2 ≤ n-2) := by
    unfold less at hcd
    omega
  rcases hl with hl | hl | hl <;> rcases hu with hu | hu | hu
  case' inl.inl => refine ⟨4, true, ?_⟩
  case' inl.inr.inl => refine ⟨5, false, ?_⟩
  case' inl.inr.inr => refine ⟨4, false, ?_⟩
  case' inr.inl.inl => refine ⟨3, false, ?_⟩
  case' inr.inl.inr.inl => refine ⟨2, true, ?_⟩
  case' inr.inl.inr.inr => refine ⟨2, false, ?_⟩
  case' inr.inr.inl => refine ⟨1, false, ?_⟩
  case' inr.inr.inr.inl => refine ⟨0, false, ?_⟩
  case' inr.inr.inr.inr => refine ⟨0, true, ?_⟩
  all_goals simp [axes, low, high, below]; omega

private theorem split_ends (l : List Triple) (h : 4 ≤ l.length) :
    ∃ a b m c d, l = a :: b :: (m ++ [c,d]) := by
  rcases l with _ | ⟨a,l⟩
  · simp at h
  rcases l with _ | ⟨b,l⟩
  · simp at h
  have h2 : (l.drop (l.length - 2)).length = 2 := by
    simp only [List.length_cons] at h
    rw [List.length_drop]
    omega
  obtain ⟨c,d,he⟩ := List.length_eq_two.mp h2
  exact ⟨a,b,l.take (l.length-2),c,d, by rw [← he, List.take_append_drop]⟩

private theorem less_of_below_left {a b c : Triple} (h : below a b) (g : less b c) : less a c := by
  unfold below at h
  unfold less at g ⊢
  omega

private theorem less_of_below_right {a b c : Triple} (g : less a b) (h : below b c) : less a c := by
  unfold below at h
  unfold less at g ⊢
  omega

theorem inner_of_pairwise (n : ℕ) (hn : 2 ≤ n) (l : List Triple)
    (hl : 4 ≤ l.length) (hp : l.Pairwise less) (hb : ∀ u ∈ l, inBox n u) :
    ∃ same : Bool, ∃ mid : List Triple, mid.length = l.length-4 ∧
      mid.Pairwise less ∧ ∀ u ∈ mid, inAnchoredBox n same u := by
  obtain ⟨a,b,m,c,d,rfl⟩ := split_ends l hl
  obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hp
  obtain ⟨hb', hmcd⟩ := List.pairwise_cons.mp hrest
  obtain ⟨hm, hcd, hcross⟩ := List.pairwise_append.mp hmcd
  obtain ⟨p,same,hlo,hhi⟩ := orient hn (ha b (by simp)) (List.pairwise_pair.mp hcd)
    (hb c (by simp)) (hb d (by simp))
  refine ⟨same, m.map (axes p), ?_, hm.map (axes p) (axes_less p), ?_⟩
  · simp
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact ⟨axes_box p (hb u (by simp [hu])),
      less_of_below_left hlo (axes_less p b u (hb' u (by simp [hu]))),
      less_of_below_right (axes_less p u c (hcross u hu c (by simp))) hhi⟩

end OMA.IncreasingTriples

namespace OMA.IncreasingTriples

/-- When no coordinates agree, two of the three strict comparisons have the same
direction. When a coordinate agrees, only the other two can witness adjacency. -/
private def colorAdjacent (u v : Triple) : Bool :=
  bif u.1 == v.1 then
    (Nat.blt u.2.1 v.2.1 && Nat.blt u.2.2 v.2.2) ||
    (Nat.blt v.2.1 u.2.1 && Nat.blt v.2.2 u.2.2)
  else bif u.2.1 == v.2.1 then
    bif Nat.blt u.1 v.1 then Nat.blt u.2.2 v.2.2 else Nat.blt v.2.2 u.2.2
  else bif u.2.2 == v.2.2 then
    bif Nat.blt u.1 v.1 then Nat.blt u.2.1 v.2.1 else Nat.blt v.2.1 u.2.1
  else true

private theorem colorAdjacent_spec (u v : Triple) : colorAdjacent u v = true ↔ comparable u v := by
  unfold colorAdjacent comparable less
  simp only [Lean.Grind.cond_eq_ite, beq_iff_eq, Nat.blt_eq]
  split_ifs <;> simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] <;> try omega
  rename_i hxne hyne hzne
  rw [true_iff]
  have hx : u.1 < v.1 ∨ v.1 < u.1 := by omega
  have hy : u.2.1 < v.2.1 ∨ v.2.1 < u.2.1 := by omega
  have hz : u.2.2 < v.2.2 ∨ v.2.2 < u.2.2 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> tauto

private def firstFit (v : Triple) : List (List Triple) → List (List Triple)
  | [] => [[v]]
  | c :: cs =>
    if c.any (colorAdjacent v) then c :: firstFit v cs else (v :: c) :: cs

private def colorClasses : List Triple → List (List Triple) → List (List Triple)
  | [], cs => cs
  | v :: vs, cs => colorClasses vs (firstFit v cs)

/-- Greedy first-fit coloring, in candidate order, of the comparability graph. -/
def colorBound (xs : List Triple) : ℕ := (colorClasses xs []).length

private def independentColor (c : List Triple) : Prop :=
  ∀ u ∈ c, ∀ v ∈ c, ¬ less u v

private theorem firstFit_mem (x v : Triple) (cs : List (List Triple)) :
    x ∈ (firstFit v cs).flatten ↔ x = v ∨ x ∈ cs.flatten := by
  induction cs with
  | nil => simp [firstFit]
  | cons c cs ih =>
    rw [firstFit]
    split <;> simp only [List.flatten_cons, List.mem_append, List.mem_cons, ih] <;> tauto

private theorem firstFit_independent (x : Triple) (cs : List (List Triple))
    (h : ∀ c ∈ cs, independentColor c) : ∀ c ∈ firstFit x cs, independentColor c := by
  induction cs with
  | nil =>
    intro c hc
    obtain rfl : c = [x] := by simpa only [firstFit, List.mem_singleton] using hc
    intro u hu v hv
    obtain rfl : u = x := List.mem_singleton.mp hu
    obtain rfl : v = u := List.mem_singleton.mp hv
    simp [less]
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have hcs : ∀ d ∈ cs, independentColor d := fun d hd => h d (List.mem_cons_of_mem _ hd)
    rw [firstFit]
    split
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact ih hcs d hd
    · rename_i hf
      have hf' : ∀ y ∈ c, ¬ comparable x y := by
        simpa only [List.any_eq_true, not_exists, not_and, colorAdjacent_spec] using hf
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · intro u hu v hv
        rcases List.mem_cons.mp hu with hux | huc
        · subst u
          rcases List.mem_cons.mp hv with hvx | hvc
          · subst v; simp [less]
          · exact fun huv => hf' v hvc (Or.inl huv)
        · rcases List.mem_cons.mp hv with hvx | hvc
          · subst v
            exact fun huv => hf' u huc (Or.inr huv)
          · exact hc u huc v hvc
      · exact hcs d hd

private theorem colorClasses_spec (xs : List Triple) (cs : List (List Triple))
    (h : ∀ c ∈ cs, independentColor c) :
    (∀ c ∈ colorClasses xs cs, independentColor c) ∧
      ∀ x, x ∈ (colorClasses xs cs).flatten ↔ x ∈ xs ∨ x ∈ cs.flatten := by
  induction xs generalizing cs with
  | nil => simpa [colorClasses] using h
  | cons v vs ih =>
    obtain ⟨hind, hmem⟩ := ih (firstFit v cs) (firstFit_independent v cs h)
    refine ⟨hind, fun x => ?_⟩
    rw [colorClasses, hmem, firstFit_mem, List.mem_cons]
    tauto

private theorem one_in_color {c w : List Triple} (hc : independentColor c)
    (hw : w.Pairwise less) (h : ∀ x ∈ w, x ∈ c) : w.length ≤ 1 := by
  rcases w with _ | ⟨u, _ | ⟨v, t⟩⟩
  · decide
  · simp
  · exact False.elim (hc u (h u (by simp)) v (h v (by simp))
      ((List.pairwise_cons.mp hw).1 v (by simp)))

private theorem chain_length_le_classes (cs : List (List Triple)) (w : List Triple)
    (hc : ∀ c ∈ cs, independentColor c) (hw : w.Pairwise less)
    (hsub : ∀ x ∈ w, x ∈ cs.flatten) : w.length ≤ cs.length := by
  induction cs generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons u t => simpa using hsub u List.mem_cons_self
  | cons c cs ih =>
    let f : Triple → Bool := fun x => decide (x ∈ c)
    have hone : (w.filter f).length ≤ 1 :=
      one_in_color (hc c List.mem_cons_self) (hw.filter f) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have hrest : (w.filter (!f ·)).length ≤ cs.length := by
      apply ih _ (fun d hd => hc d (List.mem_cons_of_mem _ hd)) (hw.filter _)
      intro x hx
      obtain ⟨hxw, hxc⟩ := List.mem_filter.mp hx
      have hnot : x ∉ c := by simpa [f] using hxc
      exact (List.mem_append.mp (hsub x hxw)).resolve_left hnot
    have hsum := w.length_eq_length_filter_add f
    simp only [List.length_cons]
    omega

theorem colorBound_sound (C W : List Triple) (hW : W.Pairwise less)
    (hsub : ∀ v ∈ W, v ∈ C) : W.length ≤ colorBound C := by
  obtain ⟨hind, hmem⟩ := colorClasses_spec C [] (by simp)
  exact chain_length_le_classes _ _ hind hW (fun x hx => (hmem x).mpr (Or.inl (hsub x hx)))

end OMA.IncreasingTriples

namespace OMA.IncreasingTriples

private def dominates (last : Bool) (u v : Triple) : Prop :=
  if last then below v u else below u v

private instance (last : Bool) (u v : Triple) : Decidable (dominates last u v) := by
  unfold dominates
  infer_instance

private theorem dominates_refl (last : Bool) (u : Triple) : dominates last u u := by
  cases last <;> simp [dominates, below]

private theorem dominates_trans {last : Bool} {u v w : Triple}
    (h : dominates last u v) (h' : dominates last v w) : dominates last u w := by
  cases last <;> simp [dominates, below] at * <;> omega

/-- In either the coordinatewise order or its dual, keep the undominated candidates. -/
private def frontier (last : Bool) : List Triple → List Triple
  | [] => []
  | u :: us =>
    let rest := frontier last us
    if rest.any (fun v => decide (dominates last v u)) then rest
    else u :: rest.filter (fun v => !decide (dominates last u v))

private theorem frontier_covers (last : Bool) {C : List Triple} {x : Triple} (hx : x ∈ C) :
    ∃ y ∈ frontier last C, dominates last y x := by
  induction C with
  | nil => simp at hx
  | cons u us ih =>
    rw [frontier]
    by_cases h : (frontier last us).any (fun v => decide (dominates last v u)) = true
    · rw [if_pos h]
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa only [List.any_eq_true, decide_eq_true_eq] using h
      · exact ih hx
    · rw [if_neg h]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, dominates_refl _ _⟩
      · obtain ⟨y, hy, hyx⟩ := ih hx
        by_cases hdom : dominates last u y
        · exact ⟨_, List.mem_cons_self, dominates_trans hdom hyx⟩
        · exact ⟨y, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy, by simp [hdom]⟩), hyx⟩

/-- Search for a 2-increasing list of a prescribed length. At each level either endpoint
may be exchanged for a Pareto-extremal candidate. Branch on the smaller frontier. -/
def canOrder (cap : List Triple → ℕ) (candidates : List Triple) : ℕ → Bool
  | 0 => true
  | k+1 =>
    if candidates.length < k+1 ∨ cap candidates < k+1 then false
    else
      let firsts := frontier false candidates
      let lasts := frontier true candidates
      if firsts.length ≤ lasts.length then
        firsts.any (fun v => canOrder cap (candidates.filter (lessB v)) k)
      else
        lasts.any (fun v => canOrder cap (candidates.filter (fun w => lessB w v)) k)

private theorem canOrder_with_length (cap : List Triple → ℕ)
    (hcap : ∀ C W : List Triple, W.Pairwise less → (∀ v ∈ W, v ∈ C) → W.length ≤ cap C)
    (k : ℕ) {C W : List Triple} (hk : W.length = k) (hW : W.Pairwise less)
    (hsub : ∀ v ∈ W, v ∈ C) : canOrder cap C k = true := by
  induction k generalizing C W with
  | zero => rfl
  | succ k ih =>
    have nodup : W.Nodup := hW.imp (fun {u v} huv eq => by
      subst v
      simp [less] at huv)
    have size := nodup.length_le_of_subset (fun _ hv => hsub _ hv)
    have bound := hcap C W hW hsub
    rw [canOrder, if_neg (by omega)]
    dsimp only
    split
    · apply List.any_eq_true.mpr
      cases W with
      | nil => simp at hk
      | cons x xs =>
        obtain ⟨y, hy, hyx⟩ := frontier_covers false (hsub x List.mem_cons_self)
        refine ⟨y, hy, ih (by simpa using hk : xs.length = k) (List.pairwise_cons.mp hW).2 ?_⟩
        intro v hv
        apply List.mem_filter.mpr
        refine ⟨hsub v (List.mem_cons_of_mem _ hv), (lessB_spec _ _).2 ?_⟩
        have hxv := (List.pairwise_cons.mp hW).1 v hv
        simp [dominates, below] at hyx
        unfold less at hxv ⊢
        omega
    · apply List.any_eq_true.mpr
      rcases List.eq_nil_or_concat' W with rfl | ⟨xs, x, rfl⟩
      · simp at hk
      obtain ⟨y, hy, hyx⟩ := frontier_covers true (hsub x (by simp))
      have hp := List.pairwise_append.mp hW
      refine ⟨y, hy, ih (by simpa using hk : xs.length = k) hp.1 ?_⟩
      intro v hv
      apply List.mem_filter.mpr
      refine ⟨hsub v (by simp [hv]), (lessB_spec _ _).2 ?_⟩
      have hvx := hp.2.2 v hv x (by simp)
      simp [dominates, below] at hyx
      unfold less at hvx ⊢
      omega

theorem canOrder_complete (cap : List Triple → ℕ)
    (hcap : ∀ C W : List Triple, W.Pairwise less → (∀ v ∈ W, v ∈ C) → W.length ≤ cap C)
    {C W : List Triple} (hW : W.Pairwise less) (hsub : ∀ v ∈ W, v ∈ C) :
    canOrder cap C W.length = true :=
  canOrder_with_length cap hcap W.length rfl hW hsub

theorem length_lt_of_canOrder_false (cap : List Triple → ℕ)
    (hcap : ∀ C W : List Triple, W.Pairwise less → (∀ v ∈ W, v ∈ C) → W.length ≤ cap C)
    {C W : List Triple} {k : ℕ} (refuted : canOrder cap C k = false)
    (hW : W.Pairwise less) (hsub : ∀ v ∈ W, v ∈ C) : W.length < k := by
  by_contra! h
  have hs := List.take_sublist k W
  have yes := canOrder_complete cap hcap (hW.sublist hs) (fun v hv => hsub v (hs.subset hv))
  rw [List.length_take, Nat.min_eq_left h, refuted] at yes
  contradiction

end OMA.IncreasingTriples

namespace OMA.IncreasingTriples

open OMA.S_oeis_a341822

/-- Enumerate a box in lexicographic coordinate order. -/
def box (n : ℕ) : List Triple :=
  (List.range n).flatMap fun x =>
    (List.range n).flatMap fun y =>
      (List.range n).map fun z => (x, y, z)

theorem mem_box {n : ℕ} {u : Triple} : u ∈ box n ↔ inBox n u := by
  obtain ⟨x, y, z⟩ := u
  simp [box, inBox, eq_comm]

def anchored (n : ℕ) (same : Bool) : List Triple :=
  (box n).filter fun u => decide (inAnchoredBox n same u)

theorem mem_anchored {n : ℕ} {same : Bool} {u : Triple} (h : inAnchoredBox n same u) :
    u ∈ anchored n same := by
  exact List.mem_filter.mpr ⟨mem_box.mpr h.1, decide_eq_true h⟩

/-- First integer lengths exceeding the real bound for the nontrivial cases. -/
def forbidden (n : ℕ) : ℕ :=
  if n = 3 then 6 else if n = 4 then 9 else if n = 5 then 12 else if n = 6 then 15 else 19

private theorem forbidden_ge_four (n : ℕ) (hn₃ : 3 ≤ n) (hn₇ : n ≤ 7) :
    4 ≤ forbidden n := by interval_cases n <;> decide

private theorem forbidden_sq (n : ℕ) (hn₃ : 3 ≤ n) (hn₇ : n ≤ 7) :
    (forbidden n - 1) ^ 2 ≤ n ^ 3 := by interval_cases n <;> decide

theorem less_asNat {n : ℕ} {u v : Fin n × Fin n × Fin n} (h : TwoLess u v) :
    less (asNat u) (asNat v) := h

private theorem map_box {n : ℕ} {l : List (Fin n × Fin n × Fin n)} :
    ∀ u ∈ l.map asNat, inBox n u := by
  intro u hu
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
  exact ⟨v.1.isLt, v.2.1.isLt, v.2.2.isLt⟩

private theorem length_two {l : List Triple} (hp : l.Pairwise less)
    (hb : ∀ u ∈ l, inBox 2 u) : l.length ≤ 2 := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  all_goals try simp
  have hxy := (List.pairwise_cons.mp hp).1 y (by simp)
  have hyz := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 z (by simp)
  have hby := hb y (by simp)
  have hbz := hb z (by simp)
  unfold less at hxy hyz
  unfold inBox at hby hbz
  omega

private theorem rpow_bound_of_sq {n k : ℕ} (h : k ^ 2 ≤ n ^ 3) :
    (k : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hpower : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
    calc
      _ = (n : ℝ) ^ (((3 : ℝ) / 2) * ((2 : ℕ) : ℝ)) :=
        (Real.rpow_mul_natCast (by positivity) _ _).symm
      _ = (n : ℝ) ^ ((3 : ℕ) : ℝ) := by (congr 1; norm_num)
      _ = _ := Real.rpow_natCast _ _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hpower]
  exact_mod_cast h

theorem finite_cases
    (hsearch : ∀ n, 3 ≤ n → n ≤ 7 → ∀ same : Bool, ∀ W : List Triple,
      W.Pairwise less → (∀ u ∈ W, u ∈ anchored n same) → W.length < forbidden n - 4) :
    OMA.R_oeis_a341822_R1.H1 := by
  intro n hn
  have hr : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  rw [← Nat.le_floor_iff hr]
  apply csSup_le
  · exact ⟨0, [], rfl, by simp⟩
  intro k hk
  obtain ⟨l, rfl, hl⟩ := hk
  apply (Nat.le_floor_iff hr).2
  apply rpow_bound_of_sq
  by_cases h₁ : n ≤ 1
  · have hn' : l.Nodup := hl.imp (fun {u v} huv he => by subst v; simp [TwoLess] at huv)
    have hlen := hn'.length_le_card
    simp only [Fintype.card_prod, Fintype.card_fin] at hlen
    interval_cases n <;> simp_all
  let l' : List Triple := l.map asNat
  have hp : l'.Pairwise less := hl.map asNat (fun _ _ h => less_asNat h)
  have hcard : l'.length = l.length := List.length_map ..
  by_cases h₂ : n = 2
  · subst n
    have hlen := length_two hp (map_box (l := l))
    rw [hcard] at hlen
    exact (Nat.pow_le_pow_left hlen 2).trans (by decide)
  have hn₃ : 3 ≤ n := by omega
  have hlen : l.length < forbidden n := by
    by_contra! h
    have hfour := forbidden_ge_four n hn₃ hn
    have hlong : 4 ≤ l'.length := by omega
    obtain ⟨same, W, hWlen, hW, hWbox⟩ :=
      inner_of_pairwise n (by omega) l' hlong hp (map_box (l := l))
    have hs := hsearch n hn₃ hn same W hW (fun u hu => mem_anchored (hWbox u hu))
    omega
  have hsq := forbidden_sq n hn₃ hn
  exact (Nat.pow_le_pow_left (by omega : l.length ≤ forbidden n - 1) 2).trans hsq

end OMA.IncreasingTriples

namespace OMA.IncreasingTriples

/-- The Boolean is true when a maximal last endpoint is removed. -/
abbrev OrderMove := Bool × Triple

def orderChild (C : List Triple) (move : OrderMove) : List Triple :=
  if move.1 then C.filter (fun w => lessB w move.2)
  else C.filter (lessB move.2)

/-- The branches examined by the positive-length search at remaining length `k+1`. -/
def orderMoves (cap : List Triple → ℕ) (C : List Triple) (k : ℕ) : List OrderMove :=
  if C.length < k+1 ∨ cap C < k+1 then [] else
    let firsts := frontier false C
    let lasts := frontier true C
    if firsts.length ≤ lasts.length then firsts.map (fun v => (false, v))
    else lasts.map (fun v => (true, v))

def orderChildren (cap : List Triple → ℕ) (C : List Triple) (k : ℕ) : List (List Triple) :=
  (orderMoves cap C k).map (orderChild C)

theorem canOrder_children (cap : List Triple → ℕ) (C : List Triple) (k : ℕ) :
    canOrder cap C (k+1) = (orderChildren cap C k).any (fun D => canOrder cap D k) := by
  rw [canOrder]
  unfold orderChildren orderMoves
  split
  · simp
  · dsimp only
    split <;> simp [List.any_map, Function.comp_def, orderChild]

theorem reject_of_moves (cap : List Triple → ℕ) {C : List Triple} {k : ℕ}
    (reject : ∀ m ∈ orderMoves cap C k, canOrder cap (orderChild C m) k = false) :
    canOrder cap C (k+1) = false := by
  rw [canOrder_children]
  apply List.any_eq_false.mpr
  intro D hD
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hD
  simp [reject m hm]

/-- Replay a coordinate trace without recomputing the cap or either frontier of an ancestor. -/
def orderReplay (C : List Triple) (trace : List OrderMove) : List Triple :=
  trace.foldl orderChild C

/-- All unpruned endpoint traces of depth `d` at a root with required length `k+d`.
The residual search length at each checkpoint is `k`. -/
def orderCheckpoints (cap : List Triple → ℕ) (C : List Triple) (k : ℕ) :
    ℕ → List (List OrderMove)
  | 0 => [[]]
  | d+1 => (orderMoves cap C (k+d)).flatMap (fun m =>
      (orderCheckpoints cap (orderChild C m) k d).map (fun path => m :: path))

theorem reject_of_checkpoints (cap : List Triple → ℕ) {C : List Triple} (k d : ℕ)
    (reject : ∀ path ∈ orderCheckpoints cap C k d, canOrder cap (orderReplay C path) k = false) :
    canOrder cap C (k+d) = false := by
  induction d generalizing C with
  | zero => exact reject [] (by simp [orderCheckpoints])
  | succ d ih =>
    apply reject_of_moves
    intro m hm
    apply ih
    intro path hp
    apply reject (m :: path)
    rw [orderCheckpoints, List.mem_flatMap]
    exact ⟨m, hm, List.mem_map.mpr ⟨path, hp, rfl⟩⟩

/-- The coverage proof computes only the first `d` levels. Each remaining subtree can be
checked in its own named theorem, with `orderReplay C path` given by a short literal path. -/
theorem reject_of_trace_cover (cap : List Triple → ℕ) {C : List Triple} (k d : ℕ)
    (paths : List (List OrderMove))
    (cover : (orderCheckpoints cap C k d).all (fun path => paths.contains path) = true)
    (reject : ∀ path ∈ paths, canOrder cap (orderReplay C path) k = false) :
    canOrder cap C (k+d) = false := by
  apply reject_of_checkpoints
  intro path hp
  exact reject path (by simpa using List.all_eq_true.mp cover path hp)

/-- For a certificate listing the traces in search order, a single list equality checks
coverage in linear time in the number of output moves. -/
theorem reject_of_traces_eq (cap : List Triple → ℕ) {C : List Triple} (k d : ℕ)
    (paths : List (List OrderMove)) (cover : orderCheckpoints cap C k d = paths)
    (reject : ∀ path ∈ paths, canOrder cap (orderReplay C path) k = false) :
    canOrder cap C (k+d) = false :=
  reject_of_checkpoints cap k d (by simpa only [cover] using reject)

end OMA.IncreasingTriples

namespace OMA.IncreasingTriples

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem small_refuted (n : ℕ) (h₃ : 3 ≤ n) (h₆ : n ≤ 6) (same : Bool) :
    canOrder colorBound (anchored n same) (forbidden n - 4) = false := by
  interval_cases n <;> cases same <;> decide +kernel

private def paths_true : List (List OrderMove) := [
  [(false, 0, 2, 2), (false, 0, 3, 3), (false, 0, 4, 4)],
  [(false, 0, 2, 2), (false, 0, 3, 3), (false, 1, 0, 4)],
  [(false, 0, 2, 2), (false, 0, 3, 3), (false, 1, 4, 0)],
  [(false, 0, 2, 2), (false, 1, 0, 3), (true, 5, 4, 6)],
  [(false, 0, 2, 2), (false, 1, 0, 3), (true, 5, 6, 4)],
  [(false, 0, 2, 2), (false, 1, 0, 3), (true, 6, 4, 4)],
  [(false, 0, 2, 2), (false, 1, 3, 0), (true, 5, 4, 6)],
  [(false, 0, 2, 2), (false, 1, 3, 0), (true, 5, 6, 4)],
  [(false, 0, 2, 2), (false, 1, 3, 0), (true, 6, 4, 4)],
  [(false, 1, 0, 2), (true, 5, 4, 6), (false, 0, 2, 3)],
  [(false, 1, 0, 2), (true, 5, 4, 6), (false, 1, 1, 3)],
  [(false, 1, 0, 2), (true, 5, 4, 6), (false, 2, 0, 3)],
  [(false, 1, 0, 2), (true, 5, 4, 6), (false, 2, 1, 2)],
  [(false, 1, 0, 2), (true, 5, 4, 6), (false, 2, 2, 0)],
  [(false, 1, 0, 2), (true, 5, 6, 4), (false, 0, 2, 3)],
  [(false, 1, 0, 2), (true, 5, 6, 4), (false, 1, 1, 3)],
  [(false, 1, 0, 2), (true, 5, 6, 4), (false, 2, 0, 3)],
  [(false, 1, 0, 2), (true, 5, 6, 4), (false, 2, 1, 2)],
  [(false, 1, 0, 2), (true, 5, 6, 4), (false, 2, 2, 0)],
  [(false, 1, 0, 2), (true, 6, 4, 4), (true, 5, 3, 6)],
  [(false, 1, 0, 2), (true, 6, 4, 4), (true, 5, 6, 3)],
  [(false, 1, 0, 2), (true, 6, 4, 4), (true, 6, 3, 3)],
  [(false, 1, 2, 0), (true, 5, 4, 6), (false, 0, 3, 2)],
  [(false, 1, 2, 0), (true, 5, 4, 6), (false, 1, 3, 1)],
  [(false, 1, 2, 0), (true, 5, 4, 6), (false, 2, 0, 2)],
  [(false, 1, 2, 0), (true, 5, 4, 6), (false, 2, 2, 1)],
  [(false, 1, 2, 0), (true, 5, 4, 6), (false, 2, 3, 0)],
  [(false, 1, 2, 0), (true, 5, 6, 4), (false, 0, 3, 2)],
  [(false, 1, 2, 0), (true, 5, 6, 4), (false, 1, 3, 1)],
  [(false, 1, 2, 0), (true, 5, 6, 4), (false, 2, 0, 2)],
  [(false, 1, 2, 0), (true, 5, 6, 4), (false, 2, 2, 1)],
  [(false, 1, 2, 0), (true, 5, 6, 4), (false, 2, 3, 0)],
  [(false, 1, 2, 0), (true, 6, 4, 4), (true, 5, 3, 6)],
  [(false, 1, 2, 0), (true, 6, 4, 4), (true, 5, 6, 3)],
  [(false, 1, 2, 0), (true, 6, 4, 4), (true, 6, 3, 3)]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem covered_true : orderCheckpoints colorBound (anchored 7 true) 12 3 = paths_true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_0 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 0, 3, 3), (false, 0, 4, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_1 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 0, 3, 3), (false, 1, 0, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_2 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 0, 3, 3), (false, 1, 4, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_3 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 1, 0, 3), (true, 5, 4, 6)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_4 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 1, 0, 3), (true, 5, 6, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_5 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 1, 0, 3), (true, 6, 4, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_6 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 1, 3, 0), (true, 5, 4, 6)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_7 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 1, 3, 0), (true, 5, 6, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_8 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 0, 2, 2), (false, 1, 3, 0), (true, 6, 4, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_9 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 4, 6), (false, 0, 2, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_10 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 4, 6), (false, 1, 1, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_11 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 4, 6), (false, 2, 0, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_12 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 4, 6), (false, 2, 1, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_13 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 4, 6), (false, 2, 2, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_14 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 6, 4), (false, 0, 2, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_15 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 6, 4), (false, 1, 1, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_16 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 6, 4), (false, 2, 0, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_17 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 6, 4), (false, 2, 1, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_18 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 5, 6, 4), (false, 2, 2, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_19 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 6, 4, 4), (true, 5, 3, 6)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_20 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 6, 4, 4), (true, 5, 6, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_21 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 0, 2), (true, 6, 4, 4), (true, 6, 3, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_22 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 4, 6), (false, 0, 3, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_23 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 4, 6), (false, 1, 3, 1)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_24 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 4, 6), (false, 2, 0, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_25 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 4, 6), (false, 2, 2, 1)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_26 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 4, 6), (false, 2, 3, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_27 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 6, 4), (false, 0, 3, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_28 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 6, 4), (false, 1, 3, 1)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_29 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 6, 4), (false, 2, 0, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_30 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 6, 4), (false, 2, 2, 1)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_31 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 5, 6, 4), (false, 2, 3, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_32 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 6, 4, 4), (true, 5, 3, 6)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_33 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 6, 4, 4), (true, 5, 6, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_true_34 :
    canOrder colorBound (orderReplay (anchored 7 true) [(false, 1, 2, 0), (true, 6, 4, 4), (true, 6, 3, 3)]) 12 = false := by
  decide +kernel

private theorem seven_true : canOrder colorBound (anchored 7 true) (forbidden 7 - 4) = false := by

  apply reject_of_traces_eq colorBound 12 3 paths_true covered_true
  intro path hp
  simp only [paths_true, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_true_0
  · exact branch_true_1
  · exact branch_true_2
  · exact branch_true_3
  · exact branch_true_4
  · exact branch_true_5
  · exact branch_true_6
  · exact branch_true_7
  · exact branch_true_8
  · exact branch_true_9
  · exact branch_true_10
  · exact branch_true_11
  · exact branch_true_12
  · exact branch_true_13
  · exact branch_true_14
  · exact branch_true_15
  · exact branch_true_16
  · exact branch_true_17
  · exact branch_true_18
  · exact branch_true_19
  · exact branch_true_20
  · exact branch_true_21
  · exact branch_true_22
  · exact branch_true_23
  · exact branch_true_24
  · exact branch_true_25
  · exact branch_true_26
  · exact branch_true_27
  · exact branch_true_28
  · exact branch_true_29
  · exact branch_true_30
  · exact branch_true_31
  · exact branch_true_32
  · exact branch_true_33
  · exact branch_true_34

private def paths_false : List (List OrderMove) := [
  [(false, 0, 2, 2), (false, 0, 3, 3), (false, 0, 4, 4)],
  [(false, 0, 2, 2), (false, 0, 3, 3), (false, 1, 0, 4)],
  [(false, 0, 2, 2), (false, 0, 3, 3), (false, 1, 4, 0)],
  [(false, 0, 2, 2), (false, 1, 0, 3), (true, 4, 5, 6)],
  [(false, 0, 2, 2), (false, 1, 0, 3), (true, 4, 6, 4)],
  [(false, 0, 2, 2), (false, 1, 0, 3), (true, 6, 5, 4)],
  [(false, 0, 2, 2), (false, 1, 3, 0), (true, 4, 5, 6)],
  [(false, 0, 2, 2), (false, 1, 3, 0), (true, 4, 6, 4)],
  [(false, 0, 2, 2), (false, 1, 3, 0), (true, 6, 5, 4)],
  [(false, 1, 0, 2), (true, 4, 5, 6), (false, 0, 2, 3)],
  [(false, 1, 0, 2), (true, 4, 5, 6), (false, 1, 1, 3)],
  [(false, 1, 0, 2), (true, 4, 5, 6), (false, 2, 0, 3)],
  [(false, 1, 0, 2), (true, 4, 5, 6), (false, 2, 1, 2)],
  [(false, 1, 0, 2), (true, 4, 5, 6), (false, 2, 2, 0)],
  [(false, 1, 0, 2), (true, 4, 6, 4), (true, 3, 5, 6)],
  [(false, 1, 0, 2), (true, 4, 6, 4), (true, 3, 6, 3)],
  [(false, 1, 0, 2), (true, 4, 6, 4), (true, 6, 5, 3)],
  [(false, 1, 0, 2), (true, 6, 5, 4), (false, 0, 2, 3)],
  [(false, 1, 0, 2), (true, 6, 5, 4), (false, 1, 1, 3)],
  [(false, 1, 0, 2), (true, 6, 5, 4), (false, 2, 0, 3)],
  [(false, 1, 0, 2), (true, 6, 5, 4), (false, 2, 1, 2)],
  [(false, 1, 0, 2), (true, 6, 5, 4), (false, 2, 2, 0)],
  [(false, 1, 2, 0), (true, 4, 5, 6), (false, 0, 3, 2)],
  [(false, 1, 2, 0), (true, 4, 5, 6), (false, 1, 3, 1)],
  [(false, 1, 2, 0), (true, 4, 5, 6), (false, 2, 0, 2)],
  [(false, 1, 2, 0), (true, 4, 5, 6), (false, 2, 2, 1)],
  [(false, 1, 2, 0), (true, 4, 5, 6), (false, 2, 3, 0)],
  [(false, 1, 2, 0), (true, 4, 6, 4), (true, 3, 5, 6)],
  [(false, 1, 2, 0), (true, 4, 6, 4), (true, 3, 6, 3)],
  [(false, 1, 2, 0), (true, 4, 6, 4), (true, 6, 5, 3)],
  [(false, 1, 2, 0), (true, 6, 5, 4), (false, 0, 3, 2)],
  [(false, 1, 2, 0), (true, 6, 5, 4), (false, 1, 3, 1)],
  [(false, 1, 2, 0), (true, 6, 5, 4), (false, 2, 0, 2)],
  [(false, 1, 2, 0), (true, 6, 5, 4), (false, 2, 2, 1)],
  [(false, 1, 2, 0), (true, 6, 5, 4), (false, 2, 3, 0)]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem covered_false : orderCheckpoints colorBound (anchored 7 false) 12 3 = paths_false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_0 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 0, 3, 3), (false, 0, 4, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_1 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 0, 3, 3), (false, 1, 0, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_2 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 0, 3, 3), (false, 1, 4, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_3 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 1, 0, 3), (true, 4, 5, 6)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_4 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 1, 0, 3), (true, 4, 6, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_5 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 1, 0, 3), (true, 6, 5, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_6 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 1, 3, 0), (true, 4, 5, 6)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_7 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 1, 3, 0), (true, 4, 6, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_8 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 0, 2, 2), (false, 1, 3, 0), (true, 6, 5, 4)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_9 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 4, 5, 6), (false, 0, 2, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_10 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 4, 5, 6), (false, 1, 1, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_11 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 4, 5, 6), (false, 2, 0, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_12 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 4, 5, 6), (false, 2, 1, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_13 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 4, 5, 6), (false, 2, 2, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_14 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 4, 6, 4), (true, 3, 5, 6)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_15 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 4, 6, 4), (true, 3, 6, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_16 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 4, 6, 4), (true, 6, 5, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_17 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 6, 5, 4), (false, 0, 2, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_18 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 6, 5, 4), (false, 1, 1, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_19 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 6, 5, 4), (false, 2, 0, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_20 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 6, 5, 4), (false, 2, 1, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_21 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 0, 2), (true, 6, 5, 4), (false, 2, 2, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_22 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 4, 5, 6), (false, 0, 3, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_23 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 4, 5, 6), (false, 1, 3, 1)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_24 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 4, 5, 6), (false, 2, 0, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_25 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 4, 5, 6), (false, 2, 2, 1)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_26 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 4, 5, 6), (false, 2, 3, 0)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_27 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 4, 6, 4), (true, 3, 5, 6)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_28 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 4, 6, 4), (true, 3, 6, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_29 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 4, 6, 4), (true, 6, 5, 3)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_30 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 6, 5, 4), (false, 0, 3, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_31 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 6, 5, 4), (false, 1, 3, 1)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_32 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 6, 5, 4), (false, 2, 0, 2)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_33 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 6, 5, 4), (false, 2, 2, 1)]) 12 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000000 in
private theorem branch_false_34 :
    canOrder colorBound (orderReplay (anchored 7 false) [(false, 1, 2, 0), (true, 6, 5, 4), (false, 2, 3, 0)]) 12 = false := by
  decide +kernel

private theorem seven_false : canOrder colorBound (anchored 7 false) (forbidden 7 - 4) = false := by

  apply reject_of_traces_eq colorBound 12 3 paths_false covered_false
  intro path hp
  simp only [paths_false, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_false_0
  · exact branch_false_1
  · exact branch_false_2
  · exact branch_false_3
  · exact branch_false_4
  · exact branch_false_5
  · exact branch_false_6
  · exact branch_false_7
  · exact branch_false_8
  · exact branch_false_9
  · exact branch_false_10
  · exact branch_false_11
  · exact branch_false_12
  · exact branch_false_13
  · exact branch_false_14
  · exact branch_false_15
  · exact branch_false_16
  · exact branch_false_17
  · exact branch_false_18
  · exact branch_false_19
  · exact branch_false_20
  · exact branch_false_21
  · exact branch_false_22
  · exact branch_false_23
  · exact branch_false_24
  · exact branch_false_25
  · exact branch_false_26
  · exact branch_false_27
  · exact branch_false_28
  · exact branch_false_29
  · exact branch_false_30
  · exact branch_false_31
  · exact branch_false_32
  · exact branch_false_33
  · exact branch_false_34

end OMA.IncreasingTriples

open OMA.IncreasingTriples in
theorem OMA.solution : OMA.R_oeis_a341822_R1.H1 := by
  apply finite_cases
  intro n h₃ h₇ same W hW hsub
  apply length_lt_of_canOrder_false colorBound colorBound_sound _ hW hsub
  by_cases h₆ : n ≤ 6
  · exact small_refuted n h₃ h₆ same
  have hn : n = 7 := by omega
  subst n
  cases same
  · exact seven_false
  · exact seven_true
