import OMAReductions.R_oeis_a394083_R1
import Mathlib

/-!
# Rotations for the eight- and ten-cycle complements

Credit: @AlbertYe2. The face-length argument uses the setup of the parent
reduction by @romechenko. The two upper bounds are explicit rotations.
For the ten-vertex lower bound, each possible directed quadrilateral has
an exhaustive certificate. At each certificate node an uncovered dart
must lie in a triangle. A candidate overlaps a previous face, closes a
vertex-link cycle of length under seven, or recurses to the next node.
The Boolean verifier has a soundness proof and the kernel checks its output
for all 400 quadrilaterals. No graph-label symmetry assumption is needed.
-/

namespace OMA.RotationFaces

open OMA.S_oeis_a394083 Finset

abbrev Face {n : ℕ} (r : Equiv.Perm (Dart n)) :=
  Quotient (Equiv.Perm.SameCycle.setoid (r * reversal n))

def faceOf {n : ℕ} (r : Equiv.Perm (Dart n)) (d : Dart n) : Face r :=
  Quotient.mk _ d

noncomputable def faceDarts {n : ℕ} (r : Equiv.Perm (Dart n)) (q : Face r) :
    Finset (Dart n) := by
  classical exact univ.filter (fun d ↦ faceOf r d = q)

-- Adapted from the face-slots argument in the parent reduction.
private theorem no_short (r : Equiv.Perm (Dart 10)) (hr : IsRotation r) (d : Dart 10) :
    (r * reversal 10) d ≠ d ∧ (r * reversal 10) ((r * reversal 10) d) ≠ d := by
  let f := r * reversal 10
  have tail (e : Dart 10) : (f e).val.1 = e.val.2 := hr.1 (reverseDart e)
  constructor
  · intro he
    exact d.property.1 ((congrArg (fun e : Dart 10 ↦ e.val.1) he).symm.trans (tail d))
  · intro he
    have hrev : f d = reverseDart d := by
      apply Subtype.ext
      exact Prod.ext (tail d) ((tail (f d)).symm.trans (congrArg (fun e : Dart 10 ↦ e.val.1) he))
    have another : ∀ e : Dart 10, ∃ e' : Dart 10, e.val.1 = e'.val.1 ∧ e ≠ e' := by decide +kernel
    obtain ⟨e,ht,hd⟩ := another (reverseDart d)
    exact hd ((hr.2 _ _ ht).eq_of_left hrev)

private theorem face_support {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) (d : Dart 10) :
    faceDarts r (faceOf r d) = ((r * reversal 10).cycleOf d).support := by
  classical
  ext e
  simp only [faceDarts, mem_filter, mem_univ, true_and,
    Equiv.Perm.mem_support_cycleOf_iff' (no_short r hr d).1]
  exact ⟨fun h ↦ (Quotient.exact h).symm, fun h ↦ Quotient.sound h.symm⟩

private theorem face_size_at_least_three {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    (q : Face r) : 3 ≤ (faceDarts r q).card := by
  induction q using Quotient.inductionOn with | _ d =>
  change 3 ≤ (faceDarts r (faceOf r d)).card
  rw [face_support hr]
  let f := r * reversal 10
  let k := (f.cycleOf d).support.card
  have hpos : 0 < k := Finset.card_pos.mpr ⟨d, (Equiv.Perm.mem_support_cycleOf_iff' (no_short r hr d).1).mpr
    (Equiv.Perm.SameCycle.refl f d)⟩
  have h1 := f.pow_mod_card_support_cycleOf_self_apply 1 d
  have h2 := f.pow_mod_card_support_cycleOf_self_apply 2 d
  change (f^(1%k)) d = (f^1) d at h1
  change (f^(2%k)) d = (f^2) d at h2
  change 3 ≤ k
  by_contra! hlt
  rcases (show k=1 ∨ k=2 by omega) with hk | hk
  · exact (no_short r hr d).1 (by simpa [hk,f] using h1.symm)
  · exact (no_short r hr d).2 (by simpa [hk,f,sq] using h2.symm)

/-- Any embedding at ten vertices of genus at most two has precisely one
quadrilateral and twenty-two triangles. The distinguished face is unique. -/
theorem ten_face_sizes (r : Equiv.Perm (Dart 10)) (hr : IsRotation r) {g : ℕ}
    (hg : g ≤ 2) (he : (2:ℤ)-2*(g:ℤ) = 10-35+(faces r:ℤ)) :
    g=2 ∧ faces r=23 ∧ ∃ q : Face r, (faceDarts r q).card=4 ∧
      ∀ q' : Face r, q'≠q → (faceDarts r q').card=3 := by
  classical
  let : Fintype (Face r) := Fintype.ofFinite _
  let L (q : Face r) := (faceDarts r q).card
  have hs : ∑ q : Face r, L q = 70 := by
    have eq := sum_card_fiberwise_eq_card_filter (univ : Finset (Dart 10))
      (univ : Finset (Face r)) (faceOf r)
    have hc : Fintype.card (Dart 10)=70 := by decide +kernel
    simpa [L, faceDarts, hc] using eq
  have hf : Fintype.card (Face r) = faces r := (Nat.card_eq_fintype_card).symm
  have lower (q : Face r) : 3 ≤ L q := face_size_at_least_three hr q
  let ex (q : Face r) := L q-3
  have hall : (∑ q : Face r, ex q) + 3*faces r = 70 := by
    calc
      _ = ∑ q : Face r, (ex q + 3) := by simp [sum_add_distrib, hf, mul_comm]
      _ = ∑ q : Face r, L q := sum_congr rfl fun q _ ↦ Nat.sub_add_cancel (lower q)
      _ = 70 := hs
  have hg2 : g=2 := by omega
  have hf23 : faces r=23 := by omega
  have hone : (∑ q : Face r, ex q)=1 := by omega
  have exist : ∃ q, ex q≠0 := by
    by_contra! h
    simp [h] at hone
  obtain ⟨q,hq⟩ := exist
  have split := univ.add_sum_erase ex (mem_univ q)
  have hv : ex q = 1 := by omega
  have rest : (∑ j ∈ univ.erase q, ex j)=0 := by omega
  refine ⟨hg2,hf23,q,?_,?_⟩
  · change L q=4
    dsimp [ex] at hv
    omega
  · intro j hj
    have hj' := single_le_sum (f:=ex) (fun i _ ↦ Nat.zero_le (ex i)) (mem_erase.mpr ⟨hj,mem_univ j⟩)
    have hz : ex j=0 := by omega
    change L j=3
    dsimp [ex] at hz
    have := lower j
    omega


/-- Return to a dart after k face steps is equivalent to divisibility by the
size of its quotient face. -/
theorem face_period_iff {r : Equiv.Perm (Dart 10)} (hr : IsRotation r) (d : Dart 10)
    (k : ℕ) : ((r*reversal 10)^k) d = d ↔ k % (faceDarts r (faceOf r d)).card = 0 := by
  rw [face_support hr]
  have h := (r*reversal 10).zpow_eq_zpow_on_iff (m:=(k:ℤ)) (n:=0) (no_short r hr d).1
  simpa only [zpow_natCast, zpow_zero, Equiv.Perm.one_apply, Int.zero_emod,
    ← Int.natCast_mod, Nat.cast_eq_zero] using h

/-- The four-step darts occupy one face. All other darts return in three
steps, so an exhaustive search can use bounded powers only. -/
theorem ten_face_powers (r : Equiv.Perm (Dart 10)) (hr : IsRotation r) {g : ℕ}
    (hg : g ≤ 2) (he : (2:ℤ)-2*(g:ℤ) = 10-35+(faces r:ℤ)) :
    ∃ d : Dart 10, ∀ e : Dart 10,
      (((r*reversal 10)^4) e = e ↔ (r*reversal 10).SameCycle d e) ∧
      (((r*reversal 10)^3) e = e ↔ ¬ (r*reversal 10).SameCycle d e) := by
  obtain ⟨_,_,q,hfour,hthree⟩ := ten_face_sizes r hr hg he
  refine ⟨q.out,fun e ↦ ?_⟩
  have hrel : (r*reversal 10).SameCycle q.out e ↔ faceOf r e = q := by
    constructor
    · intro h
      exact (Quotient.sound h.symm).trans q.out_eq
    · intro h
      exact Quotient.exact (q.out_eq.trans h.symm)
  rw [face_period_iff hr,face_period_iff hr,hrel]
  by_cases h : faceOf r e=q
  · simp [h,hfour]
  · simp [h,hthree _ h]

end OMA.RotationFaces

namespace OMA.CycleCover

abbrev Arc := ℕ × ℕ
abbrev Turn := ℕ × ℕ × ℕ
abbrev Face := List Turn

def incoming (t : Turn) : Arc := (t.1, t.2.1)

def covers (f : Face) (d : Arc) : Bool := f.any (fun t => incoming t == d)

def covered (s : List Face) (d : Arc) : Bool := s.any (fun f => covers f d)

def overlaps (f : Face) (s : List Face) : Bool := f.any (fun t => covered s (incoming t))

def edge (a b : ℕ) : Bool := a != b && (a+1)%10 != b && (b+1)%10 != a

def darts : List Arc := (List.range 10).flatMap fun a =>
  ((List.range 10).filter (edge a)).map (a, ·)

def triangle (a b c : ℕ) : Face := [(a,b,c),(b,c,a),(c,a,b)]

def quad (a b c d : ℕ) : Face := [(a,b,c),(b,c,d),(c,d,a),(d,a,b)]

def triangles : List Face := (List.range 10).flatMap fun a =>
  ((List.range 10).filter (fun b => a < b && edge a b)).flatMap fun b =>
    (((List.range 10).filter fun c => a < c && edge b c && edge c a).map (triangle a b))

def quads : List Face := (List.range 10).flatMap fun a =>
  ((List.range 10).filter (fun b => a < b && edge a b)).flatMap fun b =>
    ((List.range 10).filter (fun c => a < c && edge b c)).flatMap fun c =>
      (((List.range 10).filter fun d => a < d && b != d && edge c d && edge d a).map
        (quad a b c))

/-- Generate the same candidate list directly from the endpoints of the pivot. -/
def trianglesAt (d : Arc) : List Face :=
  ((List.range 10).filter fun c => edge d.2 c && edge c d.1).map fun c =>
    if c < d.1 && c < d.2 then triangle c d.1 d.2
    else if d.1 < d.2 then triangle d.1 d.2 c else triangle d.2 c d.1

private theorem trianglesAt_eq {d : Arc} (hd : d ∈ darts) :
    trianglesAt d = triangles.filter (covers · d) := by
  have verified : darts.all (fun v => trianglesAt v == triangles.filter (covers · v)) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp verified _ hd)

def isDart (d : Arc) : Bool := decide (d.1<10) && decide (d.2<10) && edge d.1 d.2

private theorem mem_darts_from_isDart {d : Arc} (h : isDart d = true) : d ∈ darts := by
  rcases d with ⟨a,b⟩
  simp only [isDart,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [darts,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range]
  exact ⟨a,h.1.1,b,⟨h.1.2,h.2⟩,rfl⟩

def containsTurn (s : List Face) (t : Turn) : Bool := s.any (fun f => f.contains t)

def links (center first : ℕ) : List ℕ → List Turn
  | [] => []
  | next :: rest => (first,center,next) :: links center next rest

def closedLink (center first : ℕ) (rest : List ℕ) : List Turn :=
  links center first (rest ++ [first])

inductive Token where
  | visit (d : Arc)
  | loop (center first : ℕ) (rest : List ℕ)
  deriving Inhabited, Repr

def loopCheck (s : List Face) (center first : ℕ) (rest : List ℕ) : Bool :=
  decide (rest.length < 6) && (closedLink center first rest).all (containsTurn s)

def checkChoices (next : List Face → List Token → Option (List Token)) (s : List Face) :
    List Face → List Token → Option (List Token)
  | [], code => some code
  | f :: fs, code =>
    if overlaps f s then checkChoices next s fs code
    else
      match code with
      | Token.loop center first rest :: tail =>
        if loopCheck (f :: s) center first rest then checkChoices next s fs tail else none
      | _ => (next (f :: s) code).bind (checkChoices next s fs)

def checkTree : ℕ → List Face → List Token → Option (List Token)
  | fuel+1, s, Token.visit d :: code =>
    if isDart d && !covered s d then
      checkChoices (checkTree fuel) s (trianglesAt d) code
    else none
  | _, _, _ => none

def checkRoot (q : Face) (code : List Token) : Bool :=
  match checkTree 23 [q] code with
  | some [] => true
  | _ => false

structure Cover (q : Face) (real : Face → Prop) : Prop where
  quad_real : real q
  fills : ∀ d ∈ darts, ∃ f, (f = q ∨ f ∈ triangles) ∧ covers f d = true ∧ real f
  shared : ∀ f g, real f → real g → (∃ d, covers f d = true ∧ covers g d = true) →
    ∀ d, covers f d = true → covers g d = true
  closed : ∀ center first rest, rest.length < 6 →
    (∀ t ∈ closedLink center first rest, ∃ f, real f ∧ t ∈ f) → False

private theorem covered_follows {s : List Face} {g : Face} {d : Arc}
    (hg : g ∈ s) (h : covers g d = true) : covered s d = true :=
  List.any_eq_true.mpr ⟨g,hg,h⟩

private theorem overlap_contradiction {q f : Face} {s : List Face} {d : Arc}
    {real : Face → Prop} (h : Cover q real) (hs : ∀ g ∈ s, real g)
    (hd : covered s d = false) (hc : covers f d = true)
    (ho : overlaps f s = true) (hf : real f) : False := by
  obtain ⟨turn,ht,ho⟩ := List.any_eq_true.mp ho
  obtain ⟨g,hg,hshared⟩ := List.any_eq_true.mp ho
  have hfirst : covers f (incoming turn) = true :=
    List.any_eq_true.mpr ⟨turn,ht,beq_self_eq_true _⟩
  have he := h.shared f g hf (hs g hg) ⟨incoming turn,hfirst,hshared⟩ d hc
  simp [covered_follows hg he] at hd

private theorem loop_contradiction {q : Face} {s : List Face} {real : Face → Prop}
    (h : Cover q real) (hs : ∀ g ∈ s, real g) {center first rest}
    (hc : loopCheck s center first rest = true) : False := by
  obtain ⟨hsmall,hall⟩ := Bool.and_eq_true_iff.mp hc
  apply h.closed center first rest (of_decide_eq_true hsmall)
  intro t ht
  obtain ⟨f,hf,htf⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall _ ht)
  exact ⟨f,hs f hf,List.contains_iff_mem.mp htf⟩

private theorem checkChoices_sound {q : Face} {real : Face → Prop} (h : Cover q real)
    {next : List Face → List Token → Option (List Token)}
    (hn : ∀ s code tail, next s code = some tail → q ∈ s → (∀ g ∈ s, real g) → False)
    {s : List Face} (hqs : q ∈ s) (hs : ∀ g ∈ s, real g) {d : Arc} (hd : covered s d = false)
    (fs : List Face) (hfs : ∀ f ∈ fs, covers f d = true) (code tail : List Token)
    (hcheck : checkChoices next s fs code = some tail) : ∀ f ∈ fs, ¬ real f := by
  induction fs generalizing code tail with
  | nil => simp
  | cons f fs ih =>
    have hfc := hfs f List.mem_cons_self
    have htc : ∀ g ∈ fs, covers g d = true := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have complete (continuation : List Token) (prune : ¬real f)
        (remain : checkChoices next s fs continuation = some tail) : ∀ g ∈ f :: fs, ¬real g := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact prune
      · exact ih htc continuation tail remain g hg
    have hcons (hf : real f) : ∀ g ∈ f :: s, real g := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hf
      · exact hs g hg
    simp only [checkChoices] at hcheck
    split at hcheck
    · rename_i hov
      exact complete code (overlap_contradiction h hs hd hfc hov) hcheck
    · cases code with
      | nil =>
        rw [Option.bind_eq_some_iff] at hcheck
        obtain ⟨middle, hnext, htail⟩ := hcheck
        exact complete middle (fun hr => hn _ _ _ hnext (List.mem_cons_of_mem _ hqs) (hcons hr)) htail
      | cons token code =>
        cases token with
        | visit e =>
          rw [Option.bind_eq_some_iff] at hcheck
          obtain ⟨middle, hnext, htail⟩ := hcheck
          exact complete middle (fun hr => hn _ _ _ hnext (List.mem_cons_of_mem _ hqs) (hcons hr)) htail
        | loop center first rest =>
          change (if loopCheck (f :: s) center first rest then
            checkChoices next s fs code else none) = some tail at hcheck
          by_cases hv : loopCheck (f :: s) center first rest = true
          · simp only [if_pos hv] at hcheck
            exact complete code (fun hr => loop_contradiction h (hcons hr) hv) hcheck
          · simp [hv] at hcheck

private theorem checkTree_sound {q : Face} {real : Face → Prop} (h : Cover q real)
    (fuel : ℕ) (s : List Face) (code tail : List Token)
    (hq : q ∈ s) (hs : ∀ g ∈ s, real g) (hcheck : checkTree fuel s code = some tail) : False := by
  induction fuel generalizing s code tail with
  | zero => simp [checkTree] at hcheck
  | succ fuel ih =>
    cases code with
    | nil => simp [checkTree] at hcheck
    | cons token code =>
      cases token with
      | loop center first rest => simp [checkTree] at hcheck
      | visit d =>
        simp only [checkTree] at hcheck
        split at hcheck
        · rename_i hdc
          obtain ⟨hd,hfresh⟩ := Bool.and_eq_true_iff.mp hdc
          have hda : d ∈ darts := mem_darts_from_isDart hd
          rw [trianglesAt_eq hda] at hcheck
          have hff : covered s d = false := by simpa using hfresh
          obtain ⟨f,hf,hdc,hreal⟩ := h.fills d hda
          have hft : f ∈ triangles := by
            rcases hf with rfl | hf
            · simp [covered_follows hq hdc] at hff
            · exact hf
          have hfn : f ∈ triangles.filter (covers · d) := List.mem_filter.mpr ⟨hft,hdc⟩
          have hns : ∀ t c b, checkTree fuel t c = some b → q ∈ t → (∀ g ∈ t, real g) → False :=
            fun t c b hb hqt ht => ih t c b hqt ht hb
          exact checkChoices_sound h hns hq hs hff _ (fun g hg => (List.mem_filter.mp hg).2)
            _ _ hcheck f hfn hreal
        · contradiction


theorem noCover {q : Face} {real : Face → Prop} {code : List Token}
    (hc : checkRoot q code = true) (h : Cover q real) : False := by
  unfold checkRoot at hc
  split at hc
  · rename_i he
    exact checkTree_sound h 23 [q] code [] (by simp) (by simpa using h.quad_real) he
  · contradiction

end OMA.CycleCover

namespace OMA.CycleCover
open OMA.S_oeis_a394083

def realTell (r : Equiv.Perm (Dart 10)) (f : Face) : Prop :=
  ∀ t ∈ f, ∃ d : Dart 10, d.val.1.val=t.1 ∧ d.val.2.val=t.2.1 ∧
    ((r*reversal 10) d).val.2.val=t.2.2

private theorem memTri {a b c : ℕ} (lt_a : a<10) (lt_b : b<10) (lt_c : c<10)
    (ab : a<b) (ac : a<c) (eab : edge a b=true) (ebc : edge b c=true)
    (eca : edge c a=true) : triangle a b c ∈ triangles := by
  simp only [triangles,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨a,lt_a,b,⟨lt_b,ab,eab⟩,c,⟨lt_c,⟨ac,ebc⟩,eca⟩,rfl⟩

private theorem memQuad {a b c d : ℕ} (ha : a<10) (hb : b<10) (hc : c<10) (hd : d<10)
    (ab : a<b) (ac : a<c) (ad : a<d) (bd : b≠d) (eab : edge a b=true)
    (ebc : edge b c=true) (ecd : edge c d=true) (eda : edge d a=true) :
    quad a b c d ∈ quads := by
  simp only [quads,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  exact ⟨a,ha,b,⟨hb,ab,eab⟩,c,⟨hc,ac,ebc⟩,d,⟨hd,⟨⟨ad,bd⟩,ecd⟩,eda⟩,rfl⟩

private def EqualTurns (f g : Face) : Prop := ∀ t, t ∈ f ↔ t ∈ g

private theorem canonicalTri {a b c : Fin 10}
    (ab : edge a b=true) (bc : edge b c=true) (ca : edge c a=true) :
    ∃ f ∈ triangles, EqualTurns f (triangle a b c) := by
  have ne {i j : Fin 10} (h : edge i j=true) : i.val≠j.val := by
    intro eq
    simp [edge,eq] at h
  have h := ne ab
  have h' := ne bc
  have h'' := ne ca
  rcases (show a.val<b.val ∧ a.val<c.val ∨ b.val<c.val ∧ b.val<a.val ∨
      c.val<a.val ∧ c.val<b.val by omega) with H|H|H
  · exact ⟨_,memTri a.isLt b.isLt c.isLt H.1 H.2 ab bc ca,fun _ ↦ Iff.rfl⟩
  · exact ⟨_,memTri b.isLt c.isLt a.isLt H.1 H.2 bc ca ab,
      by intro t; simp [triangle]; tauto⟩
  · exact ⟨_,memTri c.isLt a.isLt b.isLt H.1 H.2 ca ab bc,
      by intro t; simp [triangle]; tauto⟩

private theorem canonicalQuad {a b c d : Fin 10}
    (ab : edge a b=true) (bc : edge b c=true) (cd : edge c d=true) (da : edge d a=true)
    (ac : a.val≠c.val) (bd : b.val≠d.val) :
    ∃ f ∈ quads, EqualTurns f (quad a b c d) := by
  have ne {i j : Fin 10} (h : edge i j=true) : i.val≠j.val := by
    intro eq
    simp [edge,eq] at h
  have h := ne ab
  have h' := ne bc
  have h'' := ne cd
  have h''' := ne da
  rcases (show (a.val<b.val ∧ a.val<c.val ∧ a.val<d.val) ∨
      (b.val<c.val ∧ b.val<d.val ∧ b.val<a.val) ∨
      (c.val<d.val ∧ c.val<a.val ∧ c.val<b.val) ∨
      (d.val<a.val ∧ d.val<b.val ∧ d.val<c.val) by omega) with H|H|H|H
  · exact ⟨_,memQuad a.isLt b.isLt c.isLt d.isLt H.1 H.2.1 H.2.2 bd ab bc cd da,fun _ ↦ Iff.rfl⟩
  · exact ⟨_,memQuad b.isLt c.isLt d.isLt a.isLt H.1 H.2.1 H.2.2 ac.symm bc cd da ab,
      by intro t; simp [quad]; tauto⟩
  · exact ⟨_,memQuad c.isLt d.isLt a.isLt b.isLt H.1 H.2.1 H.2.2 bd.symm cd da ab bc,
      by intro t; simp [quad]; tauto⟩
  · exact ⟨_,memQuad d.isLt a.isLt b.isLt c.isLt H.1 H.2.1 H.2.2 ac da ab bc cd,
      by intro t; simp [quad]; tauto⟩

private def arcOf (e : Dart 10) : Arc := (e.val.1.val,e.val.2.val)

private theorem edgeOf (e : Dart 10) : edge e.val.1 e.val.2=true := by
  have h := e.property
  simp only [edge,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨fun eq ↦ h.1 (Fin.ext eq),h.2.1⟩,h.2.2⟩

private theorem tailOf (r : Equiv.Perm (Dart 10)) (hr : IsRotation r) (e : Dart 10) :
    ((r*reversal 10) e).val.1=e.val.2 := hr.1 (reverseDart e)

private theorem noBack (r : Equiv.Perm (Dart 10)) (hr : IsRotation r) (e : Dart 10) :
    e.val.1.val ≠ ((r*reversal 10) e).val.2.val := by
  intro he
  have eq : r (reverseDart e) = reverseDart e := Subtype.ext
    (Prod.ext (tailOf r hr e) (Fin.ext he.symm))
  have many : ∀ d : Dart 10, ∃ d' : Dart 10, d.val.1=d'.val.1 ∧ d≠d' := by decide +kernel
  obtain ⟨d,hd,hn⟩ := many (reverseDart e)
  exact hn ((hr.2 _ _ hd).eq_of_left eq)

private def observed (r : Equiv.Perm (Dart 10)) (d : Dart 10) : Turn :=
  (d.val.1.val,d.val.2.val,((r*reversal 10) d).val.2.val)

private theorem real_observed {r : Equiv.Perm (Dart 10)} {f : Face}
    (h : ∀ t ∈ f, ∃ e, observed r e=t) : realTell r f := by
  intro t ht
  obtain ⟨e,he⟩ := h t ht
  exact ⟨e,congrArg Prod.fst he,congrArg (fun u : Turn ↦ u.2.1) he,
    congrArg (fun u : Turn ↦ u.2.2) he⟩

private theorem same_real {r : Equiv.Perm (Dart 10)} {f g : Face} (h : EqualTurns f g)
    (hg : realTell r g) : realTell r f := fun t ht ↦ hg t ((h t).mp ht)

private theorem same_covers {f g : Face} (h : EqualTurns f g) {a : Arc}
    (hg : covers g a=true) : covers f a=true := by
  obtain ⟨t,ht,ha⟩ := List.any_eq_true.mp hg
  exact List.any_eq_true.mpr ⟨t,(h t).mpr ht,ha⟩

private theorem tri_of_dart (r : Equiv.Perm (Dart 10)) (hr : IsRotation r) (e : Dart 10)
    (h : ((r*reversal 10)^3) e=e) :
    ∃ f ∈ triangles, covers f (arcOf e)=true ∧ realTell r f := by
  let p := r*reversal 10
  change p (p (p e))=e at h
  have e1 : (p e).val.1=e.val.2 := tailOf r hr e
  have e2 : (p (p e)).val.1=(p e).val.2 := tailOf r hr (p e)
  have e3 : (p (p e)).val.2=e.val.1 := (tailOf r hr (p (p e))).symm.trans (congrArg (fun d : Dart 10 ↦ d.val.1) h)
  obtain ⟨f,hf,ht⟩ := canonicalTri (edgeOf e) (by simpa only [e1] using edgeOf (p e))
    (by simpa only [e2,e3] using edgeOf (p (p e)))
  refine ⟨f,hf,same_covers ht (by simp [covers,triangle,arcOf,incoming]),same_real ht (real_observed ?_)⟩
  intro t ht
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨e,rfl⟩
  · exact ⟨p e,by change ((p e).val.1.val,_,(p (p e)).val.2.val)=_; rw [e1,e3]⟩
  · exact ⟨p (p e),by change ((p (p e)).val.1.val,(p (p e)).val.2.val,(p (p (p e))).val.2.val)=_; rw [e2,e3,h]⟩

private theorem four_orbit {α : Type*} [Finite α] (p : Equiv.Perm α) (e v : α)
    (he : (p^4) e=e) (hv : p.SameCycle e v) :
    v=e ∨ v=p e ∨ v=p (p e) ∨ v=p (p (p e)) := by
  obtain ⟨k,hk⟩ := hv.exists_nat_pow_eq
  have hfold : (p^(k%4)) e=v := by
    calc
      (p^(k%4)) e = (p^(k%4)) (((p^4)^(k/4)) e) :=
        congrArg _ ((Equiv.Perm.pow_apply_eq_self_of_apply_eq_self he _).symm)
      _ = (p^(k%4+4*(k/4))) e := by rw [pow_add,pow_mul,Equiv.Perm.mul_apply]
      _ = v := by rwa [Nat.mod_add_div]
  rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with hk|hk|hk|hk
  · left; simpa [hk] using hfold.symm
  · right; left; simpa [hk] using hfold.symm
  · right; right; left; simpa [hk,sq] using hfold.symm
  · right; right; right; rw [hk] at hfold; exact hfold.symm

private theorem quad_of_dart (r : Equiv.Perm (Dart 10)) (hr : IsRotation r) (e : Dart 10)
    (h : ((r*reversal 10)^4) e=e) :
    ∃ q ∈ quads, realTell r q ∧ ∀ v, (r*reversal 10).SameCycle e v → covers q (arcOf v)=true := by
  let p := r*reversal 10
  have hp : p (p (p (p e)))=e := h
  have e1 : (p e).val.1=e.val.2 := tailOf r hr e
  have e2 : (p (p e)).val.1=(p e).val.2 := tailOf r hr (p e)
  have e3 : (p (p (p e))).val.1=(p (p e)).val.2 := tailOf r hr (p (p e))
  have e4 : (p (p (p e))).val.2=e.val.1 := (tailOf r hr (p (p (p e)))).symm.trans (congrArg (fun d : Dart 10 ↦ d.val.1) hp)
  have ac : e.val.1.val ≠ (p e).val.2.val := noBack r hr e
  have bd : e.val.2.val ≠ (p (p e)).val.2.val := by rw [←e1]; exact noBack r hr (p e)
  obtain ⟨q,hq,ht⟩ := canonicalQuad (edgeOf e) (by simpa only [e1] using edgeOf (p e))
    (by simpa only [e2] using edgeOf (p (p e))) (by simpa only [e3,e4] using edgeOf (p (p (p e)))) ac bd
  refine ⟨q,hq,same_real ht (real_observed ?_),?_⟩
  · intro t ht
    simp only [quad,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨e,rfl⟩
    · exact ⟨p e,by change ((p e).val.1.val,_,_)=_; rw [e1]⟩
    · exact ⟨p (p e),by change ((p (p e)).val.1.val,_,(p (p (p e))).val.2.val)=_; rw [e2,e4]⟩
    · exact ⟨p (p (p e)),by change ((p (p (p e))).val.1.val,(p (p (p e))).val.2.val,(p (p (p (p e)))).val.2.val)=_; rw [e3,e4,hp]⟩
  · intro v hv
    apply same_covers ht
    rcases four_orbit p e v h hv with rfl|rfl|rfl|rfl <;> simp [covers,quad,arcOf,incoming,e1,e2,e3,e4]

private theorem arc_lifts (d : Arc) (hd : d ∈ darts) : ∃ e : Dart 10, arcOf e=d := by
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
  obtain ⟨hb,hab⟩ := List.mem_filter.mp hb
  simp only [edge,Bool.and_eq_true,bne_iff_ne] at hab
  exact ⟨⟨(⟨a,List.mem_range.mp ha⟩,⟨b,List.mem_range.mp hb⟩),
    fun h ↦ hab.1.1 (congrArg Fin.val h),hab.1.2,hab.2⟩,rfl⟩

theorem rotation_fills (r : Equiv.Perm (Dart 10)) (hr : IsRotation r) {g : ℕ}
    (hg : g ≤ 2) (he : (2:ℤ)-2*(g:ℤ) = 10-35+(faces r:ℤ)) :
    ∃ q ∈ quads, realTell r q ∧ ∀ d ∈ darts,
      ∃ f, (f=q ∨ f∈triangles) ∧ covers f d=true ∧ realTell r f := by
  obtain ⟨e,periods⟩ := OMA.RotationFaces.ten_face_powers r hr hg he
  have h4 := (periods e).1.mpr Equiv.Perm.SameCycle.rfl
  obtain ⟨q,hq,realq,coverq⟩ := quad_of_dart r hr e h4
  refine ⟨q,hq,realq,?_⟩
  intro d hd
  obtain ⟨v,rfl⟩ := arc_lifts d hd
  by_cases same : (r*reversal 10).SameCycle e v
  · exact ⟨q,Or.inl rfl,coverq v same,realq⟩
  · obtain ⟨f,hf,hc,ht⟩ := tri_of_dart r hr v ((periods v).2.mpr same)
    exact ⟨f,Or.inr hf,hc,ht⟩

end OMA.CycleCover

namespace OMA.CycleCover

open OMA.S_oeis_a394083

private def dartArc (d : Dart 10) : Arc := (d.val.1.val,d.val.2.val)

private theorem dartArc_injective : Function.Injective dartArc := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem arc_turn {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    {f : Face} (h : realTell r f) {a b c : ℕ} (ht : (a,b,c) ∈ f) :
    ∃ d : Dart 10, dartArc d = (a,b) ∧ dartArc ((r*reversal 10) d) = (b,c) := by
  obtain ⟨d,ha,hb,hc⟩ := h _ ht
  have htail := congrArg Fin.val (hr.1 (reverseDart d))
  exact ⟨d,Prod.ext ha hb,Prod.ext (htail.trans hb) hc⟩

private theorem follows_from {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    {f : Face} (h : realTell r f) {a b c : ℕ} (ht : (a,b,c) ∈ f)
    {d : Dart 10} (hd : dartArc d = (a,b)) :
    dartArc ((r*reversal 10) d) = (b,c) := by
  obtain ⟨d',he,he'⟩ := arc_turn hr h ht
  obtain rfl := dartArc_injective (hd.trans he.symm)
  exact he'

private theorem triangle_shape {f : Face} (hf : f ∈ triangles) :
    ∃ a b c, f = triangle a b c := by
  simp only [triangles, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨a,_,b,_,c,_,rfl⟩ := hf
  exact ⟨a,b,c,rfl⟩

private theorem quad_shape {f : Face} (hf : f ∈ quads) :
    ∃ a b c d, f = quad a b c d := by
  simp only [quads, List.mem_flatMap, List.mem_map] at hf
  obtain ⟨a,_,b,_,c,_,d,_,rfl⟩ := hf
  exact ⟨a,b,c,d,rfl⟩

private theorem cycle_by_explicit_period {p : Equiv.Perm (Dart 10)} {f : Face}
    {root : Dart 10} {period : ℕ} (hpos : 0 < period) (hp : (p^period) root = root)
    (hl : ∀ d, covers f (dartArc d) = true ↔ ∃ i < period, (p^i) root = d) :
    ∀ d, covers f (dartArc d) = true ↔ p.SameCycle root d := by
  intro d
  rw [hl]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact p.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl p root)
  · intro hc
    obtain ⟨i,hi⟩ := hc.exists_nat_pow_eq
    refine ⟨i%period,Nat.mod_lt _ hpos,?_⟩
    have many (n : ℕ) : ((p^period)^n) root = root := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hp]
    have he : (p^i) root = (p^(i%period)) root := calc
      _ = (p^(i%period+period*(i/period))) root := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, Equiv.Perm.mul_apply, many]
    exact he.symm.trans hi

private theorem triangle_exact_cycle {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    {a b c : ℕ} (h : realTell r (triangle a b c)) :
    ∃ x, ∀ e, covers (triangle a b c) (dartArc e) = true ↔ (r*reversal 10).SameCycle x e := by
  let p := r*reversal 10
  obtain ⟨x,h0,h1⟩ := arc_turn hr h (a:=a) (b:=b) (c:=c) (by simp [triangle])
  change dartArc (p x) = (b,c) at h1
  have h2 : dartArc (p (p x)) = (c,a) := follows_from hr h (by simp [triangle]) h1
  have h3 : dartArc (p (p (p x))) = (a,b) := follows_from hr h (by simp [triangle]) h2
  have hper : (p^3) x=x := by
    apply dartArc_injective
    simpa only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h3.trans h0.symm
  refine ⟨x,cycle_by_explicit_period (by decide) hper ?_⟩
  intro e
  simp only [covers,triangle,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq,incoming]
  constructor
  · rintro (ha|hb|hc)
    · exact ⟨0,by decide,by simpa using dartArc_injective (h0.trans ha)⟩
    · exact ⟨1,by decide,by simpa [p] using dartArc_injective (h1.trans hb)⟩
    · exact ⟨2,by decide,by simpa [p,sq] using dartArc_injective (h2.trans hc)⟩
  · rintro ⟨i,hi,rfl⟩
    interval_cases i <;> simp_all [p,pow_succ', Equiv.Perm.mul_apply]

private theorem quad_exact_cycle {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    {a b c d : ℕ} (h : realTell r (quad a b c d)) :
    ∃ x, ∀ e, covers (quad a b c d) (dartArc e) = true ↔ (r*reversal 10).SameCycle x e := by
  let p := r*reversal 10
  obtain ⟨x,h0,h1⟩ := arc_turn hr h (a:=a) (b:=b) (c:=c) (by simp [quad])
  change dartArc (p x) = (b,c) at h1
  have h2 : dartArc (p (p x)) = (c,d) := follows_from hr h (by simp [quad]) h1
  have h3 : dartArc (p (p (p x))) = (d,a) := follows_from hr h (by simp [quad]) h2
  have h4 : dartArc (p (p (p (p x)))) = (a,b) := follows_from hr h (by simp [quad]) h3
  have hper : (p^4) x=x := by
    apply dartArc_injective
    simpa only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using h4.trans h0.symm
  refine ⟨x,cycle_by_explicit_period (by decide) hper ?_⟩
  intro e
  simp only [covers,quad,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq,incoming]
  constructor
  · rintro (ha|hb|hc|hd)
    · exact ⟨0,by decide,by simpa using dartArc_injective (h0.trans ha)⟩
    · exact ⟨1,by decide,by simpa [p] using dartArc_injective (h1.trans hb)⟩
    · exact ⟨2,by decide,by simpa [p,sq] using dartArc_injective (h2.trans hc)⟩
    · exact ⟨3,by decide,by simpa only [p,pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using dartArc_injective (h3.trans hd)⟩
  · rintro ⟨i,hi,rfl⟩
    interval_cases i <;> simp_all [p,pow_succ',Equiv.Perm.mul_apply]

private theorem realOrbit {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    {q f : Face} (hq : q ∈ quads) (h : (f=q ∨ f∈triangles) ∧ realTell r f) :
    ∃ x, ∀ e, covers f (dartArc e)=true ↔ (r*reversal 10).SameCycle x e := by
  obtain ⟨rfl|hf,hf'⟩ := h
  · obtain ⟨a,b,c,d,rfl⟩ := quad_shape hq
    exact quad_exact_cycle hr hf'
  · obtain ⟨a,b,c,rfl⟩ := triangle_shape hf
    exact triangle_exact_cycle hr hf'

private theorem covered_to_dart {r : Equiv.Perm (Dart 10)} {f : Face}
    (hf : realTell r f) {d : Arc} (hd : covers f d = true) : ∃ e, dartArc e = d := by
  obtain ⟨⟨a,b,c⟩,ht,hda⟩ := List.any_eq_true.mp hd
  obtain ⟨e,he1,he2,_⟩ := hf _ ht
  exact ⟨e,(Prod.ext he1 he2).trans (beq_iff_eq.mp hda)⟩

theorem preservesShared {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    {q f g : Face} (hq : q ∈ quads)
    (hf : (f=q ∨ f∈triangles) ∧ realTell r f)
    (hg : (g=q ∨ g∈triangles) ∧ realTell r g)
    (hshared : ∃ d, covers f d = true ∧ covers g d = true) :
    ∀ d, covers f d = true → covers g d = true := by
  obtain ⟨x,hx⟩ := realOrbit hr hq hf
  obtain ⟨y,hy⟩ := realOrbit hr hq hg
  obtain ⟨d,hd,hd'⟩ := hshared
  obtain ⟨e,rfl⟩ := covered_to_dart hf.2 hd
  have hyx := ((hy e).mp hd').trans ((hx e).mp hd).symm
  intro d hd
  obtain ⟨k,rfl⟩ := covered_to_dart hf.2 hd
  exact (hy k).mpr (hyx.trans ((hx k).mp hd))

end OMA.CycleCover

namespace OMA.CycleCover

open OMA.S_oeis_a394083

private theorem rotation_period_multiple {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    (d : Dart 10) {k : ℕ} (hp : (r^k) d=d) : k % 7 = 0 := by
  have other : ∀ x : Dart 10, ∃ y : Dart 10, x.val.1=y.val.1 ∧ x≠y := by decide +kernel
  obtain ⟨e,he,hne⟩ := other d
  have hn : r d ≠ d := fun hh => hne ((hr.2 _ _ he).eq_of_left hh)
  have per (n : ℕ) : ((r^n) d).val.1=d.val.1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,hr.1,ih]
  have hb : ((r.cycleOf d).support).card = 7 := by
    have cardAt : ∀ a : Fin 10,
        (Finset.univ.filter (fun e : Dart 10 => e.val.1=a)).card=7 := by decide +kernel
    classical
    have heq : (r.cycleOf d).support = Finset.univ.filter (fun e : Dart 10 => e.val.1=d.val.1) := by
      ext x
      simp only [Equiv.Perm.mem_support_cycleOf_iff' hn,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro hc
        obtain ⟨n,rfl⟩ := hc.exists_nat_pow_eq
        exact per n
      · intro hx
        exact hr.2 _ _ hx.symm
    rw [heq,cardAt]
  have hk := r.zpow_eq_zpow_on_iff (m:=(k:ℤ)) (n:=0) hn
  rw [hb] at hk
  simpa only [zpow_natCast,zpow_zero,Equiv.Perm.one_apply,Int.zero_emod,
    ← Int.natCast_mod,Nat.cast_eq_zero] using hk.mp (by simpa using hp)

private theorem linkStep {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    {a b c : ℕ} (ht : ∃ f, realTell r f ∧ (a,b,c) ∈ f) {d : Dart 10}
    (hd : dartArc d=(b,a)) : dartArc (r d) = (b,c) := by
  obtain ⟨f,hf,ht⟩ := ht
  obtain ⟨e,h0,h1⟩ := arc_turn hr hf ht
  have hrev : reverseDart e=d := dartArc_injective (by
    change (e.val.2.val,e.val.1.val) = dartArc d
    rw [hd]
    exact Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0))
  change dartArc (r (reverseDart e)) = (b,c) at h1
  rwa [hrev] at h1

private theorem walkLinks {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    (center last : ℕ) (steps : List ℕ) (first : ℕ) (d : Dart 10)
    (hd : dartArc d=(center,first))
    (ht : ∀ t ∈ links center first (steps++[last]), ∃ f, realTell r f ∧ t ∈ f) :
    dartArc ((r^(steps.length+1)) d)=(center,last) := by
  induction steps generalizing first d with
  | nil =>
    simpa using linkStep hr (ht (first,center,last) (by simp [links])) hd
  | cons next steps ih =>
    have hstep := linkStep hr (ht (first,center,next) (by simp [links])) hd
    have hrest : ∀ t ∈ links center next (steps++[last]), ∃ f, realTell r f ∧ t ∈ f := by
      intro t h
      apply ht t
      simp only [List.cons_append,links]
      exact List.mem_cons_of_mem _ h
    simpa only [List.length_cons,pow_succ,Equiv.Perm.mul_apply] using ih next (r d) hstep hrest

theorem forbidsClosed {r : Equiv.Perm (Dart 10)} (hr : IsRotation r)
    (center first : ℕ) (rest : List ℕ) (hs : rest.length < 6)
    (ht : ∀ t ∈ closedLink center first rest, ∃ f, realTell r f ∧ t ∈ f) : False := by
  have hfirst : ∃ next, (first,center,next) ∈ closedLink center first rest := by
    cases rest with
    | nil => exact ⟨first,by simp [closedLink,links]⟩
    | cons next rest => exact ⟨next,by simp [closedLink,links]⟩
  obtain ⟨next,hmem⟩ := hfirst
  obtain ⟨f,hreal,hmem'⟩ := ht _ hmem
  obtain ⟨d,hstart,_⟩ := arc_turn hr hreal hmem'
  have hrev : dartArc (reverseDart d)=(center,first) :=
    Prod.ext (congrArg Prod.snd hstart) (congrArg Prod.fst hstart)
  have hpow := dartArc_injective ((walkLinks hr center first rest first (reverseDart d) hrev ht).trans hrev.symm)
  have hp := rotation_period_multiple hr (reverseDart d) hpow
  omega

end OMA.CycleCover

namespace OMA.A394083.Positive
open OMA.S_oeis_a394083

private def step {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k+1, x => f (step f k x)

private theorem step_same {α : Type} (r : Equiv.Perm α) (x : α) (k : ℕ) :
    r.SameCycle x (step r k x) := by
  induction k with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ k ih => exact (Equiv.Perm.sameCycle_apply_right.mpr ih)

private theorem label_constant {α β : Type} [Finite α] (r : Equiv.Perm α) (label : α → β)
    (stable : ∀ d, label (r d) = label d) {x y : α} (h : r.SameCycle x y) :
    label x = label y := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, stable]
    exact ih

/-- A label preserved by the face permutation defines one orbit whenever every
dart carrying it is reached from its chosen representative. -/
private theorem face_count {n F : ℕ} (r : Equiv.Perm (Dart n)) (label : Dart n → Fin F)
    (root : Fin F → Dart n) (offset : Dart n → ℕ)
    (stable : ∀ d, label ((r * reversal n) d) = label d)
    (complete : ∀ d, step (r * reversal n) (offset d) (root (label d)) = d)
    (covers : ∀ i, label (root i) = i) : faces r = F := by
  let f := r * reversal n
  have hker : Equiv.Perm.SameCycle.setoid f = Setoid.ker label := by
    ext d e
    constructor
    · exact label_constant f label stable
    · intro h
      change label d = label e at h
      have hd := step_same f (root (label d)) (offset d)
      have he := step_same f (root (label e)) (offset e)
      rw [complete d] at hd
      rw [complete e] at he
      rw [h] at hd
      exact hd.symm.trans he
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) = F
  rw [hker, Nat.card_congr (Setoid.quotientKerEquivOfRightInverse label root covers), Nat.card_fin]

private theorem vertex_cycles {n : ℕ} (r : Equiv.Perm (Dart n))
    (root : Fin n → Dart n) (offset : Dart n → ℕ)
    (source : ∀ d, (r d).val.1 = d.val.1)
    (complete : ∀ d, step r (offset d) (root d.val.1) = d) : IsRotation r := by
  refine ⟨source,?_⟩
  intro d e h
  have hd := step_same r (root d.val.1) (offset d)
  have he := step_same r (root e.val.1) (offset e)
  rw [complete d] at hd
  rw [complete e] at he
  rw [h] at hd
  exact hd.symm.trans he

private def encode {n : ℕ} (d : Dart n) : ℕ := d.val.1.val*n+d.val.2.val

private def decode {n : ℕ} (fallback : Dart n) (k : ℕ) : Dart n :=
  if h : k/n < n ∧ k%n < n ∧ k/n ≠ k%n ∧ ((k/n)+1)%n ≠ k%n ∧ ((k%n)+1)%n ≠ k/n then
    ⟨(⟨k/n,h.1⟩, ⟨k%n,h.2.1⟩), fun eq => h.2.2.1 (Fin.mk.inj eq),
      h.2.2.2.1, h.2.2.2.2⟩
  else fallback

-- Rows of each table are indexed by the first vertex, columns by the second.
-- A dart (u,v) is stored as n*u+v. Entries for forbidden darts are unused.
-- The offset tables certify the path from each chosen vertex or face root.

namespace N8

private def seed : Dart 8 := ⟨(0,2), by decide⟩

private def forward (d : Dart 8) : Dart 8 :=
  decode seed (#[
    0, 0, 3, 5, 2, 6, 4, 0,
    0, 0, 0, 13, 14, 15, 11, 12,
    20, 0, 0, 0, 23, 16, 21, 22,
    25, 30, 0, 0, 0, 24, 31, 29,
    38, 39, 32, 0, 0, 0, 33, 34,
    43, 42, 40, 47, 0, 0, 0, 41,
    50, 52, 51, 49, 48, 0, 0, 0,
    0, 61, 60, 58, 57, 59, 0, 0] : Array ℕ)[encode d]!

private def backward (d : Dart 8) : Dart 8 :=
  decode seed (#[
    0, 0, 4, 2, 6, 3, 5, 0,
    0, 0, 0, 14, 15, 11, 12, 13,
    21, 0, 0, 0, 16, 22, 23, 20,
    29, 24, 0, 0, 0, 31, 25, 30,
    34, 38, 39, 0, 0, 0, 32, 33,
    42, 47, 41, 40, 0, 0, 0, 43,
    52, 51, 48, 50, 49, 0, 0, 0,
    0, 60, 59, 61, 58, 57, 0, 0] : Array ℕ)[encode d]!

private def perm : Equiv.Perm (Dart 8) where
  toFun := forward
  invFun := backward
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def vertexRoot (v : Fin 8) : Dart 8 :=
  decode seed (#[3, 13, 16, 31, 39, 43, 52, 58] : Array ℕ)[v.val]!

private def vertexOffset (d : Dart 8) : ℕ :=
  (#[
    0, 0, 4, 0, 3, 1, 2, 0,
    0, 0, 0, 4, 2, 0, 3, 1,
    0, 0, 0, 0, 1, 4, 3, 2,
    2, 3, 0, 0, 0, 1, 4, 0,
    2, 4, 1, 0, 0, 0, 3, 0,
    4, 2, 3, 0, 0, 0, 0, 1,
    1, 4, 2, 3, 0, 0, 0, 0,
    0, 2, 0, 4, 1, 3, 0, 0] : Array ℕ)[encode d]!

private def faceRoot (v : Fin 12) : Dart 8 :=
  decode seed (#[2, 3, 4, 5, 6, 11, 12, 14, 15, 22, 23, 29] : Array ℕ)[v.val]!

private def faceOffset (d : Dart 8) : ℕ :=
  (#[
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 2, 0, 0,
    4, 0, 0, 0, 1, 2, 0, 0,
    2, 1, 0, 0, 0, 0, 1, 2,
    2, 2, 2, 0, 0, 0, 1, 1,
    3, 2, 3, 1, 0, 0, 0, 1,
    2, 2, 1, 1, 1, 0, 0, 0,
    0, 2, 3, 2, 1, 1, 0, 0] : Array ℕ)[encode d]!

private def label (d : Dart 8) : Fin 12 :=
  ⟨(#[
    0, 0, 0, 1, 2, 3, 4, 0,
    0, 0, 0, 5, 6, 1, 7, 8,
    1, 0, 0, 0, 0, 4, 9, 10,
    3, 1, 0, 0, 0, 11, 5, 9,
    0, 7, 10, 0, 0, 0, 2, 6,
    4, 8, 1, 3, 0, 0, 0, 11,
    2, 5, 4, 9, 7, 0, 0, 0,
    0, 6, 9, 11, 10, 8, 0, 0] : Array ℕ)[encode d]! % 12, Nat.mod_lt _ (by decide)⟩

theorem embedding : HasEmbeddingGenus 8 1 := by
  have hrot : IsRotation perm := vertex_cycles perm vertexRoot vertexOffset
    (by decide +kernel) (by decide +kernel)
  have hface : faces perm = 12 := face_count perm label faceRoot faceOffset
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨perm, hrot, ?_⟩
  rw [hface]
  decide

end N8

namespace N10

private def seed : Dart 10 := ⟨(0,2), by decide⟩

private def forward (d : Dart 10) : Dart 10 :=
  decode seed (#[
    0, 0, 6, 5, 7, 8, 3, 2, 4, 0,
    0, 0, 0, 15, 19, 17, 18, 14, 13, 16,
    27, 0, 0, 0, 26, 29, 20, 28, 25, 24,
    36, 38, 0, 0, 0, 31, 39, 30, 37, 35,
    48, 47, 49, 0, 0, 0, 42, 40, 46, 41,
    57, 53, 58, 59, 0, 0, 0, 51, 50, 52,
    62, 69, 64, 60, 68, 0, 0, 0, 61, 63,
    74, 75, 70, 72, 71, 79, 0, 0, 0, 73,
    85, 86, 83, 81, 80, 82, 84, 0, 0, 0,
    0, 97, 95, 96, 92, 93, 91, 94, 0, 0] : Array ℕ)[encode d]!

private def backward (d : Dart 10) : Dart 10 :=
  decode seed (#[
    0, 0, 7, 6, 8, 3, 2, 4, 5, 0,
    0, 0, 0, 18, 17, 13, 19, 15, 16, 14,
    26, 0, 0, 0, 29, 28, 24, 20, 27, 25,
    37, 35, 0, 0, 0, 39, 30, 38, 31, 36,
    47, 49, 46, 0, 0, 0, 48, 41, 40, 42,
    58, 57, 59, 51, 0, 0, 0, 50, 52, 53,
    63, 68, 60, 69, 62, 0, 0, 0, 64, 61,
    72, 74, 73, 79, 70, 71, 0, 0, 0, 75,
    84, 83, 85, 82, 86, 80, 81, 0, 0, 0,
    0, 96, 94, 95, 97, 92, 93, 91, 0, 0] : Array ℕ)[encode d]!

private def perm : Equiv.Perm (Dart 10) where
  toFun := forward
  invFun := backward
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def vertexRoot (v : Fin 10) : Dart 10 :=
  decode seed (#[2, 13, 24, 35, 46, 57, 68, 79, 80, 91] : Array ℕ)[v.val]!

private def vertexOffset (d : Dart 10) : ℕ :=
  (#[
    0, 0, 0, 2, 5, 3, 1, 6, 4, 0,
    0, 0, 0, 0, 3, 1, 5, 2, 6, 4,
    2, 0, 0, 0, 0, 5, 1, 3, 4, 6,
    4, 1, 0, 0, 0, 0, 5, 3, 2, 6,
    5, 3, 1, 0, 0, 0, 0, 4, 6, 2,
    6, 1, 4, 2, 0, 0, 0, 0, 5, 3,
    4, 1, 5, 3, 6, 0, 0, 0, 0, 2,
    3, 5, 2, 1, 4, 6, 0, 0, 0, 0,
    0, 4, 2, 3, 6, 1, 5, 0, 0, 0,
    0, 0, 3, 5, 2, 4, 6, 1, 0, 0] : Array ℕ)[encode d]!

private def faceRoot (v : Fin 21) : Dart 10 :=
  decode seed (#[2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 24, 25, 26, 28, 29, 35, 39, 46] : Array ℕ)[v.val]!

private def faceOffset (d : Dart 10) : ℕ :=
  (#[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 5,
    2, 0, 0, 0, 0, 0, 0, 1, 0, 0,
    8, 2, 0, 0, 0, 0, 1, 2, 1, 0,
    2, 4, 2, 0, 0, 0, 0, 1, 1, 1,
    2, 2, 2, 1, 0, 0, 0, 1, 1, 1,
    2, 2, 1, 2, 1, 0, 0, 0, 1, 1,
    2, 2, 3, 7, 1, 1, 0, 0, 0, 2,
    2, 2, 2, 1, 2, 1, 1, 0, 0, 0,
    0, 2, 2, 2, 3, 1, 1, 6, 0, 0] : Array ℕ)[encode d]!

private def label (d : Dart 10) : Fin 21 :=
  ⟨(#[
    0, 0, 0, 1, 2, 3, 4, 5, 6, 0,
    0, 0, 0, 7, 8, 9, 10, 11, 12, 3,
    4, 0, 0, 0, 13, 14, 15, 0, 16, 17,
    3, 9, 0, 0, 0, 18, 1, 16, 7, 19,
    5, 3, 15, 0, 0, 0, 20, 8, 2, 13,
    6, 11, 17, 9, 0, 0, 0, 3, 14, 18,
    1, 12, 4, 19, 15, 0, 0, 0, 20, 10,
    0, 8, 16, 3, 5, 11, 0, 0, 0, 3,
    2, 7, 14, 16, 20, 6, 12, 0, 0, 0,
    0, 10, 13, 18, 3, 17, 19, 3, 0, 0] : Array ℕ)[encode d]! % 21, Nat.mod_lt _ (by decide)⟩

theorem embedding : HasEmbeddingGenus 10 3 := by
  have hrot : IsRotation perm := vertex_cycles perm vertexRoot vertexOffset
    (by decide +kernel) (by decide +kernel)
  have hface : faces perm = 21 := face_count perm label faceRoot faceOffset
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨perm, hrot, ?_⟩
  rw [hface]
  decide

end N10

end OMA.A394083.Positive

namespace OMA.CycleCover

-- A visit occupies a number below 100 and stores the two ends in decimal.
-- A loop stores its center and initial neighbor in the two low nibbles.
-- Further neighbors are stored as one plus their label, terminated by zero.
private def unpackRest : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n = 0 then [] else ((n % 16)-1) :: unpackRest k (n / 16)

private def unpackToken (v : ℕ) : Token :=
  if v < 100 then .visit (v/10,v%10) else
    .loop (v%16) ((v/16)%16) (unpackRest 5 (v/256))

private def unpackChunk : ℕ → ℕ → List Token
  | 0, _ => []
  | k+1, n => if n = 0 then [] else
      unpackToken (n % 4294967296) :: unpackChunk k (n / 4294967296)

private def unpack (chunks : List ℕ) : List Token :=
  chunks.flatMap (unpackChunk 8)

private def checkBlock (block : List (Face × List ℕ)) : Bool :=
  block.all (fun p => checkRoot p.1 (unpack p.2))

private def block0 : List (Face × List ℕ) := [
  (quad 0 2 4 6, [
    0x600000005000000030000084000000506000000280000014200000004, 0x1c00051672000000190000001b000003640000001a0000000700063730,
    0x720000000060000063000153a370000185300000025000000240000001d, 0x9620000001c000018420000001b000003640000001a0000001900000007,
    0x782000003640000001a0000001c00000007000000050000072000000006, 0x17830001728300000053000000240000001d0000001b0000182500000019,
    0x1900000008000746200000000500000003000000280000072000000006, 0x3640000001a000000190000001b0000000800000005000003640000001a,
    0x73918140000002f000000100000093100000012000000260000001d0000001c, 0x50600000940000019250000096200093a16]),
  (quad 0 2 4 7, [
    0x700000003000000300000050700000740000000280000014200000004, 0x19000003740000001b0000001c00000006000846200000000500000820,
    0x60516371800019264000000100000000f00000012000017420000001a, 0x16830000003a000017420000001a000003740000001b0000000700000005,
    0x1b0000000800000007000000050000003c000000280000196400095730, 0x51416000000100000000e0000001d0000001c0000001a0000001900000374,
    0x96206153718000000120000000f0000001000007a410391727400000029, 0x3740000001b0000001a0000000800000820000000070000385000001925,
    0x9400000050700005960]),
  (quad 0 2 4 8, [
    0x92000000008000000030000005400000740000000280000014200000004, 0x60000001b00000682000000190000001c000000060009462000000005,
    0x3000000280000050800000384000857300000001c0000000800000005, 0x70000000500000630000003840000001c000000080000000700000005,
    0x182500000019000007820000001a000003840000001c0000000800075830, 0x1c000000080000000700381784000000310000002e0000001d0000001b,
    0x260000001d000018420000001b00000019000007820000001a00000384, 0x50800000840004758500036156800000044]),
  (quad 0 2 5 3, [
    0x600000004000000030000085000000603000000320000015200000005, 0x1d00061572000000180000001c0000001b0000001a0000000700034740,
    0x185200000034000000070000472000000006003914960000002700000026, 0x4004968200000000700061892006185920000001c000000180000001b,
    0x5820000003000061418000000120000003a0000001c0000000604968520, 0x4752000000004000047200000000600000003000006030000003200001683,
    0x80000000600000004000173740000001b000000180000001a00000008, 0x520000001c0000000800000006000716280000001c0000001a0000001b,
    0x950000007400006178200016348])]

private theorem checked0 : checkBlock block0 = true := by decide +kernel

private def block1 : List (Face × List ℕ) := [
  (quad 0 2 5 7, [
    0x1100000025000003750000001b00000820000000070000015200000005, 0x600008520000000040000000300000450000000320000002f00000831,
    0x60000000700000004000000320000060700006480000183840000001c, 0x600003840000716280000001c0000001a000003750000001b00000008,
    0x7000738400006178200016348000000520000001c0000000800000007, 0x740000183640000001a00000018000003750000001b0000000800000820,
    0x95000000607]),
  (quad 0 2 5 8, [
    0x400000920000000080000000300000450000000320000015200000005, 0x4000000320000060800006470000003850000001c0000000600009520,
    0x700000006000003850000001c00000008000000060000683000000007, 0x26000000120000003000000582000000520000001c0000000800006830,
    0x596a61093152360000003d00000010014293750000001b000000110000000f, 0x34000003850000001c0000000800000007000003850000374800053718,
    0x3301938264000000100000000e0000001a000000180000001b00001852, 0x746840000618920061859200014275000000110000000f0735161800531617,
    0x6080000085000000740]),
  (quad 0 2 6 3, [
    0x3000000070000000400000560000007030000003c0000016200000006, 0x50000000300753480000183850000001c000000190000001b00000005,
    0x186a620000001d0000001c000015270000001b000000190000000700004620, 0x758000000a7200001825000000480000001b0000001c0000000700000005,
    0x190000000800004620000000050000000300000028000007030000003c, 0x18000000190000001b0000000800000005000516270000001b00000018,
    0x100000000e0000093100000012000000260000001d000009420000001c, 0x960000079400000192500093a1400000024]),
  (quad 0 2 6 4, [
    0x300005820000000070000016200000006000007040000052000000004, 0x260000000800000007000000050000003c000586200000000500000460,
    0x100000000e0000003a0000093100000012000009420000001c00000030, 0x85100000011000092530000000f00957a31000092530000001f00095731,
    0x1900000346000000180000000800005820000000070003585000001486, 0x3e000004600000003c000001620000000600000960000615270000001b,
    0x3a0000001c000000120000002600000024000000100000002e00000346, 0x2300000007000000050014937500000034059746200000000500000003,
    0x3a460000178400053a16000079410093183500009613])]

private theorem checked1 : checkBlock block1 = true := by decide +kernel

private def block2 : List (Face × List ℕ) := [
  (quad 0 2 6 8, [
    0x800000003000003860000003e000004600000003c0000016200000006, 0x1c00000019000000180000001b00000007095746200000000500000920,
    0x7484000000007000000050007189200001627007185920000003a00000026, 0x1c0075393000000008000000040000003c000007080000001c00000008,
    0x480000001b0000001c0000000800075830000000070000000500000386, 0x26000000300000001c00000008000000070000038600000a7200001825,
    0x70800000560004758500000038600000582001493460000002e00000010]),
  (quad 0 2 7 3, [
    0x400000003000000060000057000000803000000460000017200000007, 0x9520000001a00091824000000180000001c000000520000000803468560,
    0x1800000019000000340000001c00000008000000040000346000001926, 0x30000069200069592001839640003159600000031000000300000001a,
    0x4000183640000001a0000001800000019000000080046852000000004, 0x30000080300000046000617280000001c000000190000001a00000008,
    0x1900017348000000180000001c00000008086347400000000600000005, 0x260000000f0001826300000010000000250000001d0000001a00001672,
    0x1c00000019000000180000001a00000008000047200000000600003a37, 0x5000819520035149601739274000000110000000e000000270000001d,
    0x18053714180000001200000044000000300000001c0000000800000006, 0x6700000058200001468000016720000001900009562]),
  (quad 0 2 7 4, [
    0x300000008000001720000000700005720000000060000052000000004, 0x1d000819520000001c0000001a00000019000003470000001800000005,
    0x35794500000000300000008000000140035748000371894000000300000002f, 0x1c0000001a000000180000001900001672000003470000004800000007,
    0x1800000006000008040005792000000172003579500008169200015386, 0x1900000007073596300000000500735930000000080000003c00000347,
    0x50000046000000003000001720000000700035960000615280000001c, 0x1d000016720000001900000018000153680000001a0000001c00000008,
    0x9182400001936000419160000004400000024]),
  (quad 0 2 7 5, [
    0x600648520000000040000004600000172000000070000062000000005, 0x6000183640000001a0000001800000357000000190000000806485720,
    0x180000001c004715180000001200001926000000440000002600000008, 0x3400000357000000190000080500000570000015680000001a00091824,
    0x1634800000018000000080000000600000172000000070000004600000003, 0x800000006000000040000083000000172000000070000084000084740,
    0x1d00000018000015260000001a0000000800000006000163680000001a, 0xa520008573000351457001637380000002600000023])]

private theorem checked2 : checkBlock block2 = true := by decide +kernel

private def block3 : List (Face × List ℕ) := [
  (quad 0 2 8 3, [
    0x18200000008000468200000000700004620000000050000005500000003, 0x800000006000000070000004600001568000000540046852000000004,
    0x18200000008000047200000000600001953000008400000194600000054, 0xf00019263000000100000002600000005003475700000000400000007,
    0x1a00000008000000070000000500000004000019630000003a0000001a, 0x5000008500000158200001824000193750000001b0000001900000018,
    0x1b0000001a000016820000182500000019000000080000084000000007, 0x18000000190000001b0000000800000004000000060000000700000005,
    0x34000000320003485000001682000000310000002f0000001d0000001a, 0x240000001a000000180000000800000006000000040000001b00000019,
    0x6892000007400006859209183a1500064781000000440000000f00000012, 0x9030000095000000692]),
  (quad 0 2 8 4, [
    0x180001926400000040000057200000003e000000300000052000000004, 0x700001964000003480000759200000182000758920000001b00000014,
    0x5200000006000016820000034800000052000000060000000500005820, 0x1b0000001a000003480000001800058620000000140000178200000348,
    0x9040000018200001782]),
  (quad 0 2 8 5, [
    0x33000192350000002300000019000000070000003a0000062000000005, 0xe04631517000000110000004700036470000000460000003400419275,
    0x73648000000026000000060000018200000008000007410000002700000010, 0x682000000048000000340000035800000019000019350000035800000780,
    0x536846000000003000000060000001a0000001400086a420000001d00000007, 0x63507000001820037145800000030000006310000000f0000002300000008,
    0x90500000a5200006a72]),
  (quad 0 2 8 6, [
    0x1a00019236000000240000004400000182000000080000072000000006, 0x30000003e000000310193727400000029000000300000002e00000004,
    0x182500000019000000070000000500001485000000260007462000000005, 0x400000003000000280000193600000368000005800000056207591692,
    0x1a00000005000000040000036800001682000000520000000500748520, 0x5700000158200001824000193750000001b000000190000001800000368,
    0x1d0007380400000004000075200000002a0000003e000003680000001a, 0x63000000005000000030000002f00000029000000310000001900000014,
    0x85100000011000000100000000f0000000800000005005316970000003b, 0x90600000a6200007a4200057a720007592000000a4103615268])]

private theorem checked3 : checkBlock block3 = true := by decide +kernel

private def block4 : List (Face × List ℕ) := [
  (quad 0 2 9 3, [
    0x4800000004000634700000000300000008000000070000000600000005, 0x182500000048000008400000000700000004000034500000000300001825,
    0x169200001925000168920000001b00000019000000080000000700000004, 0x1892000016270000003400083450000000320000001b0000000700034850,
    0x600000850000009520000003400000019000516270000001b00000048, 0x73484000000007000000040000346000346960000000080000000700000003,
    0x17920017969200091825000000190000001c000015260000001a00000008, 0x560000017240000003e0000000800053460000000030000000700000004,
    0x7000a1852000015270000001b00000019000000080000000700000003, 0x1628000000340000000800475820]),
  (quad 0 2 9 4, [
    0x40000005810000003000000054000057200000003e0000052000000004, 0x3000000060000000500000007000058200000004800001a6400009742,
    0x260000001c0a168562000000180000001a0000001b0000000800358450, 0x300000006000168920000374909381a14000000310000093100000012,
    0x26000000250000001c000008520000001b0000001a0000001800000008, 0x1100000025000615270000001b00358460000003490000179200001853,
    0x5862000000014000000180081a7140000000e00081a140000003100000831, 0x73596300000000500735930000000080000003c00000018000000060000001a,
    0xf000000260000001b0000001a00015358000000190000001c00000007, 0x3e000004600000003c0000034900035960000314860000268300000023,
    0x100000001a0000001b000000070597462000000005000000030000002f, 0x500001892000016270018579200531617000000530000001100038264,
    0x18250000004800000007]),
  (quad 0 2 9 5, [
    0x80000001b000000070000000500000852000006200000003400000019, 0x30000078000736480000000180000000400000003000000060068a182,
    0xa17420000001a000163480000001800000008000000060000000700000046, 0x70000084000084740000314860016374800000030000000260000001b,
    0x49000000230000000f00051417000000110000002f0000001b00000830, 0x1a235000000230000003b00000005000006200000003408391a1500063839,
    0x192460000000e000000080000000600000010000000270000000700000011, 0x8000869420000001c00000007000068200000004800001a3500000571,
    0x2693000000230000000f000000270000001a000000040000000300000006, 0x359000009520006350700391496]),
  (quad 0 2 9 6, [
    0x1b00007582000000180000000400000562000007200000003e0000001a, 0x60075a182000000060000045000000003000000050000001900000014,
    0x31526800000010000000080007462000000005000000030000005400000028, 0x94000003946000019250000005200000008000000050019759200000031,
    0x45000000240000000800000006000079420000001c000007200000003e, 0x3000375700000000400007520000000140000000800001a3600041a16,
    0x3759470000000260000000f00000010000000310000001b0000001900000005, 0x36900000962])]

private theorem checked4 : checkBlock block4 = true := by decide +kernel

private def block5 : List (Face × List ℕ) := [
  (quad 0 2 9 7, [
    0x30000074000000028000000040000057200000820000000480000001b, 0x250000001c000000180000001a00000006000846200000000500000007,
    0x700000005000000060000179200001a3700001853000038940000002f, 0x17920000389400001964000000300000002f0000001c000000180000001a,
    0x7593000000053000917140000003d000000540000003c0000002800095730, 0x4800000940000059600000178400001a370000005d0000000700000033,
    0x852000000004000000030000045000000032000000070000000500000820, 0x30086a142000000040000001900006480000183840000001c00000006,
    0x37900000672000038950008363900001485000000350000002500000039]),
  (quad 0 3 1 4, [
    0x1900000005004573700000000200000008000000040000000700000006, 0x800000002000000050000457000001782000015260000001a00001358,
    0x573863000000005000000040000036000000002000003600000192600000052, 0x3158600000030000015260000001a0000000f000013570000001900000008,
    0x2e000019260000001a0000001c00001284000000120000000800000005, 0x500004560000000040000000700000670000039600000000800000005,
    0x835000000002000000050045836000001936000000530000000800000002, 0x80000000500015358000000520000001c000012840000001200000008,
    0x168200001825000000190000127400000011000000040000637000000002, 0x1000017913000000510000005300000670000013680000001b0000001a,
    0x300000003f00000024000000300000002e0000001a0000546100000024, 0x2496000009420000001c0000740800000008]),
  (quad 0 3 1 5, [
    0x1100000048000018130000004700046370000000460000000700000005, 0x1347000000480000004600000891000312750000005f000000250000001b,
    0x13a4700513a170000003b00000025000000110000002f0000001900001672, 0x12750000004b000000070000683000000049000006300000057000081692,
    0xa520000001d000000190000045100000023000000110000001b00001627, 0xa237000000250000001b000012750000001100164a270000869300000031,
    0x758100007238000000510000128500000012000000100000693000000053, 0x20000000800001285000000120000000700000011000004510000000d,
    0x1100000012000048510000217300000370000819140000000e00000004, 0x4951006495710000002500000023000921630000001e000000130000000e,
    0x4718]),
  (quad 0 3 1 6, [
    0x5000000040000000600000963000007300000003f0000046100000024, 0x13850000001c000000020000000800001835000000490000084000000007,
    0x12460000002e0000001a000000400000001c000009400000000800000950, 0x1e00000004000003800000001c0000000800007481000000260000003d,
    0x53000005810000005100000012000007300000003f0007390400075830, 0x2197a530000005f0000002300000005000741280000001c0000478000000044,
    0x1e0007263900000027000000110000000f0000000d0000003d00000051, 0xa63000006810000749107a8218300462568000000310000002e00000023])]

private theorem checked5 : checkBlock block5 = true := by decide +kernel

private def block6 : List (Face × List ℕ) := [
  (quad 0 3 1 7, [
    0x5000086930000005d0000067300000830000000490000047100000025, 0x2300003185000000320004a35700000350000000190000001b00000007,
    0x130000001000000012000000260a8621630000001e000046710000000f, 0x470000003b00000951000000330000000f000008300000004900049296,
    0x7000007940000005e000000310000001b000025070000000700000005, 0x2700004697000048500000250700168a1302168a63000000270000000d,
    0xa7300000a5100496a710000001300000010000000260000003300008a53]),
  (quad 0 3 1 8, [
    0x35000000032000000050000068300000930000000530000048100000026, 0x320000496000006370000413860000001c00000002000000080000001e,
    0x94851000000330000002500009451000000230000003a0000137500000034, 0x734000000002000003600000003c00000006000009300000005300000850,
    0x1248000000510000000d0000000f00000007095736300000000500000008, 0x135700000019000000080007384000000007000000050000181300004781,
    0x7520000000040000003c000012480000000e001697130000000d0000000f, 0x3000000008000000100000000f0007582000000048000013460000003e,
    0x7830000056000274608]),
  (quad 0 3 5 2, [
    0x600000002000000040000085000000602000000320000015300000005, 0x61728000169420000001c00000019000013640000001a0000000700035730,
    0x200000007000007400000001b00001682000000190000000700000006, 0x320009684000016962000615280000001c000000520000000609684340,
    0x167200000019000000080007434000000002000000060000000400000602, 0x600000002000007400000078200016a720000001d0000001a0000001c,
    0x240000001d0000001a0000001c00000019000013740000001b00000008, 0x9420000001c0000005200000008000037300000000600193a3600000025,
    0x95000001953000139460000004400000026]),
  (quad 0 3 5 7, [
    0x31850000003200000350000000190000001b000008300000000700000005, 0x800000006000008300000000700000004000000320000015300000607,
    0x520000001c00000008000008300000000700000006000013850000001c, 0x42913750000001b000000110000000f00000026000000120000003000000582,
    0x700001385000037480005371800596a61093152360000003d00000010, 0x1a000000180000001b0000185200000034000013850000001c00000008,
    0x110000000f07351618005316170000003301938264000000100000000e, 0x950000006070000074000074840000618920061859200004275])]

private theorem checked6 : checkBlock block6 = true := by decide +kernel

private def block7 : List (Face × List ℕ) := [
  (quad 0 3 5 8, [
    0x1c000063700000001b0000182500000019000003500000003200000005, 0x15300000608000819240000001800000004000000020000093000000008,
    0x1a000013750000001b0000000800000006000000070000000400000032, 0x520000001c00000008000000070000000600036840000716280000001c,
    0x13750000001b000000080000682000000007007368400006178200016348, 0x6080000085000000740000183640000001a00000018]),
  (quad 0 3 6 2, [
    0x5000000020000000400000560000007020000003c0000016300000006, 0x1d0000001b0000001a00000582000000180000001c0000000700003630,
    0x70000000500001385053716180000002e000000100000001200000030, 0x3c00007580000615270000001b0000001900000018000017820000001a,
    0x1c00000007079643400000000200007940000000080000000500000702, 0x1a0000000800000007000000020000001a000005820000134700000018,
    0x368300000000700000850000193750000001c0000001b0000001900001742, 0x96000000a7200071824000000480000001a000013750000001b00000008]),
  (quad 0 3 6 4, [
    0x700000002000019260000001a00000704000003600000003c00000006, 0x1900000018000000070000000500000004000000520000457000000004,
    0x3c00000163000073800000095200000044000000260000001d0000001c, 0x58300000000700000005000013860000001c005379300000000800000004,
    0x70000138600000a7200001825000000480000001b0000001c00000008, 0x582004913460000002e0000001000000026000000300000001c00000008,
    0x960000007040004585000001386]),
  (quad 0 3 6 8, [
    0x80000734000000002000015260000001a000003600000003c00000006, 0x1c00000572000000180000001b00000007095736300000000500000930,
    0x71938140000002f00009731000000100000093100000012000000260000001d, 0x1900000008000738400000000700000005000013750000048600003a47,
    0x7520000000040000003c0000016300000708000009520000001c00001357, 0x12000009420000001c0000003000000026000000080000000700000005,
    0x957a31000092530000001f00095731000000100000000e0000003a00000931, 0x758200000000700375850000004860000085100000011000092530000000f,
    0x70800000560000615270000001b00000019000013460000001800000008])]

private theorem checked7 : checkBlock block7 = true := by decide +kernel

private def block8 : List (Face × List ℕ) := [
  (quad 0 3 7 2, [
    0x600000002000000040000057000000802000000460000017300000007, 0x1d0000001c0000001a00000018000018520000001b0000000803685730,
    0x135800000019000000080000000600005962000017380000003a00000026, 0x2683000000230000000f000000260000001d0000001b0000001a00000018,
    0x7420000001a00000018000018520000001b000000080000000200000006, 0x918140000002f0000093100000012000000260000001d000079420000001c,
    0x864374000000006008643400000000200000005000008020000004600004360, 0x8192400018562000000180000001b00000682000000190000001c00000008,
    0x1b0000001800000019000013680000001a000000080000000600001386, 0x8000037300000000600008502000000020000001b0000001900017374,
    0x11000006310000000f000000230000001d0000001c0001856200000018, 0x67000185962001534570000003100006831]),
  (quad 0 3 7 4, [
    0x835000000019000016270000001b00000804000003700000004600000007, 0x173000615280000001c0000000800000006000000020000000400000018,
    0x808645720000000060086452000000004000086200000000500000046, 0x260000000800000006000183640000001a000000180000135700000019,
    0x1a00091824000000180000001c00471518000000120000192600000044, 0x1a00000008000000060000000400000034000013570000001900001568,
    0x230000001d00000018000015260000001a000000080000000600016368, 0x6700000080400000a5200005730001354570016373800000026]),
  (quad 0 3 7 5, [
    0x1900001672000013470000004800000046000001730000000700000005, 0x24950000002700846a4100000013000000230000000f000000110000002f,
    0x70000001e0000080500000630000005700008169200013a4700513a17, 0x4696000000370000015270000001b00000019000000040000000200000008,
    0x1a00000019000013470000001800000004004693600000000200000008, 0x1730004696000371894000000300000002f0000001d000819520000001c,
    0x6930]),
  (quad 0 3 8 2, [
    0x90200000050000071840000000800000030000000440000000600000004, 0x3a00000030000079400000018300000008000007400000178300000680,
    0x50000158600461728000019420000001c000000020000940500000005, 0x1c00000008086437400000000600864340000000020000084000000007,
    0x700000006000009020000196200001748000016830000003a00000030, 0x19420000001c00000019000013740000001b000000080000000200000840,
    0x1a00000007000000020000095000000183000000080000436000018385, 0x500000031000000300000001d0000001c000173740000001b00000018,
    0x800000002000000070000000600005960000000080000000700000006, 0x70000085000004360000019520000001c0000001a000013750000001b,
    0x8420000001b000013460000001800000019000000080008435000000002, 0x2e0000693100000012000006310000000f000000230000001d0000001c,
    0x850000019620015345800013a46])]

private theorem checked8 : checkBlock block8 = true := by decide +kernel

private def block9 : List (Face × List ℕ) := [
  (quad 0 3 8 4, [
    0x800045360000000020000067000000005000000070000000600000004, 0x192400001572000716280000001c0000001a000000180000135700000019,
    0x96000045370000013860000001c00000002000000070000018300000008, 0x1900000005004573700000000200000007000001830000000800000006,
    0x1c00000008000000020000573000001782000015260000001a00001358, 0x167200000019000000080000000700000005000579300000172800001952,
    0x8000008200000000700003850000153860000001c0000001a00001925, 0x53000000230000001d0000001c0000001a000000180000135700000019,
    0x200000006000000050000000700581962000016830000183500016283, 0x1c000000080000000200000006000013860000001c0000000800458350,
    0x74586200000000500000002000586300000001e000058300045836000001385, 0x182500000019000000080000000500001962000016280000001c00000008,
    0x90400000183000013680000001b0000001a00001682]),
  (quad 0 3 8 5, [
    0x700009163000000060000641800000183000000530000003a00000005, 0xe000000100000001a0000001200000004000463700000000200000008,
    0x1e00000630000004580000192500791813000000110000000d00194246, 0x1000000007000000110000002300000019000042580000000f00000053,
    0x5710046836000642728000013840000001c00000002000000040000000e, 0x90500000183000068300000178300000458]),
  (quad 0 3 8 6, [
    0x808647340000000020000084000000007000000050000000400000006, 0x20000018300000008000017820000001b0000001a0000134800000018,
    0x520000001c00000940000001830000000800000950000013850000001c, 0x73100000010000000240000001a00000008000007300000192600015358,
    0x19672000000190000960200000002000015280000001c000000300000002e, 0x500847520000000040000082000000007000000020000018300000468,
    0x120000001c00019346000000180000001a000019250000167200000019, 0x4000005810000003000000054025193960000001d0000000e00000010,
    0x9060000194600001683001352580000003a000096200000000500009142]),
  (quad 0 3 9 2, [
    0x808574350000000020000000700000005000000450000000600000004, 0x1900000007095743500000000200000008000008500000135800000019,
    0x5000000080000001c0000001a00000740000017930000095000001357, 0x190000001b00000840000000070000000500015386000079400000001b,
    0x6000009520000001c0003816400000006008643400000001800015357, 0x70000000200004360000013740000001b000000020000084000000007,
    0x1800000008003758300000000700019346000000180000001a00000008, 0x8000000070000000600000005000615270000001b0000001900001346,
    0x85000004360000013750000001b00000002000000070000000600005960, 0x1b00000019000013460000001800000008000843500000000200000007,
    0x8500001937500000842])]

private theorem checked9 : checkBlock block9 = true := by decide +kernel

private def block10 : List (Face × List ℕ) := [
  (quad 0 3 9 4, [
    0x1900000005004573700000000200000008000000040000000700000006, 0x800000002000000050000457000001782000015260000001a00001358,
    0x573863000000005000000040000036000000002000003600000192600000052, 0xa520000001d00000018000015260000001a000013570000001900000008,
    0x156800001926000000440000183500000023000000260000000800000005, 0x456000000004000000070000067000003960000000080000000500001693,
    0x13850000003400001852000015270000001b000000080000000200000005, 0x2400000026000000080000835000000002000000050045836000018a52,
    0x637000000002000000080000000500001793000413860000471800000056, 0x670000013680000001b0000001a00001682000018250000001900000004,
    0x1b00019562000000180000001c00000008000745200000000400000002, 0x1c0000001a000013570000001900000008000000040000196200001628,
    0x72830000740800000053000007310000003f000000240000456000071628, 0x2491460000003c00000010000093600000001a000000120000001c00000008,
    0xf0000000d000000130000429600000060000000100007460800174628, 0x827a15300006370000716920000001900000002000000070000000500000023,
    0x2500000691000068910000496100000012000000110000000f00000691, 0x2e0000001a000047490000089100047349000085910000003100000011,
    0x1a740000003100000030000071420000000400000561]),
  (quad 0 3 9 5, [
    0x846374000000006008463400000000200046370000000460000000700000005, 0x13680000001a000000190000000800000006000013860000001c00000008,
    0x190000004600001a25000016820016858200081724000000180000001b, 0x84150000000f00000011000000390000002f000013470000004800001672,
    0x1a2500013a4700513a17000000350000000d00086a410000641900000013, 0x1900001627000000340000000700006830000000490000063000000570,
    0x18562000000180000000400008502000000020000001b0000000f00000682, 0x6000017380000003f0000000806853730000000060000000400000002,
    0xf00000019000000340001a3750000001b000000190000000800000720, 0x81a2500009406000097200000000600000008000000240000002500000023,
    0x110000001e001a248500000026000006310000000f0000002300000019, 0x4800000046000000340000045900006930000074180000001200000010,
    0x240000001d000000180000001c00000008000000060000834000000002, 0x1a38500006a720008374000001793000139360000002e]),
  (quad 0 3 9 6, [
    0x5100007283000000120000001000000731000007300000003f00000024, 0x28000079020000001c0000001a000000060000001c0000000600000004,
    0x681000927240000002e0000001c0000001a00001a260000084000079502, 0x1c0000000800007283000000120000002e0000001a0000000600004916,
    0x7942000073040000002a000000310000002e0000001a01a2492600047380, 0x7300000003f00a249060000001c00075930000000080073a80400000004,
    0x13000000060000000800000012000796130000000d0000791300000026, 0x46900000963000042860000069100092a3500279673000000230000000f]),
  (quad 0 3 9 7, [
    0x461700000033000082530000000f00000831000008300000004900000025, 0x1000000572000000480000001b000000050000005d0000003b00000951,
    0x1000000026000000330000001100000011000005610000000e0a168263, 0x4700000830000000490000461700000a5100000024000000130000000e,
    0xd0000000f000000130000001d000000310000001b0000000700000005, 0x8290400085730000000060000035000000002000000040000001200000010,
    0x479000006730000425700008613000000230000000f00000691])]

private theorem checked10 : checkBlock block10 = true := by decide +kernel

private def block11 : List (Face × List ℕ) := [
  (quad 0 4 1 3, [
    0x194600000054000063700000000200000008000000070000000600000005, 0x96000001486000000260000000300096360000000020000000800000007,
    0x6000000070000096000006370000013860000001c0000000200000008, 0x1c00001283000000120000000808375450000000030000835000000002,
    0x540000000800000003000016270000001b000005820000134600000018, 0x148600000026000000080083545000000003000000020000546000001946,
    0x12530000000f00000682000000190000001c000000080000000300008350, 0x13860635171800000024000000100000001200018562000000180000001b,
    0x270000002500000011000516270000001b000000480000181400000047, 0x950000000080000000700000006000008500a3516170008459100000031,
    0x3546000000003000000020000148500000026000000030009735000000002, 0x135700000019000000080000000300000360000019260000005200000008,
    0x3000163480003148600000026000817420000001a000000180000001c, 0x1c00000008000000070000000200005460005469600000000800000007,
    0x800754820000000070000138500018a5200000034000018520000001b, 0x1962000016280000001c0000001b0000127300000011]),
  (quad 0 4 1 5, [
    0x638474000000006000000050000004a00000820000000070000004600000003, 0x800084720000000060001734800001914000000300000001c00000008,
    0x18140000002f0000089400007a420000005e00000018000000190000001a, 0x12850000001200000008000000060000003a0000003b0000004800001347,
    0x200051397005136970000073000018a1400001638000000260000000e, 0x600001942000000540000000805684720000000060005682000000007,
    0x1348000000300000000e0000002500001275000000110000000800000007, 0x3400000008000000070000073000006840000016370000191400021964,
    0x7007568300000069200000054000000180000001a0000001900001627, 0x60000001000000013000000110000002f000016730000003900000005,
    0x600000002000000190000585100000791000000540564836000000002, 0x1285000038950003145700000039000018420000001b0000001200000008,
    0x1c00001346000000180000128500000012000000080008373000000006, 0x47000008300007363900000035000000240000001d0000001b00000942,
    0x1c0000001b000000080856373000000006000000050000000200001814, 0x856300000138600038269000865910000003100000011000000100000001d,
    0x1900000018000195620000003e0000001c000000080000072000000006, 0x8000000060000000500001962000016280071959200013a360000005d,
    0x30000000550000003a00085630000016820000002f000000190000001b, 0x70000004600000005000009520000001c000009300000000800006581,
    0x915300063840001462680000658100000051000000120000000800000006, 0x17420000001a000000080000000600056820000000070000000200000019,
    0x18562000000180000001b0000000800000007000007200000000600001926, 0x80075682000000007000068400000162700185962005146280000001c,
    0x2178400000044000017140000000e00001346000000180000127500000011]),
  (quad 0 4 1 6, [
    0x806385730000000060006383000000007000000050000004600000003, 0x21894000013470000002f00001814000005610000000e0000002600000012,
    0x2e0000001c000000080000000700000006000006300000128600001738, 0x26000000080000082000000007000738400000004a0000001d00000561,
    0x7400000148500021894000013470000002f00001814000005610000000e, 0x18420000001b000000120000000806835730000000060000000700000002,
    0x700000006000068300000128600031697000014750000004b00001627, 0x26000006810000003a0000005500001782000000440000000800006830,
    0xd00000011014293750000001b000000110000000f0000003000136238, 0x800000007000019530000047100002a37019728530000002500000013,
    0x1b0000001900000018000513680000001a000013480000191400000030, 0x740007468400009185200005a61000012360000003d019738140000000e,
    0x805748620000000050057482000000007000057200000000600000002, 0x1d0000001b00000019000197420000001a00001628000019420000001c,
    0x540000001a000005610000002e000005610000002e0000123600000024, 0x1c00000008064857200000000600064820000000070000062000000005,
    0x195200619572000035960000396400000040000000180000001b0000001a, 0x5610000002e0000001c0000000800000830000000070000000600001728,
    0x1c00000008000000070000138500000a6400003748000000400000001a, 0x78200007a2400007582000000180000001a000005610000002e00001385,
    0x1900000008000748400000000700000006000000050000074000074840, 0x1374800001914000000300000001a000000180000001b0000168200001825,
    0xe0000003a000000080000000700000006000007400000134800000572, 0x1358000029630000002600000012000192350000000d0000181400000561,
    0x800007340000000020000003f00000006000007400000485000001935, 0x1a000005610000002e0000001c00000007095736300000000500000930,
    0x800073840000000070000000500061782006175820000191400000030, 0x12000418150000000f000000230000068200001357000000190000001c,
    0x1292600013a57000000390000001d00017572000000180000001a00006931, 0x30000005610000003d0000178300001236000000240000168300001835,
    0x74000041296000009420000001c000749400000000800007581]),
  (quad 0 4 1 7, [
    0x5000000070000001b00000842000008400000004a000005710000002f, 0x5846000013a460000005e000000020000000300000006000083940000001d,
    0x50000069200008a240000005c0000001d000008400000004a00005a27, 0x2a73002637390000002700000013000006810000000f0000003300000025,
    0x8000000070000000200000730000000060000003c0000001c00063719, 0x1a008a2124000000180000003100075830000162380000002600000012,
    0x792038a218400000480000046800000000500000003000000080000001c, 0xa740000539700008a24])]

private theorem checked11 : checkBlock block11 = true := by decide +kernel

private def block12 : List (Face × List ℕ) := [
  (quad 0 4 1 8, [
    0x8000000050000001c0000094200000940000000540000058100000030, 0x30000000200013935035712580000003a000000020000045000000003,
    0x72000000006000000080000000300001963000012380000002600000008, 0x12380000002600000010017938140000000e0000001b0000001900000007,
    0x2e00005368000003600000001a00000006000009400000005400005728, 0x97240000003e000000280000003c00005781000259360000004400000010,
    0x71959200000031005312680000001000000008000746200000000500000003, 0x7840000046000001925000000520000000800000005]),
  (quad 0 4 2 5, [
    0x648374000000006000000070000030500000005000000030000012400000002, 0x718200000008000013850000001c00064840000019240000005200000008,
    0x3178400000044000000260000001b000000180000001d0000000700000006, 0x72000000006000013750000001b00000046000069400000659200001638,
    0x800756820000000070000684000001924000000520000000800000007, 0x13a460000005e00000011000000250000001d0000001c0000172400000018,
    0x82000000007000003050000000500000003000019620000163700041617, 0x260000001d0000001c000000180000001a000000080856472000000006,
    0x73000000006000013850000001c0000182400001486000139350000003a, 0x10000000300000001d000000180000001a000000080000082000000007,
    0x1a00000008000000060000082000000007000003050000000500000053, 0x13750000001b000000460000000300017a72000018240000004800001926,
    0x7568300000172400000018000000070000073000009162000000060000001a, 0x3e000013680000001a0000000800000006000000070000030500000005,
    0x6484000000a6200001724]),
  (quad 0 4 2 6, [
    0x500000002000000080000000300000124000000280000030600000006, 0x260000001d000819520000001c00000019000018240000056200000018,
    0x800000620000000050000000200057470000003800000148500000030, 0x190000000800000005000013750000001b000018240000056200000018,
    0x50000019240000005200016a7200001824000000480000192500001672, 0x918520000001b000005620000001800000007000000030000915200000005,
    0x9602000000020000001400000124000000280000001c0000074000057480, 0x13860000794000579370]),
  (quad 0 4 2 7, [
    0x60000001c000003500000012400000002000000050000030700000007, 0x250000002300000019000000180000001d000000080375845000000003,
    0x600003906000085920000145800013a3700413a570000481500000039, 0x5846000000a62000017240000003e000013680000001a0000000800000003,
    0x300084740000013850000001c00000006000000030000012400000002, 0x480000084000001962000016280000001c000000080000072000000006,
    0x8a140000003100000025000005710000002f0000004a0000135700000572, 0x130000000f0000002700000124000000180008a7140000000e00008592,
    0x6419])]

private theorem checked12 : checkBlock block12 = true := by decide +kernel

private def block13 : List (Face × List ℕ) := [
  (quad 0 4 2 8, [
    0x1a0000094100000054000017240000003e000000300000012400000028, 0x759200000000800057418000000120000003f00000731000000100000003d,
    0x700000005001972530000000f0759462000000005000000030000003a, 0x7920000571800931815071695920179282400000018000000110000000f,
    0x2f000003600000001a0000058200001824000000180000000600000582, 0x5000000020000003d000000300000002900000024000000100000002e,
    0x1935013752580000003a0000000800000005000013750000001b00073630, 0x3745000000003000003500000000200000014000318940a31826400000461,
    0x13680000001a000000080000000300001925000005820000005200000008, 0x19360003148500000026000000240000001d000016720000001900000018,
    0x94000000308000004600000058200001824]),
  (quad 0 4 6 2, [
    0x300000002000003400000002800000460000007020000003c00000006, 0x96130000000d000000440000001200000026000000300000001c00000005,
    0x58200000851000000110000000f00947a41000000290009474100000010, 0x1782000005260000001a0000000500000003000053700000748000001385,
    0x7020000001a0000016405397470000516270000001b0000001800000019, 0x795363000000005000079300000000800000340000000020000003c00000526,
    0x12000000260000001d0000001c00000572000000180000001b00000007, 0x13750000148600003a47071938140000002f000097310000001000000931,
    0x9520000001c000013570000001900000008000038400000000700000005, 0x960]),
  (quad 0 4 6 3, [
    0x300000002000000070000000500000703000003600000003c00000006, 0x73800000192600000a7200071824000000480000001a000013750000001b,
    0x9420000001c000000070000000300097350000000020000005200000850, 0x1640000192600000a610000003d00000010000009310000001200000026,
    0x795462000000005000079200000000800000003000013860000003e0000003c, 0x7185920000003a000000260000001c00000019000000180000001b00000007,
    0x7030000001c000000080000484000000007000000050007189200001627, 0x960]),
  (quad 0 4 6 8, [
    0x964734000000002000009400000000800000005000003600000003c00000006, 0x7000000020000001a0000058200001347000000180000001c00000007,
    0x850000193750000001c0000001b00000019000017420000001a00000008, 0x71824000000480000001a000013750000001b000000080073683000000007,
    0x8000746200000000500000003000000280000003c0000070800000a72, 0x190000001b0000000800000005000516270000001b0000001800000019,
    0xe0000093100000012000000260000001d000009420000001c00000018, 0x1640000070800000460000009400000192500093a140000002400000010])]

private theorem checked13 : checkBlock block13 = true := by decide +kernel

private def block14 : List (Face × List ℕ) := [
  (quad 0 4 7 2, [
    0x34000000002000084500000000300000470000008020000004600000007, 0x180000001a00001852000005270000001b000000080368474000000006,
    0x5962000016370000148600000026000000250000001d0000001c00000562, 0x7918420000001b000000180000001a00001358000000190000000800000006,
    0x1b0000000800000002000000060035148600000030000000260000001d, 0x1b000001740000536000019346000000180000001a0000185200000527,
    0x670000064700000004600000005000000190000052700000802]),
  (quad 0 4 7 3, [
    0x300008350000000020000000600000803000003700000004600000007, 0x1b00001346000000180000001900001627000000340000000808375450,
    0x800000003000006920038179400013946000000300000002e0000001c, 0x546000091852000173740000001b0000001800000019000013680000001a,
    0x1900001627000018420000001b00000008008354500000000300000002, 0x190000001c000000080000000300008350000617280000001c0000001a,
    0x4600000174000013860008192400018562000000180000001b00000682, 0x1800001357000000190000000800000006000000030000862000000005,
    0x6700000080300004740000516280000001c]),
  (quad 0 4 7 5, [
    0x648374000000006006483400000000200000005000003700000004600000007, 0x8192400018562000000180000001b00000682000000190000001c00000008,
    0x1b0000001800000019000013680000001a000000080000000600001386, 0x8000837300000000600008502000000020000001b0000001900017374,
    0x11000006310000000f000000230000001d0000001c0001856200000018, 0x500000003000000460000080500185962005314570000003100006831,
    0x16720000001900017348000000180000001c000000080638474000000006, 0x13a37000000260000000f0001826300000010000000250000001d0000001a,
    0x1d0000001c00000019000000180000001a000000080008472000000006, 0x600000005000819520035149601739274000000110000000e00000027,
    0x956200000018053714180000001200000044000000300000001c00000008, 0x174000008050000047000000582000014680000167200000019]),
  (quad 0 4 8 2, [
    0x60000000800009602000003400000000200000528000009020000001c, 0x19000001840000001b0000001900000007000000030000000500003740,
    0x54000097020000003c0000018400003840000000280000001a00019672, 0x7963000000005000003400000000200007930000000080000004400000184,
    0x356800035268])]

private theorem checked14 : checkBlock block14 = true := by decide +kernel

private def block15 : List (Face × List ℕ) := [
  (quad 0 4 8 3, [
    0x500000370000000020000000600000184000000080000000700000003, 0x26000000240000001d0000001b0000001900000018000013680000001a,
    0x800000006008546200000000500000046000007800009185200001953, 0x200000005000001840000000800000006000546700000192600000052,
    0x800000005000047400000068000001782000013580000005200047340, 0x18420000001b000000080000000700000002000019250000005200047940,
    0x6820000000070000085000061728000013840000001c0000001900001627, 0x500001728000019520000001c0000001a000013750000001b00000008,
    0x168200000052004863400000000200000184000000080000484000000007, 0x192600000052000000080000000200004840000000070000000600001368,
    0x9172400000018000000120000001c00000008000000070000000200000360, 0x1b0000001c00000008007548200000000700001385000018520000001b,
    0x9030000196200001628000000190001956200000018]),
  (quad 0 4 8 5, [
    0x9502000000020000001c0000090500000380000000500000000800000003, 0x3a000000260000001d00000019000000180000001a0000000700000005,
    0x5000009050000003a0000002600001728000195720000148600001935, 0x684000001784000000440000000600068340000000020000000700009305,
    0x18000000190000001b0000083000000007000000050000018400001963, 0x1925000013680000001a0000000800000006068a5702000000020000001d,
    0x13680000001a000000060064834000000002000001840000000800000007, 0x193a350000167300000026000000230000001d0000001b0000001900000018,
    0x500093730000000060000003c00000008000009050006484000091852, 0x1c000008420000001b0000134600000018000000190000000709375630,
    0x13a460000002e0000693100000012000006310000000f000000230000001d, 0x1200009124000000020000001c00000184000009300000196200531458,
    0x24a460000002e000000060000001000000024000097300000003f0000003a, 0x53580000079300004a16]),
  (quad 0 4 8 6, [
    0x300000008000573700000000200000052000073400000002800000006, 0x192600003608057394700000195300000568000000440000002600000005,
    0x7518000000540000001a0001923600000024000000440000000800000184, 0x68000074840000000070000000500000003000001840000056800001936,
    0x7400000536800001925000000520000000500009124000000020000001c, 0x906]),
  (quad 0 4 9 2, [
    0x135700000019000000030000000200000008000000070000000600000005, 0x70479535000000002000000080000045000000003000753800000001a,
    0x1d000009520000001c00000562000000180000001a0000135700000019, 0x1b00000008004853500000000200000007000479500000003000000026,
    0x3964000000300000002f0000001d000000180000001c0000067200000019, 0x200008450000000030000000700004850000617280006957200001894,
    0x6000013750000001b0000001a00000008036847400000000600000340, 0x180000001a000000080000000200000006000013580000001900000008,
    0x1b00085350000000190000536000001375000008420000001b00019346, 0x260000001d0000001c0000000600000003000000080000001a00000018,
    0x1634700000742000381850000048000001738000019530000396400000030, 0x200000460000469600000000800000007000000030000000600000850,
    0x9562000000180000001a0000001c0000001b000000080000000700000340, 0x8003748400000000700193a36000035690000002e000000240000001d,
    0x110000002f0000001d00000018000183850000001c0000001b00000019, 0x30000053600000001a0019389400013936000000530000000f05361417,
    0x17940000794200000941000000540000002e])]

private theorem checked15 : checkBlock block15 = true := by decide +kernel

private def block16 : List (Face × List ℕ) := [
  (quad 0 4 9 3, [
    0x1900000003000063700000000200000008000000070000000600000005, 0x96360000000020000000800000007000013680000001a0000168200001825,
    0x96000016a72000013470000004800001925000016720000001900000003, 0x6000000070000096000006370000013860000001c0000000200000008,
    0x1900001346000000180000000808375450000000030000835000000002, 0x19000013680000001a000000080000000300000a520000162700000034,
    0x9185200001475001738940000002f000000250000001d0000001b00000018, 0x1627000018420000001b0000000800835450000000030000000200005460,
    0x1c000000080000000300008350000617280000001c0000001a00000019, 0x25000000240000001d00018562000000180000001b0000068200000019,
    0x806854720000000060000000200085450000000030000138600001475, 0x80000000600001728000019520000001c0000001a000013750000001b,
    0x2000000060000178200017582000000520000001a0000135800000019, 0x192600000a720000001d0000001c0000001a000013750000001b00000008,
    0x9735000000002000009500000000800000007000000060000085000000360, 0x9310000001200000026000009420000001c000013470000001800000003,
    0x300000002000937140000002e0000001a000092630000001000000024, 0x1900000008000000030000036000001926000000520000000800035460,
    0x26000000250000001d000817420000001a000000180000001c00001357, 0x200005460005469600000000800000007000000030001634800031486,
    0x1385000005820000578200000052000000180000001c0000000800000007, 0x8420000001b000000190000134600000018000000080075482000000007]),
  (quad 0 4 9 5, [
    0x638474000000006000000050000004a00000820000000070000004600000003, 0x1a250816974200000040000000180000001c000016720000001900000008,
    0x85620000000340000002f0000162800000034000000080008472000000006, 0x1a00019672000000190000001800000008085647200000000600000005,
    0x1d096817420000001a0000001900000018000000080000000600000742, 0x1894000013470000073000091a25000314960000006003a1828400000012,
    0x1a00000019000000080568472000000006000568200000000700000002, 0x1800000008000000060000630700000007000000340001a3750000001b,
    0x2693000000230000000f000000270000001d086917420000001a00000019, 0x39000000050000000700006840006847400000134800081a2500031496,
    0x60000000e006483400000001800000011000000130000001d0000002f, 0x1c000065290000001d000000190000167300000851000000240028a164,
    0x193a3600000024000000230000001b0000001a000000080000000600000018, 0x8563730000000060000000500000002000008300001a3850000058200031457,
    0x240000002700000019000000180000001d0000001c0000001b00000008, 0x856300000138600000a720000058200351497000017380000a2630000003f,
    0x1b0000001900019562000000180000001c000000080000072000000006, 0x13a36000000450000683100000011000006310000000f000000230000001d,
    0x1900000008000000060000000500001962000016280035145700036569, 0x37840000002f0000002e0000001d00000562000000180000001a0000001b,
    0x6000000460000003c0008563000001a25000016820000136800003a46, 0x1b00000682000000190000162700000034000000080000000700000720,
    0x35145800013a360000178300000024000000230000001d0001856200000018, 0x1b00000019000013460000001800000008007568200000000700006840,
    0x1a00000007097356300000000500000006000000020001a37500000842, 0x25000000240000001d0000001b0000001c000000190000192600001742,
    0x700009730000000060000000500009730000009520000146800163a37, 0x10000000240000001d000000180000001c0000001a0000167200000019,
    0x18000000070000000600001a2500169572000014680000003000000731, 0x240001829400000013000000250000002f000009420000001c00001347,
    0x6497400000189400001468]),
  (quad 0 4 9 6, [
    0x806385730000000060006383000000007000000050000004600000003, 0x1c000013470000056200000018000000100000001a0000002400000026,
    0x1c00000008000000070000000600000630000017380000195300005962, 0x2500000024000000270000001d000817420000001a0000001900000018,
    0x1800000008000008200000000700073840000163480039149500001853, 0x396400000030000000260000001d0000001c00000019000007420000001a,
    0x683573000000006000000070000000200000740000013470008195200001485, 0x9520000001c0000001a0000001900001627000018420000001b00000008,
    0x70000000600006830000014750000195300000026000000250000001d, 0x1d00000019000516270000001b000000180000001a0000000800006830,
    0x1758200001475000019530000863100000035000008310000001100000025, 0x19000016270000003400000018000000080000000700001a2600001782,
    0x530000002400038264000000100000000e0000001b000007420000001a, 0x74684000001348000006920000596101a352360000003d0000001000007931,
    0x8000000120000002600000030000057200000003e0000000200000740, 0x594610000002400000010000197420000001a000000070000000600000005,
    0x806485720000000060006482000000007000006200000000500000941, 0x61957200000027000000240000001d000000180000001b0000001a0000001c,
    0x180000001c000000080000083000000007000000060000172800001952, 0x16380000002600000024000000270000001d017958520000001b0000001a,
    0x1c0000000800000007000013850000058200001a26003514970031a486, 0x2e000000240000001d0000001b000097420000001a0000001800001385,
    0x74840000000070000000600000005000007400007484000001852001a3936, 0x1d0000001a000000180000001b00001682000018250000001900000008,
    0x600000740000013480000057200001a3600041a160000004500000024, 0x1a26000017820000135800017582000000520000001a0000000800000007,
    0x9300000005300001a26000000450000003f000000060000074000004850, 0xf0000000d000000080000000700007340000000020000915300000005,
    0x4500000024000005690073684000007a1300001375000416170000004b, 0x700749340000000020000000500000008000172830000005300041a16,
    0x74000001a3600001783000005690000460800074940000013750000001b]),
  (quad 0 4 9 7, [
    0x5e000006920000005c0000001d00000841000008400000004a0000002f, 0x382a164000000060000002e000000100008523900000027000058910000004f,
    0x83740000000280000001c000000020000834000000018000000480000005c, 0x8400000004a000007920008590200035158005837800000000600000005,
    0x1c000000080000000200000350000000190000001b0000000500000007, 0x1c00000008000000060000000300000002000069020000318500016962,
    0x1b00000019000000080000072000000006000000030008474000001385, 0x50000003900000025000000190000001b000038950003525700000039,
    0x690200863740000169620000001c00000008000000060000000300000002, 0x5790000084200008405])]

private theorem checked16 : checkBlock block16 = true := by decide +kernel

private def block17 : List (Face × List ℕ) := [
  (quad 0 5 1 3, [
    0x1100000027000712830000001200000026000000250000045000000003, 0x95300000026000046710000000f0000002300000011000084190000001f,
    0x4000000080000002700000013000095610000000e0000001000000012, 0x6310000001f004a2185000425970000004a047593500000000200000006,
    0x26000000130000000e00000010000046810000000f0000002300001263, 0x4835000000032000000070000057100012963000000450000003100000027,
    0x1a00000006000000100000002400000012006483800000001c00000026, 0x24000000260000005f0000001b00001273000000110000426809648360,
    0x4950000000550000485000004681000000230000000f0000001f00000783, 0x128300000012000000070495735000000002000000080000000400000006,
    0x15260000001a00001815000006310000000f000006820000135700000019, 0x192600000682000000520000000800000002000008400000000700026368,
    0x128300000012000000080000536000000002000000070000000400000360, 0x17240000001800001815000006310000000f000006820000135700000019,
    0x128300000012000000080000000700000002000005600002634800001572, 0x18000000080007582000000007000315970000004a000015270000001b,
    0x615270000001b0000001900001346]),
  (quad 0 5 1 4, [
    0x400038460000000030000036000000002000000080000000700000006, 0x110000000f00000012000005820000003000001458000000230000001c,
    0x12740000001100000004000000030000191500068a410000002900006841, 0x4700021947500000025000194150000000f00001358000019150000003a,
    0x1c00000030000012740000001100000004000004700000000300000002, 0x381284000139150000003a000000120000001b009617420000001a00000942,
    0x19260000001a0000001c0000048100000026000000120000000400000003, 0x300000360000000020000001e0000738000738480000012840000002e,
    0x1c000817420000001a0000001900000018000012840000001200000004, 0x1357000000190081794200000054000817420000001a000009520000002e,
    0x1a00000004000394600000000300000480000009520000001c0000001a, 0x2000000080000000700031596000000310000001b0000178200001526,
    0x120000001c00000030000019150000003a000000040003747000000003, 0x300000370000014580000000f000917130000000d0000127400000011,
    0x371284000000540000001a0000001800001358000000190000000400000460, 0x42580000003a000004810000002600000012000000040000000300000002,
    0x1a00000019000000300000000400000003000003700000748000001284, 0x460000000030039747000003a46000037840000002e0000001d0000001b,
    0x12000000100000000f000817130000000d000000490000181500000047, 0x200000008000014570000849100002946002817830000004400000008,
    0x4960000000300000001a0000001800001357000000190000000400049360, 0x15860000003000000004000093600000000200000008000000030000001e,
    0x1c00001274000000110000000800006520000000040000000200000960, 0x1c0000001a000000080000000400001728000019520003174800000030,
    0x120000002600000004000000020000000700000003000004700000002e, 0x946000000370000017380000195300041718002417480000138600000056,
    0x10000000110000001b0000002f00000007000065200000000400000002, 0x1b0000000700000004000018520531429700000a610000001300001264,
    0x1386000006820000002f000000190000001c]),
  (quad 0 5 1 6, [
    0x3000021485000000260000003a00000008000067300000001e00000003, 0x400000002000017840000078300000044000000060000934000000002,
    0x1572000035960003196400000040000000180000001a0000001200000006, 0x134800000018000000060000952000000004000005800000128600001924,
    0x120000003a000000550000178200003794000312460000002e0000001a, 0x695610000000e000000070946734000000002000000060000003000000026,
    0x195300000682000069610002634800946740000013470000001800091814, 0x808536730000000060000083000000007000003400000000200000004,
    0x470000001d00061572000000180000001c0000001b0000001a00000012, 0x3000000026000000080000000700000006000012860001381500931814,
    0x41296000097140000003d0005246800000024000009310000001200001582, 0x3900001724000000180000001b00000008000008300000000700074850,
    0x800000830000000070000000600000002000015820000145700001815, 0x682001839150000003a000000190000145700000023000013840000001c,
    0x3a000009310000001200000026000013840000001c0000000800000007, 0x314570019381500000039000018420000001b001792730000001100000044,
    0x1c00000008006748200000000700006720000000060007485000152458, 0x3a0000000e073152380000000d00000012000000440000195200001528,
    0x55000000120000003a0000000800000007000315680009181400057681, 0x700000006000000460000000400000830000069610015263800021385,
    0x1357000000190000001a0000178300001236000000240000000800003840, 0x700001572000412960000004a000000130000001d0000001c00000018,
    0x12460000002e0000157200000018000007820000001a0000001c00000008, 0x1a0000001c000000080000000700000006000000020075385000031784,
    0x3a5700193815000000390000001d00000672000000190000001b00051782, 0x1a00000019000013740000001b00000008000058200000000700735850,
    0x618200000008000000550005196200031458001839150000003a0000001c, 0x123600000024000015270000001b00000007000067200000000600000930,
    0x917a530000005f000139150000003a00001783]),
  (quad 0 5 1 7, [
    0x2f00000025000006710000003900000007000068300000004900000003, 0x149150000000f00008631000000350000001b0000002f000000470000a637,
    0x124a4705124a27000083040000000400000002000061830000000800000019, 0x368474000000006000000070000034000000002000000040000067100001247,
    0x800000007000007300000000600036840000019240000005200000008, 0x8500000158200000671000000100000000f000012370000000d00000030,
    0x73000000850000013840000001c00000008000000070000000600000002, 0xe000000120000001c0000003a00000008007368300000000700000006,
    0x800006820000000070000073000021385000918240000001800001247, 0x1d000008420000001b0000001800001952000015280000001c0000001a,
    0x8000000060000000700000340000000020000000400003a740000004a, 0x800000007000000060003684000000671000000390000001b0000001c,
    0x85000031894000012470000002f0007158200001824000000180000001c, 0x19150000003a000000080000000700005720000000060000000200003740,
    0x240000001d001869420000001c000018420000001b000013640000001a, 0x80000005500000850000014580000178300013a640004151600000040,
    0x1b00061782000015260000001a00000007000000060000093000006182, 0x9573000351458000139150000003a0000057200000018])]

private theorem checked17 : checkBlock block17 = true := by decide +kernel

private def block18 : List (Face × List ℕ) := [
  (quad 0 5 1 8, [
    0x25000000320000000f000009520000095000000055000006810000003a, 0xe0000000d000000130006a417000000110000003b0214937500000034,
    0x19673000000230000945000000003000000530000000d0000217500068581, 0x200000007000000460000003900000034000000030000083100000011,
    0x2302149395000524070008374000061783000000530000000600008340, 0x5500002586000000300000000e0196826300000010000007300000001e,
    0x4000069200000000800000032000007300000001e0000000300000950, 0x41517000000110000000d001394150000001f000000440000000600069520,
    0x1f0000001000000024000000260000001e000617820000049100004891, 0x726390000002700000013000005610000000e000496710000000f00009631,
    0x95300000830]),
  (quad 0 5 2 4, [
    0x700000003000013740000001b00000304000000040000012500000002, 0x720000000060006583000018a62000013860000003e0658373000000006,
    0x800000720000000060000585000001925000000190000000800000007, 0x70000000300000304000000040000595000001962000015280000001c,
    0x17280000003e000013640000001a00000008084657200000000600000820, 0x5682000000190000001d0000001c00000008000000070000000600000a62,
    0x5738500000145800000a63000000270000002500000024000000230000001a, 0x1c000013640000001a0000182500000019000000080000082000000007,
    0x54000000460000030400000004000004600000003c0000000600001384, 0x526800000044000000080000083000000007000000060000058100000030,
    0x1925000000190000000e0000526800000010000000080000000700001782, 0x60000000700000003000013740000001b00574850029713740000001b,
    0x658300003148500000030000000260000001d0000001a0000001900000008, 0x73000005850000017820000192500000052000000080000000700000006]),
  (quad 0 5 2 6, [
    0x13740000001b000058200000030600000014000005200000000400000002, 0x35848000001728000019420000001c00000006000000030000000700000019,
    0x5200000008000000070000745000000003000003060000000600003175, 0x384674000000006000000070000000400000003000001250007485000001925,
    0x8200000000700006730000003060000000600003840000013860000001c, 0x2e0000001d000000180019767200000019000015280000001c00000008,
    0x8000000180000001d0000001c000000040000178400003a7400000031, 0x2500000023000000190000000700096730000000060000318400000930,
    0x600000003000815920000145800013a3700413a570000481500000039, 0x1b00000007094675200000000400000920000000080000673000000306,
    0x180000001d0000001b0000000400000019000013460000001800001527, 0x3000000019000000080008673000000006000031740000083000000007,
    0xa72000015820000359700000031]),
  (quad 0 5 2 7, [
    0x67200000019000000030000845000000125000000320000030700000007, 0x300000001d0000001a0000000600000004000000020000004800001925,
    0x190000067200001347000000480006848000006a720000094100000054, 0x27000000250000000f0000001100000039000000320000002f00000125,
    0x8500000869200013a47000031850513a617000007930000005d])]

private theorem checked18 : checkBlock block18 = true := by decide +kernel

private def block19 : List (Face × List ℕ) := [
  (quad 0 5 2 8, [
    0x3500000951000000330000003b0000003a000000320000012500000019, 0x1e00000011000003080000000800000012000064180000693000000053,
    0x30000001b000006820000095000003175000647180000627900069730, 0x60000000700008142000000040000002f00000025000000390000003a,
    0x60000000400a314750000350700000740000019640000003000000008, 0x1a00001572000017240000001800000008007538300000000700000730,
    0x400003804000003080000517200005720000000140000000400000002, 0x308000053070000072000000014]),
  (quad 0 5 3 6, [
    0x340000000020000000400000830000004060000001e0000013500000003, 0x61572000000180000001c0000001b0000001a000000070003674000000006,
    0x180000001b00000007000000060039149600000027000000260000001d, 0x1c000000070000000600000002000015820000001a0000001900001724,
    0x600000682000415680001492600000044000000260000003a00001384, 0x241385000000550000000d00000010000000260000003a0000000700006720,
    0x1c0000000800075350000000020000000600000004000004060000001e, 0x540000002e0000001d000000190000157200000018000007820000001a,
    0x517820000001a0000001c0000000800000006000000020003178400317284, 0x5e000000110000000f000000270000001d00000672000000190000001b,
    0x173740000001b000000180000001a00000008000067200000000600031496, 0x9300035149600000031000000270000001d0000001c]),
  (quad 0 5 3 7, [
    0x673000000230000002600000407000007300000001e0000013500000003, 0x1963000008500000003a0000003200000027000192630000001f0000000f,
    0x180000001c00000008000853500000000200000007000000040000001e, 0x4f000000270000001d00000672000000190000001b0007158200001824,
    0x24000000530000000800000007000000020000085000003a5700031894, 0x193500917a13000046810000003a000013640000001a0000000d00091713,
    0x1a00000030000000440000000800006820000000070000085000001783, 0x93000000407000017830015923600000024]),
  (quad 0 5 3 8, [
    0x4000069200000000800000032000007300000001e0000013500000003, 0x9500000068300061782000000440000003a0000001c0000000600069520,
    0x1c00000008000000070000034000000002000000040000001e00000408, 0x1b00000008003748400000000700000a7200001824000000480000001b,
    0x44000000300000001d000009520000001c000000190000156200000018, 0x13640000001a000000080057482000000007000000020000192400013936,
    0x3146800000024000000230000001d008519520000001c0000001b00000019, 0x193640000001a000000300000003a000000080000000700183a3500000683,
    0x68300001964000018520018595200000951000000550000001b00000010, 0x4080000083000074840])]

private theorem checked19 : checkBlock block19 = true := by decide +kernel

private def block20 : List (Face × List ℕ) := [
  (quad 0 5 7 2, [
    0x300000350000000020000000600000470000008020000004600000007, 0x1b00001346000000180000001900000627000000340000000803758450,
    0x800000003000006920038179400013946000000300000002e0000001c, 0x5846000091852000173740000001b0000001800000019000013680000001a,
    0x1900000627000018420000001b00000008003584500000000300000002, 0x190000001c000000080000000300000350000617280000001c0000001a,
    0x8020000001b000013860008192400018562000000180000001b00000682, 0x600000002000005700000000400000018000003500000001900000627,
    0x175000615280000001c000000080003745000000003]),
  (quad 0 5 7 3, [
    0x600008340000000020000037000000046000000070000045000000003, 0x562000000180000001a00001852000015270000001b0000000808364740,
    0x600005962000006370000148600000026000000250000001d0000001c, 0x1d007918420000001b000000180000001a000013580000001900000008,
    0x800000006000085200000000400000046003514860000003000000026, 0x8030000017500000570000615280000001c000000190000134700000018,
    0x1852000015270000001b0000000800000006000000070000004600000032, 0x4950000001750000084000019346000000180000001a]),
  (quad 0 5 7 4, [
    0x808365730000000060000000200000004000003700000004600000007, 0x3a000000260000001d0000001c0000001a00000018000018520000001b,
    0x1a00000018000013580000001900000008000000060000596200001738, 0x20000000600002683000000230000000f000000260000001d0000001b,
    0x79420000001c000007420000001a00000018000018520000001b00000008, 0x80400048360000918140000002f0000093100000012000000260000001d,
    0x1c00000052000000080384656000000004000000030000000600000046, 0x8000000040003846000001926000009520000001a0009182400000018,
    0x3159600000031000000300000001a0000001800000019000000340000001c, 0x1900000008008465200000000400000003000006920006959200183964,
    0x1c000000190000001a0000000800000004000183640000001a00000018, 0x175000008040000047000061728]),
  (quad 0 5 8 2, [
    0x320000003b0000000f0000062800000852000000340000035000000019, 0x60000000800000002000009020000001c00000011000063700000001b,
    0x689200009702007138140000002f00000010000000040000946000000003, 0x13000007930000005d0000001e000000270000001100003a7500000185,
    0x1b00004297000009610183a28500000012000000070000000600000010, 0x340003a275000068920000385000000185000384500000003200000007,
    0x46000a6173000000070000003500000033000000250000003900000032, 0xa520000062800000185000038950003829500000570])]

private theorem checked20 : checkBlock block20 = true := by decide +kernel

private def block21 : List (Face × List ℕ) := [
  (quad 0 5 8 3, [
    0x46180000018500000055000192630000003f000000260000045000000003, 0x11000000250000000f0000002300091825000000190000912500000032,
    0x5500064820000000070000003200001963000006380000003100000010, 0x3e0000001a0000001c0000000600000004000000080000623800000026,
    0x903000001850000485000000638000013850364858000000a62]),
  (quad 0 5 8 4, [
    0x800065370000000020000000700000006000019240000005200000004, 0x300365780000000070000000600000002000000300000000800003708,
    0xf0001926400000010000000120000001c000000070006573000000006, 0x17830000004400000006000017280563171800002963000000260000000d,
    0x600000002004657800000000700000006000000030000196400000380, 0x18000915260000001a00000012000013850000001c0000000700065720,
    0x1a00000007000000060000185200000026000000240000001d0000001b, 0x12000000240000001d0000001b00000018000000190000178200001526,
    0x1900000007000001850000048009183a1500064781000000440000000f, 0x3300000011000000250000003900000032000015270000001b00058350,
    0x6315170003829500008a13000684810068478100006248000000510000000d, 0x73080000000800000006000013850000001c000000320000018500003895,
    0x904000058500000018500058450]),
  (quad 0 5 8 6, [
    0x67393000000008000000020000000400000052000000060000002600000003, 0x846752000000004000008200000000700000002000067300000192600003508,
    0x400000920000000080000278300000024000000100000001a00000008, 0x19346000000180000001a000192530000000f000000190000000709467520,
    0x1b00000007000000060000000800000050000000040000148500000906, 0x200000906000001850000394000001582000000190000172400000018,
    0x80000001c000001850000192600000052000000060000592000000008, 0x1b00091724000000180000001200000007000067200000000600005308,
    0x749535000000002000000060000093000000008000000040000138500001852, 0x1572000076280000001c0000001a00000018000013570000001900000007,
    0x13740000001b000000070000000600000008000000020000018500001924, 0x80000001c000001850000093000018385000019420000001c00000019,
    0x300000001d0000001b000000180000001a000000070093673000000006, 0x13850000093000000031]),
  (quad 0 5 9 2, [
    0x1b000000320000003a0000000f00000852000000340000035000000019, 0x6383000000007000000320000001b000000310000001d0000001100006370,
    0x1a000000020000001d0000385000007408000000080000000600000026, 0x34000006290000a7020000748000000026000000080000000700000006,
    0x3500000025000000110000003900000048000004700000004600000007, 0x1a869620000001c000000080846374000000006008463400000000200000023,
    0x2000000320000004600003a5700063a17000836390093823500a86902, 0x26000000230000001d00000018000615280000001c0000000600000004,
    0x62900000952000005700000638000351457])]

private theorem checked21 : checkBlock block21 = true := by decide +kernel

private def block22 : List (Face × List ℕ) := [
  (quad 0 5 9 3, [
    0xf0000002300001a630000063900000027000000250000045000000003, 0x460000000700004a170000485100000026000042850000001200000011,
    0x823500000023000064170000001100000039000015270000001b00000370, 0x482a18500068591000819140000000e00000008000000130004828500000012,
    0x134700000018000000080000000600008520000000040000004600000673, 0x5700001535800031486000000260000001a0000000f000000190000001c,
    0x63100000035000000230000003400000032000483500000001900000007, 0x803648560000000040000000200000006000193950003145700000639,
    0x15260000001a000000190000000800000004000003600000192600000052, 0x1000000639000000270000002400001358000008520000001b00001782,
    0x485000001a7300004a160000096000001728000000560000000800000026, 0x135700000019000000070495735000000002000000080000000400000006,
    0x1a0000000800000002000008400000000700004950000009520000001c, 0x2000000070000000400000360000013740000001b0000192600001742,
    0x200000560000009520000001c00001357000000190000000800005360, 0x19346000000180000001a00001852000015270000001b0000000800000007,
    0x615270000001b000000190000134600000018000000080007582000000007]),
  (quad 0 5 9 4, [
    0x400038460000000030000036000000002000000080000000700000006, 0x634900000582000a1925000000190000001800000034000000230000001c,
    0x917420000001a000000180000001d00000019000000040000000300001458, 0x4700000135800006349000314960006374900000031000000270000001b,
    0x1c00000052000013950000001d00000004000004700000000300000002, 0x25000000110000000e000000240000001b009617420000001a00000942,
    0x190000002f0000002e0000000400000003000019260000146800153a37, 0x95200391a7400063749000000310000001d0000001c000817420000001a,
    0x40000000300000360000000020000001e000073800073848000001568, 0x33000000260000001d0000001a000000180000001c0000135700000019,
    0x3946000000003000004800000095200091a24000019630015363804153618, 0x1900000572000000180000001b00001782000015260000001a00000004,
    0x374700000000300000002000000190000000800000007000183950000001d, 0x240000001c00a718420000001b00000018000193950000001d00000004,
    0x300000002000061280000037000013a36000017830001728300000012, 0x1c0000001b0000a7420000001a00000018000013950000001d00000004,
    0x40000000300000370000074800000185200193a360000002600000024, 0x30039747000918a520000003400091852000015270000001b00000019,
    0x15280000001c000000190000000807486520000000040000000200000460, 0x196200002683000000230000000f000000260000001b000000180000001d,
    0x200000008004865600000001b000013680000001a0000000800000004, 0x200000008000000030000001e00004960000013570000001900049360,
    0x2000009600001a3640000001a00000018000000190000000400009360, 0x1d0000001b000000180000001a0000001c000000080000652000000004,
    0x800000004000017280000195200003964000035960000003100000030, 0x27000000260000001d0000001900001572000000180000001c0000001a,
    0x1c00000019000000040000000200000007000000030000047000391496, 0x9683100000011000293750000001b00000012000192530000000f00000026,
    0x13860000095200001738000019530004171800081a14000000180000000e, 0x13950000001d000000070000652000000004000000020000946000000370,
    0x17380000003a000000260000001c000018520000001b000000180000001a, 0x18000000190000001c0000001b00000007000000040000079200007592,
    0x1386000006820000173800000026000000230000001d00001562]),
  (quad 0 5 9 6, [
    0x24000018530000002500000027000000070000003a0000001900000003, 0x917140000003d00000004000000020000000600000008000000120000001f,
    0x200000006000067300000001e00001495000042860000095100000380, 0x46738000001953003a14750000003500000a420000001d0000001800000004,
    0x1800000004000000020000000700000006000000550000000800046780, 0x4000003700000000200000007004673800000001c0000001a00001347,
    0x67300000001e0000195300000952000467800001a346000000180000001a, 0x2400000013000000110018a2530000000f000018530000002500000027,
    0x149500000851000819140000005100000004004673700000000200000006, 0x808536730000000060000083000000007000003400000000200000004,
    0x800000007000000060000003e0001a3860000001c0000001b0000001a, 0x700000006000000020000316400074850000157820000135800000052,
    0x1b000179420000001c00000019000017420000001a0000000800000830, 0x913a140000003100000012000006310000000f000000230000001d01796842,
    0x615280000001c00000019000000080000000700001a260006371800003849, 0x1939500031457001a393600000024000000230000001b0000001a0000001d,
    0x15280000001c000000080067482000000007000067200000000600074850, 0x5d000000110000000e0031526800000010000000540000003400001952,
    0x1a000000180000001d0000000800000007000013950003156800091814, 0x5920000579200003849000000310000002f0000001c000018520000001b,
    0x800003840000000070000000600000046000000040000083000001395, 0x8000000070000762900000952000000340000001a0000135700000019,
    0x600000002007538500000762900000034000007820000001a0000001c, 0x73585000001a26000179420000001c000017420000001a0000000800000007,
    0x1d0000001a000615270000001b00000019000000080000582000000007, 0x1852000015270000001b0000000800000007000067200000000600008a52,
    0x1a360001728300000012000000240000001c000000180000001a0000001d, 0x1a346000000180000001a0000000800675820000000070000084000018a52]),
  (quad 0 5 9 7, [
    0x2637000000250000000f0000001900000007000068300000004900000003, 0x190000001c00000008068537300000000600000004000000020000002f,
    0x80000072000000006000013860000068200001738000000260000000f, 0x26000719420000001c00000018000008520000001b0000000f00000019,
    0x1a00000008000000060000193600000053000000080000000600000004, 0x4006857300000149500001953000000350000001b0000178200001526,
    0x192400000052000000080368474000000006000000070000034000000002, 0x172400000018000000190000000800000007000007300000000600036840,
    0x700000006000000020000085000001358000008520000001b00001582, 0x600006820000000480000073000000850000013840000001c00000008,
    0x73000051a27000183840000001c0000001b000000080073683000000007, 0x1d008619420000001c000008420000001b0000001a0000000800000007,
    0x700000340000000020000000400001a37000138950000003900000025, 0x1d0000001a00001724000000180000001b0000001c0000000800000006,
    0x36840000615820037145800193a46008317140000002e0000001100000023, 0x1b0007158200001824000000180000001c000000080000000700000006,
    0x80000000700005720000000060000000200003740000008500000001d, 0x1d001869420000001c000018420000001b000013640000001a00000019,
    0x682000000048000008500000178300013a64000415160000004000000024, 0x70073684000061782000000520000001c000000080000000700000006,
    0x240000001d008619420000001c0000001b000183640000001a00000008, 0x7400000178300183a640004151600000040])]

private theorem checked22 : checkBlock block22 = true := by decide +kernel

private def block23 : List (Face × List ℕ) := [
  (quad 0 6 1 3, [
    0x26000000120000001000000963000007310000003f0000046000000024, 0x89100847591000000230000000f0000000e000000110079129300000013,
    0x50000000800000023000000130000001100000012000000510000000e, 0x9510009585100027459004a218600082904004685600000000400000007,
    0x495600000002e0000001c000000080000003a000000260000094100000012, 0x10000612730000001f0000002500000003000007310000003f00004960,
    0x47581000048050001482500000039000000050000000f0000000e00000011, 0x807486340000000020007484000000007000000040000000500004781,
    0x9634000000002000009400000000800001348000000300000151600000010, 0x69200000000800000019000812530000000f000000230000192500000052,
    0xa63000013850000001c]),
  (quad 0 6 1 4, [
    0x1b00000008053684600000000300000002000000050000000700000004, 0x1900000008000084500000000300005360000000300000001a00001375,
    0x8000915620000002e0000074100001416000000100000001a00001358, 0x10000163680000001a0000001c00000003009753500000000200000950,
    0x15720000002f000053600000000200001916000007410002193600000024, 0x190128a7240000001800128a2400000031000008310000001100000025,
    0x2900000560000006700005396000000008000000050000001a00001357, 0x700000005000000030005748100000051000000100000127400000741,
    0x213600000630000219360000136800000044000000080584636000000002, 0x80007582000000007000000050000001c0000003c0000093000000053,
    0x578100004708004213860000249700000027009574510000000d00000011, 0x30000000500075820000000140000001c0000001a000000300000002e,
    0x2500000013000046710000000f0000000d000000110000000700000450, 0x1800812a24000000310000004a00005926000031580000047100002a37,
    0x3000000070000000200000350000000190000001d000000140812a724, 0x530706a8590200375850000142580000003a000000120000000803758450,
    0x94510000000d00000741000000100000003a000000080000001200012a74, 0x7000026380000002600000024000593600000001a0000001300000011,
    0x2600094851029716730000135700000039000000050000000200297173, 0x500000002000000240000001c00004268000007410000001000000481,
    0x5960007596300097181300001925000046810000003a0000000d00000007, 0x59460000000240003156800000054000015280000001c0000000800001284,
    0x70000002f0000005c00000741000000400000003c000006810000003a, 0x5960000014570000002300000003]),
  (quad 0 6 1 5, [
    0x400476370000000020000000800000005000076300000001e00000003, 0x41517000000110000000d000014160000001f00000012000016820000003a,
    0x52000000004000000020000005300047670000004910000623800004891, 0x13740000002a000197420000001a00001628000019420000001c00000008,
    0x481000000260000001c0000192400000052000000080000000400197a42, 0x96200041357000000390097181300000025000015720000002f00000030,
    0x2000000070000000500001963000014160000003f000476800000003a, 0x3128500291894000013470000002f000918140000000e0000001200000004,
    0x86130000000d0000002500000471000000470000005b0000004900476380, 0x14a1600002a3700624128000025790000002f000000020000001200000010,
    0x1900000012000000080835763000000005000000020000000400000007, 0x500001285000009620000001c000018420000001b000013640000001a,
    0x5000918520000001b0000001a00000019000013480000001800000008, 0x18420000001b0000068200000019000013840000001c0000000800000002,
    0x1200000008085376300000000500000004000000020000083000648360, 0x1c00000008000076200000000500001285000015620000002e00000024,
    0x3a6400013516000000400000001d00000018000000190000001b00001528, 0x1b00000018000013680000001a00000008000000050000000400001962,
    0x15820000182400003a5700001673000000390000001d0000067200000019, 0x80000003a0000001e00857630000016820000003a0000000800000005,
    0x15270000001b00000018000009520000001c000000040000000200000007, 0x129250000003a000000550000000500001683000649600000037000971852,
    0x200462508000000080000000e000000130000000d0000001f00000024, 0x3f000016370000003500007a130000059104976370014625680000002e,
    0x230000001200074851000000110000000e00000013000074510000000d, 0x591000006930068496000462508068493600000002f0000000200000008,
    0x930]),
  (quad 0 6 1 7, [
    0x2500000008078463400000000200000007000000040000000500000003, 0x1516000000400000134800000572000000180000001b0000185300001237,
    0x7000013840000001c0000000800000007000000020000784000001964, 0x2a0000002f000000240000001b000012470000000e0000000800637830,
    0x240000185300001237000000250000001e0000063000008a4200018384, 0x495100846960000247480000003000000008000000120000001f00000026,
    0x700000340000000020000000400006930000009630000148500009263, 0x7820000001a000013850000001c00000008078536300000000500007830,
    0x2f000000080000000700000005000035680000002e0000182400000018, 0x18a2400001582000157820000135800000052000000180000182400001247,
    0x13840000001c000000080000783000000007000000050000000200047850, 0x100000001a000000190000001b0000182500000048000014160000003f,
    0x8000000070000089200851692014a391600003a47000075710000002f, 0x50004785000001935000009310000005300000026000013840000001c,
    0x15280000001c000012470000000e00000008006478200000000700000620, 0x200000005000000040003156800000044000000260000001800001952,
    0x1824000012470000002f0000001b0000001c000000080000000700000340, 0x12570000003900001562000000180000001b000000080003784000000007,
    0x120000003a000000080000000700000005000000020000192400001835, 0x5782000000007003578500000145800001925000000300000001c00061418,
    0x24008519520000001c0000001b00000019000013640000001a00000008, 0x2f00001516000000290000000800000007000006200000000500031468,
    0x784000002a74000125270000004a])]

private theorem checked23 : checkBlock block23 = true := by decide +kernel

private def block24 : List (Face × List ℕ) := [
  (quad 0 6 1 8, [
    0x200009560000000040000618300000008000000550000000500000003, 0x1000041517000000110000000f0000000d000012480000000e00000007,
    0x68300000001e000006300000096000002794000213460000002e00869731, 0x34000000002000000040000001000001953000000260000002500000024,
    0x78100002146000000130000083100000011000075810000000e00000007, 0x500000008000003400000000200000004000079300000005300001475,
    0x961562000000180000001c0000001a000013750000001b0000000707953630, 0x5000009620006373800006913000000260000000f000012480000000e,
    0x12480000000e0000000f0000135700000019000000080000384000000007, 0x70000000500000002000019240000003000009731000000100000000d,
    0x168a7420000001a00168a420000001d00000019000013740000001b00000008, 0x14160000001f000086310000000f0004151700000011000000250000001c,
    0x13740000001b000000080000582000000007000358500031947500086a31, 0x4138500000055000006200000000500008a52004183850000003400000019,
    0x180000001c000000080048535000000002000000070000000500000004, 0x30000000260000001d00000672000000190000001b0007158200001824,
    0x374800001516000000400000001a0000003e000079400000005400004850, 0x792]),
  (quad 0 6 2 4, [
    0x758363000000005000000070000000300000002000005600000030400000004, 0x7583000018a52000013850000003400001852000015270000001b00000008,
    0x2a00000126000019260000005200000008000000070000062000000005, 0x579200013a7400000031000000300000002e0000001a0000137400000742,
    0x5000096020000000200000008000001260000003c000013840000001c, 0x596000075930000007420000001a000196720000001900000007]),
  (quad 0 6 2 5, [
    0x500000003000000040000001c00000008000000520000000700000002, 0x35700000048000013964000000300000002f0000001d079518520000001b,
    0x19420000001c000003050000052000000014000031860000795200003904, 0x1d0000001b001967420000001a00000004000684600000000300000005,
    0x500000003000001260000390500003a4700031596000000310000002f, 0x70000030500000005000013850000001c000000040000763000000305,
    0x15260000001a000013470000001800000008000085200000000400000820, 0x800076830000000070000000400007630000003050000000500000003,
    0x550000030500000005000013750000001b000015820000182400000018, 0x95200000000400000920000000080000623800000026000006810000003a,
    0xf0000001d0000001b000015260000001a000013480000001800000007, 0x79185209413a15000038940000002f]),
  (quad 0 6 2 7, [
    0x578462000000005000578200000000700000003000005200000000400000002, 0x1c00000008000000070000000500001628000019420000001c00000008,
    0x270000002500000024000000230000001a00051682000000190000001d, 0x135700000019000000080005782000000007003578500000145800000a63,
    0x30000592000000307000013840000001c00000014000015260000001a, 0x620000000340000002f0000134700000048000078300000030700000007,
    0x7000006200000000500013a4700003905000061820000000800000005, 0x7a720000182400000048000019260000001a000000080000000400000307,
    0x2a00000008000000070000000400000005000000030000012600008560, 0x19640000003a000000300000001a00001682000000190000001800001526,
    0x800000007000000050000000400000630000078400000059200001348, 0x3a000000260000001d0000001a00000019000015820000182400000018,
    0x47850000013580003148600001935])]

private theorem checked24 : checkBlock block24 = true := by decide +kernel

private def block25 : List (Face × List ℕ) := [
  (quad 0 6 2 8, [
    0x56000000440000003c000000300000314600000004000001260000001a, 0x2000000040000003c0000078200007582000009600053148600005718,
    0x384000000007000000050000192400000052000079300000000800000340, 0x793000000308000000080000000200001924000015720000001800000008,
    0x1852000015270000001b0000000700000620000000050000135800000052, 0x800000461000000240000001000000040000079400000005400000840,
    0x9600003159600005268000079130000002600000308]),
  (quad 0 6 3 5, [
    0x2000000070000000500000830000004050000001e0000013600000003, 0x240000001d0000001a00000018000000190000001b0000000400006360,
    0x120000001000000024000000260000168200153a3604153a1600000045, 0x3900000007000000110000000e00000013000000270000001f00041618,
    0x5500000005000004050000001e000016380001927306497591004a2507, 0xa67130000000d0000049100000027009314150000001f000006810000003a,
    0x1a000000190000000800000520000000040000000209314a150000000f, 0x30000009520000001c0000192400000052000000080000000400001364,
    0x9300001393600000044]),
  (quad 0 6 3 7, [
    0x400000002000000070000000500000407000006300000001e00000003, 0xa5720000001c000000180000001d0000001000000024000000260000001b,
    0x40000001e0000013600004680000463800000195300000a7200041396, 0x1824000000480000001b0000001c00000008000000070000034000000002,
    0x1900001562000000180000001b00000008000378400000000700000a72, 0x2000019240001393600000044000000300000001d000009520000001c,
    0x1c0000001b00000019000013640000001a000000080005782000000007, 0x700183a35000016830003146800000024000000230000001d00851952,
    0x550000001b00000010000193640000001a000000300000003a00000008, 0x93000000407000078400000168300001964000018520018595200000951]),
  (quad 0 6 3 8, [
    0x1c00000004000000020000000800000005000006300000001e00000003, 0x4080000467000000960000463700007168200000783000000440000003a,
    0x1c00000008004853500000000200000007000000040000001e00000136, 0x270000001d00000672000000190000001b000715820000182400000018,
    0x530000000800000007000000020000485000003a57000318940000004f, 0x97a13000046810000003a000013640000001a0000000d0000971300000024,
    0x3000000044000000080006482000000007000048500000078300001935, 0x408000008300000078300159236000000240000001a])]

private theorem checked25 : checkBlock block25 = true := by decide +kernel

private def block26 : List (Face × List ℕ) := [
  (quad 0 6 4 2, [
    0x2000003600000003c0000084000000502000000280000014600000004, 0x18000007820000001a000013850000001c000000070007363000000005,
    0x724000000180000000700000005000000310000002e0000001d0000001b, 0x1b0000001c000000520000000200000502000000280000001b00001582,
    0x6710000000f0000001100000010000000310000001d0096156200000018, 0x1800000008000004500000000300000005000003600000096200000026,
    0x940000009620000001c0000001a0000157200000724]),
  (quad 0 6 4 7, [
    0x700000005000000020000003000000507000003400000002800000004, 0x190000000500000003000000070000001b000015620000001800053680,
    0x500000003000000280000014600001924000053800537848000000672, 0x7830000000070000000500000630000013840000001c0000000800000007,
    0x1b0000182500000019000007820000001a000013840000001c00000008, 0x13840000001c000000080000000700138784000000310000002e0000001d,
    0x44000000260000001d000018420000001b00000019000007820000001a, 0x940000005070004785000361568]),
  (quad 0 6 4 8, [
    0x96000000008000000050000000200000054000003400000002800000004, 0x190000001b000097140000000e00001824000015620000001800053670,
    0x550000063000000005000000030000002e0000001d0000001c00000672, 0x508000007840000537000003a5700001673000000390000000500381485,
    0x13740000001b0000000800000007000000050000003c0000002800000146, 0x2900051416000000100000000e0000001d0000001c0000001a00000019,
    0x19250000096206153718000000120000000f0000001000007a4101397274, 0x960000013740000001b0000001a00000008000058200000000700035850,
    0x50800000840]),
  (quad 0 6 8 2, [
    0x800000002000005620000003e000009020000001c000003600000001a, 0x960200000186075196920009182500000019000006700000000500000007,
    0x371927400000029000000300000000400003507000000280000001900000018, 0x120000000f000000110000000700000630000000050000000300000031,
    0x759200000580000016830000003a00000005000052790000067105163718, 0x1b00000005000000080000001c000000020000003c0000003e00000728,
    0x1900000008000000070000000500000004000019520047368000001375, 0x9020047385000001486000019350000003a000000260000001d0000001c,
    0xa620000072800000186])]

private theorem checked26 : checkBlock block26 = true := by decide +kernel

private def block27 : List (Face × List ℕ) := [
  (quad 0 6 8 3, [
    0x120000003d000000270000001f00000025000000240000002600000003, 0x4296000049610574969100064a17000000110000000f0000001300074941,
    0x7484000000007000000040000000500000460000007380000195300619273, 0x94000000008000016820000134800000052000000080748634000000002,
    0x95000001924000000520000000800000004000001860000192500000052, 0x19000013640000001a0000000800574820000000070000000200000186,
    0x70073163800000026000000240000001d008519520000001c0000001b, 0x1b00000018000915260000001a00000012000013850000001c00000008,
    0x903000748400000185200000026000000240000001d]),
  (quad 0 6 8 4, [
    0x359600319264000000400000002e00000030000053600000001a00000004, 0x3d000257380000003f0000001200000030000005600000074800001924,
    0x500000002000003800000001c0000000800004a160009474100000010, 0x700000005000000030000048000000026000097020000368000000007,
    0x2e0000002a000057280000003e00005718000001860000970300004680, 0x904000007480001937400003a4600053a1600253a360000004500000010]),
  (quad 0 6 8 5, [
    0x467180000001200000008000019250000003a000000050000002600000003, 0x148600000905000000250000000f00000023000768300000001e00007630,
    0x1b00000008000000040000636000000002000008300000000700000005, 0x5300001682000000310000002f0000001d0000001a0000001800000019,
    0xf00000011000000100000000d00009713000000240000048100000026, 0x193500097a1300004681000728390000002700000013000005610000000e,
    0x200009405000000050000003a00000030000000040000000800000905, 0x9300000084000000007000000050000158600146728000019420000001c,
    0x50084952000000004000008200000000700009126000000020000001c, 0x186000915260000001a00001925000016720000001900000012]),
  (quad 0 6 9 2, [
    0x1b000000020000758200000052000005620000003e000003600000001a, 0x350700000007000000180000000500038185000000080000000500000007,
    0x1100000010000000300000001d00000008000000040038646000000003, 0x40000003e0000072900000461000182350000000d0000000f03719274,
    0x1c0007363000000005000000020000003c000000300000084000000028, 0x1c00003586000615270000001b00000019000000070000000500001385,
    0x962000009400038596000000008000000050000001b0000002800007942, 0x729])]

private theorem checked27 : checkBlock block27 = true := by decide +kernel

private def block28 : List (Face × List ℕ) := [
  (quad 0 6 9 3, [
    0x13000072830000001200000010000007310000003f0000046000000024, 0x847591000a29350000a60300000023000000270000000f0000000e00000011,
    0x5810000791300000051000000120000003f000007390000491600000891, 0x1900000003000000020000000800000004000000280000005200000005,
    0x5f0000003b00000049000005700000638000016a720000004800001672, 0x6810000000f0000000d0000002600000a5200004a17000000110000000d,
    0x791a1302791a73000726390000002700000013000485610000000e00000011, 0x739000009630000428600007913]),
  (quad 0 6 9 4, [
    0x58100000030000000240000001000000054000053600000001a00000004, 0x1a2740000004a00000031000005600000046100009346000097140000002e,
    0x13000000110053a407000000070000004f00005307000000480000005c, 0x57190000690300586460000000030082a305000000050000000f00000023,
    0x30000000500000007000057290000001d0001a3740000001b00003679, 0x74900000031000000180000002f00001a74000007490005846000000019,
    0x50000000300000008000000190000001a000000140000001c0000001d, 0x53080000578200000692000536080375947000001475000000250000001b,
    0x7592000000008000000260000073100000010000000240000001a0000002e, 0x5960000000080000000500000003000000070091a3640005248600000012,
    0x13750000001b0000001a0000000800000620000000050000000200004670, 0x5000016370000149600000027000000250000001d000019520000001c,
    0x260000001c0816a7420000001a0000001d000019250000001900000008, 0x5000000030000000200000470003a14860000002e0000093100000012,
    0x190000000800008620000000050000000300008630000013960000001d, 0x3727400000029053a1416000000100000000e0000001d0000001c0000001a,
    0x5736190000001300000010001352570000000f000000110000002700007941, 0x581962]),
  (quad 0 6 9 5, [
    0x270000001d000008400000004a0000005e000000040000001a00000003, 0x8000000020005247900028693000073590000003b0000001100000025,
    0x518a620000001d000016270000001b00000007059476200000000500005920, 0x1900001347000005620000001800000008007638300000000700000005,
    0x149600931a350000003b00000026000000270000001d0000001c00001672, 0x23000092350000003300000026000476800000003a0000000800007630,
    0xa49280500476380000016720000001900000002000000070000000500092835, 0x1c00000005000000040000000200000027000076300000001e00001963,
    0x4000005800000096200091a2500002693000000230000000f00000019, 0x31a75000026930000003b0000000f00000030000000190000000500009520,
    0x8357630000000050000000200000004000000070000149600001a2500013748, 0x500006729000009620000003e000013640000001a0000001900000008,
    0x200000005000918520000003400000019000013480000001800000008, 0x648360000018420000001b0000068200000019000013840000001c00000008,
    0x13960000001d000000080853763000000005000000040000000200000830, 0x15280000001c0000000800007620000000050000a8520000001b00000019,
    0x196200003a64000000310000002f0000001d00000018000000190000001b, 0x190000000800000005000013680000001a000000080000000500000004,
    0x85763000001a2500001682000153960000001d0000001a000000180000001b, 0x1b000000180000001d000000040000000200000008000000070000001e,
    0x1628300000012000000230000001c0000001b00000019005718920000001c, 0x2000000080006496000000370000013960000059200001683001a3835,
    0x6496000081952000000340000001900001347000000180000000400649360, 0x13740000001b000000080006356000000004000000020000005500000005,
    0x1900000008000000040000636000813914000000300000001c00000011, 0x3d000004610000000d0000000f000000100000001c0000001a00001672,
    0x451000000230000003f0000003500001a250003626800931a1500004a61, 0x6918130000428500684960000146280000005500000008000000120000000d,
    0x9300000163700007459]),
  (quad 0 6 9 7, [
    0x2500000008078463400000000200000007000000040000000500000003, 0x20000784000001a370000185300001682000013480000005200000024,
    0x1b000000080063783000000007000013840000001c0000000800000007, 0xf000000250000001e000006300001a3470000001d0000001c00000018,
    0x1a3700001853000009630000148500000026000000240000001900018253, 0x48000078300000000700000340000000020000001a0000000400006930,
    0x3e00001824000915620000001800000008000000070000000500001824, 0x182500000048000078300000000700000005000000020004785000915a62,
    0x1d0000001a000013840000001c000018420000001b0000000800000007, 0x8006478200000000700000620000000050004785000001a2700000782,
    0x619759200051a270000001b000000180000001d000019520000001c0000001a, 0x700001824000000480000000700000340000000020000000500000004,
    0x9520000001c0000001900001562000000180000001b0000000800037840, 0x13640000001a00000002000019240000183500000039000000250000001d,
    0x87290000001d0000001b0000001c00000007000000050000093000000008, 0x1a0000001b000000080000000700000620000000050000963000000962,
    0x1a27000018520000096200000027000000240000001d0000001c00000018, 0x7840])]

private theorem checked28 : checkBlock block28 = true := by decide +kernel

private def block29 : List (Face × List ℕ) := [
  (quad 0 7 1 3, [
    0x5000000230000000f0000067300000831000000490000047000000025, 0x5f0000003300000011000086930000467000004a570001482500000039,
    0x19000a29250000003100638419000000130000001b0000001900000005, 0x846920000000080000000e0086129300000013000000230000001b00a29125,
    0x27000008310000004900000a5100004a57000068920000002600062508, 0x13000042580000000f0000002608a712530000001f0000000300008a53,
    0x692000000008000006200000000500000032000000110000000e00000010, 0x4000000060000000500000a510000001c000000060006952000000004,
    0x86310000001f000015170000001100000008000003500000000200000560, 0xa7300001283]),
  (quad 0 7 1 4, [
    0x8520000000040000001b00000842000008410000004a000005700000002f, 0x58182000000080000002a0007128400000029000857200000000600000030,
    0x500000003000059060000536800581682000000520000000500000003, 0x6000006300001536800581682000000520000001c0000000800000006,
    0x1d000007300058178200015358000000520000001c0000000800000005, 0x30000000500000006086a714200000004000000020000005c00008394,
    0x800000004000000030000000500000006000015280000001c00000008, 0x8410000004a00005a27000007920000046000468560000013680000001a,
    0x1d000000140000001a000000040008a7240000001800008a2400000031, 0xa740005a30600075829]),
  (quad 0 7 1 5, [
    0x1692630000001f000000260000003a00000008000000250000001e00000003, 0x3748490000004a0000001a0000001d00000039000849510000003300000027,
    0x95200000000400000580000015720000002f000000040000000200016963, 0x151700008a130000178200000044000084510000000d0000001100000006,
    0x16820000003a000063700000000200000006000000050000073000000851, 0x192630000001f000416180000085100000033000000260000067000004780,
    0x1b00000006000005200000000400000002000000250000001900000023, 0x300000000e00000012000179420000001c000017420000001a06421527,
    0x4b00000005000019630000163800642127041637180684959100002964, 0x20000002f0000001b0000001900000011000014170000004900000851,
    0x690200008495000819530000003500000008008637300000000600000004, 0x1a000000080000052000000004000000020000001e0000863000146a17,
    0x8520000002f0000085100001417000000110000001b0000001900001364, 0x80000001e000000050008693000001924000000520000000800000004,
    0x1462480000003000000012000716820000003a0000001c0000000400000002, 0x63700000151703129475000000250000001900000011000193740000001b,
    0x21470000002f000000110000123500000023000000250000093000004960, 0x67000001683000008510005212700000046]),
  (quad 0 7 1 6, [
    0x400746370000000020000000800000005000006300000001e00000003, 0xa57831000000490000000e000012360000000d0000003a0000151700000029,
    0xe001792530000000f0000093100000053000000260007467000001682, 0x148500412586000031840000000800000004000000020000003000000019,
    0x3900000035009314150000000f000006810000003a0000005500000005, 0x2931495000064970000079300007293000078310000001f0000002400000027,
    0x468000000a73000078310000004900000024000014750000002500001953, 0x5200000008036487400000000600000005000003400000000200000004,
    0x7820000001a000013850000001c00000008000087300000000600001924, 0x60000000500031784000012460000002e00061572000000180000001b,
    0x6000000020000158200001935000013580000003a0000003000000008, 0x6000006200000000500008730000013840000001c0000000800000005,
    0x195200000951000000550000000f000012460000000e0000000800648720, 0x600953630000000050000093000000008000003400000000200000004,
    0x240000001d00961562000000180000001c0000001a000013750000001b, 0x6000000050000096203a4128600073839000000490000001200001236,
    0x13740000001b000000080000000500058720000000060000000200038740, 0x3748000000400000001c0168a7420000001a00168a420000001d00000019,
    0x1b000000250000001c0000000800000006000006200000000500001925, 0x8740000617820008192400000052])]

private theorem checked29 : checkBlock block29 = true := by decide +kernel

private def block30 : List (Face × List ℕ) := [
  (quad 0 7 1 8, [
    0x6300000618300061783000000530000001e000000550000000500000003, 0x1b0000000800000004000000020000002f00001475000000250000001e,
    0x689300016351700008a130000848101728a53000000270000000d00000011, 0x200000018000000100000001a00000054000007300000000600000004,
    0x80000000500000006000000020001792400005802000158520000001b, 0x800064720000000060000062000000005000007300000193500000053,
    0x5400000008000000020000000600000005000000040000195200000055, 0x2600000008000000050000572000000006000000020000536000001946,
    0xe0000000800000006000006200000000500012458000019250000003a, 0x985100001964000015260000004000001417000000110000000f00001248,
    0x740]),
  (quad 0 7 2 4, [
    0x648572000000006000006200000000500000003000000020000030400000004, 0x80000000600000a62000017280000003e000013640000001a00000008,
    0x6179200013964000000300000002f0000001b0000001a0000001d0000001c, 0x13640000001a000000060009363000000005000000080008573000001385,
    0x842000013640000002a000001270000093000001627000008420000001b, 0x13580000001900000008000000060000045000000003000000050000001b,
    0x500000006000000030000000200000570000058920000315700058692, 0x1d000013840000001c00001627000008420000001b0000000800073630,
    0x192600000052000000080000000600000620000000050000073000008a42, 0x3157000000050000001b00001384000008420000002a0000072000000006,
    0x12700005892]),
  (quad 0 7 2 5, [
    0x852000015270000001b0000647000000127000000460000030500000005, 0x12000000260000001d0000002700000011000000390000003400000025,
    0x86494000001346000000180000000608649340000000020000000800168283, 0x1270000001b0000138500000852000000340000067000008a5200004617,
    0x1c0000001a000000080000572000000006000000030000000200000004, 0x689200003147000009410000005400000030]),
  (quad 0 7 2 6, [
    0x806358730000000060000000500000003000005200000000400000002, 0x58720000000060000063000008a62000013860000003e000015270000001b,
    0x260000001d000019420000001c000015270000001b0000001900000008, 0x192500000052000000080000000500058720000000060000148500000030,
    0x400000003000074700000592000000008000000030000030600000006, 0x15978520000001b000159520000001c00000006000000050000000800000052,
    0x6200000000500003184000016380003178400000044000000260000001d, 0x1952000015280000001c0000134600000018000000080064872000000006,
    0x13a3500001784000000440000167300000023000000260000001d0000001b, 0x62000000005000019240000005200000930000000080000000400197852,
    0x63000000005000000040000000300000127000087400000030600000006, 0x16270000001b000015820000172400000018000000080006873000000006,
    0x63000008740000016820000134800000052000000080000000600000005, 0x1358000015820000005200000008000000060000000500000004])]

private theorem checked30 : checkBlock block30 = true := by decide +kernel

private def block31 : List (Face × List ℕ) := [
  (quad 0 7 2 8, [
    0x300000308000000080000572000000006000005200000000400000002, 0x260000001d0000001b000013640000001a000019250000001900000005,
    0x800000006000000050000000300017a73000736390000002700000024, 0x3148500000030000000260000001d0000001a00000019000015270000001b,
    0x17420000001a000013580000001900000008000000050000000600000630, 0x73000031486000019350000003a000000260000001d001798420000001b,
    0x1b00000008007536300000000500000730000000060000000400000003, 0x3080000000800000620000000050000001a000017240000001800001627,
    0x623800000026000006810000003a00000055000006200000000500008940, 0x1a00001348000000180000000606489520000000040064892000000008,
    0x17985209413a15000038940000002f0000000f0000001d0000001b00001526, 0x156200000018000000080000000600000630000000050000000400000003,
    0x800063730000000060000000500003740000016270000001b00001924, 0x50000000400000630000000190000134600000018000015270000001b,
    0x1270000374000000006]),
  (quad 0 7 3 5, [
    0x637000000002000000060000000500000730000004050000001e00000003, 0xd0000000e064135180000001200000030000000260000003a00000004,
    0x2500000026000006700000478000001682000019630196826300000010, 0x52000000004000000020000003b00000039000000270000001f00000853,
    0x500000137000019630000163800019263006a412706a415270000001b, 0x1783000000440000003a0000001c0000000400000002000000080000001e,
    0x6700000040500000930000049600000637000071682]),
  (quad 0 7 3 6, [
    0x6810000003a000000550000000500000406000006300000001e00000003, 0x600000004004635800001694200000054000000060000000400000002,
    0x1784000627280016957200091724000000180000001c000000440000001a, 0x13840000001c000000060000052000000004000000020000195300046380,
    0xf000000260000001d0000001b000017420000001a0000068200000019, 0x4400001953000000260000003000000006000000040003148600019253,
    0x8000000320000001e0000013700004680000015820001494600041368, 0x61782000000440000003a0000001c00000006006495200000000400064920,
    0x930000004060000495000001683]),
  (quad 0 7 3 8, [
    0x1f000006810000003a0000005500000005000006300000001e00000003, 0x209314a150000000f00a617130000000d000004910000002700931415,
    0x800000004000013640000001a00000019000000080000052000000004, 0x408000139360000004400000030000009520000001c0000192400000052,
    0x1a0000001c00000008004753500000000200000006000000040000001e, 0x317284000000540000002e0000001d00000019000015720000001800000782,
    0x1b000517820000001a0000001c00000008000000060000000200031784, 0x314960000005e000000110000000f000000270000001d0000067200000019,
    0x1c000173740000001b000000180000001a000000080006472000000006, 0x13700000408000007300035149600000031000000270000001d])]

private theorem checked31 : checkBlock block31 = true := by decide +kernel

private def block32 : List (Face × List ℕ) := [
  (quad 0 7 4 2, [
    0x500000003000000020000000600000740000005020000002800000004, 0x1d0000001b0000082400000018000007820000001a000013850000001c,
    0x1100008a4100000029000514170000001101938264000000100000000e, 0x180000000500000003000003700005748000138285000000120000000f,
    0x280000014700005780039574700000001a000000190000158200000824, 0x1800003670000059600000000800000005000000020000005400000502,
    0x1c00000672000000190000001b000917140000000e0000082400001562, 0x500381485000000550000063000000005000000030000002e0000001d,
    0x940000017840000037000003a570000167300000039]),
  (quad 0 7 4 6, [
    0x600001924000000520000000200000506000003400000002800000004, 0x1d0000001c00000018000013750000001b000000050000747000000003,
    0x1800000005000000030000000600000962008319640000003100000030, 0x30000000260000001d0000001c0000001a000000190000192400001572,
    0x5400000028000001470000538000538780053874800000096200163748, 0x190000001c000000060059462000000005000059200000000800000003,
    0x1384000087300000001c0000000800000005000000060000001b00000682, 0x94000000506]),
  (quad 0 7 4 8, [
    0x180000001b0000001c0000005200000002000003400000002800000004, 0x26000006710000000f0000001100000010000000310000001d00961562,
    0x172400000018000000080000045000000003000000050000536000000962, 0x5720000000060000002800000508000009620000001c0000001a00001572,
    0x5000013640000001a0000001900000008005746200000000500000003, 0x260000001d0000001c000013640000001a000000190000001b00000008,
    0x19250000096200093a16071398140000002f000000100000093100000012, 0x1470000050800000740]),
  (quad 0 7 5 2, [
    0x37000000002000000060000000300000450000006020000003200000005, 0x173740000001b000000180000001a00001682000008250000001900000004,
    0x82500000019000013640000001a00000006000000040000000200064780, 0x1c0000005200000006000000040648358000061728000169420000001c,
    0x82500000602000000190000015700006480006483800001696200061528, 0x80000000600000003000000040000001a0000001c000003700000001b,
    0x782000837400008192400000018])]

private theorem checked32 : checkBlock block32 = true := by decide +kernel

private def block33 : List (Face × List ℕ) := [
  (quad 0 7 5 3, [
    0x600000004000000020000035000000032000000050000060300000003, 0x192500001672000000190000000600000004000635800000192500000052,
    0x51416000000100000000e0000001d00009562000000180000001c0000001a, 0x12001352570000000f000000110000001000007a410391727400000029,
    0x400006920000000080000003200000157000063800000096206153718, 0x6000000050000047000000950000013850000001c0000000600069520,
    0x1c000000300000003a0000000800000350000000020000056000000004, 0x1105139416000000100000000e00000044000614180000001200000942,
    0x192500000011000000100000047100002a3700000025000000130000000d, 0x15700001683]),
  (quad 0 7 5 8, [
    0x800746340000000020000000600000004000003500000003200000005, 0x7400000078200016a720000001d0000001a0000001c0000167200000019,
    0x1a0000001c00000019000013740000001b000000080000000600000002, 0x5200000008000637300000000600193a3600000025000000240000001d,
    0x320000060800001953000139460000004400000026000009420000001c, 0x180000001a000000080064752000000004000647200000000600000003,
    0x1c0000001a0000001b000000080000000600000004000173740000001b, 0x7400006178200016348000000520000001c000000080000000600071628,
    0x1570000060800000450]),
  (quad 0 7 9 2, [
    0x340000045000000032000000050000057200000048000003700000001b, 0x320000648000000026000000100000000f0000003100a6850200000028,
    0x69300004696000081924000000520000000400000002000000080000001e, 0x3000000006000007400000002800000004000000480000082900000950,
    0x300000002000000050000000f00057480000000260001926400000010, 0x800000005000000020000002800005780000019640000149700000027,
    0x310000002e0000001d000869420000001c000000190000367000005960, 0x82900000672000009400000178400003a74]),
  (quad 0 7 9 3, [
    0x1300000027000000030000001100000831000000490000047000000025, 0x60000000500001a63000007910000000f0000000e01a6826300000010,
    0x42570000000f0000004900000839000046170000001b0000056000000004, 0x3300000027000086130000467000014825000000390000000500000023,
    0x100861a7130000000d0000467000000005000000030000005f00008613, 0x310000000e000000130000000d000000050000a70300496a7100000013,
    0x8390000067300000a51001642970006a58100002a7400026349])]

private theorem checked33 : checkBlock block33 = true := by decide +kernel

private def block34 : List (Face × List ℕ) := [
  (quad 0 7 9 4, [
    0x290000001a0000003100000004000008410000004a000005700000002f, 0x5747000000003000000020000000800059306000000060000003001a38264,
    0x600008592000857920000005c00000018000000480000000200001a64, 0x800000005000014750000002500074620000000050000000300000720,
    0x3100008520000000040000001b0000004a000008490000192500000052, 0x3748000000300000001a00581682000000190000001401a283640000002a,
    0x1c0000000800000006000000050000000300001a640005818200085720, 0x1c00000008000000050000000600000630000153680058168200000052,
    0xa2830400000014000000310000001d00000730005817820001535800000052, 0x849000008420a283904000000040095860200000002000003800000001c]),
  (quad 0 7 9 5, [
    0x1a3500071683000000270000002300000026000000250000001e00000003, 0x1b00000019000000040000637000000002000000060000000500000730,
    0x381794000000300000002e0000001d0000001a001685820008172400000018, 0x41618000000330000002500000026000006700000478000001a2500001682,
    0x25357000000190000004b0000002f0000001b000000050000196300001638, 0x1a250006970204863580000000300000000800000002000069020000001c,
    0x230000000f00000026000000270000001e000086300000057200000859, 0x80000001c000063700000001b00000005000869300000149700091a35,
    0x110000002300000025000153970000001d000000040000000200000930, 0x1a3500001683000046170000426900000024000000100000001300000027,
    0x670]),
  (quad 0 7 9 6, [
    0xd0000a81300000025000000490000005d000006300000001e00000003, 0x3a000000550000000500001a360008426900000011000000100a861713,
    0x4900000024000000250000195302931475000000250000003900000681, 0x1a0000001d0000001b0000000400004680000014750000783900000831,
    0x6000000020000836900000962000017240000003e0000873000000006, 0x6000006200000000500008730000013840000001c0000000800000005,
    0x1c000008420000001b0001a346000000180000001a0000000800648720, 0x34000000002000000040000149700000027000000260000001d00861942,
    0x600000005000013750000001b00953630000000050000093000000008, 0x5000013740000001b0000000500058720000000060000000200038740,
    0x1a26000617820000001b0000001a0000001c000000080000000600000620, 0x8740]),
  (quad 0 8 1 3, [
    0x1f00000025000000030000068300000931000000530000048000000026, 0x4680000149250000003a000000050000000f000000330000002700961263,
    0x700000350000000020000056000000004000000060000000500000691, 0x1200097a31000012730000001f00009731000000100000151800000012,
    0x530016471800000560000948500000000700000004000000060000001c, 0x700000350000000020000000400000006000000050000000300000931,
    0x61517000849510000005500000011009712530000000f0000000e00000010, 0x52000000040000000600000010009712530000000f0000478000047580,
    0x17461800000012000000060000001000000024000000050000478000014926, 0x783])]

private theorem checked34 : checkBlock block34 = true := by decide +kernel

private def block35 : List (Face × List ℕ) := [
  (quad 0 8 1 4, [
    0x700000006000000040000094200000941000000540000058000000030, 0x2f0000001b009312640000001000000003000000020000067000000005,
    0x5000000020000003c00009364000003600000001a0000000600695370, 0x615270000001b000000190000000700000005000013850000001c00073630,
    0x94100000054000004600000572800000026000000050000001c0000003c, 0x4000397940000002e0000972400000018000000040000000200000052,
    0x120000000700000450000000030000000500000006000000100000001a, 0x5368000057800000000f000004610000000d039712740000001100000018,
    0x784]),
  (quad 0 8 1 5, [
    0x7300000001e00000003000009520000095100000055000006800000003a, 0x50009485100000033000000270000000d000094510000002300000053,
    0x14a26000017420000001a0000000600000520000000040000000202a49305, 0x6000000040000000200000830000000070000000500096a1300642128,
    0x5500006380000169620009182400169562000000180000001c0000001b, 0x1000000012000697030000000300006480000000260000000500000951,
    0x1275000000330000001b0000001900007a31016972730000001f0000000d, 0x95300006407000000040000000300008502000000020000000700000035]),
  (quad 0 8 1 6, [
    0x2500061783000012360000002400000026000006300000001e00000003, 0x3100000027000000130079484100000011000000120000000e0000000f,
    0x463700000000200000006000000050000794100002a64000028950000004f, 0x20000003000001485000000260000467000000780000016820000003a,
    0x34000000002000000040003178400000783000000440000000600000004, 0x1a000013850000001c0000000600853630000000050000083000000007,
    0x1200001236000000240000001d0000001b000018240000001800000782, 0x60000000200039740000000060000000500001618000095610000002e,
    0xd0000001200000026000013840000001c000000070000000500059720, 0x62000000005000015180002969300001457000000230000946100009613,
    0x1c000000120000003a0000151800000029000000260000000700000006, 0x4000097300000003f000097400a3918140000002f0009182400000018,
    0x60000000200031784000012460000002e0000001a0000003000000006, 0x16830000003a000017420000001a000013740000001b0000000700000005,
    0x16830000003a0000062000000005]),
  (quad 0 8 1 7, [
    0x2000069020000001c00031485000000260000003a0000000500000003, 0x1485000000260000001e0000063000000783000000440000000400069502,
    0x2600364740000000060000000500000340000000020000000400069830, 0x7820000001a000013850000001c00000007000007300000000600001486,
    0x600000002000015820000003000000006000000050000005300000010, 0x3a00000019000013840000001c000012570000000f0000000700000005,
    0x700064720000000060000062000000005000007300000068200183935, 0x4985000000007000000060000000500000004000716830000003a00000026,
    0x713840000001c000000300000000700000005000057200000000600000002, 0x16830000003a0000062000000005])]

private theorem checked35 : checkBlock block35 = true := by decide +kernel

private def block36 : List (Face × List ℕ) := [
  (quad 0 8 2 4, [
    0x10000005810000003000000054000013640000001a0000030400000004, 0x3d0000003a000000260000046100000024000573800000001c00000006,
    0x29713740000001b0000000e0000000d00000007095736300000000500000002, 0x791300001357000000190000000700000005000074910079181307469591,
    0x600000620000000050000003c00000002000009420000526800005780, 0x1d0000001c0000001a00001852000015270000001b0000000700064720,
    0x1628000009420000001c0000000600005962000014860000002600000025, 0x3000000006000007200000003e00000942000013740000002a00000730,
    0x50000000300000031000000290000002400009264000000100000002e, 0x597169200001825000000190000000700000005000014850000002600074620,
    0x5800000012800003906]),
  (quad 0 8 2 5, [
    0x62380000648000000026000006810000003a000000550000030500000005, 0x5720000000060000000200000004000001280000001c0006970300000003,
    0x1375000000340000095200003148009518520000001b0000001a00000007, 0x13640000001a000000060000000300000004000000480000000200000952,
    0x480000000700000006000000040000000300683580000018420000001b, 0x680000001280000374000001824]),
  (quad 0 8 2 6, [
    0x64180000005300000026000746800000003a000000030000030600000006, 0x962000015280000001c0000000500000520000000040000000200061783,
    0x74800000012800000962000016280000001c000000040000062000000005, 0x1280000001c0000002e00000962000013460000003e0000758000000030,
    0x78000013a4600005718000031580000003a00000012]),
  (quad 0 8 2 7, [
    0x700000019000013640000001a00000014000005200000000400000002, 0x5720000036070000848000001728001689420000001c0000000600000003,
    0x1a00001357000000190000000700000005000000060000003c00000307, 0x36474000000006000000050000001a00000004000000030000073000001742,
    0x1486000139350000003a000000260000001d0000001c0000001800000007, 0x1589520000001c000017240000001800000007000007300000000600001824,
    0x3070000000700000620000000050000005300000010000000300000001d, 0x606498520000000040064982000000007000006200000000500009840,
    0x630000000050000000400000003000015260000001a0000134700000018, 0x89520000001c000000190000182400001562000000180000000700000006,
    0x637300000000600000005000037400000148500000030000000260000001d, 0x2e0000001d000000180097167200000019000015280000001c00000007,
    0x3740000000060000000500000004000006300000178400003a7400000031, 0x128])]

private theorem checked36 : checkBlock block36 = true := by decide +kernel

private def block37 : List (Face × List ℕ) := [
  (quad 0 8 3 5, [
    0x6810000003a000000550000000500000730000004050000001e00000003, 0x600000004000635800001694200000054000000060000000400000002,
    0x1784000627280016957200091724000000180000001c000000440000001a, 0x13840000001c000000060000052000000004000000020000095300006380,
    0xf000000260000001d0000001b000017420000001a0000068200000019, 0x4400000953000000260000003000000006000000040003148600009253,
    0x200000830000000070000000500000680000015820001494600041368, 0x180000001d0000001000000024000000260000001b0000000600000004,
    0x68000000405000063800000095300000a72000413960000a5720000001c, 0x138]),
  (quad 0 8 3 6, [
    0x4637000000002000000060000000500000406000006300000001e00000003, 0xd0000000e064135180000001200000030000000260000003a00000004,
    0x2500000026000046700000078000001682000009630961826300000010, 0x52000000004000000020000003b00000039000000270000001f00001853,
    0x260000001e000009630000163800009263006a412706a415270000001b, 0x3a0000003200000027000092630000001f0000000f0000167300000023,
    0x13800000830000004060000096300004850]),
  (quad 0 8 3 7, [
    0x400046360000000020000000700000005000006300000001e00000003, 0x4153a1600000045000000240000001d0000001a00000018000000190000001b,
    0x1f00041618000000120000001000000024000000260000168200153a36, 0x6497591004a25070000003900000007000000110000000e0000001300000027,
    0x60000034000000002000000040000001e000004070000163800009273, 0x1d00061572000000180000001c0000001b0000001a0000000700364740,
    0x1724000000180000001b0000000700000006003914960000002700000026, 0x13840000001c000000070000000600000002000015820000001a00000019,
    0x647200000000600000682000415680001492600000044000000260000003a, 0x73000241385000000550000000d00000010000000260000003a00000007,
    0x13800000407]),
  (quad 0 8 4 2, [
    0x600000924000000520000000200000740000005020000002800000004, 0x1d0000001c00000018000013750000001b000000050005747000000003,
    0x1800000005000000030000000600000962001839640000003100000030, 0x30000000260000001d0000001c0000001a000000190000092400001572,
    0x3000000502000000280000038000385780038574800000096200163748, 0x70000001b000015620000001800003680000000070000000500000002,
    0x84000000924000003800375848000000672000000190000000500000003, 0x148])]

private theorem checked37 : checkBlock block37 = true := by decide +kernel

private def block38 : List (Face × List ℕ) := [
  (quad 0 8 4 6, [
    0x1c00000005000000030000000200000340000000280000000600000004, 0xe0000001d0000001b0000182400000018000007820000001a00001385,
    0xf0000001100008a410000002900051417000000110931826400000010, 0x182400000018000000050000000300005370000074800013828500000012,
    0x30000000280000078000000506053974700000001a0000001900001582, 0x1b0000001c000000060058462000000005000058200000000700000003,
    0x9264000000100000000f00000012000017420000001a0000001900001374, 0x17420000001a000013740000001b00000007000000050000000605163718,
    0x14800000840000005060000096400009730000016830000003a]),
  (quad 0 8 4 7, [
    0x7536300000000500000002000053600000003c000003400000002800000004, 0x1d0000001b00000018000007820000001a000013850000001c00000007,
    0x1b0000158200001724000000180000000700000005000000310000002e, 0x1a00000007006357300000000600000005000000030000002800000507,
    0x25000000240000001d0000001c00051672000000190000001b00001364, 0x1a000000190000000700005720000000060000063000153a3700001853,
    0x50000572000000006000009620000001c000018420000001b00001364, 0x1b000018250000001900000782000013640000001a0000001c00000007,
    0x1480000050700000740000017830001728300000053000000240000001d]),
  (quad 0 8 5 2, [
    0x600000004000000020000000300000450000006020000003200000005, 0x92500001672000000190000000600000004000035800000092500000052,
    0x51416000000100000000e0000001d00009562000000180000001c0000001a, 0x12001352570000000f000000110000001000007a410391727400000029,
    0x3a00000004000000020000000600006470000003800000096206153718, 0x100000000e000000440006141800000012000009420000001c00000030,
    0x100000047100002a3700000025000000130000000d0000001105139416, 0x1b00000925000006020000001900649370000016830000092500000011,
    0x15800000850000084500000003200000007]),
  (quad 0 8 5 3, [
    0x400000006000000050000048100000026000000530000060300000003, 0x97161300000023000047800004758000014946000000540000035000000002,
    0x9350000015809716a130004929500094851000000330000000f0000000d, 0x13640000001a000000060000000400000002000003500000003200000005,
    0x6000000040486358000061728000169420000001c0000182500000019, 0x480000001580048638000016962000615280000001c00000052])]

private theorem checked38 : checkBlock block38 = true := by decide +kernel

private def block39 : List (Face × List ℕ) := [
  (quad 0 8 5 7, [
    0x700635730000000060000000200000004000003500000003200000005, 0x70000000600061728000169420000001c00000019000013640000001a,
    0x6098463400000000200000007000007400000001b0000168200000019, 0x300000032000006070000984000016962000615280000001c00000052,
    0x180000001c0000001b0000001a00000007003647400000000600000004, 0x700064720000000060039149600000027000000260000001d00061572,
    0x700061892006185920000001c000000180000001b0000185200000034, 0x61418000000120000003a0000001c00000006064985200000000400649820,
    0x1580000060700000450000016830000058200000030]),
  (quad 0 8 6 2, [
    0x300000002000000070000000500000460000007020000003c00000006, 0x3800000092600000a7200071824000000480000001a000013750000001b,
    0x9420000001c000000070000000300009350000000020000005200000850, 0x1a0000092600000a610000003d00000010000009310000001200000026,
    0x52000475700000000400000007000000020000003c0000092600000702, 0x260000001d0000001c0000001900000018000000070000000500000004,
    0x16800000560000003800000095200000044]),
  (quad 0 8 6 3, [
    0xf0000000d009617130000002400000481000000260000005300000003, 0x340004930500000005000046800000003a000000330000002700004258,
    0x7000015260000001a0000000400000360000000020000000700000006, 0x93609617a1300000a510000016800468380000013460000003e00000002,
    0x700000350000000020000056000000004000000060000000500000703, 0x310000002e0000001d0000001900091724000000180000001b0000001c,
    0x6948520000000040069482000000007000000320000016800013a4600003597, 0x96130000000d000000440000001200000026000000300000001c00000006,
    0x58200000851000000110000000f00947a41000000290009474100000010, 0x4800009485000001385]),
  (quad 0 8 6 4, [
    0x1b00000003000000020000067000000005000000070000000600000004, 0x3c00000006000007040000016800695370000183850000001c00000019,
    0x582000000180000001c0000000700073630000000050000000200000360, 0x53716180000002e0000001000000012000000300000001d0000001b0000001a,
    0x1b0000001900000018000017820000001a000000070000000500001385, 0x1b00000019000000070007462000000005000000030000003c00061527,
    0x1b0000001c000000070000000500186a620000001d0000001c00001527, 0x580000001680000046000000a720000182500000048])]

private theorem checked39 : checkBlock block39 = true := by decide +kernel

private def block40 : List (Face × List ℕ) := [
  (quad 1 3 5 7, [
    0x3500000001900000005000009510000061700000033000002530000000f, 0x6282900000572000000480000083100000011000063700000001b00000032,
    0x7000000110000001f00000026000000250000083100000049002a3185, 0x48500694859100000044000483500000000200000006000000040000000e,
    0x85731000000100000000e0000003300000831000000110000089300694891, 0x2400000026000000130000001000000475000000250000002400000013,
    0x61700000a5100002a360027915300004708000000080000000600000005]),
  (quad 1 3 5 8, [
    0x32000000050000003b000006180000085100000033000002530000000f, 0x931000000120000000e00000007000064170000001100000035002a3175,
    0x30000001f000000270000647000000025000000320000689100068591, 0x40000036000000002000000080000000600000034000000240628a703,
    0xa730000093100004708000000300000000800004708000015260000001a, 0x26000000130000001200000010000000470000003300002a7500004185,
    0x800000005000000040000002700000025002791530000001e00000024, 0x48500002a36000007400000734000000028000000060000470800084950,
    0x6a7100000485000000260000002500000013000009310000001200004961, 0xa5100000618]),
  (quad 1 3 5 9, [
    0xa412500000019000000050000005f0000085100000033000002530000000f, 0xa7300000053000000100000001300000027000064700000002500000032,
    0x35000097030000000300006920000000080000001c0000002600000019, 0x270000001300000012000000100000000e000000330000061900000495,
    0x49500000027000000130008694100000012000000100000074100000495, 0x27a815302514a570000005f0000000700000005000029360000002400000025,
    0x1e00000024000000250000049500000027000000130000001200000893, 0x9510058696100000893000a8163004726790000004f0000003100000026,
    0x619]),
  (quad 1 3 6 4, [
    0x3600000001a0000000600000961000007140000003d0000026300000010, 0x274580000003a0000001c00007418000000120000003f000000300000002e,
    0x2600004146000031840000005400000030000000040000000e00000942, 0x17296730000002300729603000000030000001200005831000000110000000f,
    0x263700072803000000250000001105a796310000000f005a793100000012, 0x8634000000002000008400000000700004146000000040000000500000026,
    0x5831000000110000000e000007140000003d00002794000413460000002e, 0xf0002848500000026000000230000002500000013000586310000000f,
    0x1300000011000827390000002700000025000000260000001300000011, 0xa610000085100072893000274590000005d00000027])]

private theorem checked40 : checkBlock block40 = true := by decide +kernel

private def block41 : List (Face × List ℕ) := [
  (quad 1 3 6 8, [
    0x9420000001c000000300000002600000931000000120000026300000010, 0x3d000007180000048600049560000941260000003c0000000800000006,
    0x827390000002700000025000000260000001300000011000000120000000f, 0x274590000005d000000270000001300000012000000110000495100000486,
    0x2500000023000000260000001300000931000000120008495100072893, 0xa6100000718000008510000048600029475]),
  (quad 1 3 6 9, [
    0xf00000a31000000130000000e000005610000003d0000026300000010, 0xf0000003d00000719000075810000049600000027000000110000a631,
    0x1200000011000004960000002700000013000000110000794100000012, 0x310000001d0000003b000006930000005d000000270000001300007941,
    0x40000000500006930028a61630000001e0004a3050000000500000003, 0x27000000130000001200000496000048590006482905a4260700000007,
    0x400000023007296030000000300072903000000260000003f00000496, 0x2614a470000002f00000002000000070000000502a491750000000700000005,
    0x7190000096100000851008579510000296300486360]),
  (quad 1 3 7 4, [
    0x3700000001b000000070000067100000814000000470000027300000011, 0x100000000e000000120000000f000086910000003b000000390000002f,
    0x500864591000294960000002700000024001826830000002300000026, 0x23000000190000001b00002a5700062a27000068020000001b00000039,
    0x33000008140000004700008691000000310000001000000a5300000027, 0x627380000002600000023000000240000001300005731000000100000000e,
    0x3100000027000000230000001e00000024000000260000001300000010, 0x4708000928040000002f00000008000a41250000001900000a420000001d,
    0xa7100008a5100002a3600279173]),
  (quad 1 3 7 5, [
    0xe0000693100000012000002730000001100000815000006310000000f, 0x3100000013000000120000001000000047000697310000001000000571,
    0x5000000030000004500000a420000001d00000a53000000270000003b, 0x2597000a31640000000600000004064a25070042a506000000280a827153,
    0x7263800000026000000240000002300000013000069310000001200046961, 0x39000000490000057100000047000002730000001100000a7100000457,
    0x45000000270000001d000000310000002f000641270000001b00004157, 0x19260000001a00000008000000020000000604a283050000000500000003,
    0x4570000289500008a52000000060000000500000360])]

private theorem checked41 : checkBlock block41 = true := by decide +kernel

private def block42 : List (Face × List ℕ) := [
  (quad 1 3 7 9, [
    0x2f0000001b000000050000004900000571000000470000027300000011, 0x2600000019000000030000000400038450000000030000000600000031,
    0xe000182630000001000000a31000074180000001f0000001000001485, 0x6952000000004000069200000000800000019000000230000001300000012,
    0xf00000047000008190000049700857951000013850000001c00000006, 0x13000869410000001200000010000004970000002700864a4100000013,
    0x1300000012000004970000293600000930000000530000002600000027, 0x497000006930025a457000000390000001b000000310000003b00000027,
    0x8190000067100586961]),
  (quad 1 3 8 4, [
    0xf0000000e000000110000068100000914000000510000028300000012, 0xa63000a29350000002500000023000000270000005d0000001304579671,
    0x460000000240000003f00000027000000130000000f0000457100002a37, 0xe002a4186001627280000001c00000005000000080007a60300000003,
    0xf0002947500000025000000230000002400000013005796310000000f, 0xe00000914000000510007283900000027000000240000002500000013,
    0x6300000001e000000230000002700000013097458510000001100000010, 0x110002845900004805000463800000001c000000050000002500000024,
    0x815300462507000000070000000500000023000000250000001300005831, 0x64825290000001d0000004f0000003b00000027000000130000001100000010,
    0x78100000693000025790000a673000027830000002400000023]),
  (quad 1 3 8 5, [
    0xe0000001300000283000000120000683100000011000006310000000f, 0x48290500006173000000070000000500000025000000240000002300000010,
    0x53000000120468a5610000000e000000130000001f0046859100000458, 0x4580000415801927a530000005f00000023000927030000002400000005,
    0x4700000023000000110000091500068a310000028300468a6100002783, 0x726390000002700000024000000120846a7410000001000846a4100000013,
    0x1300000010000005710000000e00000283000000120000045800046a71, 0x740000000060000000400000005000008300000001e0000002500000027,
    0x26479000041580000035000002a470000002f00000002]),
  (quad 1 3 8 6, [
    0x11007596310000000f0000005100000283000000120000073100000010, 0x1100000468000294750000002500000023000000240000001307596831,
    0x2300000027005826290000001d00002a370000004f0000003100000013, 0x7300000003f00000024000009160000068100002679000a293500000025,
    0x473800000001c0000000800000283000000120000002e0000001a00000006, 0x400007942000073040000002a000000310000002e0000001a014a2926,
    0x468004a29060000001c00075930000000080073a804])]

private theorem checked42 : checkBlock block42 = true := by decide +kernel

private def block43 : List (Face × List ℕ) := [
  (quad 1 3 9 4, [
    0x2930000001300057931000000120000573100000010000000600000000e, 0x13000000110000001200000051000026790000005f005796310000000f,
    0x29300000013000058310000001100002a640000095100002a570000005f, 0x250000001a0000001b0000003100000010004586810000000f00000012,
    0x250000001300000012000000100000000f00002a740002a37400000045, 0x100000096100002693000029350002a486000000260000002400000023,
    0x279300002936000000260000002500000024000000130000095100000012, 0x230000002400000026000000130000000f000000110000001200000010,
    0x240000003f0000003d00045961000027930a2791530000005f00000005, 0x13000000110000000f0007960300000003000079030000002600000460,
    0x85100042607000485600000830400000004000000070000002f00000023, 0xa1400000a61]),
  (quad 1 3 9 5, [
    0x8603000000230002a3750000004b000000490000003b000006310000000f, 0x1200002a75000004590000683100086903001869630000002600000003,
    0x5d0000001100002793000004590000005d000000110000001000006931, 0x2893000000260000002500000023000697310000001f0000289300000459,
    0xa150000029300000459]),
  (quad 1 3 9 6, [
    0x60002a3460000002e0000002400000012000000450000073100000010, 0x29300000013000007300073963000000005000000040000001c00000008,
    0x3f0000002400002a460000046900000891008475910000003100000011, 0x1f000971530000001e0000001200007931000071830000005300000730,
    0x2a41570000005f0000000500000013064795710000000e0000001100000025, 0xa16000004690007461800000293]),
  (quad 1 3 9 7, [
    0x7000000250000002f0000004f00000293000000130000083100000011, 0x3200008603000000230000035000000019000000050000000f0052a307,
    0x600000003063584800000148600000026000000060000000300000002, 0x3300002a47000004790002a347000006910000638000168a6200000060,
    0xf00000479000027930000005d00000010008596310000000f0000000e, 0x293500004607000028940000002f00000007000000230000002500000010,
    0x815300000035000008300000004900000025000006810000047900002693, 0x500000032000000240000001f0000001e000849150000000f00008631,
    0x701462a47000018240000002f00000007000000040000003400000620, 0xa17000004790006818300086a3100074840001642480000000e00000008])]

private theorem checked43 : checkBlock block43 = true := by decide +kernel

private def block44 : List (Face × List ℕ) := [
  (quad 1 4 2 5, [
    0x1000007184000000080005930600000006000000300000001a00000004, 0x700000005000000030000001b0000962000000005000000030000001c,
    0x5500000630000019530000005500000008063857300000000600063830, 0x800000007000000060000000500001485000065820000630800000052,
    0x738400000000700000006000007400000385000001458000319150000003a, 0x2f00000a620000001d0000074000017a720000001d0000001c00000008,
    0x30000001c0000001d00000007000000050000001b0008374900000031, 0x70000001d0000001c0000084000186582000000300000000600000450,
    0x280000001d00000031000000480000084000003a570000381500000039, 0xa72000315970005838000000794018a65620000002e0000000200008340,
    0x200000008000000030000000500000032000039150000003a0000001c, 0x17328400000054000000180000001a039418150000000f0000000600009340,
    0x970200009340000000020000005200000670000064700000094000196572, 0x7820000005500000005]),
  (quad 1 4 2 6, [
    0x1d000000310000000600007a410000005e000000450000002400000004, 0x59620000003e0000003000000a7400231596000058290000001c0000001b,
    0x59620000003e000000300000004400000010000007400004158600002396, 0x12000051280000001c0000003000000054000007410000158600042396,
    0x7000000050000001b000079410000196400005962000351580000003a, 0x1900000008000000060000045000000003000086020000834000000002,
    0x273800000026000000100000001d00000012000005620000001800018682, 0x300000001800007582000000300000001c000008400000328400003a16,
    0x4500000000300000006000000050000582000005162000000140000001c, 0x200000562000031580001327400000471000000250000001100000007,
    0x328400031597000000310000001d0000001200000007000000050000001c, 0x300000006000000070000001400000019000059620000390500000840,
    0x5916200003175000008400005846000001946000032840000005400000008, 0x4500000000300000005000096020000934000000002000000520000001c,
    0x2e0000001d000005620000001800019672000000190000000700000006, 0x3c0000068200007941000032740000002903a514160000001000001784,
    0x178400003916000000440000073000000006]),
  (quad 1 4 2 7, [
    0x5e000006920000005c0000001d00000841000008400000004a0000002f, 0x32a8164000000060000002e000000100008523900000027000058910000004f,
    0x83740000000280000001c000000020000834000000018000000480000005c, 0x4a00000572000007920008590200035158005837800000000600000005,
    0x593060000000600000030018a3264000000290000001a0000003100000004, 0x18000000480000000200018a6400057470000000030000000200000008,
    0x746200000000500000003000007200000000600008592000857920000005c, 0xa7400000841000019250000005200000008000000050000147500000025]),
  (quad 1 4 2 8, [
    0x3c000003600000001a0000000600000941000009400000005400000030, 0x193750000001b073596300000000500735930000000080000000200000052,
    0x800000026000057080047385000001347000000180000000700000005, 0x97040000000400000054000005820000916400005708000006830000003a,
    0x1a00000018000000070007363000000005000000060000003c00000002, 0x720000000060000516800000730037516180000002e0000001000000012,
    0x784000009410000516800135936000000440000002e00000010])]

private theorem checked44 : checkBlock block44 = true := by decide +kernel

private def block45 : List (Face × List ℕ) := [
  (quad 1 4 2 9, [
    0x1a00000030000000040000079400000a410000005e0000059200000031, 0x517920000002e0000001a0000001800000006000a59620005a3060000003e,
    0x400000a410000005e00000048000000050000000f0000002600000010, 0x834000000018000000070000263700000025000004710000004700000011,
    0x5a42607000032840000a741000000290000361900000013000000190000001a, 0x280000002f003857190000003b000000130005a307000000070000001b,
    0x78200075920000058920000001b000000140000001a0000003e00000029, 0x89400000940]),
  (quad 1 4 6 3, [
    0x5e000000040000000600000961000007130000003d0000026400000010, 0xf0000000500000026000000400007a50200000018000003600000001a,
    0x30000000540000003e0000001a00005136000000240000001c00000012, 0x854510000000d000000110000000f000007130000003d0002734800072904,
    0x27830002718300000893000000250000001e000000270000002400000013, 0x2791530000001e000000240000002600000013000000110000000d00000851,
    0x48410000001100002485002a41470000005e000000040279185300000025, 0x2a6400024a570000004f0000003100000a53000000270000005d00000013,
    0xa61]),
  (quad 1 4 6 8, [
    0x42960000003d000004610000002400000026000009410000001200000010, 0x130000001100000941000000120000000f0000003d0000026400000718,
    0x5d00000027000000130000094100000012000000110000249600000027, 0x1e0004a3050000000500000003000000310000001d0000003b00000693,
    0x48590006482905a4260700000007000000040000000500006930028a6163, 0x72903000000260000003f0000249600000027000000130000001200002496,
    0x502a49175000000070000000500000004000000230072960300000003, 0x85100085951000029630048636002614a470000002f0000000200000007,
    0xa6100000718]),
  (quad 1 4 6 9, [
    0x1300000027000074810000002600000024000004610000003d00000010, 0x264000007190000293600092a35000000230000000f0000000d00000a41,
    0x2700000025000000260000001300000011000000120000000f0000003d, 0x5d00000027000000130000001200000011000479510000248600082739,
    0x2300000026000000130000793100000012008479510007289300027459, 0x7190000096100000851000024860002947500000025])]

private theorem checked45 : checkBlock block45 = true := by decide +kernel

private def block46 : List (Face × List ℕ) := [
  (quad 1 4 7 3, [
    0x39000000070000000f0000067100000813000000470000027400000011, 0x2500002a570000003100000a520000001d0000001b0000835000000019,
    0x8520000000040000001b0000001200004741000000100000000d00005137, 0x869100008a13000829040000063000001672000000390000000500000023,
    0x1208a754510000000d00008a5100000013000000100000081300000047, 0x13000000120000000d0000069300002458000000250000002300000027,
    0x1200000961000028530002a48600000027000000260000002400000025, 0x248600082935000009300000005300000025000000260000001300047941,
    0xa71]),
  (quad 1 4 7 5, [
    0x390000001b000000070000002500000815000004710000004700000011, 0x142a2700008a150000849100006941000000120000000d000000050000000f,
    0x260000000d000000100000001d0000849100000027000000310000001b, 0x648a41000000130000000f000000470000027400002a370053826900002486,
    0x2600000027000000130000694100000012000000100000249700000027, 0x3b00000027000000130000001200002497000029360000093000000053,
    0x815000569610000249700000693005a2457000000390000001b00000031, 0xa71]),
  (quad 1 4 7 9, [
    0x130000004b0000001b0000000700000025000004710000004700000011, 0x1b001426270000a74100000010000084510000000d0000861900000a41,
    0x3100000a410000001300000a5300000027000086920000003b00000048, 0x82a412500000032000000050a31826400000010000000060000000400000045,
    0x86310000000f000000470000027400000819000026370004260700485950, 0x1d00000a53000000270000003b00000031000000130000001200000010,
    0x624a5070042a506000000280a82715300000005000000030000004500000a42, 0x1300086931000000120048696100000597000a31640000000600000004,
    0x819000006710000245700072638000000260000002400000023]),
  (quad 1 4 8 3, [
    0x110000000d0000000f0000068100000913000000510000028400000012, 0x35000000032000000050000002500000023000000260000001304796841,
    0x7300000001e000000250000002300000024000000130000001100002963, 0x130000000d000000110000246900264147000000520000000500000004,
    0x2000005600000000400000006000000070000001e0000002300000026, 0x54710000296300029163000041750005836000152a27000018520000001b,
    0x130975485100000011009754510000000d000000100000091300000051, 0x24970000079300092a350002967300000023000000260000002400000027,
    0x247900028485000000260000002300000024000000250000001300000011, 0x1e000000130000484100000011000096130000000d0000002600000024,
    0x7810002415700000350000000320000000500000730])]

private theorem checked46 : checkBlock block46 = true := by decide +kernel

private def block47 : List (Face × List ℕ) := [
  (quad 1 4 8 5, [
    0x2300009461000000240000002600000915000004810000005100000012, 0x1100049560000000040000000600000008000000050000000d0000000f,
    0x973100000010000000510000028400002738008291530004270800019274, 0x250000002300000024000000130975683100000011009756310000000f,
    0x1d00002a370000004f0000003100000013000000110000246800029475, 0x3f0000002400002679000a293500000025000000230000002700582629,
    0x6004a2906014a2946000017240000002e000000060000000400000730, 0x8400007189300000025000000070000001b00007502000000180000001a,
    0x1b00000007000006200000000500000002000000080000001a014a2926, 0x91500002468004a29060072412800031597000000310000185200001527,
    0x781]),
  (quad 1 4 8 6, [
    0x3a00092703000000240000005300000051000002840000001200000010, 0x70000000500000003000000040000001a006241280000001c00024158,
    0x1200000029000009160000074100000681000027830000245800000840, 0x57a71000004810000263800000026000000240000000f0000000d00000013,
    0x50000002500000024000000230000000f0057a4710000000d00000013, 0x7a410000028400057a7100002458004829050000617300000007]),
  (quad 1 4 9 3, [
    0xa130000005b00008295000000130000003b0000004f000000110000000f, 0x450000003b00008a510000029400000013000008510000289400000791,
    0x10000026970057283900002a53000000270000000d0000a51600000010, 0x27000000130975485100000011009754510000000d0000095100000012,
    0x120000001100000a1300002a730000285900002794000000450000003b, 0x2949600002a53000000270000002400000026000000130000000d00000951,
    0x25000000120000000d00000a6100000294000000130000547100002485, 0x10000081530000001b0000035000000019000000070000000500000023,
    0x130000000d000000120000001100006a71000000130000001200000011, 0x1200000961000054710000248600002a63000000270000002500000026,
    0x9530000002600002457000000230000002400000013000954610000000d, 0x52746080000000800047570000000040000000600000005000971530000001e,
    0x96100024157]),
  (quad 1 4 9 5, [
    0x13000564710000000d000007810000001000000012000000110000000f, 0x2683000827390000002700000025000007300000001e0000002300000024,
    0x2497000000270000000d0000001200000294000000130000246800002a35, 0x5684810000000d0000001200000294000000130000001100000a7100056481,
    0xd00006841000024690000289300002637000000250000002400000010, 0x13000000120000001000068a410000283900002a630000002700000013,
    0x120000496100002a360000278300026497000000270000002500000024, 0x73000000006000000050000002500000023000000240000001300000931,
    0xd00000011000000100000001200002468007246080000035000000032, 0x27000000130000000d0000001100002497000000270000001300569461,
    0x8569731000000100000000d0006974100000029000069410056947100002496, 0x2500000024000000130000001000002a73000027390000002700000013,
    0xa150000029400002793000029360000247900000026])]

private theorem checked47 : checkBlock block47 = true := by decide +kernel

private def block48 : List (Face × List ℕ) := [
  (quad 1 4 9 6, [
    0x120000a2740000001100007529000002940000005e0000004500000010, 0x2600000005000000250000001d0000000f000574810000000d00000013,
    0x2e000000240000001a0000005e00000029000007410000056900002a36, 0x6700000000500a57172000000070000001b000000120000001c00000006,
    0x29400007941000028940000056900005369000035060000630800000014, 0xa16]),
  (quad 1 4 9 7, [
    0x13097584510000000d0000095100000012000000100000000f00000011, 0xd00000294000000130000245900002893000000260000002500000023,
    0x5d0000002700000a51000002940000001300000a610000249600000027, 0x830000000070000002f00000025000000130000084100002a3700026469,
    0x240000a7130000000d00002639000000270000003b000000390000001b, 0x9586310000000f00000931000000120000000d00000294000005790002a783,
    0x5009271530000001e0002a45700000023000000250000002400000010, 0x2a41570024614800006380000013740000001b000000020000000400000008,
    0x100000a2530000000f000006920000003b0000005f00002a3600002783, 0xa1700002a570000279400246369000000450000a731]),
  (quad 1 5 2 4, [
    0x70000000600006942000061280000001c000000550000003a00000005, 0x418500000055000032850003616800000370000139460000005400000002,
    0x2f0000001b000462680000658100000051000062380000690300000026, 0x25000000110000002f0000539700038a14000000310000001d00003814,
    0xd00000781000000100000328500000012000083500000001900000007, 0x1c00005851006425070000000400000002000081350000000300058451,
    0x53680000001a039718140000000e00000004000000280000391400000030, 0x1000000012000000300000057000000a62000857200000003e0000001b,
    0x2825000007820000001a000000190000001d000000130000000d00000011, 0x59510065947100005692]),
  (quad 1 5 2 6, [
    0x64800000002600000012000061280000001c000000550000003a00000005, 0x400000002000964600000000300000044000361480000003000000481,
    0x5500003285000069620013926400000010001932350000000d00000007, 0x29412500000032000697030000000300006238000069030000002600004185,
    0x600008502000000020000000700000003000000040000001b00004850, 0x44000000060000001c0000683000000740000019640000005600000008,
    0x845000000003000000070000001d0000001c000007400000178300003916, 0x250000003b0000003a0000001900000850000085920000001800000006,
    0x100000000e000000130000001200006820000000070000083100000011, 0x40000001c0000000200048591000023960000a5720000002f0000001d,
    0x390400003285000139640361424800000030000000030000000800000012, 0x83040000001400006830000000070000002f000000250000003200006962,
    0x950200000002000000520000001c00003608000008500000147500069162, 0x1900019572000000180000000700000006000000030000000400009350,
    0x7400000148500003a1600018264000000100000000e000000260000001d, 0x3941516000000100000391600000044000004600000003c0000000600000582,
    0x134700000018000000070746934000000002000000080000000300000040, 0x13000713940000001d0000000800574820000000070000000200746940,
    0x12000000080000000700007a5100007519000014570007a45100000023, 0x30039514160000001000003916000000440000003c0007484000013285,
    0x56000007348000064080000000400009350000000020000000800000026])]

private theorem checked48 : checkBlock block48 = true := by decide +kernel

private def block49 : List (Face × List ℕ) := [
  (quad 1 5 2 7, [
    0x851000048500000004b0000167300000672000000390000002500000005, 0x250000469700000851000041750000004b000006720000003900000a75,
    0x1e000062390000002702a481250000001900002a250000003b0000005f, 0x270000004b00000007000000110000002f00006a730000003200006407,
    0x351700000850000000350008a713000084510000000d0000863900008a13, 0x2300000851009132350000003300013285000000550000001900000851,
    0x48000000020000067209132a3500006891000000110000617200000007, 0x330000000300006a720000357000000950000000080000000600000004,
    0x7074695200000000400746920000000080000001e0000003500000851, 0x40000329503291495000069300000617300013936000000530000001c,
    0x3740000019240000005200000008003748400000000700000006]),
  (quad 1 5 2 8, [
    0x7300000001e00009135000000030000095100000950000000550000003a, 0x6178200000044000000060006952000000004000069200000000800000032,
    0x11000000470000005f0000001d0000001b000000040000001e00006408, 0x84100001924000000180000000800000340000000020004250700000007,
    0x13640000001a000000080057482000000007000000020000003e00000a72, 0x196400000792000193640000001a00000030000000080000000700000792,
    0x300009405000000050000005500000682000064080000083000074840, 0x17420000001a000000190000000700000006000005200000000400000002,
    0x9530000095100006138000007300003148600000026]),
  (quad 1 5 2 9, [
    0x3a000000050000002700000a5300000a510000005f000006920000003b, 0x850200000002000000070000001b0006a70300000003000a417500000032,
    0x1b00000019000064800064838000000026000000100000000600000004, 0x68390000692000005307000000140000056000000004000000060000001c,
    0x70000001b0000083100000011000000250000000500000a510000005f, 0x250000002300000039000064790000003100386419000000130006a307,
    0x26000000100000000e0061829300000013000000070000083100000011, 0x8950000a83500a8323500006479]),
  (quad 1 5 3 6, [
    0x97618130000000d000004810000002600000053000061630000001e00000003, 0x4916000024790000002500000013000675710000000e0000001100000010,
    0x13000000120000001000000027000004160000001f0000002500000026, 0x830000000070000000200000004000000050006196300004a1600004297,
    0x120000041600000010000013640000001a000000080863573000000006, 0x5600000008000748400000000700000006000003500006758100000030,
    0x13840000001c000000080000000700000006000000020000074000001964, 0x44000000120000001c0000000700000006000000080000005200000350,
    0x700000340000000020000000400003185000009400001696200006781, 0x3748400000000700000006000013850000001c000000080000000600000830,
    0x700005720000000060000000200003740000019240000005200000008, 0x55000000260004151600000010000013640000001a0000000800574820,
    0x162380000000d0000000700000006000000080000001c0000678100000044, 0x800000006000000040000000500001385000009620000074000000045,
    0x700000006000000020000074000017683000019250000003a00074940, 0x3a0000001c000000080000084000000007000000060000035000035850,
    0x37585000001458000019250000003a00000008000000070001768300071682, 0x13750000001b000000080000000600000007000003400000000200000004,
    0x70000000600036840000024960000002700000416000000100000001a, 0x374000000850000000600007158200001824000000180000001c00000008,
    0x1627000018420000001b0000000800000007000057200000000600000002, 0x800000007000000060000003a00000850000013640000001a00000019,
    0x74000069163007368400000428500000012])]

private theorem checked49 : checkBlock block49 = true := by decide +kernel

private def block50 : List (Face × List ℕ) := [
  (quad 1 5 3 7, [
    0x100000000d000000130000000e00000235000000330000041700000011, 0x429050000002f000016270000001b00000004000000050000000700000023,
    0x731000000100000000d0006858100000491000029350000067300006173, 0x1300000010000029350000067300002486000000260000002300000013,
    0x2a350000005d00002a360000278300002935000271830000005300000024, 0xa29630000002600000023000000120000000e0000a263000000100000005b,
    0xd0000001f000002350000003300000027000008510006859100000673, 0x249700008a510068a4810000a713]),
  (quad 1 5 3 8, [
    0x110000002700000461000002350000000d000000100000041800000012, 0x2e0000002300009603000000030000001e00000013048695610000000e,
    0xe0000001100004a170000256900004780000475800000003000000006, 0xd00069571000024790000283500000830000000490000002500000013,
    0x110000000e000958510000249600000027000000110000000e00000235, 0x55000000530000095100002a7300002739000000270000001300000831,
    0x40000000200000003000094500000912500000032000000300000003a, 0x2468000006830000068200069470000317840000004400000006]),
  (quad 1 5 3 9, [
    0x4700000002500000a520000005f000000490000003b0000023500000033, 0x4500086a3100000013000685290000001d0000004a0000001b00000048,
    0x814200000004008469200000814200000014000846200000000500000003, 0x2300000011000006930000283500006829000008420000074000000006,
    0x70000001b0042930500000005000429050000003a0000047100000025, 0x683730000000060000000400008502000000020000003b000000340000002f,
    0x69300002935014293750691859200000018000000040000178400000054, 0x6930000005d00000013000485610000000e000004610000000d0000001f,
    0x400000005000008300000001e00000025000000130000000e00002a36, 0x41900000571000024790002415800000044000003500000000200000006,
    0xa51]),
  (quad 1 5 7 3, [
    0x2f00000007000004510000003300000571000008130000004700000011, 0x100000000e0000000d000000250008292500008602000000190000001b,
    0x8a13000064810000859100003a64000000310000001d0000834000000018, 0x100000000e000000030000000d000061370000002500002a4700152a27,
    0x8a130000648100008591000016830000002300008620000000050000001b, 0x8a41000000130000004b0000001b00000007000000470000002500000275,
    0x480000001b000146270008a74100000010000004510000000d00008619, 0x450000003100008a410000001300000a5300000027000086920000003b,
    0x485950082a412500000032000000050a318264000000100000000600000004, 0x6370000081300000a7100004607])]

private theorem checked50 : checkBlock block50 = true := by decide +kernel

private def block51 : List (Face × List ℕ) := [
  (quad 1 5 7 4, [
    0x1b00000025000000050000000700000814000004710000004700000011, 0x30000000200000008000000060000000400002a3700142a270000005f,
    0x156270000001b00000740000009500000037000142a27000018520000001b, 0x5000000190000001b0000002500018a52000013850000003400000019,
    0x7a848103182485000000260000000d00000781000000100031828500000012, 0x2f0000001b0000000500000049000000470000027500002a3700008630,
    0x2600000019000000030000000400038450000000030000000600000031, 0xe000182630000001000008a31000074180000001f0000001000001485,
    0x6952000000004000069200000000800000019000000230000001300000012, 0xa71000008140000249700057951000013850000001c00000006]),
  (quad 1 5 7 9, [
    0xa7584510000000d00000a510000001300000010000004710000004700000011, 0x120000000d000006930000245800000025000000230000002700000012,
    0x961000028530002a4860000002700000026000000240000002500000013, 0x8293500000930000000530000002500000026000000130084794100000012,
    0x1300085731000000100000000e00000033000000470000081900002486, 0x2400000026000000130000001000062738000000260000002300000024,
    0xa41250000001900000a420000001d0000003100000027000000230000001e, 0x57100000a5100002a360027917300004708000928040000002f00000008,
    0x27500000819]),
  (quad 1 5 8 3, [
    0x4510000000d000095610000000e00000581000009130000005100000012, 0x5000291630000001e0000002500000026000000130479585100000011,
    0x1300000011000029630000063800004157000046080000035000000032, 0x291740000000700000004000000080000001e000000230000002500000024,
    0x2500000026000000130000000d00000011000024690000073000284185, 0x2400000026000002850000647100002963000006380002a45700000023,
    0x6380000091300000781000075810000005100000010]),
  (quad 1 5 8 4, [
    0xe000094610000000d0000001100000914000004810000005100000012, 0x5000000080000002300000460000000240000003f0000001309486561,
    0x25000000130000000e0000273800002457002a41860028148500000026, 0xd0000657100002479000a296300028485000000260000002300000024,
    0x728390000002700000025000000240000002600000013009465610000000e, 0x260000002400000027000000130000000e000094610000273800002953,
    0x100000005100000285000024970000079300092a350002967300000023, 0x6273900000027000000230000002400000013000000110000000e00009731,
    0x781000009140000585100002468])]

private theorem checked51 : checkBlock block51 = true := by decide +kernel

private def block52 : List (Face × List ℕ) := [
  (quad 1 5 8 6, [
    0x759485100000011007594510000000d00000010000004810000005100000012, 0x79300092a35000296730000002300000026000000240000002700000013,
    0x2848500000026000000230000002400000025000000130000001100002497, 0x130009484100000011000096130000000d000000260000002400002479,
    0x510000091600024157000003500000003200000005000007300000001e, 0x1e0000002300000027000000130749585100000011000000100000000e,
    0x2845900004805000463800000001c00000005000000250000002400000630, 0x46250700000007000000050000002300000025000000130009583100000011,
    0x1d0000004f0000003b0000002700000013000000110000001000008153, 0x58100000693000025790000a67300002783000000240000002306482529,
    0x28500000916]),
  (quad 1 5 9 3, [
    0x11000000130000a713000004510000000d0000063900000a1300000027, 0x24000002950000002600000024000000120000000e0000001000004851,
    0x5f0000a813000000470002a78300000295000049510000003300000025, 0x8a74100000010000004510000000d00008a41000000130000004f00000295,
    0x467900046379]),
  (quad 1 5 9 4, [
    0x10000004810000000d000000110000029500000013000000120000000e, 0x310000002f0000002600000024000081530000001e0000002300000025,
    0x1300000011009657310000001000000051000008910000247900002a64, 0xd000000100000029500000013000000110006578100002a370000005d,
    0x1300000010000058510000079100002893000024690000005d00058451, 0x240000002600000013000000120000000d00002a360000005d00058a51,
    0x793100000012000009610000273800002953000728390000249500000027, 0x10000024860000283900002a6300000027000000250000002600000013,
    0x27930000005d005974510000000d00000295000000130000595100000012, 0x2a370000005d000000130000000d00005951000000120000001100002479,
    0x26000000230000001d0000002700000013000000120000000d00000471, 0x260000002700000013008659310000001200002496000a283500002963,
    0xa1400002a7300002739000000240002a67300000023]),
  (quad 1 5 9 6, [
    0xa6130000000d0000002700000a16000004910000005b000000130000000e, 0x4500000031000000240000001e00000023000000250000001200000010,
    0xa160000004500000031000028390002a68302a681830000259700002a46, 0x28950000004f00000011000794510000000d000000120000a41600000010,
    0x24000000260000094100000012000000100000029500002a7400007951, 0x8000000060000000700000011079168130000000d0000001e00000023,
    0x7594510000000d00000295000000130000001200002a360000417500004708, 0x50000000400000024000081530000001e000000230000002500000011,
    0xa160007595100002479002a414601462a47000018240000002f00000007, 0x24000000120a48674100000010000a4841000000110000004700000013,
    0x600000005000971530000001e00000953000000260000245700000023, 0x270000029500000a410002415705274608000000080004757000000004,
    0x1b000005700000002f0000004a000000450000001d0000a2350000000d, 0xa841000069200a5861620000001400000002000351570000000500005127,
    0x6469])]

private theorem checked52 : checkBlock block52 = true := by decide +kernel

private def block53 : List (Face × List ℕ) := [
  (quad 1 5 9 7, [
    0xe00000013000684810000000d0000005d000084510000003300000011, 0x2a37000047190684a58100002a64000006790000004f0000003100000010,
    0x2a347000086290000005f000000250000002f0000004f0000001300000295, 0x7910008595100000012000000100000000e000002950000067900002a47,
    0x8510000647900002a360000005d000000100000a2350000000d00000027, 0xa17]),
  (quad 1 6 2 4, [
    0x1823840000001c0000003000000031000005700000002f0000002800000006, 0xe000004600000001b0000001900000008000000020000000300000005,
    0x26000000080000001200000011000053700000001b0000002a00000561, 0x40000000700005a610000006000002384000007420000596100007480,
    0x5200958350000000020000000500001964000059610000005600000030, 0x400000580000071420000000400000002000004600000000300000580,
    0x56000007420000001a0000168200001825000000190000000500009520, 0x561000005600000002e000006700000001c000000050000196400003286,
    0x1c0000001a017923740000002a00792304000000040000790400000030, 0x300000001a000000540000579200005961000257380000005600000012,
    0x240000000d0000001200000011000000130000001d000000310000000e, 0x1a000057820000391403917a140051329600005a170000049100002468,
    0x8400000001c000000080000000700000005000000030000714200000004, 0x3914000000300000002a00000028000000240000002e0000074200000630,
    0x5610000794000007a4200001586]),
  (quad 1 6 2 5, [
    0xe0000000f0000000d0000046000000024000000120000006000000006, 0x48100007691000026380000238500042608000000550000002600000011,
    0x390000002700000025000000110000000f0000000d0000000e00007239, 0x800000460000000240000001c00000011000a76310000000f00007691,
    0xd00000011000005810000238500002469000041860000002600000920, 0x1a0000001d000006930000003b0000002e000000270000000f00000471,
    0x1d000000450000256900002a26000748400000004a0000000300000008, 0xd000004600000002400000012000000110000005e00007a5200007529,
    0x375279000028930000004f0000000f0004a5710000000e0000723800000471, 0xa41460000830400000004000000480000004a000000110000005c00037579,
    0x52a307000000480000002f0000001300000a7200008a42000183840000002a, 0x78300000024000000030000000d000000600000003f000007940002a347,
    0x700000630000071520000000500007520000000040000002e0000001a, 0x80000001a002a49260000790400007691000182530000000f00075820,
    0x72490000769100000941000000120000000f0000000e0000002e00007183, 0x7000000020000002e00007183000000080000001a0000002400002a26,
    0x3a00000030000319150000005100000005008475200000000400000820, 0x200007a520000005f00000045000024690000078300002a2600137458,
    0x13a6370000004b000000070000001d0000001c000015720000001800000004, 0x4500000000307a58152000000050000001d00000018000005600003a607,
    0x5600000914200000004000009200000005200001784014a32460000002e, 0xe0000063000000a75000018530000004b000000070000000500000003,
    0x793000716930000003b00000005001793740000001b0000002e014a3246, 0x110000000f0000000e0000000d0000a713000a51360000002400000013,
    0x2300052407000758200000000700007520000000040000001a00000012, 0x3a4150000000f00003a150000003b0000001d000a79130007424900152457,
    0x7a290400000030024a51260000001a00000012000000110000000e0000000d, 0x2800000004000093600000950200000002000000520000001c0000a841,
    0xf000000030000000500000032000039150000003a0000058200793840, 0x670000064700001696300000039000000250000002603941815]),
  (quad 1 6 2 7, [
    0x941000000560000002800000031000000290000000e0000006000000006, 0x802a415260000001a00002a26000000450000002e000a784100000029,
    0x7841000000290000000e000025690007917200009620000000140000001c, 0x50000001c00000030025a41260000001a0000001300025a2600000045,
    0x2400000025000000260000000f00007294000014750000002500000003, 0xd00000013000075290000001d0000005c0000178300000a7300000027,
    0x2347000a29250007a672000000190000001800000012000000110000a451, 0x1a000000030000000d000000600000003f00007a720063751900a47851,
    0x1100000005000000040007917200000007000000020000718300000008, 0x40000001a000007830000002400002a26000475700000789100000054,
    0x12000000110000000f0000000e002a4926000017840000002e00007520, 0x246900000783000029350000718300000053000000240000234700000018,
    0x1c000005600000000400000018000000070000000200000045004a7851, 0x1468000a3236000000240000000805836460000000030000000500000942,
    0x300000560087a61420000000400087a420000001d0000004800003905, 0x19000000180000000400007a720000047000001784014a32460000002e,
    0x560000015820005396000003608000a3236005394600000002400000008, 0xa32360000000d000000080000000300000007000000140000001900000018,
    0x234700000018000000290000000e0000079300003175000584600000003a, 0x6200000000500000003000000020000003d0000002a0007a30400000004,
    0x1d00057419000000130000094100085961024a51260005230700000007, 0x1a000000040000001c00000942000075200000002a0000001a00000018,
    0x30000003900000031000000300003249600000027000000240000001d, 0x2800007a7200001586000005820007a672000008930000147500000025,
    0x300000005000008400000518200005820000516820000005200000014, 0x320000148600000a510000005f0000000f000000260000002500000450,
    0x1900000003000048500000096000006182000000080006482000000007, 0x173800000026000000240000147500000025000068300000001e00000682,
    0x6158200000052000003400000000200000004])]

private theorem checked53 : checkBlock block53 = true := by decide +kernel

private def block54 : List (Face × List ℕ) := [
  (quad 1 6 2 8, [
    0x96100004960000000560000178300000782000000440000002600000006, 0x460000617830003641800000053000049050000003a0000000300000964,
    0x4400000008048635600000000400000002000003500000003200000005, 0x700000002000000520000000400486360000015680000193600000782,
    0x851000000110000000f00009461000096130000000d0000001200000008, 0x4158600000961000000560000078200000044000007820005970200003518,
    0x30000752000000004000007830000004400000961000000560000001a, 0x329600000060000007820000790400007182000000080007582000000007,
    0x120000003a00000026000009610000794100000054000a32360000003d, 0x400000002000000050000946000009603000000030000000800036418,
    0x3a00000030000006830000096100000960000697020000158600000030, 0x74608000095600000930400000004000000080000913600000003]),
  (quad 1 6 2 9, [
    0x2e0000001a0000000600000a6300000a61000000600000079200000045, 0x2e00003158007196920000001900000005000000080000001c0a413246,
    0x190000000300000005000715280000001c0000003c00000030000a4146, 0x80000003f000009420000001c000000300000002e0000001a00079692,
    0x600000a61000000600079582000000014000795200000000400007408, 0x7a6310000000f00007a31000000130000003d00000841000000290000000e,
    0x3100000029000728930000004f00000018024a51260000001a00000011, 0x5a718200075820000000140000001a0000002a0000001b0007a30400000004,
    0x300000005000000080000001c0000001a00000004000009410005a782, 0xf00000005000000260000000e00037940000715920000003100000007,
    0xa6400000048]),
  (quad 1 6 3 5, [
    0x96718130000000d000004810000002600000053000071530000001e00000003, 0x2f000000310000002500000013000685610000000e000000110000000f,
    0x320000003a000000550000002600004915000281840008474000000028, 0x120000001f00000025000004150000000f000918250000001900009125,
    0x719530000068200684961000025690000004500000013068495610000000e, 0x1100000931000000120000000e000004150000000f000002360000000d,
    0x1300000012000000110000283900000830000000490000001309576831, 0x2936000000240000001300000931000000120068496100002a360000005d,
    0x1e0000000f000000260000057100000047000000110000249500000027, 0x2000000040000000600004915000041580000005f0000000500000830,
    0x1a0000001c000000070957363000000005000009300000000800007340, 0x7384000000007000000050003159600001964000000400006178200001526,
    0x56000418150000000f0000068200001357000000190000001c00000008, 0x1a00000008000000020000084000000007000000050000196400006961,
    0x53600000003c0000000400000360000013740000001b0000192600001742, 0x1724000000300000002e0000001a0000146800000236000000240000001c,
    0x15270000001b000000080000000700000620000000050000000200000560, 0x120000003a00000008000000070000000500018a520000005f00001852,
    0x700375850000019250000696100000011000695610000000e00061418, 0x615270000001b0000001900001346000000180000000800075820]),
  (quad 1 6 3 7, [
    0x495785100000011000000120000000f0000000e000002360000000d00000003, 0x93100000012000078410000041700000011000049510000249700000027,
    0x26183000000270000001e0000000f00002639000006300000003500000013, 0x260000001e00000a3100006418000004170000001f0000000f00000026,
    0x1300000931000000120000784100000417000000110000000e0000000f, 0x418500002964000000300004250600000006000000080007167300000023,
    0x13740000001b000000070000000200000005000000040000000600007173, 0x50094735000008a520001838500000034000000190000041700000011,
    0x180000041700000011000013750000001b000000070094734000000002, 0x500000002000000070000000400008a420000001d000183840000001c,
    0x6200000000500000002004753800000005d0000000f0000135700000019, 0x500018a52000013850000003400001852000015270000001b00000007,
    0x173740000001b000000180000001a00001682000018250000001900000007, 0x93000000008000073400000000200000004000000060000478000047580,
    0x50001878300061782000000440000001c000000070957363000000005, 0xf0000068200001357000000190000001c000000080007384000000007,
    0x20000084000000007000000050000196400001526000000400000000e, 0x400000360000013740000001b00001926000017420000001a00000008,
    0x2e0000001a0000146800000236000000240000001c000053600000003c, 0x800000007000006200000000500000002000005600000172400000030,
    0x70000000500019346000000180000001a00001852000015270000001b, 0xf00041517000000110000002300018783000002360000002400000008,
    0x800075820000000070037585000001458000069310000001f00000631, 0x615270000001b000000190000134600000018])]

private theorem checked54 : checkBlock block54 = true := by decide +kernel

private def block55 : List (Face × List ℕ) := [
  (quad 1 6 3 8, [
    0x53000000240000000e00009561000002360000003d0000041800000012, 0x5f0000003b000000250000001e000000110000000f0000000d00007183,
    0x2360000970300000024000000530007959100002a360000078300000a52, 0x28000000040000001c000000440000003c0000003d000241580000003a,
    0x9610000078300002458000042960624172800000840]),
  (quad 1 6 3 9, [
    0xf0000003a0000003000000044000000450000000e0000002600000024, 0x110000000f001425860000461800000019000000080000001200009253,
    0x2500002683000028350000002300000013008649410000001200000841, 0xf000049150000041900006283000068310000001f0000000f0000000d,
    0x3c000000450000003d000002360000041900006418000008310000001f, 0x9734000000018000000040000752900007a410000005e0000004000000006,
    0x79300000a610000428600942506]),
  (quad 1 6 4 7, [
    0x600000000600000004000009410000051700000029000002460000000e, 0x57020000001a0000002e0000002e0005a7020000001a0000034000000018,
    0x4785100000011000004510000000d0000000f00000682000000520000001c, 0x28000000060000002600000830000524060000001e0000002500000012,
    0x283500000023000000260000001200000011005249060000717400007340, 0x24950000002700000012000000110000000d000026930000002500000024,
    0x52906001529260000001a0000734000000018000071740000000700000006, 0x60000004500002963000524060000003f000000120000783100000011,
    0x110000000f0000051700000029000713740000001b000000180524a306, 0x1e0000268300000023000000250000002700000013000864610000000d,
    0xd00000893026a818300042895004283950000005f0000003900000024, 0x3900042507000000070000000500000025000000270000001300000011,
    0x500000023000000250000001300007831000000110006289300001825, 0xa41000081530046250700000007]),
  (quad 1 6 4 8, [
    0x1a0000002e00000031000005180000084100000029000002460000000e, 0x2a74000007840000718400000961000000450000003d0000002a00000028,
    0x230000002700000013000964610000000d000000120000000f00000029, 0x961000826930000293500042905000028940000002f0000000500000007,
    0x2500a28124000000180000002f0000005e00000013000000120000000d, 0x12000009610000289400002a46000a2824000057920000004500002475,
    0x28940026a3470000002f000000250000003b0000004f0000001300007931, 0xa4100000518])]

private theorem checked55 : checkBlock block55 = true := by decide +kernel

private def block56 : List (Face × List ℕ) := [
  (quad 1 6 4 9, [
    0xf00007a31000000130000003d0000084100000029000002460000000e, 0xa6100000794000728930000004f0000004500000027000000110007a631,
    0x270000001300000012000004510000000d0000000f0000002900000519, 0x2600000013004859510000001200002935000009300000005300000026,
    0x24a470000004f0000003b00000027000000240000001e0000267300000023, 0x24000000250000001300685931000000120000000d00002a3500269173,
    0x83000294146002491750000000700000005000000040000001e00000026, 0x70000001b000000250000003b00000045000000130000001200002475,
    0x860200000a62000713940000001d00000002000524060000000600000004, 0x51900000941000859510000079400002a750002a47500000830]),
  (quad 1 6 8 3, [
    0xe000004610000000d0000001100000581000009130000005100000012, 0x5000000080000002300000460000000240000003f0000001304869561,
    0x25000000130000000e0000073800002457002a41860028148500000026, 0xd0006957100002479000a296300028485000000260000002300000024,
    0x728390000002700000025000000240000002600000013004695610000000e, 0x260000002400000027000000130000000e000004610000073800002953,
    0x4610000002400000026000024970000079300092a350002967300000023, 0x40000000600000008000000050000000d000006810000000f00000023,
    0x82915300004708004615170000001100000007000003500000000200049560, 0x2860000073800000913]),
  (quad 1 6 8 4, [
    0x11000094510000000d000004810000005100000012000005610000000e, 0x3200000005000291630000001e00000025000000260000001309475851,
    0x2400000013000000110000296300002638000041570004260800000350, 0x284185000291740000000700000004000000080000001e0000002300000025,
    0x230000001300000011000096310000000f000000510000246900000730, 0x3d00000914000002860000068100002458000726390000002700000024,
    0x2a45700000023000000250000002600000013000000110000001200000051, 0x5a6100000286000009510000296300002638]),
  (quad 1 6 8 5, [
    0x1309476841000000110000000d0000000f000004810000005100000012, 0x1100002963000003500000003200000005000000250000002300000026,
    0x500000004000007300000001e00000025000000230000002400000013, 0x2300000026000000130000000d00000011000024690026414700000052,
    0x18520000001b00000002000005600000000400000006000000070000001e, 0x5100000915000594710000296300029163000041750005836000152a27,
    0x23000000270000005d00000013049576710000000f0000000e00000011, 0x27000000130000000f0004957100002a3700000a63000a293500000025,
    0x1c00000005000000080007a6030000000300000460000000240000003f, 0x230000002400000013009576310000000f0000000e002a418600016728,
    0x72839000000270000002400000025000000130000000f0002947500000025, 0x2860000091500000581])]

private theorem checked56 : checkBlock block56 = true := by decide +kernel

private def block57 : List (Face × List ℕ) := [
  (quad 1 6 9 3, [
    0x493060000000600004906000000440000003d000007300000003f00000024, 0x46100000739000002960007290400000030000000120000718300000008,
    0x74941000000120000003d000000270000002500000026000000030000003f, 0x1795300000296000049610574969100064a17000000110000000f00000013,
    0x5200000008074863400000000200074840000000070000000400000005, 0x400004186000019250000005200000940000000080000168200001348,
    0x7124000000020000001a0000418600000950000019240000005200000008, 0x739000009630000790300415386000013850000001c]),
  (quad 1 6 9 4, [
    0x3d0000572900000296000000600000004a00000031000005610000000e, 0x520000001c0000001a000000060082a30400000004000000240000a236,
    0x120000003d00002a74000007490002a374000a2936014a292600000682, 0x27000000110000000f0000001300007349000000310000006000075931,
    0x29600005961000007490000249604759691000008300000004900000025, 0xa14]),
  (quad 1 6 9 5, [
    0x13000764810000000d000000120000001100002a350000005d0000000f, 0xe0047689100000012000000110000000d0000003b0000001300004819,
    0x40000000040000001b0000001d00000027000000120007684100000011, 0x491000028940000004f0000001100002839067428290002a37500029164,
    0x76831000000110000000d0057689100000012000000110000000e00002a75, 0xa81530000001e00000023000000250000001d000024960000002700000012,
    0x24000000250000001200000011000a2637000000310000002f00000026, 0x830400000004000000070000002f0000002600a281530000001e00000023,
    0x2400000012000002960000059100002893000026370004260700048560, 0x8000493060000000600004906000000440000003d0000263800000026,
    0x167200000019000000050084752000000004000008200000000700000002, 0x1100002496000000270000003d00069461000002960742612800192a25,
    0xa150000696100000296000695610000841900000013]),
  (quad 1 6 9 7, [
    0x784a41000000130000000d0000000f0000005d00000011000000310000000e, 0x95786310000000f00000931000000120000000d0000784100002a3700004619,
    0xf00000a3100000013000038940000002f0000001b0000002500000013, 0x2a45700000023000000250002a3640000001a00000024000000120a578631,
    0x260000001200000011000000130000005b0000000f0000259600000a17, 0xd00000a170000029600004a5100002693000000240000283500000023,
    0x13000000270000029600002a370000005d0000001100006a3100000013, 0x296300000026000000230000001d00000012000078310000001100006419,
    0x85a64610000000d0000001100000a41000000130000000f00002496000a2835, 0x87390000002700000025000007300000001e000000230000002400000012,
    0x1200000011000000130000000d000002960000246800002a3500002683, 0x29600000a41000024850002949600002a53000000270000002400000026,
    0x700000005000000250000001200a47841000000110000001300000027, 0x249600000a410002a35700000350000000190000001b00000830])]

private theorem checked57 : checkBlock block57 = true := by decide +kernel

private def block58 : List (Face × List ℕ) := [
  (quad 1 7 2 4, [
    0x190000001b000000050000000700000842000008400000004a0000002f, 0x20000690200003185000169620000001c000000080000000200000350,
    0x60000000300084740000013850000001c000000080000000600000003, 0x1b0000389500003257000000390000001b000000190000000800000720,
    0x800000006000000030000000200000005000000390000002500000019, 0x1b0000004a00000571000084050000690200863740000169620000001c,
    0x5816820000001900000014018a23640000002a000000310000852000000004, 0x50000000300018a64000581820008572000003748000000300000001a,
    0x6000006300001536800581682000000520000001c0000000800000006, 0x1d000007300058178200015358000000520000001c0000000800000005,
    0x40095860200000002000003800000001c008a23040000001400000031, 0xa740000084208a23904]),
  (quad 1 7 2 5, [
    0x1853000008520000004b0000067100004670000000390000003200000007, 0x6358000000052000000060000000400000002000000050000000300000a75,
    0x600000002000000040000001b00000852000000340000638000006802, 0x1458000319150000003a000000050000047000000680000068920000001c,
    0x32000000250000067100000039000132470000002f0000001b00049670, 0x1c00000018000000060000852000000004000000030000815200000005,
    0x31000005700000002f000008520000085300000680000064800018a384, 0x3900008a520000001a000000040000a72400000018000000130000001d,
    0x26000007300000001e000000030000003a0000003b0000067100000670, 0x196300001638069473700000003000000002000000060001926300000010,
    0x5000086310000000f000a613700000025000000230000004900006137, 0x845900006903000169630000002600000003008a2305]),
  (quad 1 7 2 6, [
    0x31000000180000002f00000004000032470000000e0000004a00000007, 0x2000000050000001d00008562000081240000001800008a2400138a64,
    0x2700000a520000001d0000005c00085a6200006920085a616200000014, 0x58781000000100000000f0000005c00008741000000290000000e0000004b,
    0x26830000467000000039000000230000001d00000013000004510000000d, 0x47000004670000463700000001b00000005000000030000005300062729,
    0x25a270000273900002a530000002700000013069587310000001000000023, 0x5200008a62000085290000001d0000001b000000050000002f00008294,
    0x1b00000002000005700000002f00000894000093500000000600000002, 0x1d00068419000000130000003b00000049032514570000003900000046,
    0x36800003174800000030000000060000000500000004000000140000001c, 0x400078a420000001d0000001800000031000038050000845900003148,
    0x159520000001c0000000400000005000004600000000300000006078a6142, 0x60000062000000005000000030000000800000794000035680000002e,
    0x50000000600000004000251270000048000001385000009420000001c, 0x19000000180000002a0000046000001582000000300000000800000003,
    0x1673000000390000045000000003000000050000001b00a5915200000014, 0x40000234600000018000000290000000e000005920032515700003895,
    0x3f0523a4060000000600000045000523060000003e0000002a0008a304, 0x9410000740800735839000016730000004900000450000000030000001e,
    0x1c000000020000002a00000027000000180000001d0000001300000045, 0x200000005000000190000581900000942000059020000537000015952,
    0x1b0000000400009460000000030000000600000008000169420000001c, 0x34000069020000637000013a6400391516000000400000001d01697842,
    0x67000001835000064700000002500018235000000230000003900000952, 0x829400000013000000250000002f0000004a00008620000000340000001b,
    0x560000000800000730000000060000000400000003000000050000000f, 0x20000003100000a520000001d00000a5200000894000a391500001963,
    0x16280000001c000000050000000300000006000000040a78515200000014, 0x400000028000000180000001400003580000038040003578000357480,
    0x920000035080000196300000056000000080000000300000560]),
  (quad 1 7 2 8, [
    0x30000085820000812400000018000000040000000e0000004a00000007, 0x5931416000000100000001a0000000500000003000000020000000600000028,
    0x6000000180000002f00005168000003600005848000007a4100000029, 0xf0000324700008a240085178200000044000084500000000300000005,
    0x1800000470000000460000004b000000130000001d0000002700000010, 0x1b000000050000002f0000000e0000858200000a410000005e00008124,
    0x1900000003000031850035845000000032000000180000035000000019, 0x80084734000000002000000060000389500003257000000390000001b,
    0x340000003e0000005e0000002900000894000847400000004400000018, 0x36000008125000517920000004500000002000000390000047000000025,
    0x894100000054000005700000002f00008294000089410008279400a82724, 0x800000460000000030005367000000005000000060000000400000002,
    0x5a620000001d0000001b0000001a0000001800000a620000003e0000001a, 0x2512700013a3600413a1600000045000000240000003e0000072000000006,
    0x2a0008a30400000004000023480000001800000741000000290000000e, 0x52308000358590000004b000000050075a60200000002000000140000001d,
    0x5400000012005a64610000000d00000013000000100000000f00005a62, 0x10000082350000000d000000250000001b0000581900005a6100002946,
    0x500003618000000550000001900002627000085200000002a00000731, 0x6000000040000000300698502000000020000004a0093183500000049,
    0x63700000001b000000340000067000001784000000440000000800863730, 0x54000000040000000300000008000000060000001a000000020000001d,
    0xa520006a7020000748000371518])]

private theorem checked58 : checkBlock block58 = true := by decide +kernel

private def block59 : List (Face × List ℕ) := [
  (quad 1 7 2 9, [
    0x4859000026270000004b00000470000000250000000f0000002700000007, 0x4700000002500000013004695610000000e000000120000001f00000033,
    0x84950008493500000003200000008000000390000002408a6270300000003, 0x500000006000000100000095100006293000069310004696100004708,
    0x14a26000023590000005c000000020000000400008450000000030000005f, 0x1b0000000e000000080000734000000002000000040084735000000892,
    0xa8520000004b000000190000000300071914000008920000137500002527, 0x470000013850000001c0000000800847340000000020000000400001853,
    0x96000046370000013860000001c00000002000000080000000500000003, 0xa7100071893002374590000005d00037419000000130000001a00004670,
    0x73400000000200000004000000260000000f000000050000000600000470, 0x400009135000000030000002600001964000015260000004000000008,
    0x1a000000240000000e000004700000001c000000080084734000000002, 0x4510000000d0000000f0000079300000942000079410000005400000018,
    0x50000000408a726030000000300000470000000250000001300000012, 0x132470000002f0000001b000479510000056000041697000023590000003b,
    0xe0018a3640000001a00000019000000180000000e0000852000000004, 0x86920000003b00000060005a8162000000060000001a0000001900000018,
    0x467900003257000381850000003200008125000000190000003900000049, 0x2000069020000001c000063700000001b000000340000001900000892,
    0x26000032470000000e0000000400009460000000030000000600000008, 0x3300008620000000340000001b00000952000008920006970200173638,
    0x310000361900000039000000250000000500013257000006310000000f, 0x2f0000000f000000100000a5710000a7140000000e0000001300000045,
    0x79400000a710000361900326147]),
  (quad 1 7 3 5, [
    0x24850000002600000005000000030000000d00000671000004150000000f, 0x853000000250000815300000010000695710000000e0000728300000012,
    0x5910000249600008a530000002700000731000000100000000e00000013, 0x3b00000032000000390000680300000025000000350000023700004297,
    0x1300000237000000470000249500000027000024850000085300024185, 0x2a78300000853000000250000002400000012000000100000a7130000000d,
    0x6a7100086a41]),
  (quad 1 7 3 6, [
    0x1b00001475000002370000002500000630000000050000000700000003, 0x24860000002600000010000000130000000f000000190000004b0000002f,
    0x400000002000000080000001e00000019000016270081429500058791, 0x6930000469600000037000413916000000440000001c000015270000001b,
    0x50000002500000416000192530000001f00000053000002370000000d, 0xa495100000033000042570000000f00000004009463600000000200000006,
    0x416000000100000000e00000a310000005d000009310000468000004805, 0xf00000013000004160000001000002486000000260000000f00008741,
    0x24146000018240000002f00000004000006300000001e000000120000a631, 0x26000000530004835000000032000000070000001e0000481900000570,
    0x491600249146000000040000000600000010097816130000000d00000481, 0x192600000052000000080364856000000004000000020000000600001935,
    0x1b0000001900001782000015260000001a000000080000000400000360, 0x1a0000001c000000080064852000000004000000020000135800000852,
    0x13860000001c0000000800000004000017280000195200000a620000003e, 0x350000000320000000500081963000004160000003f0000816300004850,
    0x2004863800000001c0000001b00000019000018250001425700000039, 0x697020486358000004a16000075710000002f000000100000000600000004,
    0xd0000163800004a160004161800000012000000100000002600018a25, 0x27000000130291785300000025000291530000001e0000093000000053,
    0x4960000019250000003a00042508000000080000000e000000050000000f, 0x4000000050000003f000002370000429700004a150000468100000591,
    0x3a00041516000000100000000707496340000000020007494000000008, 0xe00000008000863400000000200000840000000070000145800001925,
    0x100000001c000000080008535000000002000000070000000400000044, 0xf0000000e000415160000001000000850004139160241394600000044,
    0x4160000269300002935000000230008794100000012]),
  (quad 1 7 3 8, [
    0x1b00001475000002370000002500000630000000050000000700000003, 0x20000003b0000000f0000003300000952000000340000003a0000002f,
    0x1800000004000017840000005400683730000000060000000400008502, 0x400000002000000080000001e000000190000162700093a1506918592,
    0x6930000469600000037000013936000000440000001c000015270000001b, 0x1200000010000000270000001f0001985300000025000000530000000d,
    0x100000000e00000237000004180000073100004a160000429700000013, 0x12000000100000000f000007410000263700000630000000350000000f,
    0x246900004186000429050000003a000000080000001e0000002400000013, 0x1900009125000000320000003a00000055000000530000000d00058961,
    0x46895610000000e000000120000001f00000025000006310000000f00091825, 0x3f00000237000004180000068200468961000025690000004500000013,
    0x80000001e0000002300000013000000120000000e0000000f00000730, 0x1e00008951000024590000418500002964000000300004250600000006,
    0x61280000001c00000012000004180000005300004850000000320000003a, 0x9571000917140000000e0000000700007520000000040000000200000006,
    0x461800000033000000050000041800000053000816830000471800000018, 0x81830008178300006491069817130000000d0000001f])]

private theorem checked59 : checkBlock block59 = true := by decide +kernel

private def block60 : List (Face × List ℕ) := [
  (quad 1 7 3 9, [
    0x1b00008a41000004190000001300000039000000070000004700000025, 0x50004250700008a250000000f00000005000086020000001900142527,
    0xd0000000f0000001900008a4100000419000000130000182500000039, 0x230000001e0000000f0000863000018a250008a7410000001000000451,
    0x5f0008693000004619000049510000003306a817130000000d00000451, 0x419000000130000002f000000070000001b000426070000004b00008a51,
    0x3b000042570000000f0000023700000a710000637900008a2400000031, 0x8930000869300000a710064259700006829000000610000004f00000047]),
  (quad 1 7 4 6, [
    0x280000002f00000004000009410000051600000029000002470000000e, 0x580200095360000000520000000200000006000000100000003100083164,
    0x6000000260000000f000074710000000d000000120000001000005a16, 0x527290000001d0000001b0000003100008164000526070000000700000005,
    0x2900002749000081640002a3840000001c000000060000000500000007, 0x340000000280000002a0000079200000045000000600000001000000516,
    0x6310000000f0000000d00a42526000053600000001a0001782400000018, 0x2a350000005d000000130000000f00002475000000250000002400000013,
    0xa4100024a470000004f0000003b00000a6300000027]),
  (quad 1 7 4 8, [
    0xf0000000d00000012000000100000051800000741000000290000000e, 0x31524570000002300000007000000050000001b0000002f0000003100000026,
    0xd0000000f0000002900000247000057910005749100002a6400001683, 0x293500000930000000530000002600000027000000130000001200000451,
    0x240000001e000026730000002300000026000000130004895100000012, 0x120000000d00002a350026917300024a470000004f0000003b00000027,
    0x5000000040000001e0000002600000024000000250000001300068931, 0x4500000013000000120000247500000830002941460024917500000007,
    0x2000524060000000600000004000000070000001b000000250000003b, 0x279400002a750002a475000008300000860200000a62002713940000001d,
    0xa410000051800008951]),
  (quad 1 7 4 9, [
    0x270000000f0000000d000000130000001000000741000000290000000e, 0x5190000578100000a710005748100082793000008940000004f00000045,
    0x2700000013005964610000000d000000120000000f0000002900000247, 0x826930000293500042905000008940000002f000000050000000700000023,
    0xa8124000000180000002f0000005e00000013000000120000000d00005961, 0x59610000089400002a460000a82400005792000000450000247500000025,
    0x26a3470000002f000000250000003b0000004f000000130007593100000012, 0x5190000094100000894])]

private theorem checked60 : checkBlock block60 = true := by decide +kernel

private def block61 : List (Face × List ℕ) := [
  (quad 1 7 5 3, [
    0x50000047100000047000009510000061300000033000002570000000f, 0x100000000d000831350000002300062527000068020000001b00000039,
    0x600000002000000040000083000000007000000250000001200084741, 0x330000002500008135000000230000083500006a130008290400085730,
    0x32000000230000001e00000026000000270000005d0000000d00000613, 0x40068492000000008000000100000000e000000130000062000000005,
    0xa7300000930004162970006a581004627080000001c0000000606849520, 0x27000000250000002300000013000005610000000e0000001000000471,
    0xa51000026830000083500000a73]),
  (quad 1 7 5 8, [
    0x2a313500000023000000050000003b0000061800000451000000330000000f, 0x1b00006491000068130006479100000012000000100000000d00000007,
    0xd00316247000005610000000e000000100000001d0000000700000023, 0x330000025700002a3500006830000362690000002600000012005a6461,
    0x100000074100002495000000270000001300000012000000100000000e, 0x293600000024000000250000249500000027000000130000894100000012,
    0x130000001200000893027a815302514a570000005f0000000700000005, 0x4f00000031000000260000001e00000024000000250000249500000027,
    0xa51000006180005896100000893000a816300472679]),
  (quad 1 7 5 9, [
    0x23000a812500000019000000050000005f00000451000000330000000f, 0x2700000024006197130000000d000068300000001e0000648100000026,
    0x7000015260000001a0000000400000360000000020000000700000006, 0xd00000023000000190000416800468380000013460000003e00000002,
    0x25700000619000008950000a82500006481000068130000005d00000003, 0x1e00000024000000260000001300000012000000100000004700000033,
    0x470800084950000000080000000500000004000000270000002500279153, 0x12000469610000248500002a3600000740000073400000002800000006,
    0x6190000095100000a710000248500000026000000250000001300006931]),
  (quad 1 7 9 3, [
    0x46070000001b000000070000000500000047000008300000004900000025, 0x3500046307000000070000003400000033000000190000000f00008153,
    0x86179200000045000000060000001c00000008000000060000000400000048, 0xa130000002700000471000008390000029700000a510029139500085730,
    0x3200000005000000230a7186130000000d000086030000000300000049, 0x1b0000000400000002000000330000000f001948250000001900000350,
    0x415700006380004615180000002900000006000000040006358000001374, 0xd00000008000003500000000200000560000000040000000600000005,
    0x83900000673000041570000a713000002970000467100000047])]

private theorem checked61 : checkBlock block61 = true := by decide +kernel

private def block62 : List (Face × List ℕ) := [
  (quad 1 7 9 4, [
    0x480000002a0000084000000028000000300000002f000000310000000e, 0x5a72000536070000516800085a520000001d000000060000000700005307,
    0xd00085951000000120000000f00000010000005710000084900002a64, 0x5d00000a510000001300002793000024590000005d0000001308597451,
    0x29700000a6100002a350000005d000000130000000f0000029700002a36, 0x1e0000002600000024000000250000001300685931000000120000000d,
    0x1300000012000024750000083000842749000000310000002f00000027, 0x26000a81530000001e00000023000000250000001d0000249600000027,
    0xa1400085951000a2637000000310000002f]),
  (quad 1 7 9 5, [
    0x2a350042a375000046070000004b000000390000003b000000250000000f, 0x1b000000480000004a0000001d0000003b000006710000647100000859,
    0x100000000d00000491000000270000001300036849000a585200005127, 0x12000000100000000e00000591000000310000a8130000479100000012,
    0x1900000005000000350000004900006829000002970000a81400005791, 0x68390002a485000041570036414700000046000068020000001b00000350,
    0xa1500000859]),
  (quad 1 7 9 6, [
    0x578290000001d0000001300002a360000004500000010000000310000000e, 0x259700000a16000000300000001a0000002e000879410000002900008741,
    0x26000000130000000f000074710000000d000009410000001200000010, 0x310000005e000027930a2791530000005f000000050000002300000024,
    0x6000000050000001c0000001b000a8124000000180000002f00000592, 0x10000000450000003b0000000f0000001300000a1600002a460000a824,
    0x1200000010000026970025783900002a53000000270000000d0000a516, 0xf00000931000000120000a2370000000d0000002700000a4100000951,
    0x2a3600002783000a263700000025000000240000001d000000100095a631, 0x297]),
  (quad 1 8 2 4, [
    0x1c00000006000091640000002800000942000009400000005400000030, 0x200000460000000030000000800005708000032580000003a00000008,
    0xa61000000130000000f00051417000000110000000e0000001000000005, 0x500000007000000060000000400000054000005810000570800058681,
    0xe000142570000000f000000110000001b000000030000000200000670, 0x516800695370000584810008171300002495000000270000000d00319714,
    0x2593600000044000000100000002e000003600000001a0000000600009704, 0x5163268000000100000000700000003000000050000001c0000003c00005781,
    0x784000009420000516800000460000015270000001b000000190000000e])]

private theorem checked62 : checkBlock block62 = true := by decide +kernel

private def block63 : List (Face × List ℕ) := [
  (quad 1 8 2 5, [
    0x30000001e00009135000000320000095200000950000000550000003a, 0x1c00001562000000180000001b00000004000000020000000800000460,
    0x300000055000006810000640800486960000139360000326800000044, 0x540000000600000004000000020000000500000730000094050000001e,
    0x180000001c000000440000001a00000006000000040006358000016942, 0x52000000004000000020000638000001784000027280016957200091724,
    0x17240000003e0000001a0000000600000004000013840000001c00000006, 0x5600000006000000040000000200000830000000070000000500000a62,
    0x9530000095200006138000094050000638000016962]),
  (quad 1 8 2 6, [
    0x240000079300000045000000600000000600000030000000290000000e, 0x514170000004900000450000000030000001e00000028000000310a523136,
    0x15680000193600000044000004600000003c00027a740000094000001673, 0x58910000279300000045000074810000000d000000110000001000000841,
    0x200000004000000280002a3740000002a0000003e0000003100000781, 0x2a74000027490005272900000962082a3904000573700000002400000008,
    0x73800000001c000000040000000600002528000000540000005600000010, 0x7960203257158000016830000003a00000450000000030000000500000002,
    0x13000006310000000f0000000d00000029000097410000096200009506, 0x96300000962000025280000003a0000001c000000260000002400000025,
    0x290000001000097a4100002a350000005d000000130000000f00002475, 0x3b0000001d0008279300000045000000270000000f0000000d00000013,
    0xa4100005a71000074810002a48500000030000000060000002600257359, 0x5708000032580000003a000000080000001c000023460000002e00000030,
    0x7810000279400000962]),
  (quad 1 8 2 7, [
    0xf008574810000000d000000130000001000000741000000290000000e, 0x35845000000023000000070000000400000006000000180000004500000034,
    0x5e00000031000857810000262800002793000023470003585000002459, 0x7000000030000000d0000003b00000024000000190000001a00000a42,
    0x6000000010000025960028a36400523697000089520000005500000830, 0x4000000280000003003a42506000000060000001a0000079200000045,
    0x3000002a6400a425260000750800000570000715920000182400000018, 0xd0000000f00005791000025860000894200000940000000540000002f,
    0x1100002a350000005d0000001304759851000000110000001000000451, 0x230000001e000000260000002500002496000000270000001300009841,
    0x3b00000013000000110000001000000893000428950000235700000039, 0x1300000010000000110000000d0000269300002a460000246900000045,
    0x1300759831000000110000073100000010000098410000249500000027, 0xd0000000f0000235700002a6300000a62000000600000001a00000019,
    0x25000000260000001100a647410000001000000a410000001300000451, 0x46080000035000000032000000050000002f000000230000001e00000027,
    0xd0004985100000011000000100000248600000a730000093000002347, 0x2791530000001e000000240000002600000013000000100006983100000011,
    0x100000248500002a36000048590000004b000000270279185300000025, 0x262800000034000000060000003000000027000000130000001100000731,
    0x9851]),
  (quad 1 8 2 9, [
    0x74100007294000728940000005e0000002900000060000000100000000e, 0x258608579a310000005d000000030000000d0000003a0000003000000029,
    0x70000001b000000250000005f00000841000000110000000f00079a41, 0x1300000010000000110000000d0000083000028a350000002300000005,
    0x13000758310000001100000731000000100000084100002a460000005e, 0x5f000000130000000d00000011000000100000000f00002a6300000060,
    0x31000000130000001000006831000000110000000d0000647100002a57, 0x19000000130000001100000731000000100002356900002a3600000045,
    0x23590000a96200002a75000026370000004b000025280000001c0000001a, 0x851])]

private theorem checked63 : checkBlock block63 = true := by decide +kernel

private def block64 : List (Face × List ℕ) := [
  (quad 1 8 3 5, [
    0x1f0000001e0000095300000026000000030000000d000004150000000f, 0x4916000475910000283900000027000000110000000e0000001001697273,
    0x100000000e000000130000247500000025000000050000083000004791, 0x4960000019250000003a00042508000000080000001e0000001100000731,
    0x6970300000003000069030000002600000035000002380000915300000591, 0x426800002469000000240000001300000011000005610000000e00000010,
    0x100000095300000026000000030000000d000006810000095300002475, 0x110000001e000091530000003500004916097281530000001e00000011,
    0x5710000000e000000080000000200000004000000050000000706917273, 0x300000035000008310000001100002495000691730000835000000010,
    0x2380000249500000953000069030001696300000026]),
  (quad 1 8 3 6, [
    0x3000000006000000260000758100000238000000510000041600000010, 0x28000000040426350800000008000009420000001c000003600000001a,
    0x7903000000260000003f0000078100000963000026380000916300000840, 0x6831000000110000000e0000000f0000000d000796030000000300000238,
    0x2496000009630000491500000a520000005f0000003b0000002700000013]),
  (quad 1 8 3 7, [
    0x100000000e000086810000000f000000330000005d0000000d00000003, 0x2e0000003100000026000006300000001e00002a630000263900000027,
    0x130000001f0000002400000238000028950000004f0000278400024146, 0xd000004170000a2630000471900004a51000027380000002600000010,
    0x1e0000263800000026000000100000000e000000110000000f0000005d, 0x4691004698910469859100097173000025960000003b0000003100000027,
    0x461900009851000000330000a2530000000f00000a310000005d00000238, 0x89162930000001300000011000000230009167300000417000000490000001e,
    0x89169300004a1700002a3600000024000000100000000f000085810000000e, 0x24000004170000004900001925000142580000003a0000005500000005,
    0x310000002f00000011000000100000000e00000013000000230000001f, 0x91730089179308917293000042950000059100002749]),
  (quad 1 8 3 9, [
    0xe00000419000000130000683100000011000006310000000f0000000d, 0x31000000260027185300000025000271530000001e0000002400000010,
    0x11000000100000000e00002a360002818400084740000000280000002f, 0x320000000500000025027a91530000001e000000240000002600000013,
    0x1300000010000000110000074100002638000041570004260800000350, 0x94000000008000000040000000600000026000000250000001e00000024,
    0x110000000f0000000e0000084100002469000007300000490600024185, 0x2500002835000000230000002600000013008647410000001000000841,
    0x7310000001000009a510000041900000013000007310000001000002738, 0xf00759a31000000130000734900000031000007920000004500000060,
    0x24590000834000000018000000040000000700000023000000110759a631, 0x2600000023000000130000001100000741000000100000000f0000000e,
    0x130007484100000011000000100000485100002a350000267300002738, 0x100000000f000007410000263800000024000024570000002300000026,
    0x2380000485100000011])]

private theorem checked64 : checkBlock block64 = true := by decide +kernel

private def block65 : List (Face × List ℕ) := [
  (quad 1 8 4 6, [
    0x931640000002800000030000000040000084100000516000000290000000e, 0x2515700007481000000260000000500000011000000060000001000000031,
    0x520000001d0000001c000000060000096400005a160000078100005891, 0x318600079602000008500000000700000002000000050000000800000682,
    0x274900052729000000600000003100000460000000240000078100000010, 0xf0000000d000000130000002900000010000002480000916400002a74,
    0xa4100005a710000748100082793000028940000004f0000004500000027, 0x78100000516]),
  (quad 1 8 4 7, [
    0x450000006000000010000000040000051700000741000000290000000e, 0x200000006000000050000005f00000852000000340000004800000792,
    0x59020000001c0000003000002a6400172a24006815820000001800005360, 0x945000000003000000050000000800005360000596020000000200000028,
    0x1000005791000027480005272800093174000251860000196300000026, 0x6310000000f0000000d00002a6400005960000000560000000600000060,
    0x28a71530000001e000028530000002500000024000024950000002700000011, 0x110000000f000007930009474000009174009473400000002800000006,
    0x3d0000002900000248000057910000005f000000050000001c00000026, 0x4f0000004500000027000000110075a6310000000f00075a3100000013,
    0xa410000051700005a610000279400072893]),
  (quad 1 8 4 9, [
    0x2a0000079200000045000000600000001000000741000000290000000e, 0xd00a42526000053600000001a00172824000000180000034000000028,
    0x130000000f00002475000000250000002400000013000006310000000f, 0x51900024a470000004f0000003b00000a630000002700002a350000005d,
    0x250000002700000013005864610000000d000000110000000f00000029, 0x42895004283950000005f00000039000000240000001e0000268300000023,
    0x5000000250000002700000013000000110000000d00000893026a8183, 0x1300075831000000110006289300001825000000390004250700000007,
    0x51900000841000081530046250700000007000000050000002300000025, 0x248]),
  (quad 1 8 5 3, [
    0x230000003a00000005000000110000085100000613000000330000000f, 0x1a00062528000069020000001c000000100000000e0000000d00093135,
    0x230000093500006a13000004810006859100026a630000006000069702, 0x74000000026000000060000000400000007000000030000000d00009135,
    0x61300000033000002580000689100006a130000048102a4917500000830, 0x1e00000481000000260000002300a2812500000019000000050000005f,
    0x200000007000000060000002700000024006197130000000d00006830, 0x13460000003e0000000200000007000015260000001a0000000400000360,
    0x68130000005d000000030000000d00000023000000190000416800468380, 0xa5100002895000a282500000481])]

private theorem checked65 : checkBlock block65 = true := by decide +kernel

private def block66 : List (Face × List ℕ) := [
  (quad 1 8 5 7, [
    0x2a350000005d0000000d000000050000061700000451000000330000000f, 0x3845000000032000000070000001b00000010000085810000000e00000011,
    0x1b000000190000000700000023000000100000000e0000001100003850, 0x6491006498910649859100002a350000268300142a250000002500046370,
    0xd0000001e000064910000002700000011000000250000001900000023, 0x330000025800002a3500000a730000693006498591000000310618a713,
    0x2700006470000000250000003200a2412500000019000000050000005f, 0x80000001c000000260000001900000a73000000530000001000000013,
    0xa51000006170000249500000035000097030000000300006920]),
  (quad 1 8 5 9, [
    0x1e00000026000000270000005d0000000d00000451000000330000000f, 0x8000000100000000e0000001300000620000000050000003200000023,
    0x4162970000a581004627080000001c00000006068495200000000400684920, 0x2300000013000005610000000e000000100000647100000a7300000930,
    0x110000003300000619000026830000283500000a730000002700000025, 0x247500000025000000240000001300685731000000100000000e00006831,
    0x470800000008000000060000000500000024000000260000001300000010, 0x258000006190000085100002a3600279153]),
  (quad 1 8 6 3, [
    0xd000000110000000e0000000600000561000007130000003d00000010, 0x279300000936000149260000005200000004000000240000000f00000481,
    0x278400152a260007252800027184000000540000001a0000002e00075891, 0x1c00000481000000260000001a00009136000000240000759100002a46,
    0x2700000481000000260000002400000268000008400000002800000004, 0x2300000013000000110000000e0000000f007196130000000d0000001e,
    0x936000007130009485100092a35]),
  (quad 1 8 6 4, [
    0x1a0000000400000006000004610000003d00000010000007140000000e, 0x31000000110000000f0000000d00000024000073400000001800015926,
    0x3600000001a000009460000002e00007491000079130007469100002597, 0x1b0007363000000005000000020000002a000000280000003100000024,
    0x27a740000094000001935015372580000003a000000080000000500001375, 0x91460000089200081592000000310000001b0000001d0000001c00000004,
    0x27000000110007a6310000000f00007a31000000130000003d00000268, 0xd000006710000000f00000011000000100000058100000a6100002496,
    0x725290000001d00000a53000000270000003b000000450000001300000461, 0x79300000001e0042a306000000060a82715300000005000000030000004f,
    0x2680000279400002a3600a27174000000070000000400000006])]

private theorem checked66 : checkBlock block66 = true := by decide +kernel

private def block67 : List (Face × List ℕ) := [
  (quad 1 8 6 9, [
    0x13008574510000000d000000110000000f000004610000003d00000010, 0x851000027830002718300000893000000250000001e0000002700000024,
    0x25002791530000001e000000240000002600000013000000110000000d, 0x13000748410000001100002485002a41470000005e0000000402791853,
    0x71900002a6400024a570000004f0000003100000a53000000270000005d, 0x2500000013007586310000000f00075831000000110000000e0000003d,
    0x250000002600000013000000110000000f000284850000002600000023, 0x72893000274590000005d0000002700000013000000110008273900000027,
    0x268000007190000056100000851]),
  (quad 1 9 2 4, [
    0x28000000300000000e0000079400000a420000005e0000059100000031, 0x579100025a360000004500000010000003600000001a0000003e0000002a,
    0x1d0000001000000011000053700000001b000000280000000400000940, 0x190000001d0000002a000a7174000000280000001a0002318400275829,
    0x40000000e00000a420000005e00005a720005a672000009620000001c, 0x1b00000670000000050000000700000006000000300a82316400000028,
    0x5a782000a51260000001a0000003e0000002a000000280000516800695370, 0x894002857290000001d000000110000001b0000002f0000001000000940]),
  (quad 1 9 2 5, [
    0x12000000110000000f00000a5300000a520000005f000006910000003b, 0xa423750000003a000000260000001b0000000e0000000d0000078100000010,
    0x2f0000002500000011000063700000001b0000003200000005007a6481, 0xa417500000032000231850000047100000572000007940000005e00000031,
    0x5f0000683900000783000a693100000053000000270000648000000026, 0xa8350004a80500000039000000230000000f0000000d0000005d00000a52,
    0x6479000008300000002300000005000000070000001b000000250000000f, 0x895]),
  (quad 1 9 2 6, [
    0x841000000290000000e00000a6300000a62000000600000079100000045, 0x1c000000020000003e00000028000a7124000000180000002e0000005e,
    0x94100000012000000100000a562000a5962007a590200057370017a5952, 0x50a423146000000040000000600000026000000110000000f0000000d,
    0x7591000000310000001000000a62000000600000749100027a7300000027, 0x240000157200000018000000040000001b0000001d0007a8140000000e,
    0xa640004a506000000520000000500000004000000400000002600000006])]

private theorem checked67 : checkBlock block67 = true := by decide +kernel

private def block68 : List (Face × List ℕ) := [
  (quad 1 9 2 7, [
    0x140000001a000000300000002f0000003100000741000000290000000e, 0x7200052360700001386000009420000001c000000060000000700000019,
    0x45000574810000000d0000001100000010000728940000234700052307, 0xf0000000d0000003b0000259600000031000057810000089100002793,
    0x12000004510000000d0000000f00042895000008940000004f00000011, 0x2300000025000024960000002700000011009647410000001000000941,
    0x4a5230700000007000023470000002f00000026026a81630000001e00002935, 0x4a85100000011000000100000089300048680000027290000001d00000005,
    0x31000024950000002700000012000000100006a831000000110000000d, 0x26290000a5720000a724000025680003a7040000002e000000180000001d,
    0x1900000007000000340000003100000012000000110000073100000010, 0x3b000000110000000f0000004a0000a851000026290000002300001825,
    0x1200000010000000110000000d00042895000023570000003900000025, 0x73100000010000024850000279400000045000028530000002500000026,
    0xa8410000279400000045]),
  (quad 1 9 2 8, [
    0xd00007a1300000027000425960000003100000045000000100000000e, 0x2596000000310000002900000741000008940000004f0000000f0007a613,
    0x31004758510000001100000010000004510000000d0000000f0007a941, 0x1b00000025000024960000002700000012000008410000001100002597,
    0x110000000d000026930000003b0000001100000010000008930000005e, 0x24000007200000000600002495000000270000001a0000001200000010,
    0x1200075831000000110000073100000010000008410000236800000793, 0x5a9610000001200000011000000100000000f000827940000004500000031,
    0x82495000000270000003b000000120000001000006831000000110000000d, 0x2794000000450000073100000010]),
  (quad 1 9 3 5, [
    0x70000001b000006920000003b0000005f00000025000004150000000f, 0x85020000000200000045000000310000002f000684910000002700000011,
    0x8a24000007400000000600000004008369300000001e0008363000000005, 0x3000000470000000d0000247500000a53000063790000083000006891,
    0xa5300000027000000110000001000007283000000120000248500000026, 0x4a1601524a26000000450000000400000006000000100000002700000025,
    0x1b000000320000003b0000001100000831000000490000003500006a73, 0x8647200000000600008142000000040000000300000039000000340000002f,
    0x196400000030000000080000000600008142000000040000178400000054, 0x23900000a530000248500004a170002418500024a4700000a5200000740,
    0x691]),
  (quad 1 9 3 6, [
    0x734900007591000000310000079200000045000000600000041600000010, 0x6831000000110000000d0000000f00000239000000270007a8140000000e,
    0xd0000003f00000a630000425900a62963000000260000002500000012, 0x2475000029530000002600000025000000110000000e0000000f00000053,
    0x4851000029350000005300000012000000110000000f0000000e00794691, 0x79100000a630000248600000239])]

private theorem checked68 : checkBlock block68 = true := by decide +kernel

private def block69 : List (Face × List ℕ) := [
  (quad 1 9 3 7, [
    0x75290000005e0000003100085791000000450000000e0000041700000011, 0xa73000026390000002700000010000006310000000f0000000d00072894,
    0x85910000023900000a7300002739000000270000000f0000073100000010, 0x1d0000023900000027000241570000003900000049000086910000003b,
    0x89100000a7300002457000068290000426900000045]),
  (quad 1 9 3 8, [
    0x33000042570000000f000007310000001f000000250000000d00000003, 0x1100000741000000100000000f0000003d00000024000004180000a951,
    0x940600000006000009400000000800000004000000050000001200000007, 0x471800002639000006300000003500004851000261730004290500009740,
    0x470000627300000011000048150000000f000000250000000d00000239, 0x2739000007300000003f00000741000000100000000f0000000e00000571,
    0x80000001e000024570000002300000012000748410000001100000010, 0xf00000741000271730000418500002964000000300004250600000006,
    0x3d00000012000000240000000d00000239000048510000001100000010, 0x95791095746910000283900279a5300000027000000110000000f00000010,
    0x700000841000000110000005f000000050000000f0000000e00004718, 0x600000010000042750000084100000011000000230000001b00000830,
    0x1200000731000000100026816300004607000271740000000700000004, 0x75a96310000000f0075a9310000001200000731000000100000a95100000418,
    0x2390000245800000023]),
  (quad 1 9 4 6, [
    0x450000006000000010000000040000084100000516000000290000000e, 0x200000006000000050000005f00000852000000340000004800000792,
    0x59020000001c0000003000000a6400017a24006815820000001800005360, 0x945000000003000000050000000800005360000596020000000200000028,
    0x1000000791000027480005272800293174000251860000196300000026, 0x6310000000f0000000d00000a6400005960000000560000000600000060,
    0x28a71530000001e000028530000002500000024000024950000002700000011, 0x110000000f000007930009474000029174009473400000002800000006,
    0x9410000001200000010000007910000005f000000050000001c00000026, 0x50000001b0000002f0000003100000026000000110000000f0000000d,
    0x791000005160000749100000a6400001683031524570000002300000007, 0x249]),
  (quad 1 9 4 7, [
    0x2931640000002800000030000000040000051700000741000000290000000e, 0x2515700057481000000260000000500000011000000060000001000000031,
    0x520000001d0000001c000000060000296400005a160000578100000891, 0x318600079602000008500000000700000002000000050000000800000682,
    0x274900052729000000600000003100000460000000240000578100000010, 0x2a000000280000001a0000002e00000031000000290002916400000a74,
    0x9410000051700000a74000027840002718400005961000000450000003d, 0x249])]

private theorem checked69 : checkBlock block69 = true := by decide +kernel

private def block70 : List (Face × List ℕ) := [
  (quad 1 9 4 8, [
    0x3100283164000000280000002f0000000400000741000000290000000e, 0x1000005a16000058020009536000000052000000020000000600000010,
    0x70000000500000006000000260000000f000574710000000d00000012, 0x500000007000527290000001d0000001b000000310002816400052607,
    0x4000000290000051800002749000281640000a3840000001c00000006, 0x2e0000002e0005a7020000001a00000340000000180000006000000006,
    0x4510000000d0000000f00000682000000520000001c000057020000001a, 0x2600000830000524060000001e00000025000000120047585100000011,
    0x2600000012000000110052490600027174000073400000002800000006, 0x12000000110000000d0000269300000025000000240000283500000023,
    0x1a00007340000000180002717400000007000000060000249500000027, 0x2963000524060000003f0000001200075831000000110005290600152926,
    0x51800000841002713740000001b000000180524a3060000000600000045, 0x249]),
  (quad 1 9 5 3, [
    0xa350000005d0000000d000000050000085100000613000000330000000f, 0x3845000000032000000070000001b00000010000685810000000e00000011,
    0x1b000000190000000700000023000000100000000e0000001100003850, 0x491004968910496859100000a350000268300014a250000002500046370,
    0xd0000001e000004910000002700000011000000250000001900000023, 0x6130000003300000a3500000a730000693004968591000000310618a713,
    0x12000000100000000d00000007000a313500000023000000050000003b, 0x100000001d00000007000000230000001b000004910000681300004791,
    0x3626900000026000000120005a4610000000d00316247000005610000000e, 0x2590000095100000a3500006830]),
  (quad 1 9 5 7, [
    0x293135000000230000003a000000050000045100000033000000110000000f, 0x697020000001a00062528000069020000001c000000100000000e0000000d,
    0x29135000000230000293500006a13000064810000859100026a6300000060, 0x8300000074000000026000000060000000400000007000000030000000d,
    0x50000003b00000033000008910000061700006a13000064810a429175, 0x120000000e00000007000064170000001100000035000a317500000032,
    0x1f00000027000064700000002500000032000008910000859100006931, 0x36000000002000000080000000600000034000000240628a70300000003,
    0x693100004708000000300000000800004708000015260000001a00000004, 0x259000009510000061700000a750002418500000a73]),
  (quad 1 9 5 8, [
    0x1b0000003900000005000064710000004700000451000000330000000f, 0x1200864741000000100000000d00283135000000230006252700006802,
    0x8290400085730000000060000000200000004000008300000000700000025, 0x500000033000006180000002500028135000000230000283500006a13,
    0x480000683100000011000063700000001b000000320000035000000019, 0x1f00000026000000250000683100000049000a31850006282900000572,
    0x44000483500000000200000006000000040000000e0000000700000011, 0x259000006180000085100000893009468910000485009468591])]

private theorem checked70 : checkBlock block70 = true := by decide +kernel

private def block71 : List (Face × List ℕ) := [
  (quad 1 9 6 3, [
    0x1a000000040000000e0000000600000561000007130000003d00000010, 0x31000000110000000f0000000d00000024000073400000001800152926,
    0x3600000001a000029460000002e00000491000079130000469100002597, 0x1b0007363000000005000000020000002a000000280000003100000024,
    0x27a740000094000001935015372580000003a000000080000000500001375, 0x24001529260000001a0000002e0000000f0000000d0000001100007581,
    0x279400002946000726380047260800000008002791730000000700000026, 0x2400000a3600007581000000300000002e0000001a000000240075a481,
    0x26900000a360000071300000961000095610000003d0000001200000026]),
  (quad 1 9 6 4, [
    0xa827124000000180000000400000592000000310000005e000007140000000e, 0x7000000110000001b00000018000a59620005a3060000003e0000001a,
    0x1000000a4600a827240000537900005891000031570000000600000005, 0x7252800027184000000540000001a0000002e00000006000004610000003d,
    0x8000000260000001a000291360000002400000a460000278400015a26, 0x59100000269000725080000000500000004000096030000000300007920]),
  (quad 1 9 6 8, [
    0x3600000001a0000005e0000000400000006000004610000003d00000010, 0x1c000000120000000f0000000500000026000000400007a50200000018,
    0x273480007290400000030000000540000003e0000001a0002513600000024, 0x3f000000300000002e000003600000001a000000060000003d00000718,
    0x40000000e00000942000274580000003a0000001c0000741800000012, 0x75831000000110000000f0000002600024146000031840000005400000030,
    0xf0075a931000000120172967300000023007296030000000300000012, 0x4000000050000002600002637000728030000002500000011075a9631,
    0x2794002413460000002e0008634000000002000008400000000700024146, 0x2690000071800000561]),
  (quad 1 9 7 3, [
    0x1b00000025000000050000000700000571000008130000004700000011, 0x30000000200000008000000060000000400000a3700014a270000005f,
    0x1526270000001b00000740000009500000037000014a27000018520000001b, 0x5000000190000001b0000002500018a52000013850000003400000019,
    0x7a48103182485000000260000000d00000781000000100031828500000012, 0xf000000390000001b00000007000000470000002500000a3700008630,
    0x1b00014a2700008a150000049100086941000000120000000d00000005, 0x2486000000260000000d000000100000001d000004910000002700000031,
    0x27900000a37000008130000067100538269])]

private theorem checked71 : checkBlock block71 = true := by decide +kernel

private def block72 : List (Face × List ℕ) := [
  (quad 1 9 7 4, [
    0x1a0a728124000000180000002f00000592000000310000005e0000000e, 0x500000003000000240000001000000006000007200000003e00000028,
    0x597169200001825000000190000000700000005000014850000002600074620, 0x11000000100000081400000a4700a72824000053690000390600005791,
    0x1e000000260000002700000012000004610000000d000006710000000f, 0x18278300000044000003500000000200000560000000040000000600000005,
    0xf007a5931000000120000003d00000279000009300002415700281784, 0x30000004f0000001d000000310000003b000000270000001107a59631,
    0x4000000060000000500006930028a61630000001e0004a30500000005, 0x591000a5961000024960000069305a426070000000700a24146]),
  (quad 1 9 7 5, [
    0x260000000e0000000d000007810000001000000012000000110000000f, 0x47000000110000081500000279007a6481000294960000002700000024,
    0xa520000001d0000001b0000835000000019000000390000000700000471, 0x1200084741000000100000000d000251370000002500000a5700000031,
    0x6300000167200000039000000050000002300008520000000040000001b, 0x1900000005000003700000001b000000070000004700008a1300082904,
    0x6a27000068020000001b0000003900000005000a315700018a520000005f, 0x310000001000000a530000002700000023000000190000001b00000a57,
    0x6910000027900000571]),
  (quad 2 4 6 8, [
    0x240000000800000006000007200000003e000009420000001c0000001a, 0x375700000000400007520000000140000000800013a3600413a1600000045,
    0x260000000f00000010000000310000001b000000190000000500000003, 0x300000084000000028000000040000003e000003640000072803759470,
    0x700000005000013850000001c0007363000000005000000020000003c, 0x1b00000028000009420000001c00000586000615270000001b00000019,
    0xa620000072800000940003859600000000800000005]),
  (quad 2 4 6 9, [
    0x600097152000000050000718200000052000007200000003e0000001a, 0x230000001d0000001b0000000700007520000000040000000300000008,
    0x500000000300003906000064800097185200193a350000167300000026, 0x195300000026000000240000001d0000001b000000070000000600000008,
    0x1b00000008000000070000000600000004000039060000094000971852, 0x20000003c0000003e0000036400000729000037400000085000019375,
    0x40001795200473680000013750000001b00000005000000080000001c, 0x3a000000260000001d0000001c00000019000000080000000700000005,
    0x729000009620000318600007902004738500003148600001935])]

private theorem checked72 : checkBlock block72 = true := by decide +kernel

private def block73 : List (Face × List ℕ) := [
  (quad 2 4 7 5, [
    0x4500000003200000007000000050000082500000820000000480000001b, 0x1900006480000183840000001c00000006000085200000000400000003,
    0x836390000148500000035000000250000003900000003006a814200000004, 0x3000000006000007400000002800000004000000480000037400003895,
    0x300000002000000050000000f00057480000000260001926400000010, 0x800000005000000020000002800005780000019640003149700000027,
    0x310000002e0000001d000069420000001c000000190000367000005960, 0xa7200000825000009400000178400003a74]),
  (quad 2 4 7 9, [
    0x110000002500000007000081520000000500000820000000480000001b, 0x1c00000006000085200000000400000003000004500000003200000831,
    0x800000006000000070000000400000032000036070000648000018384, 0x1485000000260000000e0000005e00003840000716280000001c0000001a,
    0x360700000a42000005910000074000000597000738400000004a00000006, 0x270000003b0000003100000a420000001d000003740000082900000950,
    0x5970005a671000031570000003900000013000000070000001100000a53, 0x829]),
  (quad 2 4 8 5, [
    0x600000005000091620000003e0000092500000920000000520000001c, 0x7000000060000000306a7914200000004000000190000370800000008,
    0x520000038400000740007468400000003a000000260000001b00000008, 0x3684800000005000000005000000070000001b006197420000001a00000002,
    0x700000003000000050000000600000004000097020000368000003168, 0x31680000074000000a610000003d00000010000009310000001200000026,
    0x78200000925]),
  (quad 2 4 8 6, [
    0x30000000500000052000003840000001c00007142000000040000001a, 0xe0000004400631418000000120000003a000000070000000600000450,
    0x47100002a3700000025000000130000000d000000110513941600000010, 0x1c00000926000007420000068200003158000016830000001100000010,
    0x3200003608000000080000000600009152000000050000092000000052, 0x100000000e0000001d0000001b0000000800000007000000060000003c,
    0x9185200014275000000110000000f07513618005316170000003301938264, 0x1900007a420000001d0000038400003608000008500000074000746840,
    0x6820007a8420000001b])]

private theorem checked73 : checkBlock block73 = true := by decide +kernel

private def block74 : List (Face × List ℕ) := [
  (quad 2 4 9 5, [
    0x6000000050000001c0000079200000a250000005c000003940000001d, 0x691420000000400000019000037080000000800a79172000000070000001a,
    0x14750000002f000000250000001a00000008000000070000000600000003, 0x2f0000004a000000280000001a00000014000000020000074000746840,
    0x5710031529700273839000000270000001000000013000817140000000e, 0x300000002e000000280000001900000004000a71720000001400056182,
    0x70000001b0000001900000a250000005c000031480000084000013a46, 0x2e0000001c000000060000000400000003000000050a85616200000014,
    0x140000000500000002000036800036848000001784000038940000002f, 0x27000000260000000600000003000000080000001c0000384000000007,
    0x4000000280000001b0006914200000014000a81620538648000391496, 0x110000000f000000270000000700000450000000030000000500039560,
    0x892000314960000289300000025]),
  (quad 2 4 9 6, [
    0x8400000004a00005269000000450000005e00007142000000040000001a, 0x70000000600000450000000030000000500005307000000140000001c,
    0x3000005690000039400003158000016830000003a0a3817140000000e, 0x394000719420000002a0000000800746820000000070000000600000046,
    0x1d0000001c0000001900001627000718420000001b0000000800000007, 0x520000001c000000050000683000000952000014750000002f00000025,
    0x485000015358000000520000001c00000008000000070000000600571682, 0x5e0000002a00015236000000240000002e000000100000000600000742,
    0x2e00000460000000240000056900000561000003940000794200003894, 0x5600000002e000003940000794200003894000075190000005e0000002a,
    0xa260000056900007942000172840000005400000030]),
  (quad 2 4 9 7, [
    0x85720000000060000003000008520000000040000004a0000002f0000001b, 0x52000000050000000300058182000000080000002a0071828400000029,
    0x1c00000008000000060000000500000003000059060000536800581682, 0x1c00000008000000050000000600000630000153680058168200000052,
    0x1d00000842000005790000084100000730005817820001535800000052, 0x7000000040000001c086a714200000014000000020000005c00000394,
    0x31480000084000013a46000000300000002e000000060000000300000005, 0x920000005790003a586000000300000002e0000002f0000001a00000014,
    0xa2700000792]),
  (quad 2 5 3 6, [
    0x3a0000002600006830000061630000001e000043050000000500000003, 0x70000000200000560000000040000001c000061630000000600061963,
    0x1438500000044000000300000001d0000001b000000180000000800075820, 0x670200516782000000520000001c00000830000000070000000200000005,
    0x1678200001348000000520000000800074840000000070000000600000004, 0x1c000000080000052000000004000000020000001e0000003200000740,
    0x1d0000001c000000050000095000086930000041260000162800001942, 0x1a0000058200000018000000080000000700000006000000040000001b,
    0x1c00000850000000320000089200000740000038500000004500000027, 0x1d0000001a000016270000001b00000007000000060000000200000004,
    0x3a35000176830000002500000023])]

private theorem checked74 : checkBlock block74 = true := by decide +kernel

private def block75 : List (Face × List ℕ) := [
  (quad 2 5 3 7, [
    0x2f000008520000001b0000430500000005000061730000000700000003, 0x69100000027000000100000000f000000130000001d0000003100000011,
    0x18000000040046936000000002000000080000001e0005161700008a52, 0x69300004696000000030000000260000001d000819520000001c0000001a,
    0x179420000001c00000006000000520000000200000032000007300000001e, 0x158200001724000000180000000600000004000096200000000500004127,
    0x192630000001f0000000f000006730000002300000026000008520000001b, 0x478000014a26000000450000000600000010000000130000001d00000027,
    0x600000002000068020000004600000005000019630000439500046269, 0x1d097168420000001b000009420000001c000000520003585000000007,
    0x120000001000000008000008400000000700000006000000310000002e, 0x70000085000000032000035680000384900005a160000005f07351418,
    0x8a5200000034000008520000001b00000006000000040000000200096830]),
  (quad 2 5 3 8, [
    0x29143750000003400000025000000320000000f00000950000000550000003a, 0x29175000685810000000e0000000d000000130006a417000000110000003b,
    0x8310000001100019673000000230000945000000003000000530000000d, 0x600008340000000020000000700000046000000390000003400000003,
    0x7300000001e000000230291439500052407000837400006178300000053, 0x3000000550000095200002586000000300000000e0196826300000010,
    0x33000000270000000d000094510000002300000053000007300000001e, 0x1a00000006000005200000000400000002092a43050000000500094851,
    0x200000830000000070000000500096a130042612800014a2600001742, 0x169620009182400169562000000180000001c0000001b0000000600000004,
    0x683000009520000095100006380]),
  (quad 2 5 3 9, [
    0x1b000000320000003a0000000500000a5200000a510000005f0000003b, 0x461800000033000817130000000d000000250000001e0000001100006370,
    0x2000000040000001b0000002300000025000000110004318500000471, 0x4500000013000000310000047100a24375000000260000572000000006,
    0x50000a8150000000f0000005f000006930000a2750000681900000794, 0x7000000110000001b0000627900000011000000070000313500000023,
    0x627900000471000695910000005e000000100000000e000000120000000d, 0x89500000a52]),
  (quad 2 5 7 4, [
    0x30000074000000028000000040000082400000820000000480000001b, 0x250000001c000000180000001a00000006000846200000000500000007,
    0x700000005000000060008179200013a3700001853000038940000002f, 0x817920000389400001964000000300000002f0000001c000000180000001a,
    0x7593000000053000917140000003d000000540000003c0000002800095730, 0x37500000940000059600000178400013a370000005d0000000700000033,
    0x31008a6502000000280000003400000450000000320000000500000048, 0x2000000080000001e000000320000648000000026000000100000000f,
    0xa7200000824000009500000693000046960000819240000005200000004])]

private theorem checked75 : checkBlock block75 = true := by decide +kernel

private def block76 : List (Face × List ℕ) := [
  (quad 2 5 7 9, [
    0x35070000074000000028000081420000000400000820000000480000001b, 0x3100019264000000290000001d000000140000001c0000005200000030,
    0x3a0000000500000697003914750000004b000006300000000500000003, 0x300000007000000140000001a00000028000019640000096200001683,
    0x2900051416000000100000000e0000001d0000001c0000000800038450, 0x38500000096206153718000000120000000f0000001000007a4103917274,
    0x480000002f0000003100000a520000001d000008290000094000003507, 0x375000008290000057200005307]),
  (quad 2 5 8 4, [
    0x80000916200000006000000040000092400000920000000520000001c, 0x50000003c000000300000002800000740000096200000000500000003,
    0x1b00916562000000180000561800000012000000080007583000000007, 0x4758500561371800000a610000003d00000010000000120000000800000007,
    0x600000002000097020000001a00000052000003850000084000003708, 0x56000000004000000060000000500003168000008500000000700000005,
    0x316800000044000000260000001d00000018000000070000045000000003, 0x78200000924]),
  (quad 2 5 8 6, [
    0x35080000000800000006000091420000000400000920000000520000001c, 0x50000003c0000001a0000002800000740000096200000000500000003,
    0x381784000000310000002e0000001d0000001b000000080007583000000007, 0x61356800000044000000260000001d000918420000001b0000000800000007,
    0x200003148000000300000005200000926000035080000084000475850, 0x1200000007000000060000045000000003000000050000000400009502,
    0x6000004500000000300000005000000040000001b0000001800531418, 0x385000009260000058200000740]),
  (quad 2 5 9 4, [
    0x140000001c0000001a0000079200000a240000005c000003950000001d, 0x25000000070000000300000005000000060000000400000018000a7172,
    0x1c00005152000000140000000600000002000937400000147500000026, 0x147500000025000000240000000500000003000035700000000400000008,
    0x300000008000000060000000400000018000000140359747000193a36, 0x740000039500000196400003a7400000031000000300000000703957450,
    0xa72400000018000000310000002f0000001b00000a240000005c00a79172, 0x8038574500000000300000007000000060000001c0000001400000004,
    0x7000000020005a306005a390600003850000735180000002900000010, 0x1800000014000000040000845000000003000000050a86516200000006,
    0x920000035080000057000031596000000310000002f0000000400000028, 0x892])]

private theorem checked76 : checkBlock block76 = true := by decide +kernel

private def block77 : List (Face × List ℕ) := [
  (quad 2 5 9 6, [
    0x1a0000002e0000002f0000003100000a26000005920000005c0000001d, 0xa5720093a264000758200000715200000014000000060000001000000018,
    0x8520000000040000004a0000002f0000001b0000005c0000039500003849, 0x60000590600007952000075280000001c0000001a0000000600000030,
    0x460000715280000001c0a8167420000001a000000080000000500000003, 0x40000001c0a86714200000014000000020000a8420000357900000841,
    0x84000013a46000000300000002e00000006000000030000000500000007, 0x35790003a586000000300000002e0000002f0000001a0000001400003148,
    0x89200000a2600000920]),
  (quad 2 5 9 7, [
    0x230000003900000450000000320000000500008152000000340000001b, 0x68158200000052000000060000000400068182000000080000000300018235,
    0x70000002f000000390000000300013a57000018350000690300000580, 0x7000007300000000600000004000006790003a5070000185300000025,
    0x260000001d0000001a0068158200001724000000180000000800753830, 0x2f0000005e0000005c000003950000001d000003950000196300000030,
    0x2000000050000000f0000002500735239000000270003526900000045, 0x852000007920000389400003569000a3814000a3135000000030685a702,
    0xa27]),
  (quad 2 6 3 5, [
    0x60000001c0000001d0000001b00000004000071530000000500000003, 0x43060000000600000a720000085000001358000000190000000800000007,
    0x600061962000015280000001c00000008000068200000000700000002, 0x1b00000007069475200000000400006920000000080000000200004306,
    0x44000000260000001d000009420000001c000143460000001800001527, 0x135700000019000000080075383000000007000000040007195300143946,
    0x349500000027000000260000001d0000001c000015720000172400000018, 0x3200000024000009310000001f00000027000000260000000500071953,
    0x5500000026000008300000001e000419250000003a0000485000004125, 0x1678300000055000000530000412500000032000000050000163800041618,
    0x1c00000008000000040000616200000006000000320000001e00004950, 0x9300008495000000560]),
  (quad 2 6 3 7, [
    0x58462000000005000000020000003c00004127000000460000000700000003, 0x4670000415270000001b0000168200000019000000060000000500000052,
    0x27000192530000001f000000100000002400000026000006300000001e, 0x600001953000043960000059200000031000005700000002f0000001d,
    0x807538630000000050000000400000002000071730000000700004306, 0x1345700000026000000230000001d0000001c000815620000001800000019,
    0x800000019000143460000001800000008000086200000000500815962, 0x1434600000018000016820000001900000005009475200000000400000920,
    0x1e00153457000049150000003a00000026000000230000001d0000001b, 0x4000000070000003300000023000009310000001f0000002700000026,
    0x200000006000079300000717300004618000005700004795000000008, 0x19000178420000001b0000000800000007000000050000356000000004,
    0x287930003193600000024000000110000000f000000270000001d0000001c, 0x96178420000001b000009420000001c00000052000009520000349700061517,
    0x2f0000000709573630000000050000093000000008000000040000001d, 0x3c000078020000084000000007000000050000384900193a6400000031,
    0x140007141800000012000009420000001c000000300000004400000560, 0x194600001468000016830000003a000000050005960200000002])]

private theorem checked77 : checkBlock block77 = true := by decide +kernel

private def block78 : List (Face × List ℕ) := [
  (quad 2 6 3 8, [
    0x1e0000063000000951000000550000003a000000050000001900000003, 0x1d000000130000002700000024000097130000000d0000000f00000053,
    0x2400000053000006300000001e00006930000007830006471900004396, 0x3a0000078300097a1300042628000000550000000f0000000d00009713,
    0x800004306000000060000590600000044000000300000003c00004680, 0x1c0143a2460000002e0000004500000962000143460000003e00007183,
    0x7930000000080000001c0000000400143a46000134580000003a00000030, 0x793000000008000000020000096200001748000034580000003a00000030,
    0x100000001d0000001c00000019000013740000001b0000000700000005, 0x362970000049100048691008319150000000f0000000d0000001300000011,
    0x500079630000009620143a28600073819009718130000004700000012, 0x1c0000001800001852000015270000001b000000080000000700000620,
    0x19000000070000001e000008400000003900000027000000250000001d, 0x1c000018420000001b0000000600000004000000020000003200048350,
    0x648358000000962000019350000167300003a3600000024000000230000001d, 0x180000001c000000060064852000000004000000080000000200648380,
    0x1795200003a57003918940000004f000000270000001d0000001b00091824, 0x572000000006000000020000003c00000830000048500000916200000006,
    0x5000009620000001c0000001b00001825000000190000000700000005, 0xe0000002900000012000000440000001c000000070000000600000620,
    0x412800000740000179520000096100000591000058910005141700000011]),
  (quad 2 6 3 9, [
    0x290000a2460000000e0000000600000a6200000a610000006000000045, 0x40000005200000029000075190315a2360000003d0000002e00000841,
    0x5000009520002838400073940000000280000001c0000734000000018, 0x94100000952002813840000001c00000002000031360000045000000003,
    0x4000000280000003000000841000000290000a2460000000e00007519, 0x2600007519000016720000001900000350000000020000001400829304,
    0x93135000000320000001b000000290000035000000019000000050000000f, 0xe0000a516000000100000006000000793000075190000094100003850,
    0x430600000006000000240000001200000011000006310000000f0000000d, 0xa6400000a620000724900000841000527280000003e00000018]),
  (quad 2 6 4 7, [
    0x187240000003e0000034000000028000004600000003c0000000600000004, 0x20000003c000078920000001c0003515700000005000053700000001b,
    0x384000000007000000050000192400000052000079300000000800000340, 0x1d000009520000001c0000001900001924000815620000001800000008,
    0x300007174000000070000530600000006000009600000003000000026, 0x50000690207486340000000020000000500000019000005270000001b,
    0x357945000000003000000080000001400000028000006700007494000000008, 0x579200035795000008a62000153860000003e000005270000001b00000007,
    0x952000013840000001c0000000200000052000000060000794000007174, 0x35000009124000000020000001c00000014000004600000003c00007802,
    0x38500000350700000007]),
  (quad 2 6 4 8, [
    0x180000002a000003460000003e0000002800009162000000060000001c, 0x200003146000000040000003e00000528000035080079159200001824,
    0x78400013a74000000310000002e0000001d00000019000013740000001b, 0x700000460000000030000001900000005000000060000034600079602,
    0x9745000000003000635080000000800079692000049600000000800006820, 0x10000095600000002e0000000800000005009748500000912500000032,
    0x70000000400000003000000190000096000003a4600053a1600000012, 0x7961592000016370000148600000026000000250000001b0000001800000008,
    0x9620007969200036840])]

private theorem checked78 : checkBlock block78 = true := by decide +kernel

private def block79 : List (Face × List ℕ) := [
  (quad 2 6 4 9, [
    0x60000000450000045000000003000000050000001b000005290000001d, 0x79400007a4100007419000000130000000e0000000f0000002600000a61,
    0x70000000300a681620000000600000019000031460000000400000006, 0x140000001c000000180000046000000018000000080000852000000004,
    0x2f00000019000000050000000300000007000000060000000400005172, 0x57200000346000035800000380400035780003574800071389400000030,
    0x700000005000000030000530600000006000000040000000200000028, 0x938040000578000057480000058910000004f000000290000001c0000000e,
    0xa2360000003d0000003b00000045000000600000005e00000a6200005128, 0x7a581000428950000004f000000110000000f0000000d0000000e0000a561,
    0x35790000079400000793]),
  (quad 2 6 8 4, [
    0x91520000000500000008000000040000092000000052000000300000001c, 0x1b000000110000000f0000002600000012000000070000000600000003,
    0x3608000007400000571800596a61093152360000003d0000001001429375, 0x74800000924000036080000000800000450000000030000915200000005,
    0x85000000007000000050000000600000002000005620000003e00000052, 0x45000000003000005600000000400000006000000050000960200003158,
    0x39172740000002900051416000000100000000e000000190000001800000007, 0x75920631571800000012001352570000000f000000110000001000007a41,
    0x386000006820000092400003158]),
  (quad 2 6 8 5, [
    0x80000914200000004000035080000005400000920000000520000001c, 0x5000007400000001b0000001900000007000000060000000300000005,
    0x1b00009502000000020000005200000925000000080000045000000003, 0x1d00000007000000030000000500000006000000040061956200000018,
    0x600000004000031480000074000003680001839640000003100000030, 0x260000001d000000190001957200000018000000070000000300000005,
    0x386000009250000058200003148000007400031674800000030]),
  (quad 2 6 9 4, [
    0xa6172000000140000001c000000190000069200000a240000005c0000001d, 0xa67200003a7400000749000315680000002e000000300000003100000018,
    0x600000030000035700000002f0000001c000051620000001400000002, 0x30000000500000008000000040000001800000014000004600000003c,
    0x39600a69172000036080007394000001475000000250000002400000007, 0x74900000a2400000892000086920000005c0000001b0000002f00000031])]

private theorem checked79 : checkBlock block79 = true := by decide +kernel

private def block80 : List (Face × List ℕ) := [
  (quad 2 6 9 5, [
    0xa57200000018000000040000001c00000a25000005920000005c0000001d, 0x2f00000008000000070000045000000003000000050000001900000014,
    0x2500000450000000030000000500a59172000048500003159600000031, 0xa741000000100000000e0000000f00008293000000130000002700000026,
    0x670000000050000000700000006000a5172000000140000000200007259, 0x384900013a64000000310000002700000019000000040000046000000003,
    0x130000002e0000002f0000004a00000018000000140000316800361497, 0x7618200003849000005710000356800315297003925960000003100000010,
    0x1c000a81420000001400000005000000190000001b0000005c00000396, 0xa250000a842003859600005360800000008000385600000000400000028,
    0x892]),
  (quad 2 6 9 7, [
    0xa72400000018000000310000002f0000001b000005920000005c0000001d, 0x8038574500000000300000007000000060000001c0000001400000004,
    0x7000000020005a306005a390600003850000735180000002900000010, 0x180000001400000004000084500000000300000005086a516200000006,
    0x920000035080000057000031596000000310000002f0000000400000028, 0x5085a616200000014000000070000001b000000190000005c00000a27,
    0x1784000038940000002f0000002e0000001c000000060000000400000003, 0x1c00003840000000070000001400000005000000020000368000368480,
    0x816205386480003914960000002700000026000000060000000300000008, 0x3000000050003956000000004000000280000001b00a6914200000014,
    0x314960000289300000025000000110000000f000000270000000700000450, 0x39600000a2700000692]),
  (quad 2 7 3 5, [
    0x97168130000000d000004810000002600000053000000460000001e00000003, 0x73000004268000049060000001100000840000000070000000600000010,
    0x1c00000006000685200000000400006820000000070000003200000005, 0x853003918940000002f000000250000001d0000001a0009182400000018,
    0x500001963000016380004161800000055000000260000085000003a37, 0x2000086920000003c000000190000001d0000001c0000000400008153,
    0x1a00000672000000190000000800574820000000070000572000000006, 0x14347000000180000001c0000000800000006000043070000000700001364,
    0x8573000143a4700003748000000300000002f0000001d0000001a00000582, 0x800000019000006720000004800000046000041250000003200000005,
    0x25000000240000001c000017420000001a000000060000000200864940, 0x9171300000024000000530000001e00004950000086920000146800003a37,
    0x2000486810000000f006243070000000700000033000000270000000d, 0x917a1300064719000018240000002f00000013000000080000000404a28125,
    0x93000001783]),
  (quad 2 7 3 6, [
    0x683573000000006000000040000357000000046000000020000000700000003, 0x27000000260000001d0000001c00000019000187420000001a00000008,
    0x187420000001a000000080000000600000952000017380000195300003496, 0x400000630000000050000870200187a42000013840000002a00041926,
    0x74000018782000415260000001a00001348000000180000000800000006, 0x1c00000008000000040000340600000006000000020000057000000046,
    0x173800000026000000250000001d00071572000000180000068200000019, 0x1582000018240000001800000008000000040000000600003a3700001475,
    0x1e0000430700000007000081630000000600468560000419260000001a, 0x19000000180000001d0000001c00000004000000020000000500008630,
    0x500000004000486800048638000081963001536380000004400000026, 0x700000002000048500000001c00000008004853500000000200000007,
    0x7a720000182500000048000013640000001a000000080000000500004307, 0x1434700000018000000080006482000000007000006200000000500008630,
    0x200000046000041260000003c00000006000019520000001c0000001a, 0x270000001d00000019005187820000001a0000001c0000000800000007,
    0x1a0000000800006820000000070000085000002693000000230000000f, 0x19520034159600000031000000270000001d0000001c0000001800041526,
    0xf0000000d000916130000002300000053000000460000001e00004960, 0x9300000168300916a130009485100017274000000110000000e00000010])]

private theorem checked80 : checkBlock block80 = true := by decide +kernel

private def block81 : List (Face × List ℕ) := [
  (quad 2 7 3 8, [
    0x3704000000040000001a0000000200000034000000190000000700000003, 0x540000002e0000001d0000000800000006000006300000000500003570,
    0x400003506000000280000001d0000001800003a460001378400137284, 0x516341800000012000000100000000e00000027000000060000063000000005,
    0x3400000019000005700000004600000a52000005800039149500005961, 0xa5200468580000018240000156200000018000000040000000800000002,
    0x75020000000200000840000000070000000600000030000000040000001a, 0x700000002000000080000001e00000730000000440000000800000005,
    0x2000000060000793000047950000037940000002e0000056200000018, 0x9617572000000180000001c0000000800000007000736300000000500007502,
    0x357900008a41000182840000002900051617000000110000002f0000001d, 0x500000004000000080000001c00000018000000070000001900000730,
    0x189520003414800351496000000440000000e000000270000001d00000006, 0x89420000001c000000180000000500000570000000040000000600000008,
    0x460000478000003749000314960005371900000060000000310000001d, 0x807358630000000050000001800008305000000140000084000000007,
    0x89520003149600002693000000230000000f000000270000001d0000001c, 0x600000005000000040000000200008183000000080000430700000007,
    0x120000000d00000011000000060000000500000680000013860000001c, 0x817830000002400291894000143470000002f000918140000000e00817283,
    0x817a28300064a7100004719000143470064a5710000002f000000130000001f, 0x14347001827840008178300000044000000100000000f0000002f00000027,
    0x1434700000018000000060964852000000004000096200000000500859630, 0x30000000110000002f000143470000004800000032000015260000001a,
    0x1568000a8942000000540000001800000012000000060000062000000005, 0x5000086300000001e000143570000001900143a4705143a1700018284,
    0x8172830000001f0a3182350000000d0000003500000039004863600000001a, 0x800031895000047910002418600000580000000300000000800000010,
    0x24000000230000001d0000001c00001562000000180000000400000002, 0x8183004869600015896200013a3600081783]),
  (quad 2 7 3 9, [
    0x1393500000023000364700000002500000005000000340000001900000007, 0x560000000040000000606a82703000000030000001f000000330000000f,
    0x390500003670000008930413929500086931000014680000002400000008, 0x357000003704000000040000001a00000002000009520000003400018a52,
    0x1800003137000004600000001c00000008000000050000000300000006, 0x2f000000250000006100000011008a690200003506000000280000001c,
    0xa720000089300058269000086910000005b000082490000003100014347, 0xa5710000a7140000000e00000013000475290000001d0000004500000031,
    0xa7200000a710007a813000026970000003b0000000f0000000d00000010, 0x2f00000005000143570000001900000025000000610000001100000794,
    0x2a4700006902000085910000003100863730000000060000000400000002, 0x13000046290000001d000000450000003b00000a720000089300008630,
    0xa7200000a7100002597000000310000000e0000a6710000a4150000000f]),
  (quad 2 7 4 6, [
    0x110000002f000003470000004800000470000000460000000700000004, 0x45081394150000000f0000003200000034000084500000002300000025,
    0x3400000000200008630000000050000004600003a4700053a1700008792, 0x700000006000006700000374000001924000000520000000800000006,
    0x1c00000008000863400000000200000005000004600000000300005307, 0x1c00000008008463400000000200000007000000050000000300008164,
    0x700000002000053070000004800000031000005260000001a00000630, 0x1c00000028000000060000359600007a72000536070584792000000052,
    0x1a00000682000000190000000800000007000000030000000500001384, 0x180000000200000940000004600000003a000000260000001d00018742,
    0x512600005960000594600000003c000000080000001a0000000e00000347]),
  (quad 2 7 4 8, [
    0x110000002f000003470000004800000470000000460000000700000004, 0xd0000000f000000130000828400000012000084500000002300000025,
    0x8630000000050000004600003a4700053a17000586910058649100006913, 0x1900019824000015620000001800000008000000060000034000000002,
    0x530000000f05361417000000110000002f0000001d000089520000001c, 0x1800000002000000540000000e00000670000037400031989400013936,
    0x1c0000000700000620000000050000000300005306000000060000001a, 0x51280000578000057480000058910000004f000000290000001d00018952,
    0x70000001400000019000013640000001a000000180000052800008284, 0x500005307000000070000034700005720000031750000047000000046,
    0x59200005792000051260000001a00000018000005280000002a00000006, 0x1200000026000005280000001c00000003000000020000818400000008,
    0xf029813640000001a00095731000000100000000e0000003a00000931, 0x95000008184000000080000096000096360000008510000001100009253,
    0x17a42000005280000002a000017420000001a000000060000000200000003, 0x51620005862000000014000000180000002a000000480001535700000019,
    0x52800000562])]

private theorem checked81 : checkBlock block81 = true := by decide +kernel

private def block82 : List (Face × List ℕ) := [
  (quad 2 7 4 9, [
    0x5e000031470000002f0008a6020000001900000048000005290000001d, 0x1c00000008000000030000000500000006000000180000000400008294,
    0x450000002f0000005e0000a672000003470000089400000460018a6942, 0x2704153617000000110000002500000007000053070000004800035269,
    0x3569000003470000a814000536070015363700000951000000330000000f, 0xa7200000894]),
  (quad 2 7 5 8, [
    0x13a235000000230000003b0000000500000628000006200000003400000019, 0x192460000000e000000080000000600000010000000270000000700000011,
    0x8000089420000001c00000007000068200000004800013a3500000571, 0x2693000000230000000f000000270000001a000000040000000300000006,
    0x4800000470000000460000000700000034000003570006350700391496, 0x600846340000000020000002300000035000000250000001100000039,
    0x63a170008363900098235006a8902016a89620000001c0000000808463740, 0x615280000001c000000060000000400000002000000320000004600003a57,
    0x62800000570000063800035145700000026000000230000001d00000018, 0xa52]),
  (quad 2 7 5 9, [
    0x3300139235000000230000003a00000005000006200000003400000019, 0x100000000e046315170000001100000047000000070000680300000046,
    0x1d00000007000068200000004800013935000008400000074100000027, 0x23000000080536846000000003000000060000001a0000001400008a42,
    0x390500000a7200063507000061820037145800000030000006310000000f, 0x3500000033000000250000003900000032000000340000035700000629,
    0x9520000318500000895000082950000057000000046000a617300000007, 0x629]),
  (quad 2 7 9 4, [
    0x57200000018000000040000001c0000069200000a240000005c0000001d, 0x2f00000008000000070000045000000003000000050000001900000014,
    0x2500000450000000030000000500059172000048500003159600000031, 0xa741000000100000000e0000000f00008293000000130000002700000026,
    0x67000000005000000070000000600005172000000140000000200037259, 0x84900013a64000000310000002700000019000000040000046000000003,
    0x130000002e0000002f0000004a00000018000000140000316800361497, 0x7a618200000849000005710000356800315297003925960000003100000010,
    0x130000000600000010000000180000001a0000002e0000002f00000031, 0x524070007582000000007000004610000000d0005a6710000000f00000011,
    0x84900000a2400000572000007920093a264000058190075862000000014, 0x397])]

private theorem checked82 : checkBlock block82 = true := by decide +kernel

private def block83 : List (Face × List ℕ) := [
  (quad 2 7 9 5, [
    0x1c0a586162000000140000001d0000005c000061720000004800000019, 0x39700000a6200003a7400003749000315680000002e0000003000000031,
    0x85900000851000048500000004b000000250000000f0000000500000672, 0x250000000f0003a2850000461700000033000068030000002500000039,
    0x31000005920000005c0000001d0000085900004851000008500000004b, 0x1300000027068537190006a47100000025000000110000001300003749,
    0x2f000000140624a3070000000700000025000000230000001100068419, 0xa250000039700001824]),
  (quad 2 7 9 6, [
    0x1800007172000000140000001c0000001a000005920000005c0000001d, 0x147500000026000000250000000700000003000000050000000600000004,
    0x4000000080000001c000a515200000014000000060000000200093740, 0x359747000193a36000014750000002500000024000000050000000300003570,
    0x703957450000000030000000800000006000000040000001800000014, 0xa260007917200000740000039500000196400003a740000003100000030,
    0x800079172000000070000001a00000006000000050000001c0000005c, 0x800000007000000060000000300a69142000000040000001900003708,
    0x14000000020000074000746840000014750000002f000000250000001a, 0x1000000013000817140000000e0000002f0000004a000000280000001a,
    0x40000717200000014005a618200000571003152970002783900000027, 0x692000031480000084000013a46000000300000002e0000002800000019,
    0x39700000a26]),
  (quad 2 8 3 5, [
    0x800000032000007300000001e0000000300000950000000550000003a, 0xd009134150000001f0000004400000006000695200000000400006920,
    0x24000000260000001e0006178200000491000048910004151700000011, 0x13000005610000000e000496710000000f000096310000001f00000010,
    0x648000000026000000050000005500000953000008300007263900000027, 0x7a31016972730000001f0000000d00000010000000120006970300000003,
    0x850200000002000000070000003500019275000000330000001b00000019, 0x6820000095300000951000064070000000400000003]),
  (quad 2 8 3 6, [
    0x41260000003c000007820000004400000026000006300000001e00000003, 0x200046370000000460000000500017953000746800000714800000050,
    0xe00000951000000120000003a00000008084637400000000600846340, 0x60000467000071682000027940000002e00913416000000100000000d,
    0x14850000078200007182000000080000001a000092630000001000000026, 0x92630000001f0000000f0000167300000023000000260000001e00000963,
    0x45000005610000000e0000000600000010000849510000003300000027, 0x700000520000000040000000200000963000462690000279400004a26,
    0x1b00000019000197420000001a00000008057486200000000500574820, 0x80000000700000005000316380043161800000033000000260000001d,
    0x5200000620000000050000156800000782000715180000005400000044, 0x1d0000001b000000080000000700000004000097420000001a00006920,
    0x1792730000001100913815000096310000000f000000260000001200000010, 0x1d0000001b000000080000000700071618000095610000002e00000012,
    0x83000004126000007820007484000001852003516380000004400000026, 0x2e0000003c00000782000053600000001a000000040000916300000006,
    0x700000620000000050000000200000560000019460005191600000044, 0x43080000000800001852000015270000001b000007820000001a00000008,
    0x100000000e0614351800000012000000300000003a0000000700000005, 0x96300007168200791813000974510000000d])]

private theorem checked83 : checkBlock block83 = true := by decide +kernel

private def block84 : List (Face × List ℕ) := [
  (quad 2 8 3 7, [
    0x58462000000005000000020000005500004127000000460000000700000003, 0x7200000003e000415270000002a00001926000000520000000800000006,
    0x30000000110000001b0000001900000008000000050000350600000006, 0x2000006300000001e0000467000018953005716920000174800081914,
    0x1d0000001b000000180000001900000005000005700000000400000008, 0x50000852000000004000081820000000800003a64000000310000002f,
    0x310000002f0000001d000007420000001a000000180008168200000019, 0x800000006000085200000000400000046000000070000001e00003a64,
    0x440000000e0000000f000000450000001d0000001a0000001900000018, 0x600000004000000020000000800000019000000340000057000003794,
    0x58006981592000014860003196400000030000000260000001a00000018, 0x500000019000000230000002600000032000000020000073000000692,
    0x1a04361518000000120000000f00000006000005200000000400009305, 0x4162700000034000006200000000500018963000314960000002700001742,
    0x3e00000033000000230000001f000092350000000d000000260000003a, 0xa3100264368000429060000004400086941000000120000000e00684720,
    0x2300000012000000060006952000000004000069200000000800018963, 0x1b0000001d0000002e0001896300189263000096310000001f00000026,
    0x400009173000000070000412708a61782000007810000004400041527, 0x1800014358000000190000000800085350000000020000000500000006,
    0x43080000000800013a3600000024000000230000001d0000001b00001562, 0x1d0000001a000000180008168200000019000000060000000500000002,
    0x3a00000055000005700000963000153a3604153a160000004500000024, 0x1436248000000300000000400000002000000080000001e0000000500000681,
    0x637000931815000796310000000f0000000d000092460000000e00000044, 0x80000000e00000013000000240000000f000916730000002300004960,
    0x6700000059100916a730000249600000027000007310000001004362508]),
  (quad 2 8 3 9, [
    0x68020000001b00000005000006800000003a000000190000005500000012, 0x4000000030000001b0000000700063780000000440006850200000002,
    0x4900000005000093050000003400000852000064800002614800008520, 0x4710000923600062803000000460000000d00000044000000300000003f,
    0x3400000019000000050000000800009a52000938050019383500000581, 0x1b000000020000000500000019000000030004315800019a5200001375,
    0x52000000004000000020000001e00004358000049050000680200016842, 0x400000620000000050000435800001825000000190000000700000005,
    0x69200000000800000003000000190000003a00000830001643680000001a, 0x41517000000110000000d0000001800000007000000060006952000000004,
    0x8300000963100000035000000260000001e000007300351623800000039, 0x61730000000700000035000914150000000f000000230000085200000034,
    0x6810000345900a681820000000800008520000000040000001b00000011, 0x1b000000180000000400000002000000080000000500009a520000005f,
    0x700000006000000040000058009318a150000000f0000000700000011, 0x362380000748000000026000000060000001a000005800000578000003850,
    0x26000007300000003f0000002400000450000000230000000f00000780, 0x40000000e0000001300000011000000250000000d0000001e00007481,
    0x4729000000600007181300008591002a4147000429060000000800000006, 0x3a0000000e00000003007a96130000000d000000550000005400000010,
    0x78100a429460000435800004905]),
  (quad 2 8 4 6, [
    0x180000001400000348000071820000005200003506000000280000001a, 0x971520003189400000964000000300000002f0000001d0000001b00001824,
    0x3529600000060000000060000003000000040000000180000078200000526, 0x8614200000004000008420000001b00000002000035960000096400007914,
    0x34800003507000091640000002800008142000000040000530800000014]),
  (quad 2 8 4 7, [
    0x1a0000000200003164000000280000001d000003400000001800000004, 0x270000001b000000080000046000000003000536700000000500000006,
    0x3480000537000005702006157920035149703189264000000100000000e, 0x3748000000300000002e0000001b000000020005a7020000001a0000003e,
    0x3e00000527000013640000002a000000180000000e05a7980200003569, 0x300086182000000080000001b00000002000007400000002800005720,
    0x18000051270000048000861782000015260000001a0000000600000005, 0x30000000700000348000057200000003e00000527000013640000002a,
    0x1535800000019000053080000000800004670000463700000004600000005, 0x3100000018000000120000000e00000045000005270000002a00000052,
    0x5000053080000000800000003000091740000047000913a7400002596, 0x3900000019000005270000001b00000005000006700009474000000006,
    0x685791000000450000000e00318285000000330000003b0006141700000011, 0x86300000145700068591])]

private theorem checked84 : checkBlock block84 = true := by decide +kernel

private def block85 : List (Face × List ℕ) := [
  (quad 2 8 4 9, [
    0x53080000000800000026000000300000074100000010000000120000000e, 0x5000000020000003e0000003a0000002400925306000000060000001a,
    0x2738000493050000000500000003001493750000001b0000000309a75152, 0x260000000f0000000d0000001300000029000000240000258600000348,
    0x48100297173002a41850000005502971673000000230000001e00002638, 0x7000013740000001b00000520000000040000001800007a4100057a71,
    0x1900a913740000001b0000002f00000672000000190000000500005820, 0x5e00006307000000070000000500005162000000060000001a00000672,
    0x1d0000000600000005000051270000001b002a91640000002800000030, 0x1a000008410000004a0000001800000348000005290002a96400035157,
    0x800000007000000050000356000000004000851520000001400000019, 0x6000000240000a2360000003d00000045000000600000005e00035960,
    0x4a29060000002a000000020007593000005308000000080000730400000004, 0x59610000003d0000004500000029000003480000052900000793000a2936,
    0xf0000000d0000001100007239000000270000001d000005290000005e, 0x92794000058290000a682000a282500000023000000190000001200008631,
    0x17420000002a00000018000000040000003e00000010000005290000005e, 0x92940009289400005729]),
  (quad 2 8 5 7, [
    0x80000001b000000070000000500000627000006200000003400000019, 0x3000007800073648000000018000000040000000300000006008a6182,
    0xa617420000001a000163480000001800000008000000060000000700000046, 0x70000084000084740000314860016374800000030000000260000001b,
    0x49000000230000000f00051417000000110000002f0000001b00000830, 0x1b000000320000003a0000000f000000340000035808913a1500063839,
    0x6383000000007000000320000001b000000310000001d0000001100006370, 0x1a000000020000001d0000385000007408000000080000000600000026,
    0xa52000006270006a7020000748000000026000000080000000700000006]),
  (quad 2 8 5 9, [
    0x400000046000061720000000700000005000006200000003400000019, 0x6000183640000001a0000001800000008064857200000000600648520,
    0x700000046000000030000380500000570000019260000005200000008, 0x700000840000847400001634800000018000000080000000600006172,
    0x6000163680000001a0000000800000006000000040000083000006172, 0x16373800000026000000230000001d00000018000015260000001a00000008,
    0x6850200000002000068020000001b00000034000006290008573000351457, 0x317500000580000819240016856200000018000000040000000800000007,
    0x3580000062900000852]),
  (quad 2 8 6 4, [
    0x1b00000582000000180000000400000724000007200000003e0000001a, 0x6005a7182000000060000045000000003000000050000001900000014,
    0x31526800000010000000080007462000000005000000030000005400000028, 0x94000000946000019250000005200000008000000050071959200000031,
    0x5000000070000001b0000000200000582000000520000003e00000368, 0x38646000000003000035070000000700000018000000050003818500000008,
    0xf037192740000001100000010000000300000001d0000000800000004, 0xa620000072400000461000182350000000d])]

private theorem checked85 : checkBlock block85 = true := by decide +kernel

private def block86 : List (Face × List ℕ) := [
  (quad 2 8 6 9, [
    0x84000003506000000280000714200000004000007200000003e0000001a, 0x600000630000314850000002600000005000000030000005200000030,
    0x800000003000000050000001b00000028000000060000178300000044, 0x7502000000020000003c0000003e00000729000035060000094000000019,
    0x180000000800000007000000040000380500073630000000050000001b, 0x314600017572000000180000000400000840000000310000002e0000001d,
    0x3680000072900000562]),
  (quad 2 9 3 5, [
    0x19000000050000a2750000003300000a5300000a510000005f0000003b, 0xe00000013000008310000001100006470000000250000003200004125,
    0x19036251680000000600000008000625280000001c0000001b00000010, 0x110000000f0000005f000006920000681900000061000000110000001b,
    0x1900000005000000260000000e0000000d000007810000001000000012, 0x50000a81500006279007a648103862739000000270000001b042a8125,
    0x689200000471000000250000001b00000011000000070000412500000019, 0x1b00006820000000070000083100000011000000250000001900006279,
    0x89500000a5300006279043862690000001000000027]),
  (quad 2 9 3 6, [
    0xe000000290000a2460000003d00000a6300000a610000006000000045, 0x41260000001a00000006000000260000000f0000000d0000001300000571,
    0x8500007969200008350000000190000000700000005000725280000001c, 0x8410000a516000000290000000e00000060000007920000751900597a71,
    0xd0000000f000000050000005f00000852000000340000004800000004, 0x17a240068158200000018000053600000000200000006000000100000a235,
    0x60000000500001475000000250000063000000005000000030000001c, 0xd00000941000000120000001000004850000059600000000800000007,
    0xa63000072490000a5160000749100027a7300000061000000110000000f, 0xa64]),
  (quad 2 9 3 7, [
    0x1900000005000415270000001b00004127000000460000000700000003, 0x1e00000019000000270000000d00000049000046700000089200008692,
    0x2a000000040000036000000002000000050000000600000026028a6163, 0x8000006300000001e0000002400028a63000043590000416800001526,
    0x60000000400000a7300008a1300004186000036390000002700000019, 0x70000000200000018000007820000001a000017240000003e00000730,
    0x80000001900007930000000530000003f0000001a0597a80200000008, 0x5000415270000001b0000000700003739000014860000192400000052,
    0x84000000892000847400000001c00000008008473400000000200000006, 0x817240000003e00000730000000060000003400008124000000020000001b,
    0x3409647340000000020000094000000008000000050000000600000892, 0x7368300000000700000850000013840000001c000000080000000700000002,
    0x6200000000500000007000000020000073000000892000013750000001b, 0x862000000005000034070000000700001952000416270000003400000008,
    0x1e00008a53000000270000002300000024000015280000002a00000008, 0x93000004175000005700000495000000008000000040000000600000007,
    0x4006a8502000000020006a8020000001b000003500000001900000005, 0x91530086374000000a730000363900000027000000060005340700000007,
    0x196400000056000000080000000600000007000000040000001b00000032, 0x3600000003c000000060000460800000850000008920000137500000740,
    0x70957363000000005000000080000734000000002000015260000001a, 0x17a85200918a63000094160000003f000000120000001c0000001b00000018,
    0x13460000003e00007520000000040000003c00009163000047080007a802, 0x963000000892000415270000001b00000007000000050004730800000008,
    0x470800000560])]

private theorem checked86 : checkBlock block86 = true := by decide +kernel

private def block87 : List (Face × List ℕ) := [
  (quad 2 9 3 8, [
    0x951000000550000003a0000002400000025000000050000001900000003, 0x700000008000000240000002500000852000000340000063000031475,
    0x63470809681792000015260000001a00000004000003600000000200000006, 0x6810029147500000025000914150000000f0000003a0000005500391475,
    0x200007502000000180000000600000030000000040000001a0000a952, 0x1200000010000005620000002e000007300075a9020175a9520000001c,
    0x1c000000060001428600007a2400000018000079300000000800000941, 0x230000001b000000180000000700947340000000020000000500000008,
    0x7300000003f000007300000094009617592000028530000002500000011, 0x83040000002a000000070000001800004780000000440000000800000019,
    0x1200000005000000230000000f0000a96200003458000000530000001c, 0xa5100000013000000310000004f00027153000469610000005e00000011,
    0x500000023000000240000373900000a740000a8510000a51700000011, 0x340000003200008153000046070000001b000003500000001900000007,
    0x500000950000046070000138500146347000000480004630700000007, 0x3b00000008000000100000001300000027000000120000001f0000001e,
    0x7310000001f000008300001727300004285000647910002418601942a25, 0x600648520000000040000000800064820000000070000003200000027,
    0x485000002a750000003b00000a41000000130000000f000142470000000e, 0x80000001c000000050000058100000051000000120000000d00004185,
    0x5f00016273000000110002418500000008000047280003470800003950, 0x46710000000f00000027000281530000001e00009416000006310000001f,
    0x800000002000485600000000400000007000003500000001900000005, 0x9a2630000001000004a15000043590000317500000060000142470000000e,
    0x84150000001f0000001100000023]),
  (quad 2 9 4 6, [
    0x400a41351600000010000007910000004500000060000000060000001a, 0xa6400000349007158920000001b00003174000000070000000400000018,
    0x180007a8140000000e0000034900007a14000000310000004000003506, 0x3c000000060000052600000a6400013586000379400000002800000004,
    0xe0000034900007a140000003101935236000000240000004000000460, 0x300000004000071280000001c0000001200007480000000260007a814,
    0x40000000e000000450000003c0000001800000a6409617a1300000027, 0x792000003490003518600317a7400000031]),
  (quad 2 9 4 7, [
    0x8a7140000000e0000034900008a1400000031000035070000004a0000001b, 0x460000000070000000300000005000000060000001a0000000400000018,
    0x110000003100008692000003490000005c0000052700000a7400815792, 0x270000000d00000005035142570000000f000000250000003b00000007,
    0x89200000a74000037490000a2740000047102816a63]),
  (quad 2 9 4 8, [
    0x20057a9020000001c000057020000001a000003400000001800000004, 0x3607000038400000316400000006000000050000000700000019057a9602,
    0x3740097158920000001b0000317400000007000000060000001a0000003e, 0x3e000013640000001a000000180000000e000003490000979200003906,
    0x35000000019000000140000002a0000002f000003490000a96200005720, 0x6a90200003850000035070000000600038450000000030000000700000002,
    0x7000000140000002a000000180000000e000005280000084200005306, 0x3585000003849000000310000001b00000008003584500000000300000006,
    0x140000002a000000180000034900000528000013740000582000005162, 0x528000013740000582000005162000358500000002e0000000600000007,
    0x53070000350800038164000000280000001c00000014000007420000002a, 0x528])]

private theorem checked87 : checkBlock block87 = true := by decide +kernel

private def block88 : List (Face × List ℕ) := [
  (quad 2 9 5 7, [
    0x62700001385000000340000062000000005000000070000001b00000019, 0x11000063700000001b000000320000003b0000000f0000003400000892,
    0x40000946000000003000000060000000800000002000069020000001c, 0x1100000a75000031850000089200069702007138140000002f00000010,
    0x7000000060000001000000013000007930000005d0000001e00000027, 0x3845000000032000000070000001b00004297000009610318a28500000012,
    0x35900000952000006270000a275000008920000385000003185]),
  (quad 2 9 5 8, [
    0x600000008000061720000000700000005000006200000003400000019, 0x780007364800000959200091824000000180000001c0000000400000003,
    0x600000470000068020000004600000007000000340000062800003805, 0x1b00001346000000180000000803758450000000030000000200000030,
    0x94100000054000000080000000300381794000139460000002e0000001c, 0x11000005610000000e000000100000000f000000530005846000001946,
    0x68020000001b000009600a283185000013860000001c0000000200000008, 0x1c00000008000374500000000300000006000005700000000400000002,
    0x3590000062800000852000031750068a9020168a96200061528]),
  (quad 2 9 6 4, [
    0x2800000018000000040000000600000724000007200000003e0000001a, 0x300000031019372740000002900000024000000100000002e00000840,
    0x182500000019000000070000000500001485000000260007462000000005, 0x30000094000007182000000080000059200000a4600005a1605971692,
    0x2000079020000001c0000003e00003906000716820000005200000005, 0x318605179692000918250000001900000670000000050000000700000008,
    0x2900000030000000040000350700000028000000190000001800079602, 0xf00000011000000070000063000000005000000030000003103719274,
    0x580000016830000003a0000000500005279000006710516371800000012, 0x369000009620000072400000592]),
  (quad 2 9 6 8, [
    0x84000000028000071420000000400000006000007200000003e0000001a, 0x9400000000800009692000000190000000700000003000000050000001c,
    0x12000000260000001c000000190000001b000000070000000500000003, 0x3e000007280000350600009a16073918140000002f0000001000000931,
    0x75a9020175a9520000001c0000000200007502000000180000314600000004, 0x91837140000000e00000018000000020000005400007502000000280000001c,
    0x94000385960000000080000000509617592000004610000003d00000010, 0x3690000072800000562])]

private theorem checked88 : checkBlock block88 = true := by decide +kernel

private def block89 : List (Face × List ℕ) := [
  (quad 2 9 7 4, [
    0x1a00000018000000040000002800000592000000310000002f0000001b, 0x50000004800000a470000082400000580000a59620005a3060000003e,
    0x3e00000004000000020000000600000003000004500000860200000032, 0x23000009310000001200000026006483800000001c0006478000081724,
    0x19000031570000648000000a470000002f0000000f0000193500001673, 0x18000000080000000600000003000000040086a5020000000200008602,
    0x379000006720000082400083740000819240186a562]),
  (quad 2 9 7 5, [
    0x40000001800000014000007820000001a0000001c0000001b00000019, 0x1938264000000100000000e0000000500000003000000060000074000000028,
    0x138285000000120000000f0000001100008a41000000290053141700000011, 0x32000000050000082500000379007a6182000031470000578000057480,
    0x2000000070000001b0000002501938235000000230000003900000450, 0x38940000002f000185620000001800000011000000060000000400008502,
    0x7000000320000001b00000a5700193835000003790064838000006a17, 0x8502000000020000003500000033000000250000000f000000110000002f,
    0x691859200000018000000040000178400000054006837300000000600000004, 0x69200000379000381850000683000316a4705316a1700000a51]),
  (quad 3 5 7 9, [
    0x470000003b00000951000000330000000f000008300000004900000025, 0x7000007940000005e000000310000001b000425070000000700000005,
    0x2700000697000048500004250700816a1302816a63000000270000000d, 0x83900000a5100496a710000001300000010000000260000003300000a53,
    0xf000000260a7182530000001f000000030000004900000a5300000027, 0x6200000000500000032000000110000000e000000100000001300004258,
    0x500000a510000001c0000000600069520000000040000692000000008, 0x4151700000011000000080000035000000002000005600000000400000006,
    0x475000008390000083100018283000086310000001f]),
  (quad 3 5 8 6, [
    0x734000000002000003600000003c00000006000009300000005300000026, 0x14248000000510000000d0000000f00000007095736300000000500000008,
    0x135700000019000000080007384000000007000000050009181300004781, 0x7520000000040000003c000142480000000e009167130000000d0000000f,
    0x3000000008000000100000000f0007582000000048000013460000003e, 0x400000006000000050000000300000053000009360000056000427608,
    0x11007192530000000f0000000e00000010000000070000035000000002, 0x10007192530000000f0000478000047580000615170008495100000055,
    0x1000000024000000050000478000014926000000520000000400000006, 0x4850000093600000931004176180000001200000006])]

private theorem checked89 : checkBlock block89 = true := by decide +kernel

private def block90 : List (Face × List ℕ) := [
  (quad 3 5 9 6, [
    0x718a2530000001f000000030000004900000a3600000a310000005d00000027, 0x4500000031000000130000000e00000010000000110000000f00000026,
    0x481900004a510000002400000010000000130000001f0000425800000851, 0x72a81530000001e000000250000000d0000005d000004950000a2730018a283,
    0x479100004279004795910000005b00000010000000120000000500000026, 0x120000000e00000010000000110000000f0000a8130072a85300004158,
    0x42790000085100000820000000480000001b00000a420000001d00000031, 0x89300000a36]),
  (quad 3 5 9 7, [
    0xf000018250000001900000007000000110000005f0000000500000025, 0x31008637300000000600000004000000020000002f0000001b0000a415,
    0x200000004000081530000067900000495000062790000690200068591, 0x800374840000000070000000600001824000000480000000700000340,
    0x57482000000007000057200000000600000002000037400000192400000052, 0x35000000390000005d000013640000001a0000000f0000001900000008,
    0x185200000034000000070069572000000006000064080000692000000008, 0x5d0000049500000027000082530000000f000006790000049500491395,
    0x7425290000001d000000450000001200000011000005610000000e00000010, 0x79300000001e0004a30600000006082a715300000005000000030000004f,
    0x85300000793000042690000279400a27174000000070000000400000006, 0xa37]),
  (quad 3 6 4 7, [
    0x200005406000000060000000400000370000000460000000700000003, 0x8000000020000000600001627000018420000001b0000001a00000008,
    0x40046836000018a42000013840000002a00001627000018420000001b, 0x892000086920000003b000000110000001b000000480000537000000046,
    0x1800000008000746200000000500000720000000060000000200008704, 0x918724000000180000001c0000000800000006000000050000001900041346,
    0x86300000000500004507000000070000000600000630000153680000001a, 0x48500000450700000007000000050000000400008163000869300000001e,
    0x80000000700000005000713740000001b00000028000000100000001a, 0x700000005000000060000000400007940000045070000193500000053,
    0x1b0000001900071582000000180000001c000000080008535000000002, 0x500007340000000020000717400000007000000060000085000019375,
    0x54060000001a000000180000068200001357000000190000001c00000008]),
  (quad 3 6 4 8, [
    0xe001792530000000f0000001000000026000006300000001e00000003, 0x834000000028000000040000000700096831000000110000451800000012,
    0x13860000001c000000020000000800000006000000050001795300728184, 0x1a00009263000000100000002600000006000046700000096000046370,
    0x96300001485000031860046957000009704000000040000000800000360, 0x1c00000008004853500000000200000007000000060000000500000004,
    0x13850000001c000003400000000200000052000000060000485000001386, 0x9630000000f0000000e0000926300000010000000260000001e00000962,
    0x734000000002000045080000000800000004000000060000083000005406, 0x1a00000008000000020000084000000007000000050000963000000005,
    0x916300000360000013740000001b00001926])]

private theorem checked90 : checkBlock block90 = true := by decide +kernel

private def block91 : List (Face × List ℕ) := [
  (quad 3 6 4 9, [
    0x1c0413a2460000002e0000001a0000000600000a610000006000000045, 0x30000041460000002e0000315800719692000000190000000500000008,
    0x1a00079692000000190000000300000005000715280000001c0000003c, 0x400007408000000080000003f000009420000001c000000300000002e,
    0x841000000290000000e0000006000000a63007958200000001400079520, 0x1c000000020000003e00000028000a7124000000180000002e0000005e,
    0x94100000012000000100000a562000a5962007a590200057370017a5952, 0x5042a3146000000040000000600000026000000110000000f0000000d,
    0x79400000a6300000a620000749100027a7300000027]),
  (quad 3 6 8 5, [
    0x80000001e000003500000003200000005000009300000005300000026, 0x137500000034000000320000496000006370000413860000001c00000002,
    0x9350000085000094851000000330000002500009451000000230000003a, 0xf0000003300000027006192630000001f000000250000000300000053,
    0x400000006000000050000069100004680000149250000003a00000005, 0x973100000010000415180000001200000007000003500000000200000560,
    0x700000004000000060000001c0000001200097a31000192730000001f, 0x4860000093500000931004167180000056000094850]),
  (quad 3 6 9 5, [
    0x1f0000001e000000260000000300000a3500000a310000005d00000027, 0x467000014a250000003b00000005000006710000000f0000001100000010,
    0x200074940000000080000000600000004000000050007618300004268, 0x614180000001f000006710000000f0000a273000000110000000707496340,
    0x470000a273000000110000035000008124000000020000001b00000740, 0x5000000250000005d00000496000000230000000f0000481900000671,
    0x427900000011000748400000000700000006000000100000003d00000004, 0x35000001825000000480000000700000006000000020000078100052906,
    0xa81913000046910000003b0000000d00000007000000060000000800000052, 0x46891004685910000005b000000110000000f000000230000318500000940,
    0x89300000a350000a81300004691]),
  (quad 3 6 9 7, [
    0x13000000110000a2530000000f0000000300000a310000005d00000027, 0x50000004700000033000008510000a731000000100000000e00004619,
    0x2600000013000000120816a2630000001002514a570000005f00000007, 0x1100000025000046190000095100586961007246790000004f00000031,
    0x42590000003b0000005d00000a3700164a270000001b0000000500000007, 0x1200000011000005610000000e000000100000000f0000a6130000000d,
    0x5610000000e000000100000000f0000002600000023006425290000001d, 0x49600000a37000006930000085100000011])]

private theorem checked91 : checkBlock block91 = true := by decide +kernel

private def block92 : List (Face × List ℕ) := [
  (quad 3 7 4 6, [
    0x9468340000000020000000400000005000006300000001e0000000700000003, 0x84620000000050000004600004680000016270000001b0000001800000006,
    0xa620000003e000163680000001a0000001c000000080000000600000004, 0x110000001b000000040000717300000007000000060000467000004147,
    0x8719130000002600000008073586300000000500000002000145260000001a, 0x1e00004506000006700000094000000008000000050000790200001638,
    0x1b000000040000000700000011000009310000001f0000002700000026, 0x53600000003c000000060000000400007930000071730000427900154a27,
    0x735190000005e0001782400000018000000100000001a0000003e0000001c, 0x1a00000008000000020000000700000005000000060000079200317894,
    0x8164000003600000001b0000192600001742]),
  (quad 3 7 4 8, [
    0x370000000020000000800000004000006300000001e0000000700000003, 0x46000081840000834000000028000016270000001b0000001800000005,
    0x1892530000001f000000240000005100846920000000520008462000000005, 0x4147000049610000001c0000000400624508000000080000451800000012,
    0x47537000000002000000070000000800000730000000060000000400004670, 0x1a005416270000001b0000172400000018000013580000001900000005,
    0x1e0001982400000682000000520000001c000000180000034000000028, 0x135800000019000000060000834000000002000081840000000800000007,
    0x110000001b000000060000000200000008000000450000000e00000018, 0x700005407000007300000818400000380000014860000891300000026,
    0x19000016270000001b0000000800000002000000050000000600000004, 0x80000000200000006000000050000074000008350000013640000001a,
    0x50000917300058360000519260000001a00000018000018520000001b, 0x2000045080000000800000006000097300000001e0000450800000008,
    0x400000002064973700000001b00001926000017420000001a00000004, 0x1800000008000000040000001b00001346000000180000000800007520,
    0x6700000056000015a7200001357000000480000157200001724]),
  (quad 3 7 4 9, [
    0x83400000000200000630000000050000002f000000490000000700000003, 0x424700083740015426270000001b0000000f000000190000000800000006,
    0x27000000350000002f00084620000000050000004600000a7300000894, 0x28590000004b0000001100008294000000130618a7130000000d00618a13,
    0x6000000040000467000004147000008940004134700018a5300001485, 0x172400000018000000050047537000000002000000080000000700000730,
    0x5000000020000000800001582005416270000001b0000135800000019, 0x1a004753800000001a0000135700000019000015720000172400000018,
    0x13750000001b000000020000000500000026000000300000034000000028, 0x18520000001b000083400000000200000007000017480000192400001486,
    0x562000000180000001a0000000808364740000000060000000500000034, 0x8000000060000000500018a520000390500001486000000560000000e,
    0x540700000a52008173940000001d000000180000001a0000135800000019, 0x50000000200008305000000340015425700000039000000110000001b,
    0x73593000000008000000280000000600008a52000839050018393500000053, 0x75936300000000500000008000000020000073000000940000013840000001c,
    0x8000000070000000500075930000013750000001b0000001a00000007, 0x800000820000000070000385000041347000173840000001c00000018,
    0x1100008294000000130000000e000000240000001a0000135700000019, 0x1000000a730000285900004569000000450000003b0000002700005417,
    0x2300000011007596310000000f00000013000759310000001200000731, 0x700000011000000050000000f0000002700028a630002949500000027,
    0x3c0000000600000a730000249600000851004261470000637000000046, 0xe000000120000001c0000734000000028000015260000001a00000360,
    0x47080014724800005417000000110000000d000000130000941600000010, 0x500005407000758200000000700007520000000040000003c00009163,
    0x47080000056000001346000000180000000800758620]),
  (quad 3 7 5 8, [
    0x1c00000006000000080000623800000026000000550000000500000003, 0x1d00000011000000070000001b0000000f000000190000063000000638,
    0x1b0000037000000046000000070000001e000068300000003100000a52, 0x562000000180000001a0000000808364740000000060000001900001527,
    0x4000000460000596200091416000000100000000e000000120000001c, 0x110000000f000000190000134700000018000000080000000600008520,
    0x3500000001900000023000000260000000500000730000005700000005d, 0x62000000005000000320000415700018963000006380008318500000032,
    0x180000001a000015270000001b00000008000000060000000700000046, 0x600068520000000040000640700006820000000070000084000019346,
    0x2495000000270000000d0000000f000000110000001b0000000800685720, 0x460800891713])]

private theorem checked92 : checkBlock block92 = true := by decide +kernel

private def block93 : List (Face × List ℕ) := [
  (quad 3 7 5 9, [
    0x8a2603000000230000003500000049000000330000a2730000001100000027, 0x4600000005000000030000004900000639000046190000045700002935,
    0xf0000001900004670000008950000a815000000470000005f00046370, 0x310000001000000011000641270000001b0000001d0618a7130000000d,
    0x35000000002000005600000000400000006000000050008a70300008395, 0xe000013460000001800000011006415270000001b0000001900000008,
    0xd000042570000000f0000415700001925002817940000004500081714, 0x93000004950000008950000003900000032000000240000001e00000026,
    0xa73000004570008a71300002485]),
  (quad 3 7 9 5, [
    0x61730000001e000000260000000300000a310000005d0000003b00000027, 0x23000046800000095100000012000000100000000f0004a30500000005,
    0x40000000e0000a2630000001000000013000000050000000f00000673, 0x3000000490000005d0000085900000a35000047190000682900000048,
    0xe000006710000000f00000011000000100a7186130000000d00008603, 0x5000000060000001b0000000500000004000000230000001200000561,
    0x1200000010000000110000000d0000426904a281850000094000000008, 0x4970000079300000a35000006730000a7130000426900000961]),
  (quad 3 7 9 6, [
    0x1e0000002600000003000046190000005f00000a310000005d00000027, 0x947340000000020000000400000006000000100000000f0000000500007173,
    0x1300000006000000100000002400004158000047800000001b00000007, 0x260000a6130000000d0000005d00000a3608246369000003600000001a,
    0x4259000046080000035000000032000000050000000f000000230000001e, 0x1e00000023000000120000000e00000010000000110000000f00000930,
    0x4259000008510002a683002a6183004278590000003b0000003100000024, 0x49700000a3600000693]),
  (quad 3 8 4 6, [
    0xe0000000d000097130000002400000053000006300000001e00000003, 0x3c0000078300097a130000467000000055000000050000000f00004248,
    0x1c00000007000000040079462000000005000046800000414800000050, 0x71830000000800000006000013860000001b000006820000001900000012,
    0x79300000000800000004000045060073963000000005000000040000001c, 0x926400000010000000300000002800079630000000050000034000000002,
    0x9640014538600071683000006820000003a000000050000001c0000001a, 0x800485350000000020000000600000007000000050000000400000840,
    0x53600000083000000007000000020000000600004850000013860000001c, 0x36000001926000000520000000800000002000000070000000500000006,
    0x916400004850])]

private theorem checked93 : checkBlock block93 = true := by decide +kernel

private def block94 : List (Face × List ℕ) := [
  (quad 3 8 4 7, [
    0x600000002000000080000000400000370000000460000000700000003, 0x5408000000080046838000001627000018420000001b000013640000001a,
    0x9520000001c0000001900001627000018420000001b0000000600000002, 0x86920000003b000000110000001b00000048000053700000004600000004,
    0x120000001c000000080638573000000006000000050000000200000892, 0x630001892640000000f000004610000000d000000100000000e00000011,
    0x1100189264000000100000000e00000018000000080008572000000006, 0x413480000001800000006000946200000000500000920000000080000003b,
    0x70000073000000006000000040000890400001782000015260000001a, 0x1a00001724000000180000135700000019000000050000000200000008,
    0x7000000460000001e000796300000001e000079300000000800475380, 0x1a00001357000000190000000800864720000000060000917400000820,
    0x200000005000081830000000800000004000000070000540800000730, 0x68000648380000617280000001c00000019000013640000001a00000006,
    0x2a00001346000000180000000800048350000000020000000600000005, 0x5200000000400000028000086300000001e0000450700000a4200014527,
    0x6145270000001b00000019000013640000001a000000080574862000000005, 0x81830000001c0000000800000005]),
  (quad 3 8 4 9, [
    0x1c00000046000061730000000700000005000000250000002400000003, 0x57004638580004173480000134700000018000000060000000400000008,
    0x1800000004004693600000000200000007000000080000001e00004805, 0x700000630000000050000000800006930000061730004696000001347,
    0x19620000001c0000001b0000001900000006000000040000000200006830, 0x6000097020000003c0000003000000012000016280000001c00000380,
    0x1c00000012000007400000134700000018000000070746934000000002, 0x6810000003a000000050009752000000004000094060000972000000006,
    0x270000001e00000023000000120000000e000000250000063000001682, 0x6000000070000001100000741000000100000000f0000461700000033,
    0x11000000130000073000000691000041750004795000000008004a2506, 0x600000004000006810000293500002673000000230000000f00000831,
    0x4859610000003d000000100000002e00000029000017240000001800000730, 0x7963000000005000003400000000200007930000000080000929400514296,
    0x7300000000600000002000000080000000500002673000000230000000f, 0x54180000001200000a510000929400000013000063800546171800000012,
    0x2545800524607015246270000004b00000007000000230000001100000010, 0x697310000001f0000693100000012000048150000000f0000000d0096a741,
    0xe00000010000000270000057100000047000062730000001100006273, 0x2300024895002483950000005f00004157000000390000001e00000012,
    0x73000000006000000020000000400000008000000050000000f00000673, 0x1e00000023000000120000000e00000024000461480000638000000052,
    0x485600000000400000007000000050000000f000000130000002700008153, 0x10000006810000000f000000110000001300045259000046070082a904,
    0x2816300004850000425070004835000000019000000070000001e00000023, 0x700000011000000230000929400000013000054180000001200005891,
    0xe000000120000000d000254580000089100004607000928940000002f, 0x70000000500000011000006310000000f000094160000001000000013,
    0x11000000230009a2630000001000047248000281530000000800042507, 0x84150000001f]),
  (quad 3 8 5 7, [
    0x2f00000019000013470000004800000046000000070000000500000003, 0x513a1700086a4100000025000000130000000d089314150000000f00000011,
    0x270000001e0000000f0000001900000630000005700008169200013a47, 0x42580000000f000000530000001e0000693000004a510091427500000033,
    0x310000002700000025000000130000000e00000010000000110000000d, 0x400000006000000050000073000000458000098130000057100000045,
    0x1b000000180000001a0000168200000019000000070000035000000002, 0x700000620000000050000003200004158000047800004758000017374,
    0x53013892350000000d0000001b00009275000000110000003a00064820, 0x230000000f0000002700091375000000340000001e0008168300006418,
    0x46070000640800002693]),
  (quad 3 8 5 9, [
    0x9a6300000639000000270000002400000025000000050000001900000003, 0x250000000f000006300003147500000570000068020000004600000007,
    0x182530000000f000000250000000700000005009142950000485100000033, 0x13a47000000250000000f0000002f00001347000000480000004600001853,
    0x7000000080000001e00000024000000250000000f0000063000000570, 0xf00000025000000230000683000004186000093950000162700000034,
    0x1e00000013004695610000000e00000011000000120000001f00004815, 0x69310000627300046961002641480000001b000000050000000400627173,
    0x45800000853000092950000461700000033000082530000000f00000025, 0x120000001f0000001e00009a6300000639000000270000002400000023,
    0x4850004a25070004835000000032000000070000000e0000001300000011, 0xf00008153000006200000000500000032009a81630000428600000581,
    0x46070000640800004a510000427500000033006817130000000d0000001e, 0x458])]

private theorem checked94 : checkBlock block94 = true := by decide +kernel

private def block95 : List (Face × List ℕ) := [
  (quad 3 8 6 9, [
    0x4400000053000005810000005100000012000007300000003f00000024, 0x5102719a530000005f0000002300000005000741280000001c00004780,
    0x230000001e0007263900000027000000110000000f0000000d0000003d, 0x3f0000073900000681000074910a82718300462568000000310000002e,
    0xf0000000e0000001100000010006172730000001f0000002500000003, 0x400000005000047810004758100004805000148250000003900000005,
    0x3000041516000000100000000807486340000000020007484000000007, 0x2300001925000000520009634000000002000009400000000800001348,
    0x731000013850000001c000069200000000800000019008172530000000f, 0x46800000739]),
  (quad 3 9 4 6, [
    0x3d00000841000000290000000e0000000600000a610000006000000045, 0x180a2451260000001a000000110007a6310000000f00007a3100000013,
    0x2a0000001b0007a304000000040000003100000029000728930000004f, 0x1a00000004000009410005a782005a718200075820000000140000001a,
    0x379400007159200000031000000070000000300000005000000080000001c, 0x100000006000000a64000000480000000f00000005000000260000000e,
    0x18000000040000001b0000001d0007a8140000000e0000759100000031, 0x5200000005000000040000004000000026000000060000002400001572,
    0x79300000a6400000a6200004506]),
  (quad 3 9 4 7, [
    0x45161700000011000000250000513700005370000000460000000700000004, 0xe0008a6310000000f00008a310000001300018a24000000310000001b,
    0x89300051637000013860000001c00085350000000020000000600000010, 0x80000000600000340000000020000863000000005000000250000004a,
    0x180000000e00000a740000089300005237000037400000192400000052, 0x1a00000a7400000941000057200000003e0000002a0000002900000031,
    0x5a6200000a610000006000000010000053060000000600a3717400000028, 0x20000003e0000002900000740000000280000a3740000002a00005780,
    0x70000a2740000001100095a6200057370005736700000513700000046, 0x859020000367000053137000000460000000200008502000000180000004a,
    0x130000001200000010000086310000000f000051370000002500000018, 0x8930018a2640048696100082793000015260000002a0000000600000024,
    0x560000000600000010000a72740000002900000031000000180000000e, 0xa3740000a7420000002a0000006000000a7400005a160000578100035960,
    0x4500000006000004500000000300000005000000070000001b0000001a, 0x70000a274000000110005a78200a39174000031570003546900513a16,
    0x857020000367000053137000000460000000200008502000000180000004a, 0x800046360000000020000000500000025000000030000000600000018,
    0x46000000893002451570018a2840008693100000012000086310000000f, 0x5137]),
  (quad 3 9 4 8, [
    0x460000057020000003c0000000600000340000000180000002f00000004, 0x452580000000f000052380000748000000026003182640000002900000028,
    0x4527158000192360000000d0000000300085350000000020000000500000010, 0x60000002e00000682000000520000001c000057020000001a00003164,
    0x6800000001c00000012000000070000000300000005000000080000001a, 0x2000084500000000300000470000058020000004600000007009a3164,
    0x1a00001358000000190000000800000006000000520368474000000006, 0x800000002000000060000063100000035000000230000001d0000001b,
    0x359700009a1400000031000000120000001c0000001a000158520000001b, 0x6470000000460000000500000019000058020000001b0000317400005360,
    0x300000008000000070000572000000006000000180000000e00000670, 0x13640000001a0000001900001627000018420000001b0000000500357470,
    0x490000001b00000019000013640000001a000000050000000300000008, 0x700579620000000050000000300057920000000080035748005361417,
    0x280000001a00000a62000617280000003e00000019000013640000001a, 0x57470000000030000000d0000004400000006000053060000003e00000029,
    0x280000002a00a3718400005a6200053906015392360009179300000024, 0xa9630052a4060000003f000000130000001d000000450000002900000740,
    0x28000000080000a284000000120000002f0000a38400005a7200054729, 0x29000003800000512700000681000036800000003a0000000200000740,
    0x600000002400005a71000254690000002400005419000000130019a264, 0x74840000000070000000300a27184000000080000001a0000001000000006,
    0x794000037174000000280000001a0000001000000740000007810007a903, 0x1c00000005000000600000523800000051000000120000000e00091516,
    0x700000006000000260000045000000003000526380000395000000055, 0x354690000002400000018000000060000490600475850000015270000002a,
    0x6810000000f000000130000000d00000741000000290000578100029a64, 0x73000152457000000230005240700000007000000060000002400000010,
    0x230000002400000010000096310000000f000092930000001300028164, 0x18520000001b00008340000000020004250600000006000000070000001e,
    0x10000000110000000f0000a28400000012000927930000417500152a27, 0xd0000541900000013000026730005240700000049000964610000000d,
    0x927189300152637000000250000000700000008000000240000001100000010, 0x2e0000001800000060000006810000a7410009279300a2818400052607,
    0x95160000001000000006])]

private theorem checked95 : checkBlock block95 = true := by decide +kernel

private def block96 : List (Face × List ℕ) := [
  (quad 3 9 5 7, [
    0x390500083630000000050000003200014627000000340000000700000025, 0x8a250000003b0000001b0000045900008a150000003b0000001b00000011,
    0x1f00000459000082930000005d00004617000000330000460700000459, 0x637000a82630000293500042905001429250000003a0000000500000023,
    0x893]),
  (quad 3 9 5 8, [
    0x600000470000068020000004600000007000003500000001900000005, 0x1a00000008000000030000460800000008037584500000000300000002,
    0x200000052000584600016858200081724000000180000001b00001368, 0x5700000002f0000001e000068020000001b00001386000009420000001c,
    0x60000000400000008000a318500000055000031750000369700000061, 0x60000001c000000180000001b00005780000062380005748000000026,
    0x600000002000000040000002600000580000819240039585000000007, 0x68310000004900000450000000230000000f000006380000623800009730,
    0x13000057810005748100000051000000100000000e0000001200000459, 0x852000000004000000070000001900000046000000250000002400006419,
    0x24000000260000003f0000a28500000581000264690000360700082904, 0x7481000024570000002300974841000000110000000e07a916130000000d,
    0x230000001900000459000004510000683000000049000000230000000f, 0x62730000640700000049000000350000137500000034]),
  (quad 3 9 6 8, [
    0x84000000007000000050000000400000006000007300000003f00000024, 0x800000950000013850000001c00000002000000080000183500000049,
    0x260000003d000142460000002e0000001a000000400000001c00000940, 0x73904000758300000001e00000004000003800000001c0000000800007481,
    0x1100917293000000130000002600000012000000100000003f00000738, 0x12000000510000000e0000089100847591000000230000000f0000000e,
    0x46856000000004000000070000000500000008000000230000001300000011, 0x26000009410000001200000951000958510002745900a2418600082904,
    0x7380000073100004960000495600000002e0000001c000000080000003a, 0x469]),
  (quad 3 9 7 5, [
    0x1b0000000700000005000006930000005d000008300000004900000025, 0x46710000000f0000002300003185000000320000a3570000035000000019,
    0x83500049296000000130000001000000012000000260a6281630000001e, 0x467000000a57000148250000003900000005000000230000000f00000049,
    0x130000001b00000019000000050000005f000000330000001100000693, 0x13000000230000001b00a2912500000019000a29250000003100638419,
    0xa5700006892000000260006250800846920000000080000000e00618293, 0x479000008350000083100000a51])]

private theorem checked96 : checkBlock block96 = true := by decide +kernel

private def block97 : List (Face × List ℕ) := [
  (quad 4 6 9 7, [
    0x250000047100000047000000110000000400000a410000005e00000031, 0x5361900000013000000190000001a00008340000000180000000700002637,
    0x130005a307000000070000001b05a426070003a2840000a74100000029, 0x140000001a0000003e00000029000000280000002f005387190000003b,
    0xe0000005e00000a47000009400000078200075920000058920000001b, 0x67000000005000000070000000600000030082a31640000002800000004,
    0xa51260000001a0000003e0000002a0000002800005168006953700000001b, 0x5287290000001d000000110000001b0000002f00000010000009400005a782,
    0x59600000a4700000a42]),
  (quad 4 7 5 8, [
    0x800000007000189240000005200000006000000070000000500000004, 0x6507000813850000001c0000034000000002000084500000000300008185,
    0x97a410000002900009741000000100000561800000012000000110000000e, 0x1b00000025000059610000561800000012000000100000000f00009274,
    0xf00000a410000005e0000083000000740000085020000002800000007, 0x11000009610006274800a2892400000030000000120000001000000011,
    0x200000005000000080000001c00000052000000070000651700000061, 0x4637000000046000000050000000300000962005637080000835000000006,
    0x180000001a000000060000934000000002000000050000000800004670, 0x91740000047000005608009173740000001b]),
  (quad 4 7 5 9, [
    0x600165237000000250000001b000000050000004a0000000700000004, 0x11000053700000001b00000a7400001946000000540000095000000008,
    0xe00000471000816130000002300000005005142570000000f00000025, 0x2700000013005964610000000d0000001200000011000000100000000f,
    0x249600000027000004510000000d0000005d000000110000596100002497, 0xa740000a3740000001b000000190000001a000000310000002900000a73,
    0x200008502000000180000004a00000007000000110000094100006517, 0x2653137000000460000000f0038a28400000012001859520000001c0000001a,
    0x13000084510000000d0000000f0018a264000000100008590200000681, 0x10000a72740000002900000031000000180000000e0000a27400005619,
    0x30000001b00000a7400005a1600005781000359600000005600000006, 0x6300018a3840000001c0000000800000006000638300000000700000005,
    0x110000a374000056290000192500001672000000190000003400000032, 0x1856200000018000000020000000800000006000000050000004a00000007,
    0x130000001d0000001c0000000500000006000000180005315700005960, 0xa274000051570000a7410000002900005619]),
  (quad 4 7 9 6, [
    0x5a3060000003e0000001a000000300000000400000a410000005e00000031, 0x2600000010000517920000002e0000001a0000001800000006000a5962,
    0x28000000300000000e0000005e00000a4600000048000000050000000f, 0x579100025a360000004500000010000003600000001a0000003e0000002a,
    0x1d0000001000000011000053700000001b000000280000000400000940, 0x190000001d0000002a00007174000000280000001a002a318400527829,
    0x59700000a4600000a4200005a720005a672000009620000001c])]

private theorem checked97 : checkBlock block97 = true := by decide +kernel

private def block98 : List (Face × List ℕ) := [
  (quad 4 8 5 7, [
    0x23000000110000000f0000001900000034000000070000000500000004, 0x91750000001c0000000800000006000000070000069200046a7100000061,
    0x1a000000310000003e000000070000828400000012000000110000000e, 0x28000000080000001c0025613700000003000a79420000002a0000a742,
    0x82718400000031000000280000002900005617000009300000074000009502, 0x2f000000270000647100000047000000110000000f00008a4100008284,
    0x7308000000080000074000000006000083840000001c0000001b00000007, 0x130000000d00000012000000100000001100062a4700562a2700007940,
    0x1b00000007000092750000047100002a37000028530000002600000025, 0x8000583600000001a000000280000000e000083400000001800015627,
    0x50000001b000000480000818400035186000079420000001c00000005, 0x560700000892000086920008912500000019]),
  (quad 4 8 5 9, [
    0xf00000019000539600000000800000006000000050000001c00000004, 0x2400000008000000070000000300000006000000180000001b0000001a,
    0x93950000001d000000520069157200003164000004600000193600061713, 0x390600003740000a31840000000800000006000000020000034000000018,
    0x120000001300000841000000110000000f0000000e000007820005a802, 0x4510000003300000025000024690000002400000010005864810000000d,
    0x1300000012000000290002a935000007930000005d0000002700000023, 0x110000000d000000130000246900000024000094510000000d00009295,
    0x651800000841000092950000049100529406000000520000000600000024, 0xf0000001100000740000000280000001900000008000000120000002f,
    0x6947100002963000000260005240600000006000000100000000d00000671, 0x3a0000001d00000013000000110000000d0000000f0019a26400000010,
    0x290000561900000013000000100000a284000094610000a92500005158, 0x152926000000520000000600000003000000020000002a000000280000a841,
    0x178300000044000000060009363000000005000000080005290600085730, 0x74100000029000000120000000e0000078100a271840000512700000930,
    0x2738000000260000002300000010000004810000000d000000130000000f, 0x957a310000005d000957310000001000000051000092950000945100000033,
    0x84000005a720000003f000056290000001d0000002a000000280000005c, 0x130000000d00000010000000110000000f000000120000578100005258,
    0x9461000027380000003f00526307000000070000001b0000247500000025, 0x70000001b00000025000000130000000d000000110000001000000851,
    0x561900000013000000100000a28400069471008256390000003500005307, 0xa27384000004600000003c000000060000001c0000002e0000a84100000029,
    0x781000a2784]),
  (quad 4 8 6 9, [
    0x730000000060000003c00000682000000520000001c0000001a00000004, 0x3e000013640000001a000000180000000e00009396000017240000003e,
    0x7528000079020000001c000015260000001a0000003e0000939600005720, 0x100000003d0000002f0000572900179672000000190007960200000002,
    0x7518000079310000001200007528000008420000002a0000001a00000731, 0x5306000000060000001a000000130079683100000011000796310000000f,
    0x60000000100000000e0000571900000026005261270000000200000007, 0x70000045000000003000000050000001c0000001a0000000600000018,
    0x74100000749000073490000001b00137274000000110000000800005820, 0x5000000070000001b0000750200000018000000060000001a00000024,
    0x3506000000280000003c0000003d0000002e00000730000008400000001c, 0x56800005719000051680019a27400413516000000290000000600000840]),
  (quad 4 9 5 7, [
    0xa72000000480000001b0000056000000004000000060000000700000005, 0x1c0000001a000019250000001900000003005963600000000200000008,
    0x962002514960000002700051416000000100000000e0000956200000018, 0x96000046370000013860000001c00000002000000080000000300005960,
    0x1900000470000003500000192500000052000000080000000200000004, 0xa7200046a7100000061000000230000000f00000011000063700000001b,
    0x1a000156270000001b0000056000000004000000060000000700018a25, 0x1346000000180000000200000008008173940000001d0000001800058360,
    0x800008340000000020000000400000450000000030000596000000370, 0x5962000000560000000e00000562000000180000001a000018520000001b,
    0x3e00000019000013640000001a00000008000000020000000400001486, 0x1b0000000f0000068200000019000000340004835000000a6200061728,
    0x2f000000130628a7030000000300000027000000110000002500000023, 0x1b0000001900000023000000110000000f00004297000613470000a814,
    0x618a1300000027000065290000001d00006471000000250000082000000007, 0x1b000000190002913500000023000004510000003300028a3500041397,
    0x700000019000000110000047000000053000000030000617200000007, 0xa275000013850000185200000034])]

private theorem checked98 : checkBlock block98 = true := by decide +kernel

private def block99 : List (Face × List ℕ) := [
  (quad 4 9 5 8, [
    0x600000470000068020000004600000007000003500000001900000005, 0x120000000e000013460000001800000008037584500000000300000002,
    0x13680000001a00000008000000030319a27500017274000000110000000f, 0x520000000200000008000584600016858200081724000000180000001b,
    0x1100000046000005700000002f000068020000001b0000096000096360, 0x6a1300002468000000240000000d000000120000000f0000002300051417,
    0x4800000029000063700000001b00000007000000060000000800003175, 0x120000001c0036527900008451000000230000000f0000001100000572,
    0x40000001c000a3185000075820000624800000030000091260000001a, 0x120000000e0000000f000013680000001a006397300000000600000003,
    0x5791005794910000273800062903000000260000000d0000001000000013, 0x57910000278300000053000000100000000d000000130000045000000023,
    0x929400816293000000130000002500006831000000490000003300065239, 0x85100000893000007910002846900000024000000110000001000000012,
    0x450000000230000000d0000001300000011000000100000001200005618, 0x49500000003000000006000000080000002600006a710000048100002457,
    0x7238000000510000941600000010000000530000a2850000273800042708, 0x1c00006481000000260000001900000023000000120000000f00007581,
    0x1a00000006094685200000000400946820000000070000092000000008, 0x250002813500000023000004510000003300029a350000178200001526,
    0x682000000007000000350000137500000034000000230000001900006471, 0x62730000001100006407]),
  (quad 4 9 6 8, [
    0x57000003146000000040000750200000028000003600000001a00000006, 0x356000000004000000280000002a00075802000000520000000200000018,
    0x5610000000e000000100000752900517a720000001d0000001c00003804, 0x4800000003000000050000001c00000018000000040000001a0000005e,
    0x80000002600075931000000120000003d000005690000536900746820, 0x290000046000000024000059610000496000024146000493600000003c,
    0x1000007519000037040000002e0000001a00000028000005710000000e, 0x80000001c0000001a0002513600000024000004610000003d00000012,
    0x145700000023000000030000000700007520000000040000001800007182, 0x40000001c00007481000000260000001a000000240000000e00007348,
    0x13460000002e000000240000001a0000724800029a360075393000000008]),
  (quad 5 8 6 9, [
    0x600000470000068020000004600000007000003500000001900000005, 0x80000638000000582000000520000001c000000030000000200000008,
    0x1d00000031000005700000002f000068020000001b000076080000001c, 0x20006a8020000001b000000480000003e000031750000a7240000003e,
    0xf0000672900038164000004600000003c000000060000000406a85702, 0x100000001a000000040000000300000006000000080000000700000019,
    0x1a00000004009364600000000300000006000000080003647000000053, 0x49500002417500000032000000260000045000000023000019520000001c,
    0x4758100000051000000100000000d00091613000000230000002600000012, 0x58100007913000000510000001000000053000004810091681300004781,
    0x1200029a350000005d0000001100000012000000100000000f0000a285, 0x9249600000027000004510000000d000095610000000e0000929600000013,
    0x58100000051000000120000002400000026000000230000001900007618, 0xa2485]),
  (quad 5 9 6 8, [
    0x30000000500003146000000040000001c000003600000001a00000006, 0x340000001b000175820000001800000008000008400000000700000450,
    0x8000a31860000000500039560000000040000001c0000000800000007, 0x7629000a3186029a31460000002e00000012000000100000001100000031,
    0x240000048100000561000917130000003d000000260000001200000010, 0x46000000024000195620000002e000000080000001c0000001a00000460,
    0x58100000030000000040000000500000008000172830000001200000026, 0xd0000001300000012000000110000000f00000010000049600a241586,
    0x1200000013000008510000279300000026000000240000000e00007481, 0xd0000001100009295000000130000001200008a5100029a360000005d,
    0x240000001a000067180000089100002479000027930000005d00000461, 0x13460000002e])]

private theorem checked99 : checkBlock block99 = true := by decide +kernel

private def certBlocks : List (List (Face × List ℕ)) := [
  block0, block1, block2, block3, block4, block5, block6, block7,
  block8, block9, block10, block11, block12, block13, block14, block15,
  block16, block17, block18, block19, block20, block21, block22, block23,
  block24, block25, block26, block27, block28, block29, block30, block31,
  block32, block33, block34, block35, block36, block37, block38, block39,
  block40, block41, block42, block43, block44, block45, block46, block47,
  block48, block49, block50, block51, block52, block53, block54, block55,
  block56, block57, block58, block59, block60, block61, block62, block63,
  block64, block65, block66, block67, block68, block69, block70, block71,
  block72, block73, block74, block75, block76, block77, block78, block79,
  block80, block81, block82, block83, block84, block85, block86, block87,
  block88, block89, block90, block91, block92, block93, block94, block95,
  block96, block97, block98, block99]

private theorem allBlocksChecked (b) (hb : b ∈ certBlocks) : checkBlock b = true := by
  unfold certBlocks at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked0
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked1
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked2
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked3
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked4
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked5
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked6
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked7
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked8
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked9
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked10
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked11
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked12
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked13
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked14
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked15
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked16
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked17
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked18
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked19
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked20
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked21
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked22
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked23
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked24
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked25
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked26
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked27
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked28
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked29
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked30
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked31
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked32
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked33
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked34
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked35
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked36
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked37
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked38
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked39
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked40
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked41
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked42
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked43
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked44
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked45
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked46
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked47
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked48
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked49
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked50
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked51
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked52
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked53
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked54
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked55
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked56
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked57
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked58
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked59
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked60
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked61
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked62
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked63
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked64
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked65
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked66
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked67
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked68
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked69
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked70
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked71
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked72
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked73
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked74
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked75
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked76
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked77
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked78
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked79
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked80
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked81
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked82
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked83
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked84
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked85
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked86
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked87
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked88
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked89
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked90
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked91
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked92
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked93
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked94
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked95
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked96
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked97
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked98
  rcases List.mem_cons.mp hb with rfl | hb
  · exact checked99
  exact False.elim (List.not_mem_nil hb)



theorem quads_certified (q : Face) (hq : q ∈ quads) :
    ∃ code, checkRoot q code = true := by
  have roots : quads = certBlocks.flatMap (fun b => b.map Prod.fst) := by decide +kernel
  rw [roots] at hq
  obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨entry,he,hq⟩ := List.mem_map.mp hq
  subst q
  refine ⟨unpack entry.2, ?_⟩
  exact List.all_eq_true.mp (allBlocksChecked b hb) _ he

end OMA.CycleCover

namespace OMA.CycleCover

open OMA.S_oeis_a394083

/-- A genus-two rotation would give a cover by the unique quadrilateral and
triangles. Every candidate for its quadrilateral has a checked refutation. -/
theorem ten_not_low {g : ℕ} (hg : g ≤ 2) : ¬ HasEmbeddingGenus 10 g := by
  rintro ⟨r,hr,he⟩
  obtain ⟨q,hq,hqr,hfill⟩ := rotation_fills r hr hg he
  obtain ⟨code,hcode⟩ := quads_certified q hq
  let real (f : Face) : Prop := (f = q ∨ f ∈ triangles) ∧ realTell r f
  apply noCover (real := real) hcode
  refine ⟨⟨Or.inl rfl,hqr⟩,?_,?_,?_⟩
  · intro d hd
    obtain ⟨f,hf,hcovers,hr⟩ := hfill d hd
    exact ⟨f,hf,hcovers,hf,hr⟩
  · intro f f' hf hf' hcommon
    exact preservesShared hr hq hf hf' hcommon
  · intro center first rest hsize hturn
    apply forbidsClosed hr center first rest hsize
    intro t ht
    obtain ⟨f,hf,hft⟩ := hturn t ht
    exact ⟨f,hf.2,hft⟩

end OMA.CycleCover

theorem OMA.solution : OMA.R_oeis_a394083_R1.H1 := by
  refine ⟨OMA.A394083.Positive.N8.embedding, ?_⟩
  refine ⟨OMA.A394083.Positive.N10.embedding, ?_⟩
  intro g hg
  by_contra! h
  exact OMA.CycleCover.ten_not_low (show g ≤ 2 by omega) hg
