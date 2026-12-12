import Mereology.RepresentedHistories
import Mereology.ReverseFormula

namespace Mereology

open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4

namespace RepresentedProfiles

noncomputable section

/-- A represented class of exactly the admitted raw labels. -/
structure Admission where
  valid : Cl
  correct : ∀ q, N.inClass (E.encode q) valid ↔ H.admitted q

variable (K : Admission T E H)

abbrev Token := N.Ordinal ⊕ Label H

def tokenCode : Token T E H → U
  | .inl i => E.encode (T.ordinalFrame.zero,i.val)
  | .inr a => E.encode (T.ordinalFrame.succ T.ordinalFrame.zero,E.encode a.val)

theorem tokenCode_injective {a b : Token T E H} (h : tokenCode T E H a = tokenCode T E H b) :
    a = b := by
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd (E.injective h)))
    | inr b =>
      exact (T.ordinalFrame.succ_ne_zero T.ordinalFrame.zero
        (congrArg Prod.fst (E.injective h)).symm).elim
  | inr a =>
    cases b with
    | inl j =>
      exact (T.ordinalFrame.succ_ne_zero T.ordinalFrame.zero
        (congrArg Prod.fst (E.injective h))).elim
    | inr b =>
      exact congrArg Sum.inr (Subtype.ext (E.injective (congrArg Prod.snd (E.injective h))))

def Aggregate :=
  {c : Cl // (∃ a, N.inClass (tokenCode T E H a) c) ∧
    ∀ x, N.inClass x c → ∃ a, tokenCode T E H a = x}

def atoms (z : Aggregate T E H) (t : Token T E H) : Prop :=
  N.inClass (tokenCode T E H t) z.val

private def inClass (x : Variable .set Γ) (c : Variable .class Γ) : ClassTemplate N Γ :=
  .atom (.classMem x c)

private def mem (x y : Variable .set Γ) : ClassTemplate N Γ := .atom (.setMem x y)
private def eq (x y : Variable .set Γ) : ClassTemplate N Γ := .atom (.setEq x y)
private def ord (x : Variable .set Γ) : ClassTemplate N Γ := .atom (.ordinalSpec x)

@[simp] private theorem holds_inClass (x : Variable .set Γ) (c : Variable .class Γ)
    (v : N.Valuation Γ) :
    (inClass x c).holds v ↔ N.inClass (v .set x) (v .class c) := ClassTemplate.holds_atom ..

@[simp] private theorem holds_mem (x y : Variable .set Γ) (v : N.Valuation Γ) :
    (mem x y).holds v ↔ N.mem (v .set x) (v .set y) := ClassTemplate.holds_atom ..

@[simp] private theorem holds_eq (x y : Variable .set Γ) (v : N.Valuation Γ) :
    (eq x y).holds v ↔ v .set x = v .set y := ClassTemplate.holds_atom ..

@[simp] private theorem holds_ord (x : Variable .set Γ) (v : N.Valuation Γ) :
    (ord x).holds v ↔ N.OrdinalSet (v .set x) :=
  (ClassTemplate.holds_atom ..).trans (ClassFormula.holds_ordinalSpec ..)

attribute [local simp] TwoSortedModel.Valuation.push TwoSortedModel.domain
  ClassTemplate.val1 ClassTemplate.val2 ClassTemplate.val3

def markerToken : ClassTemplate N [.set,.set] :=
  (((ord v1).conj (E.graph.at3 v0 v1 v2))).fix (s := .set) T.ordinalFrame.zero.val

theorem markerToken_correct (x y : U) :
    (markerToken T E).holds (ClassTemplate.val2 N (s := .set) (t := .set) x y) ↔
      ∃ i, x = (i : N.Ordinal).val ∧ y = tokenCode T E H (.inl i) := by
  simp only [markerToken,ClassTemplate.holds_fix,ClassTemplate.holds_conj,holds_ord,E.graph_at,
    ClassTemplate.val2,TwoSortedModel.Valuation.push]
  constructor
  · rintro ⟨hx,j,e,h⟩
    refine ⟨⟨x,hx⟩,rfl,?_⟩
    have he : j = T.ordinalFrame.zero := (Subtype.ext e).symm
    subst j
    exact h
  · rintro ⟨i,ex,hy⟩
    rw [ex]
    exact ⟨i.property,T.ordinalFrame.zero,rfl,hy⟩

def labelToken : ClassTemplate N [.set,.set] :=
  (((E.graph.at3 v0 v2 v3).conj (inClass v2 v1)).fix
    (s := .set) (T.ordinalFrame.succ T.ordinalFrame.zero).val).fix (s := .class) K.valid

theorem labelToken_correct (x y : U) :
    (labelToken T E H K).holds (ClassTemplate.val2 N (s := .set) (t := .set) x y) ↔
      ∃ a, x = E.encode (a : Label H).val ∧ y = tokenCode T E H (.inr a) := by
  simp only [labelToken,ClassTemplate.holds_fix,ClassTemplate.holds_conj,holds_inClass,E.graph_at,
    ClassTemplate.val2,TwoSortedModel.Valuation.push]
  constructor
  · rintro ⟨⟨i,e,hy⟩,hx⟩
    obtain ⟨q,rfl⟩ := E.surjective x
    refine ⟨⟨q,(K.correct q).mp hx⟩,rfl,?_⟩
    have he : i = T.ordinalFrame.succ T.ordinalFrame.zero := (Subtype.ext e).symm
    subst i
    exact hy
  · rintro ⟨a,rfl,hy⟩
    exact ⟨⟨T.ordinalFrame.succ T.ordinalFrame.zero,rfl,hy⟩,(K.correct _).mpr a.property⟩

def isToken : ClassTemplate N [.set] :=
  (((markerToken T E).at2 v0 v1).disj ((labelToken T E H K).at2 v0 v1)).ex .set

theorem isToken_correct (x : U) :
    (isToken T E H K).holds (ClassTemplate.val1 N (s := .set) x) ↔
      ∃ a, tokenCode T E H a = x := by
  simp only [isToken,ClassTemplate.holds_ex,ClassTemplate.holds_disj,
    ClassTemplate.holds_at2,ClassTemplate.val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨v,h | h⟩
    · obtain ⟨i,_,e⟩ := (markerToken_correct T E H v x).mp h
      exact ⟨.inl i,e.symm⟩
    · obtain ⟨a,_,e⟩ := (labelToken_correct T E H K v x).mp h
      exact ⟨.inr a,e.symm⟩
  · rintro ⟨i | a,rfl⟩
    · exact ⟨i.val,Or.inl ((markerToken_correct T E H _ _).mpr ⟨i,rfl,rfl⟩)⟩
    · exact ⟨E.encode a.val,Or.inr ((labelToken_correct T E H K _ _).mpr ⟨a,rfl,rfl⟩)⟩

theorem represent (f : ClassTemplate N [.set]) (p : U → Prop)
    (hp : ∀ x, f.holds (ClassTemplate.val1 N (s := .set) x) ↔ p x)
    (hne : ∃ a, p (tokenCode T E H a))
    (hvalid : ∀ x, p x → ∃ a, tokenCode T E H a = x) :
    ∃ c : Aggregate T E H, ∀ x, N.inClass x c.val ↔ p x := by
  obtain ⟨c,hc⟩ := ClassTemplate.comprehension T f
  have hh x := (hc x).trans (hp x)
  obtain ⟨a,ha⟩ := hne
  exact ⟨⟨c,⟨a,(hh _).mpr ha⟩,fun x hx => hvalid x ((hh x).mp hx)⟩,hh⟩

def singleton (x : Variable .set Γ) (c : Variable .class Γ) : ClassTemplate N Γ :=
  ((inClass v0 c.succ).iff (eq v0 x.succ)).all .set

private theorem singleton_exists (a : Token T E H) :
    ∃ c : Aggregate T E H, ∀ x, N.inClass x c.val ↔ x = tokenCode T E H a := by
  let f : ClassTemplate N [.set] := (eq v1 v0).fix (s := .set) (tokenCode T E H a)
  exact represent T E H f _ (by intro x; simp [f]) ⟨a,rfl⟩ (fun x e => ⟨a,e.symm⟩)

def single (a : Token T E H) : Aggregate T E H :=
  (singleton_exists T E H a).choose

theorem single_spec (a : Token T E H) (x : U) :
    N.inClass x (single T E H a).val ↔ x = tokenCode T E H a :=
  (singleton_exists T E H a).choose_spec x

private def profileMember : ClassTemplate N [.set,.set,.set] :=
  ((markerToken T E).at2 v0 v2).disj
    (((mem v0 v2).conj ((labelToken T E H K).at2 v0 v3)).ex .set)

private theorem profileMember_correct (i : N.Ordinal) (p x : U) :
    (profileMember T E H K).holds (ClassTemplate.val3 N (s := .set) (t := .set)
      (k := .set) i.val p x) ↔
      x = tokenCode T E H (.inl i) ∨
        ∃ a : Label H, N.mem (E.encode a.val) p ∧ x = tokenCode T E H (.inr a) := by
  simp only [profileMember,ClassTemplate.holds_disj,ClassTemplate.holds_at2,
    ClassTemplate.holds_ex,ClassTemplate.holds_conj,holds_mem,ClassTemplate.val3,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  apply or_congr
  · exact (markerToken_correct T E H i.val x).trans
      ⟨fun ⟨j,e,h⟩ => (Subtype.ext e : i = j).symm ▸ h,fun h => ⟨i,rfl,h⟩⟩
  · constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨a,rfl,eq⟩ := (labelToken_correct T E H K z x).mp h
      exact ⟨a,hz,eq⟩
    · rintro ⟨a,ha,eq⟩
      exact ⟨E.encode a.val,ha,(labelToken_correct T E H K _ _).mpr ⟨a,rfl,eq⟩⟩

include K in
private theorem contents_exists (b : Label H) :
    ∃ c : Aggregate T E H, ∀ x, N.inClass x c.val ↔
      x = tokenCode T E H (.inl b.val.1) ∨
        ∃ a : Label H, N.mem (E.encode a.val) b.val.2 ∧ x = tokenCode T E H (.inr a) := by
  let f := (((profileMember T E H K).fix (s := .set) b.val.1.val).fix (s := .set) b.val.2)
  exact represent T E H f _ (fun x => by
    simp only [f,ClassTemplate.holds_fix,ClassTemplate.val1]
    exact profileMember_correct T E H K b.val.1 b.val.2 x)
    ⟨.inl b.val.1,Or.inl rfl⟩ (fun x h =>
      h.elim (fun e => ⟨.inl b.val.1,e.symm⟩) (fun ⟨a,_,e⟩ => ⟨.inr a,e.symm⟩))

private def contents (b : Label H) : Aggregate T E H := (contents_exists T E H K b).choose

private theorem contents_spec (b : Label H) (x : U) :
    N.inClass x (contents T E H K b).val ↔
      x = tokenCode T E H (.inl b.val.1) ∨
        ∃ a : Label H, N.mem (E.encode a.val) b.val.2 ∧ x = tokenCode T E H (.inr a) :=
  (contents_exists T E H K b).choose_spec x

private theorem initial_exists (i : N.Ordinal) :
    ∃ c : Aggregate T E H, ∀ x, N.inClass x c.val ↔
      ∃ j, T.ordinalFrame.Through j i ∧ x = tokenCode T E H (.inl j) := by
  let body : ClassTemplate N [.set,.set,.set] :=
    ((eq v0 v1).disj (mem v0 v1)).conj ((markerToken T E).at2 v0 v2)
  let f := (body.ex .set).fix (s := .set) i.val
  refine represent T E H f _ ?_ ⟨.inl i,⟨i,Or.inl rfl,rfl⟩⟩
    (fun x ⟨j,_,e⟩ => ⟨.inl j,e.symm⟩)
  intro x
  simp only [f,body,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_disj,ClassTemplate.holds_at2,holds_eq,holds_mem,ClassTemplate.val1,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨z,hj,ht⟩
    obtain ⟨j,rfl,h⟩ := (markerToken_correct T E H z x).mp ht
    exact ⟨j,hj.imp Subtype.ext id,h⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨j.val,hj.imp (congrArg Subtype.val) id,(markerToken_correct T E H _ _).mpr ⟨j,rfl,h⟩⟩

private def initial (i : N.Ordinal) : Aggregate T E H := (initial_exists T E H i).choose

private theorem initial_spec (i : N.Ordinal) (x : U) :
    N.inClass x (initial T E H i).val ↔
      ∃ j, T.ordinalFrame.Through j i ∧ x = tokenCode T E H (.inl j) :=
  (initial_exists T E H i).choose_spec x

private theorem leastMarkersAfter (c : Aggregate T E H) (lo : N.Ordinal)
    (h : ∃ i, (lo = i ∨ T.ordinalFrame.lt lo i) ∧ atoms T E H c (.inl i)) :
    ∃ i, (lo = i ∨ T.ordinalFrame.lt lo i) ∧ atoms T E H c (.inl i) ∧
      ∀ j, (lo = j ∨ T.ordinalFrame.lt lo j) → atoms T E H c (.inl j) →
        j ≠ i → T.ordinalFrame.lt i j := by
  let body : ClassTemplate N [.set,.class,.set,.set] :=
    ((eq v2 v3).disj (mem v2 v3)).conj
      (((markerToken T E).at2 v3 v0).conj (inClass v0 v1))
  let spec := ((body.ex .set).fix (s := .class) c.val).fix (s := .set) lo.val
  obtain ⟨b,hb⟩ := ClassTemplate.comprehension T spec
  have trace (i : N.Ordinal) : N.inClass i.val b ↔
      (lo = i ∨ T.ordinalFrame.lt lo i) ∧ atoms T E H c (.inl i) := by
    rw [hb]
    simp only [spec,body,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
      ClassTemplate.holds_disj,holds_eq,holds_mem,ClassTemplate.holds_at2,holds_inClass,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨x,hlo,hx,hxc⟩
      obtain ⟨j,e,rfl⟩ := (markerToken_correct T E H i.val x).mp hx
      exact ⟨hlo.imp Subtype.ext id,(Subtype.ext e : i = j).symm ▸ hxc⟩
    · rintro ⟨hlo,hxc⟩
      exact ⟨tokenCode T E H (.inl i),hlo.imp (congrArg Subtype.val) id,
        (markerToken_correct T E H _ _).mpr ⟨i,rfl,rfl⟩,hxc⟩
  obtain ⟨i,hi,hm⟩ := T.ordinalPresentation.predicate_least T h ⟨b,trace⟩
  exact ⟨i,hi.1,hi.2,fun j hl hj => hm j ⟨hl,hj⟩⟩

def aggregates : ProfileAggregates (profileFrame H) (Aggregate T E H) where
  atoms := atoms T E H
  ext := by
    intro a b h
    apply Subtype.ext
    apply T.classExtensionality
    intro x
    exact ⟨fun hx => by
      obtain ⟨t,rfl⟩ := a.property.2 x hx
      exact (h t).mp hx,fun hx => by
      obtain ⟨t,rfl⟩ := b.property.2 x hx
      exact (h t).mpr hx⟩
  nonempty a := a.property.1
  single := single T E H
  single_atoms a b := (single_spec T E H a _).trans
    ⟨tokenCode_injective T E H,congrArg (tokenCode T E H)⟩
  contents := contents T E H K
  marker_contents a i := by
    refine (contents_spec T E H K a _).trans ⟨?_,?_⟩
    · rintro (h | ⟨b,_,h⟩)
      · exact Sum.inl.inj (tokenCode_injective T E H h)
      · cases tokenCode_injective T E H h
    · exact fun e => Or.inl (congrArg (fun j => tokenCode T E H (.inl j)) e)
  label_contents a b := by
    refine (contents_spec T E H K a _).trans ⟨?_,?_⟩
    · rintro (h | ⟨q,hm,h⟩)
      · cases tokenCode_injective T E H h
      · exact (Sum.inr.inj (tokenCode_injective T E H h)).symm ▸ hm
    · exact fun h => Or.inr ⟨b,h,rfl⟩
  initial := initial T E H
  initial_markers i j := (initial_spec T E H i _).trans
    ⟨fun ⟨k,hk,e⟩ => (Sum.inl.inj (tokenCode_injective T E H e)).symm ▸ hk,
      fun h => ⟨j,h,rfl⟩⟩
  initial_no_labels i a h := by
    obtain ⟨j,_,e⟩ := (initial_spec T E H i _).mp h
    cases tokenCode_injective T E H e
  leastMarkers c h := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,_,hj,hm⟩ := leastMarkersAfter T E H c T.ordinalFrame.zero
      ⟨i,(T.ordinalFrame.zero_min i).imp Eq.symm id,hi⟩
    exact ⟨j,hj,fun k hk => hm k ((T.ordinalFrame.zero_min k).imp Eq.symm id) hk⟩
  leastMarkersAfter := leastMarkersAfter T E H


private def domain : ClassTemplate N [.class] :=
  ((inClass v0 v1).ex .set).conj
    (((inClass v0 v1).imp ((isToken T E H K).at1 v0)).all .set)

private theorem domain_correct (c : Cl) :
    (domain T E H K).holds (ClassTemplate.val1 N (s := .class) c) ↔
      ∃ a : Aggregate T E H, a.val = c := by
  simp only [domain,ClassTemplate.holds_conj,ClassTemplate.holds_ex,ClassTemplate.holds_all,
    ClassTemplate.holds_imp,ClassTemplate.holds_at1,holds_inClass,ClassTemplate.val1,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨⟨x,hx⟩,hf⟩
    have all z hz := (isToken_correct T E H K z).mp (hf z hz)
    obtain ⟨a,rfl⟩ := all x hx
    exact ⟨⟨c,⟨a,hx⟩,all⟩,rfl⟩
  · rintro ⟨⟨c,⟨a,ha⟩,hc⟩,rfl⟩
    exact ⟨⟨tokenCode T E H a,ha⟩,fun z hz => (isToken_correct T E H K z).mpr (hc z hz)⟩

private def part : ClassTemplate N [.class,.class] :=
  ((inClass v0 v1).imp (inClass v0 v2)).all .set

private theorem part_correct (a b : Aggregate T E H) :
    (part (N := N)).holds (ClassTemplate.val2 N (s := .class) (t := .class) a.val b.val) ↔
      (aggregates T E H K).structureOf.part a b := by
  simp only [part,ClassTemplate.holds_all,ClassTemplate.holds_imp,holds_inClass,
    ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact ⟨fun h t ht => h (tokenCode T E H t) ht,fun h x hx => by
    obtain ⟨t,rfl⟩ := a.property.2 x hx
    exact h t hx⟩

private def contentsRelation : ClassTemplate N [.set,.class] :=
  ClassTemplate.ex .set (ClassTemplate.ex .set
    ((E.graph.at3 v1 v0 v2).conj
      (ClassTemplate.all .set ((inClass v0 v4).iff ((profileMember T E H K).at3 v2 v1 v0)))))

private theorem contentsRelation_correct (z : U) (c : Cl)
    (hz : ∃ a : Label H, z = E.encode a.val) :
    (contentsRelation T E H K).holds (ClassTemplate.val2 N (s := .set) (t := .class) z c) ↔
      ∃ a : Label H, z = E.encode a.val ∧ c = (contents T E H K a).val := by
  obtain ⟨a,rfl⟩ := hz
  simp only [contentsRelation,ClassTemplate.holds_ex,ClassTemplate.holds_conj,E.graph_at,
    ClassTemplate.holds_all,ClassTemplate.holds_iff,holds_inClass,ClassTemplate.holds_at3,
    ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨_,p,⟨i,rfl,e⟩,hc⟩
    have ep := E.injective e
    refine ⟨a,rfl,T.classExtensionality _ _ fun x => (hc x).trans ?_⟩
    have ei : i = a.val.1 := (congrArg Prod.fst ep).symm
    have ej : p = a.val.2 := (congrArg Prod.snd ep).symm
    rw [ei,ej]
    exact (profileMember_correct T E H K a.val.1 a.val.2 x).trans (contents_spec T E H K a x).symm
  · rintro ⟨b,e,rfl⟩
    exact ⟨b.val.1.val,b.val.2,⟨b.val.1,rfl,e⟩,fun x =>
      (contents_spec T E H K b x).trans (profileMember_correct T E H K b.val.1 b.val.2 x).symm⟩

theorem holds_singleton (x : Variable .set Γ) (c : Variable .class Γ)
    (v : N.Valuation Γ) :
    (singleton x c).holds v ↔ ∀ y, N.inClass y (v .class c) ↔ y = v .set x := by
  simp only [singleton,ClassTemplate.holds_all,ClassTemplate.holds_iff,holds_inClass,
    holds_eq,TwoSortedModel.Valuation.push,TwoSortedModel.domain]

private theorem singleton_correct (x : U) (c : Cl) (a : Token T E H)
    (e : x = tokenCode T E H a) :
    (∀ y, N.inClass y c ↔ y = x) ↔ c = (single T E H a).val := by
  subst x
  exact ⟨fun h => T.classExtensionality _ _ fun z => (h z).trans (single_spec T E H a z).symm,
    fun h z => h.symm ▸ single_spec T E H a z⟩

private def labels : ClassTemplate N [.class,.class] :=
  ClassTemplate.ex .set (ClassTemplate.ex .set
    (((labelToken T E H K).at2 v1 v0).conj
      ((singleton v0 v2).conj ((contentsRelation T E H K).at2 v1 v3))))

private theorem labels_correct (a b : Aggregate T E H) :
    (labels T E H K).holds (ClassTemplate.val2 N (s := .class) (t := .class) a.val b.val) ↔
      (aggregates T E H K).structureOf.labels a b := by
  simp only [labels,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at2,
    holds_singleton,ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨z,x,hz,ha,hb⟩
    obtain ⟨l,rfl,hx⟩ := (labelToken_correct T E H K z x).mp hz
    obtain ⟨l',el,eb⟩ := (contentsRelation_correct T E H K _ _ ⟨l,rfl⟩).mp hb
    have e : l = l' := Subtype.ext (E.injective el)
    exact ⟨l,Subtype.ext ((singleton_correct T E H x a.val (.inr l) hx).mp ha),
      Subtype.ext (e.symm ▸ eb)⟩
  · rintro ⟨l,rfl,rfl⟩
    exact ⟨E.encode l.val,tokenCode T E H (.inr l),
      (labelToken_correct T E H K _ _).mpr ⟨l,rfl,rfl⟩,single_spec T E H (.inr l),
      (contentsRelation_correct T E H K _ _ ⟨l,rfl⟩).mpr ⟨l,rfl,rfl⟩⟩

def interpretation : ClassInterpretation N (aggregates T E H K).structureOf where
  repr := Subtype.val
  injective := Subtype.ext
  domain := domain T E H K
  domain_correct := domain_correct T E H K
  part := part
  part_correct := part_correct T E H K
  labels := labels T E H K
  labels_correct := labels_correct T E H K

private def onSingleton (f : ClassTemplate N [.class]) : ClassTemplate N [.set] :=
  ClassTemplate.ex .class ((singleton v1 v0).conj (f.at1 v0))

private theorem onSingleton_correct (f : ClassTemplate N [.class]) (a : Token T E H) :
    (onSingleton f).holds (ClassTemplate.val1 N (s := .set) (tokenCode T E H a)) ↔
      f.holds (ClassTemplate.val1 N (s := .class) (single T E H a).val) := by
  simp only [onSingleton,ClassTemplate.holds_ex,ClassTemplate.holds_conj,holds_singleton,
    ClassTemplate.holds_at1,ClassTemplate.val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact ⟨fun ⟨c,hs,hc⟩ => ((singleton_correct T E H _ c a rfl).mp hs) ▸ hc,
    fun h => ⟨(single T E H a).val,single_spec T E H a,h⟩⟩

def onContents (f : ClassTemplate N [.class]) : ClassTemplate N [.set] :=
  ClassTemplate.ex .set (ClassTemplate.ex .class
    (((labelToken T E H K).at2 v2 v1).conj
      (((contentsRelation T E H K).at2 v2 v0).conj (f.at1 v0))))

theorem onContents_correct (f : ClassTemplate N [.class]) (q : N.Ordinal × U) :
    (onContents T E H K f).holds (ClassTemplate.val1 N (s := .set) (E.encode q)) ↔
      ∃ a : Label H, a.val = q ∧ f.holds (ClassTemplate.val1 N (s := .class) (contents T E H K a).val) := by
  simp only [onContents,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_at2,ClassTemplate.holds_at1,ClassTemplate.val1,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨z,c,hz,hc,hf⟩
    obtain ⟨a,e,_⟩ := (labelToken_correct T E H K _ _).mp hz
    obtain ⟨b,e',rfl⟩ := (contentsRelation_correct T E H K _ _ ⟨a,e⟩).mp hc
    exact ⟨b,(E.injective e').symm,hf⟩
  · rintro ⟨a,rfl,hf⟩
    exact ⟨tokenCode T E H (.inr a),(contents T E H K a).val,
      (labelToken_correct T E H K _ _).mpr ⟨a,rfl,rfl⟩,
      (contentsRelation_correct T E H K _ _ ⟨a,rfl⟩).mpr ⟨a,rfl,rfl⟩,hf⟩

def onContentsMarker (f : ClassTemplate N [.class,.class]) : ClassTemplate N [.set,.set] :=
  let body : ClassTemplate N [.class,.class,.set,.set,.set,.set] :=
    ((labelToken T E H K).at2 v4 v3).conj (((markerToken T E).at2 v5 v2).conj
      (((contentsRelation T E H K).at2 v4 v1).conj
        ((singleton v2 v0).conj (f.at2 v1 v0))))
  (((body.ex .class).ex .class).ex .set).ex .set

theorem onContentsMarker_correct (f : ClassTemplate N [.class,.class])
    (q : N.Ordinal × U) (y : U) :
    (onContentsMarker T E H K f).holds
      (ClassTemplate.val2 N (s := .set) (t := .set) (E.encode q) y) ↔
      ∃ a : Label H, ∃ i : N.Ordinal, a.val = q ∧ y = i.val ∧
        f.holds (ClassTemplate.val2 N (s := .class) (t := .class)
          (contents T E H K a).val (single T E H (.inl i)).val) := by
  simp only [onContentsMarker,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_at2,holds_singleton,ClassTemplate.val2,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨z,x,c,d,ha,hi,hc,hd,hf⟩
    obtain ⟨a,e,_⟩ := (labelToken_correct T E H K _ _).mp ha
    obtain ⟨i,ey,ex⟩ := (markerToken_correct T E H _ _).mp hi
    obtain ⟨b,e',rfl⟩ := (contentsRelation_correct T E H K _ _ ⟨a,e⟩).mp hc
    have ed := (singleton_correct T E H x d (.inl i) ex).mp hd
    exact ⟨b,i,(E.injective e').symm,ey,ed ▸ hf⟩
  · rintro ⟨a,i,rfl,rfl,hf⟩
    exact ⟨tokenCode T E H (.inr a),tokenCode T E H (.inl i), (contents T E H K a).val,
      (single T E H (.inl i)).val,(labelToken_correct T E H K _ _).mpr ⟨a,rfl,rfl⟩,
      (markerToken_correct T E H _ _).mpr ⟨i,rfl,rfl⟩,
      (contentsRelation_correct T E H K _ _ ⟨a,rfl⟩).mpr ⟨a,rfl,rfl⟩,
      single_spec T E H (.inl i),hf⟩

def translations : (E.historyEncoding T).ProfileTranslations T (aggregates T E H K) where
  tokenCode := tokenCode T E H
  traceAggregate := by
    intro c hex
    let f : ClassTemplate N [.set] :=
      (((inClass v1 v0).conj ((isToken T E H K).at1 v1))).fix (s := .class) c
    let p := fun x => N.inClass x c ∧ ∃ t, tokenCode T E H t = x
    obtain ⟨z,hz⟩ := represent T E H f p (fun x => by
      simp only [f,ClassTemplate.holds_fix,ClassTemplate.holds_conj,holds_inClass,ClassTemplate.holds_at1,
        ClassTemplate.val1,p,TwoSortedModel.Valuation.push]
      exact and_congr Iff.rfl (isToken_correct T E H K x))
      (by obtain ⟨t,ht⟩ := hex; exact ⟨t,ht,t,rfl⟩) (fun _ h => h.2)
    exact ⟨z,fun t => (hz (tokenCode T E H t)).trans ⟨And.left,fun h => ⟨h,t,rfl⟩⟩⟩
  atomFormula := by
    rintro p ⟨f,v,h⟩
    let F := (interpretation T E H K).unaryFormula f v
    let Q := onSingleton F
    refine ⟨fun x => Q.holds (ClassTemplate.val1 N (s := .set) x),Q.unary,?_⟩
    intro a
    exact (onSingleton_correct T E H F a).trans
      (((interpretation T E H K).unary_correct f v (single T E H a)).trans (h _).symm)
  payloadFormula := by
    rintro p ⟨f,v,h⟩
    let F := (interpretation T E H K).unaryFormula f v
    let Q := onContents T E H K F
    refine ⟨fun x => Q.holds (ClassTemplate.val1 N (s := .set) x),Q.unary,?_⟩
    intro q
    exact (onContents_correct T E H K F q).trans
      (exists_congr fun a => and_congr Iff.rfl
        (((interpretation T E H K).unary_correct f v (contents T E H K a)).trans (h _).symm))
  ordinalImageFormula := by
    rintro p ⟨f,v,h⟩
    let F := (interpretation T E H K).binaryFormula f v
    let Q := onContentsMarker T E H K F
    refine ⟨fun x y => Q.holds (ClassTemplate.val2 N (s := .set) (t := .set) x y),Q.binarySet,?_⟩
    intro q y
    exact (onContentsMarker_correct T E H K F q y).trans
      (exists_congr fun a => exists_congr fun i => and_congr Iff.rfl (and_congr Iff.rfl
        (((interpretation T E H K).binary_correct f v (contents T E H K a)
          (single T E H (.inl i))).trans (h _ _).symm)))

/-- The reverse construction from ambient axioms and two represented
coding graphs. The hierarchy, aggregate domain and every formula
translation are constructed internally. -/
theorem reverse_model (P : RepresentedTags T E) (hSucc : P.scheme.SuccessorTags) (hEnabled : P.scheme.enabled = true) :
    ∃ (M : LanguageStructure (Aggregate T E (RepresentedHistories.hierarchy T E P))),
      Nonempty (FullTheory M) := by
  let H := RepresentedHistories.hierarchy T E P
  obtain ⟨c,hc⟩ := RepresentedHistories.admittedClass T E P
  let K : Admission T E H := ⟨c,hc⟩
  exact ⟨(aggregates T E H K).structureOf,
    (E.historyEncoding T).reverse_full_model T P.scheme
      (RepresentedHistories.classRepresentations T E P) (aggregates T E H K)
      T.ordinalPresentation_complete (translations T E H K) hSucc hEnabled⟩


end

end RepresentedProfiles
end Mereology
