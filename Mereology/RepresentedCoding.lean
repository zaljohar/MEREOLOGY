import Mereology.ClassTemplates

namespace Mereology

open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

namespace ClassTemplate

def val1 (N : TwoSortedModel U Cl) (a : N.domain s) : N.Valuation [s] :=
  N.noParams.push a

def val2 (N : TwoSortedModel U Cl) (a : N.domain s) (b : N.domain t) :
    N.Valuation [s,t] :=
  (N.noParams.push b).push a

def val3 (N : TwoSortedModel U Cl) (a : N.domain s) (b : N.domain t)
    (c : N.domain k) : N.Valuation [s,t,k] :=
  ((N.noParams.push c).push b).push a

def val4 (N : TwoSortedModel U Cl) (a : N.domain s) (b : N.domain t)
    (c : N.domain k) (d : N.domain l) : N.Valuation [s,t,k,l] :=
  (((N.noParams.push d).push c).push b).push a

end ClassTemplate

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4
local notation "v6" => Variable.succ v5

variable (T : TwoSortedSetAxioms N)

/-- A grade/payload coding with a single represented graph. The other
definability witnesses used by the history algebra are derived from it. -/
structure RepresentedCoding where
  encode : N.Ordinal × U → U
  injective : ∀ {a b}, encode a = encode b → a = b
  surjective : ∀ z, ∃ q, encode q = z
  graph : ClassTemplate N [.set,.set,.set]
  graph_correct : ∀ a p z, graph.holds (ClassTemplate.val3 N a p z) ↔
    ∃ i : N.Ordinal, a = i.val ∧ z = encode (i,p)

namespace RepresentedCoding
variable (E : RepresentedCoding (N := N))

@[simp] theorem graph_at (a b c : Variable .set Γ) (v : N.Valuation Γ) :
    (E.graph.at3 a b c).holds v ↔ ∃ i : N.Ordinal, v .set a = i.val ∧
      v .set c = E.encode (i,v .set b) :=
  (ClassTemplate.holds_at3 E.graph ..).trans (E.graph_correct ..)

private def fixedPayload (p : U) : ClassTemplate N [.set,.set] :=
  (E.graph.at3 v1 v0 v2).fix (s := .set) p

private def fixedGrade (i : N.Ordinal) : ClassTemplate N [.set,.set] :=
  (E.graph.at3 v0 v1 v2).fix (s := .set) i.val

private def projection : ClassTemplate N [.set,.set] :=
  (E.graph.at3 v0 v2 v1).ex .set

private def before (i : N.Ordinal) : ClassTemplate N [.set] :=
  ((E.graph.at3 v1 v0 v3).conj (.atom (.setMem v1 v2)) |>.ex .set |>.ex .set).fix
    (s := .set) i.val

private def atGrade (i : N.Ordinal) : ClassTemplate N [.set] :=
  ((E.graph.at3 v1 v0 v2).ex .set).fix (s := .set) i.val

def cofinalGraph : ClassTemplate N [.set,.set] :=
  let witnesses : ClassTemplate N [.set,.set,.set,.set,.set,.set,.set,.set] :=
    (E.graph.at3 v2 v1 v0).conj
      ((ClassTemplate.atom (.setMem v0 v4)).conj
        ((ClassTemplate.atom (.setMem v3 v2)).conj (.atom (.setMem v2 v6))))
  let condition := ((ClassTemplate.atom (.setMem v0 v3)).imp
    (((witnesses.ex .set).ex .set).ex .set)).all .set
  ((E.graph.at3 v1 v0 v3).conj condition).ex .set |>.ex .set

private def cofinal (i : N.Ordinal) : ClassTemplate N [.set] :=
  E.cofinalGraph.fix (s := .set) i.val

theorem unary_of_template (p : ClassTemplate N [.set]) (P : U → Prop)
    (h : ∀ x, p.holds (ClassTemplate.val1 N (s := .set) x) ↔ P x) :
    N.DefinableUnary P := ⟨p.params,p.formula,p.values,fun x => by
      simpa [ClassTemplate.val1,ClassTemplate.holds] using h x⟩

theorem binary_of_template (p : ClassTemplate N [.set,.set]) (P : U → U → Prop)
    (h : ∀ x y, p.holds (ClassTemplate.val2 N (s := .set) (t := .set) x y) ↔ P x y) :
    N.DefinableBinary P := ⟨p.params,p.formula,p.values,fun x y => by
      simpa [ClassTemplate.val2,ClassTemplate.holds] using h x y⟩


/-- All the set operations on bounded stages can use the same graph. -/
def historyEncoding : HistoryEncoding T.ordinalPresentation where
  encode := E.encode
  injective := E.injective
  surjective := E.surjective
  fixedPayload p := binary_of_template (E.fixedPayload p) _ (by
    intro x y
    simp only [fixedPayload,ClassTemplate.holds_fix,graph_at,ClassTemplate.val2,
      TwoSortedModel.Valuation.push]
    rfl)
  fixedGrade i := binary_of_template (E.fixedGrade i) _ (by
    intro x y
    simp only [fixedGrade,ClassTemplate.holds_fix,graph_at,ClassTemplate.val2,
      TwoSortedModel.Valuation.push]
    exact ⟨fun ⟨j, e, h⟩ => (Subtype.ext e : i = j).symm ▸ h,fun h => ⟨i,rfl,h⟩⟩)
  payloadProjection := binary_of_template E.projection _ (by
    intro x y
    simp only [projection,ClassTemplate.holds_ex,graph_at,ClassTemplate.val2,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    exact ⟨fun ⟨_,i,_,e⟩ => ⟨(i,y),e,rfl⟩,fun ⟨q,e,h⟩ => ⟨q.1.val,q.1,rfl,h.symm ▸ e⟩⟩)
  beforeFilter i := unary_of_template (E.before i) _ (by
    intro x
    simp only [before,ClassTemplate.holds_fix, ClassTemplate.holds_ex,
      ClassTemplate.holds_conj,ClassTemplate.holds_atom,graph_at,ClassTemplate.val1,
      ClassFormula.holds,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    exact ⟨fun ⟨_,p,⟨j,rfl,hj⟩,hlt⟩ => ⟨(j,p),hj,hlt⟩,
      fun ⟨q,hq,hlt⟩ => ⟨q.1.val,q.2,⟨q.1,rfl,hq⟩,hlt⟩⟩)
  atFilter i := unary_of_template (E.atGrade i) _ (by
    intro x
    simp only [atGrade,ClassTemplate.holds_fix,ClassTemplate.holds_ex,graph_at,
      ClassTemplate.val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    exact ⟨fun ⟨p,j,e,h⟩ => ⟨(j,p),h,Subtype.ext e.symm⟩,
      fun ⟨q,h,e⟩ => ⟨q.2,q.1,congrArg Subtype.val e.symm,h⟩⟩)
  cofinalFilter i := unary_of_template (E.cofinal i) _ (by
    intro x
    simp only [cofinal,cofinalGraph,ClassTemplate.holds_fix,ClassTemplate.holds_ex,
      ClassTemplate.holds_conj,ClassTemplate.holds_atom,graph_at,ClassTemplate.val1,
      ClassFormula.holds,ClassTemplate.holds_all,ClassTemplate.holds_imp,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨_,p,⟨l,_,hx⟩,hall⟩
      refine ⟨(l,p),hx,?_⟩
      intro j hj
      obtain ⟨_,r,u,⟨k,rfl,rfl⟩,hm,ha,hb⟩ := hall j.val hj
      exact ⟨(k,r),hm,ha,hb⟩
    · rintro ⟨q,hx,hall⟩
      refine ⟨q.1.val,q.2,⟨q.1,rfl,hx⟩,?_⟩
      intro a ha
      let j : N.Ordinal := ⟨a,T.ordinal_member i.property ha⟩
      obtain ⟨r,hm,haj,hri⟩ := hall j ha
      exact ⟨r.1.val,r.2,E.encode r,⟨r.1,rfl,rfl⟩,hm,haj,hri⟩)

theorem cofinalGraph_correct (i : N.Ordinal) (q : N.Ordinal × U) :
    E.cofinalGraph.holds (ClassTemplate.val2 N (s := .set) (t := .set) i.val (E.encode q)) ↔
      ((E.historyEncoding T).payloadCodes T).StrictlyCofinal q.2 i := by
  simp only [cofinalGraph,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_atom,graph_at,ClassTemplate.val2,ClassFormula.holds,
    ClassTemplate.holds_all,ClassTemplate.holds_imp,TwoSortedModel.Valuation.push,
    TwoSortedModel.domain]
  constructor
  · rintro ⟨_,p,⟨l,_,e⟩,hall⟩
    have eq := E.injective e
    intro j hj
    obtain ⟨_,r,_,⟨k,rfl,rfl⟩,hm,ha,hb⟩ := hall j.val hj
    exact ⟨(k,r),(congrArg Prod.snd eq).symm ▸ hm,ha,hb⟩
  · intro hall
    refine ⟨q.1.val,q.2,⟨q.1,rfl,rfl⟩,?_⟩
    intro a ha
    let j : N.Ordinal := ⟨a,T.ordinal_member i.property ha⟩
    obtain ⟨r,hm,haj,hri⟩ := hall j ha
    exact ⟨r.1.val,r.2,E.encode r,⟨r.1,rfl,rfl⟩,hm,haj,hri⟩

end RepresentedCoding

/-- Private tags are represented as a binary relation on raw codes and
ordinals, so the stage equation can read them from a class parameter. -/
structure RepresentedTags (E : RepresentedCoding (N := N)) where
  scheme : PrivateStages U T.ordinalFrame
  graph : ClassTemplate N [.set,.set]
  graph_correct : ∀ z i, graph.holds (ClassTemplate.val2 N (s := .set) (t := .set) z i) ↔
    ∃ q, z = E.encode q ∧ i = (scheme.tag q).val

end Mereology
