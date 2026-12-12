import Mereology.OrdinalPairing
import Mereology.RepresentedProfiles

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N)

open TwoSortedSetAxioms (ClassRelation)
open AmbientOrdinalPairing

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3

/-- Global Choice in the form of a represented bijection from the
ambient ordinals to all ambient sets. -/
def TwoSortedModel.GlobalChoice (N : TwoSortedModel U Cl) : Prop :=
  ∃ g : Cl, (∀ i : N.Ordinal, ∃! x, ClassRelation N g i.val x) ∧
    ∀ x : U, ∃! i, ClassRelation N g (i : N.Ordinal).val x

namespace ReverseGlobalChoice

noncomputable section

structure Enumeration where
  relation : Cl
  forward : ∀ i : N.Ordinal, ∃! x, ClassRelation N relation i.val x
  backward : ∀ x : U, ∃! i, ClassRelation N relation (i : N.Ordinal).val x

variable (G : Enumeration (N := N))

def Enumeration.value (i : N.Ordinal) : U := (G.forward i).choose
def Enumeration.index (p : U) : N.Ordinal := (G.backward p).choose

theorem Enumeration.forward_iff (i : N.Ordinal) (p : U) :
    ClassRelation N G.relation i.val p ↔ p = G.value i :=
  ⟨(G.forward i).choose_spec.2 p,fun e => e.symm ▸ (G.forward i).choose_spec.1⟩

theorem Enumeration.backward_iff (i : N.Ordinal) (p : U) :
    ClassRelation N G.relation i.val p ↔ i = G.index p :=
  ⟨(G.backward p).choose_spec.2 i,fun e => e.symm ▸ (G.backward p).choose_spec.1⟩

theorem Enumeration.index_value (i : N.Ordinal) : G.index (G.value i) = i :=
  ((G.backward_iff i _).mp ((G.forward_iff i _).mpr rfl)).symm

theorem Enumeration.value_index (p : U) : G.value (G.index p) = p :=
  ((G.forward_iff _ p).mp ((G.backward_iff _ p).mpr rfl)).symm

private def enumerationSpec : ClassTemplate N [.set,.set] :=
  (((ClassTemplate.atom (.ordinalSpec v1)).conj
    (ClassTemplate.classRelation v0 v1 v2))).fix (s := .class) G.relation

private theorem enumerationSpec_correct (a p : U) :
    (enumerationSpec G).holds (ClassTemplate.val2 N (s := .set) (t := .set) a p) ↔
      ∃ i : N.Ordinal, a = i.val ∧ p = G.value i := by
  simp only [enumerationSpec,ClassTemplate.holds_fix,ClassTemplate.holds_conj,
    ClassTemplate.holds_atom,ClassFormula.holds_ordinalSpec,ClassTemplate.holds_classRelation,
    ClassTemplate.val2,TwoSortedModel.Valuation.push]
  constructor
  · intro ⟨h,hr⟩
    exact ⟨⟨a,h⟩,rfl,(G.forward_iff ⟨a,h⟩ p).mp hr⟩
  · rintro ⟨i,rfl,h⟩
    exact ⟨i.property,(G.forward_iff i p).mpr h⟩

private def packedOrdinal (q : N.Ordinal × U) : N.Ordinal :=
  pair T q.1 (G.index q.2)

private theorem packedOrdinal_injective {a b : N.Ordinal × U}
    (e : packedOrdinal T G a = packedOrdinal T G b) : a = b := by
  obtain ⟨e₁,e₂⟩ := pair_injective T e
  exact Prod.ext e₁ (by simpa only [G.value_index] using congrArg G.value e₂)

private def encode (q : N.Ordinal × U) : U := G.value (packedOrdinal T G q)

private def encodingSpec : ClassTemplate N [.set,.set,.set] :=
  let f : ClassTemplate N [.set,.set,.set,.set,.set] :=
    ((enumerationSpec G).at2 v1 v3).conj
      (((graph T).at3 v2 v1 v0).conj ((enumerationSpec G).at2 v0 v4))
  (f.ex .set).ex .set

private theorem encodingSpec_correct (a p z : U) :
    (encodingSpec T G).holds (ClassTemplate.val3 N (s := .set) (t := .set) (k := .set) a p z) ↔
      ∃ i : N.Ordinal, a = i.val ∧ z = encode T G (i,p) := by
  simp only [encodingSpec,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at2,
    ClassTemplate.holds_at3,ClassTemplate.val3,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨x,y,hxp,haxy,hyz⟩
    obtain ⟨j,rfl,rfl⟩ := (enumerationSpec_correct G x p).mp hxp
    obtain ⟨i,j',e,ej,ey⟩ := (graph_correct T a _ y).mp haxy
    obtain ⟨k,ek,hz⟩ := (enumerationSpec_correct G y z).mp hyz
    have hj : j' = j := (Subtype.ext ej).symm
    have hk : k = pair T i j' := Subtype.ext (ek.symm.trans ey)
    refine ⟨i,e,?_⟩
    simpa only [encode,packedOrdinal,G.index_value,hk,hj] using hz
  · rintro ⟨i,rfl,rfl⟩
    let j := G.index p
    let k := pair T i j
    exact ⟨j.val,k.val,(enumerationSpec_correct G _ _).mpr ⟨j,rfl,(G.value_index p).symm⟩,
      (graph_correct T _ _ _).mpr ⟨i,j,rfl,rfl,rfl⟩,
      (enumerationSpec_correct G _ _).mpr ⟨k,rfl,rfl⟩⟩

def coding : RepresentedCoding (N := N) where
  encode := encode T G
  injective := fun e => packedOrdinal_injective T G
    (by simpa only [encode,G.index_value] using congrArg G.index e)
  surjective := by
    intro p
    obtain ⟨i,j,h⟩ := AmbientOrdinalPairing.surjective T (G.index p)
    refine ⟨(i,G.value j),?_⟩
    simp only [encode,packedOrdinal,G.index_value,h,G.value_index]
  graph := encodingSpec T G
  graph_correct := encodingSpec_correct T G

private def tagSpec : ClassTemplate N [.set,.set] :=
  (((enumerationSpec G).at2 v0 v1).conj
    (.atom (.successorSpec v0 v2))).ex .set

def tags : RepresentedTags T (coding T G) where
  scheme :=
    { tag := fun q => T.ordinalSucc (packedOrdinal T G q)
      injective := fun e => packedOrdinal_injective T G (T.ordinalFrame.succ_injective e)
      above := fun q => (T.ordinalFrame.below_succ ..).mpr
        (left_bound T q.1 (G.index q.2)) }
  graph := tagSpec G
  graph_correct := by
    intro z i
    simp only [tagSpec,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at2,
      ClassTemplate.holds_atom,ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨a,ha,hs⟩
      obtain ⟨q,e⟩ := (coding T G).surjective z
      obtain ⟨j,rfl,ej⟩ := (enumerationSpec_correct G a z).mp ha
      have ep : packedOrdinal T G q = j := by
        simpa only [coding,encode,G.index_value] using congrArg G.index (e.trans ej)
      exact ⟨q,e.symm,ep.symm ▸ T.successorSet_unique hs (T.ordinalSucc_spec j)⟩
    · rintro ⟨q,rfl,rfl⟩
      let j := packedOrdinal T G q
      exact ⟨j.val,(enumerationSpec_correct G _ _).mpr ⟨j,rfl,rfl⟩,T.ordinalSucc_spec j⟩

theorem tags_successor : (tags T G).scheme.SuccessorTags :=
  fun q => ⟨packedOrdinal T G q,rfl⟩

private def limitTagSpec : ClassTemplate N [.set,.set] :=
  (((enumerationSpec G).at2 v0 v1).conj
    ((limitSpreadGraph T).at2 v0 v2)).ex .set

/-- Use the represented ordinal enumeration to give each potential profile
a distinct nonzero limit grade above the profile. -/
def limitTags : RepresentedTags T (coding T G) where
  scheme :=
    { tag := fun q => limitSpread T (packedOrdinal T G q)
      injective := fun e => packedOrdinal_injective T G (limitSpread_injective T e)
      above := fun q => (left_bound T q.1 (G.index q.2)).elim
        (fun e => e.symm ▸ limitSpread_above T (packedOrdinal T G q))
        (fun h => T.ordinalFrame.trans h (limitSpread_above T (packedOrdinal T G q))) }
  graph := limitTagSpec T G
  graph_correct := by
    intro z i
    simp only [limitTagSpec,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at2,
      ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨a,ha,hs⟩
      obtain ⟨q,e⟩ := (coding T G).surjective z
      obtain ⟨j,rfl,ej⟩ := (enumerationSpec_correct G a z).mp ha
      have ep : packedOrdinal T G q = j := by
        simpa only [coding,encode,G.index_value] using congrArg G.index (e.trans ej)
      obtain ⟨k,ek,ei⟩ := (limitSpreadGraph_correct T _ _).mp hs
      exact ⟨q,e.symm,((Subtype.ext ek : j = k).symm.trans ep.symm) ▸ ei⟩
    · rintro ⟨q,rfl,rfl⟩
      let j := packedOrdinal T G q
      exact ⟨j.val,(enumerationSpec_correct G _ _).mpr ⟨j,rfl,rfl⟩,
        (limitSpreadGraph_correct T _ _).mpr ⟨j,rfl,rfl⟩⟩

theorem limitTags_limit (q : N.Ordinal × U) :
    T.ordinalFrame.IsLimit ((limitTags T G).scheme.tag q) :=
  limitSpread_limit T (packedOrdinal T G q)

include T in
/-- Every model of Kelley–Morse with a represented Global Choice
bijection yields a model of the full mereological theory. -/
theorem reverse_model_of_globalChoice (h : N.GlobalChoice) :
    ∃ (D : Type u) (M : LanguageStructure D), Nonempty (FullTheory M) := by
  obtain ⟨c,hf,hb⟩ := h
  let g : Enumeration (N := N) := ⟨c,hf,hb⟩
  obtain ⟨M,hM⟩ := RepresentedProfiles.reverse_model T (coding T g) (tags T g) (tags_successor T g) rfl
  exact ⟨_,M,hM⟩

end

end ReverseGlobalChoice
end Mereology
