import Mereology.HistorySetOperations

namespace Mereology
open OrdinalStages

universe u v w
variable {I : Type u} {U Cl : Type v} {D : Type w} {N : TwoSortedModel U Cl}
variable {O : OrdinalFrame I}

/-- A transitive set with membership linear on its elements is an
ordinal in a set model with Foundation. -/
def TwoSortedModel.OrdinalSet (N : TwoSortedModel U Cl) (x : U) : Prop :=
  (∀ y z, N.mem y z → N.mem z x → N.mem y x) ∧
  ∀ y z, N.mem y x → N.mem z x → N.mem y z ∨ y = z ∨ N.mem z y

namespace OrdinalPresentation
variable (V : OrdinalPresentation N O) (T : TwoSortedSetAxioms N)

theorem ord_injective {i j : I} (h : V.ord i = V.ord j) : i = j := by
  rcases O.trichotomy i j with e | e | e
  · have hm := (V.mem_ord i j).mpr e
    rw [← h] at hm
    exact (O.irrefl i ((V.mem_ord i i).mp hm)).elim
  · exact e
  · have hm := (V.mem_ord j i).mpr e
    rw [h] at hm
    exact (O.irrefl j ((V.mem_ord j j).mp hm)).elim

theorem ordinalSet (i : I) : N.OrdinalSet (V.ord i) := by
  constructor
  · intro y z hy hz
    obtain ⟨j,rfl⟩ := V.ord_members i z hz
    obtain ⟨k,rfl⟩ := V.ord_members j y hy
    exact (V.mem_ord k i).mpr (O.trans ((V.mem_ord k j).mp hy) ((V.mem_ord j i).mp hz))
  · intro y z hy hz
    obtain ⟨j,rfl⟩ := V.ord_members i y hy
    obtain ⟨k,rfl⟩ := V.ord_members i z hz
    rcases O.trichotomy j k with h | h | h
    · exact Or.inl ((V.mem_ord j k).mpr h)
    · exact Or.inr (Or.inl (congrArg V.ord h))
    · exact Or.inr (Or.inr ((V.mem_ord k j).mpr h))

include T

/-- A set of ambient ordinals has a strict upper bound. The union is
an ordinal and its immediate successor is strictly above every member. -/
theorem bounded_set (complete : ∀ x, N.OrdinalSet x → ∃ i, x = V.ord i)
    (b : U) (hb : ∀ x, N.mem x b → ∃ i, x = V.ord i) :
    ∃ j, ∀ i, N.mem (V.ord i) b → O.lt i j := by
  obtain ⟨sup,hs⟩ := T.union b
  have hOrd : N.OrdinalSet sup := by
    constructor
    · intro y z hy hz
      obtain ⟨x,hx,hz'⟩ := (hs z).mp hz
      obtain ⟨i,rfl⟩ := hb x hx
      exact (hs y).mpr ⟨V.ord i,hx,(V.ordinalSet i).1 _ _ hy hz'⟩
    · intro y z hy hz
      obtain ⟨r,hr,hy'⟩ := (hs y).mp hy
      obtain ⟨s,hs',hz'⟩ := (hs z).mp hz
      obtain ⟨r',rfl⟩ := hb r hr
      obtain ⟨s',rfl⟩ := hb s hs'
      obtain ⟨i,rfl⟩ := V.ord_members r' y hy'
      obtain ⟨j,rfl⟩ := V.ord_members s' z hz'
      rcases O.trichotomy i j with e | e | e
      · exact Or.inl ((V.mem_ord i j).mpr e)
      · exact Or.inr (Or.inl (congrArg V.ord e))
      · exact Or.inr (Or.inr ((V.mem_ord j i).mpr e))
  obtain ⟨j,rfl⟩ := complete sup hOrd
  refine ⟨O.succ j,fun i hi => (O.below_succ i j).mpr ?_⟩
  rcases O.trichotomy i j with e | e | e
  · exact Or.inr e
  · exact Or.inl e
  · exact (O.irrefl j ((V.mem_ord j j).mp
      ((hs (V.ord j)).mpr ⟨V.ord i,hi,(V.mem_ord j i).mpr e⟩))).elim

end OrdinalPresentation

namespace HistoryEncoding

variable {V : OrdinalPresentation N O} (E : HistoryEncoding V) (T : TwoSortedSetAxioms N)

noncomputable def historyPrinciples (S : PrivateStages U O)
    (F : (E.historyAlgebra T).ClassRepresentations S V) :
    (E.historyAlgebra T).HistoryPrinciples S :=
  (E.historyAlgebra T).principles_of_classes S V T F E.encode (fun _ _ => Iff.rfl)

noncomputable def hierarchy (S : PrivateStages U O)
    (F : (E.historyAlgebra T).ClassRepresentations S V) :=
  (E.historyAlgebra T).hierarchy S (E.historyPrinciples T S F)

noncomputable def codedStages (S : PrivateStages U O)
    (F : (E.historyAlgebra T).ClassRepresentations S V) : CodedStages (E.hierarchy T S F) :=
  (E.historyAlgebra T).codedStages S (E.historyPrinciples T S F)

/-- The reverse-model interpretation of the mereological comprehension
instances. Each translation is expressed using actual set/class formulas
of the ambient model. -/
structure ProfileTranslations {S : PrivateStages U O} {H : Hierarchy (E.payloadCodes T) S}
    (A : ProfileAggregates (profileFrame H) D) where
  tokenCode : (I ⊕ Label H) → U
  traceAggregate : ∀ c : Cl, (∃ t, N.inClass (tokenCode t) c) →
    ∃ z, ∀ t, A.atoms z t ↔ N.inClass (tokenCode t) c
  atomFormula : ∀ p, Definable₁ A.structureOf p →
    ∃ P, N.DefinableUnary P ∧ ∀ t, P (tokenCode t) ↔ p (A.single t)
  payloadFormula : ∀ p, Definable₁ A.structureOf p →
    ∃ P, N.DefinableUnary P ∧ ∀ q, P (E.encode q) ↔
      ∃ a : Label H, a.val = q ∧ p (A.contents a)
  ordinalImageFormula : ∀ p, Definable₂ A.structureOf p →
    ∃ P, N.DefinableBinary P ∧ ∀ q y, P (E.encode q) y ↔
      ∃ (a : Label H), ∃ i, a.val = q ∧ y = V.ord i ∧ p (A.contents a) (A.marker i)

theorem ambientClassOperations {S : PrivateStages U O}
    {H : Hierarchy (E.payloadCodes T) S} {A : ProfileAggregates (profileFrame H) D}
    (complete : ∀ x, N.OrdinalSet x → ∃ i, x = V.ord i)
    (F : E.ProfileTranslations T A) : AmbientClassOperations A where
  tokenFusion := by
    intro p hd hex
    obtain ⟨P,⟨Γ,f,v,hP⟩,h⟩ := F.atomFormula p hd
    obtain ⟨c,hc⟩ := T.comprehension f v
    have trace (t : I ⊕ Label H) :
        N.inClass (F.tokenCode t) c ↔ p (A.single t) :=
      (hc _).trans ((hP _).trans (h t))
    obtain ⟨t,ht⟩ := hex
    obtain ⟨z,hz⟩ := F.traceAggregate c ⟨t,(trace t).mpr ht⟩
    exact ⟨z,fun t => (hz t).trans (trace t)⟩
  payloadSeparation := by
    intro p hd b
    obtain ⟨P,hP,h⟩ := F.payloadFormula p hd
    obtain ⟨c,hc⟩ := T.separate_definable b P hP
    exact ⟨c,fun q => (hc (E.encode q)).trans (and_congr Iff.rfl (h q))⟩
  boundedOrdinalImage := by
    intro b p hd hb hFun
    obtain ⟨P,hP,h⟩ := F.ordinalImageFormula p hd
    have total (x : U) (hx : N.mem x b) : ∃! y, P x y := by
      obtain ⟨q,rfl⟩ := E.surjective x
      let a : Label H := ⟨q,hb q hx⟩
      obtain ⟨i,hi,hu⟩ := hFun a hx
      refine ⟨V.ord i,(h q _).mpr ⟨a,i,rfl,rfl,hi⟩,?_⟩
      intro y hy
      obtain ⟨c,j,e,rfl,hj⟩ := (h q y).mp hy
      exact congrArg V.ord (hu j ((Subtype.ext e : c = a) ▸ hj))
    obtain ⟨r,hr⟩ := T.image_definable b P hP total
    have hr' (x : U) (hx : N.mem x r) : ∃ i, x = V.ord i := by
      obtain ⟨y,_,hy⟩ := (hr x).mp hx
      obtain ⟨q,rfl⟩ := E.surjective y
      obtain ⟨a,i,_,hi,_⟩ := (h q x).mp hy
      exact ⟨i,hi⟩
    obtain ⟨j,hj⟩ := V.bounded_set T complete r hr'
    exact ⟨j,fun a i hb hi => hj i ((hr (V.ord i)).mpr
      ⟨E.encode a.val,hb,(h a.val (V.ord i)).mpr ⟨a,i,rfl,rfl,hi⟩⟩)⟩

/-- From the represented coding and formula data in an ambient model,
the set-coded ordinal recursion yields the full named reverse model. -/
theorem reverse_full_model
    (S : PrivateStages U O) (G : (E.historyAlgebra T).ClassRepresentations S V)
    (R : ProfileAggregates (profileFrame (E.hierarchy T S G)) D)
    (complete : ∀ x, N.OrdinalSet x → ∃ i, x = V.ord i)
    (F : E.ProfileTranslations T R) (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true) : Nonempty (FullTheory R.structureOf) :=
  OrdinalStages.reverse_full_model R (E.codedStages T S G)
    (E.ambientClassOperations T complete F) hSucc hEnabled

end HistoryEncoding
end Mereology
