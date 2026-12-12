import Mereology.OrdinalHistories
import Mereology.ProfileModel
import Mereology.TagNames

namespace Mereology
namespace OrdinalStages

universe u v w
variable {I : Type u} {U : Type v} {D : Type w} {O : OrdinalFrame I}
variable {C : PayloadCodes I U O} {S : PrivateStages U O} (H : Hierarchy C S)

abbrev Label := {q : PotentialLabel I U // H.admitted q}

def emptyLabel (i : I) : Label H := ⟨(i,C.empty),H.admitted_empty i⟩

def tagLabel (a : Label H) (ha : S.Eligible a.val) : Label H :=
  ⟨(S.tag a.val,C.pair C.root a.val),H.admitted_tag a.property ha⟩

/-- Membership and grade on the labels produced by the recursion. -/
def profileFrame : ProfileFrame I (Label H) where
  lt := O.lt
  irrefl := O.irrefl
  trans := O.trans
  total := O.trichotomy
  higher i := ⟨O.succ i,O.lt_succ i⟩
  limit := ⟨O.firstLimit,O.firstLimit_limit⟩
  grade a := a.val.1
  elements a b := C.mem a.val b.val.2
  descent := fun {a b} h => (H.member_earlier b.property h).1
  extensional := by
    intro a b eq h
    apply Subtype.ext
    refine Prod.ext eq (C.ext ?_)
    intro q
    constructor
    · intro hp
      exact (h ⟨q,(H.member_earlier a.property hp).2⟩).mp hp
    · intro hp
      exact (h ⟨q,(H.member_earlier b.property hp).2⟩).mpr hp
  cover := by
    intro i j hij
    rcases O.zero_or_succ_or_limit j with rfl | ⟨k,rfl⟩ | hl
    · exact (O.zero_least i hij).elim
    · let a := emptyLabel H k
      let b : Label H :=
        ⟨(O.succ k,C.single a.val),H.admitted_successor (fun q h => by
          have e := (C.mem_single q a.val).mp h
          exact ⟨congrArg Prod.fst e,e.symm ▸ a.property⟩)⟩
      exact ⟨a,b,rfl,(C.mem_single _ _).mpr rfl,(O.below_succ i k).mp hij⟩
    · have h (q : PotentialLabel I U) (hq : C.mem q (C.emptyProfilesBelow j)) :
          O.lt q.1 j ∧ H.admitted q := by
        obtain ⟨hq,hp⟩ := (C.mem_emptyProfilesBelow q j).mp hq
        exact ⟨hq,(show (q.1,C.empty) = q from Prod.ext rfl hp.symm) ▸ H.admitted_empty q.1⟩
      have hcf : C.StrictlyCofinal (C.emptyProfilesBelow j) j := by
        intro k hk
        obtain ⟨i,hki,hij⟩ := hl.2 k hk
        exact ⟨(i,C.empty),(C.mem_emptyProfilesBelow _ _).mpr ⟨hij,rfl⟩,hki,hij⟩
      let b : Label H := ⟨(j,C.emptyProfilesBelow j),H.admitted_limit hl h hcf⟩
      exact ⟨emptyLabel H i,b,rfl,(C.mem_emptyProfilesBelow _ _).mpr ⟨hij,rfl⟩,Or.inl rfl⟩

variable {H}
variable (A : ProfileAggregates (profileFrame H) D)

local notation "M" => A.structureOf

/-- The ambient class operations used by the reverse model. Separation
is applied to the supplied set of potential labels. Size is the bounded
ordinal image of an ambient set of labels under a class function. -/
structure AmbientClassOperations where
  tokenFusion : ∀ p, Definable₁ M p → (∃ a, p (A.single a)) →
    ∃ z, ∀ a, A.atoms z a ↔ p (A.single a)
  payloadSeparation : ∀ p, Definable₁ M p → ∀ b : U, ∃ c : U, ∀ q,
    C.mem q c ↔ C.mem q b ∧ ∃ a : Label H, a.val = q ∧ p (A.contents a)
  boundedOrdinalImage : ∀ b : U, ∀ p, Definable₂ M p →
    (∀ q, C.mem q b → H.admitted q) →
    (∀ a : Label H, C.mem a.val b → ∃! i, p (A.contents a) (A.marker i)) →
    ∃ j, ∀ (a : Label H) i, C.mem a.val b → p (A.contents a) (A.marker i) → O.lt i j

variable (B : CodedStages H)
include B

theorem supplies (K : AmbientClassOperations A) : A.Supplies where
  fusion := K.tokenFusion
  emptyAt i := ⟨emptyLabel H i,rfl⟩
  homogeneous := by
    intro p j hd h
    obtain ⟨c,hc⟩ := K.payloadSeparation p hd (B.levels j)
    have admitted : H.admitted (O.succ j,c) := H.admitted_successor (by
      intro q hq
      exact (B.mem_levels j q).mp ((hc q).mp hq).1)
    refine ⟨⟨(O.succ j,c),admitted⟩,?_⟩
    intro a
    change C.mem a.val c ↔ p (A.contents a)
    constructor
    · intro ha
      obtain ⟨_,b,e,hb⟩ := (hc a.val).mp ha
      exact (Subtype.ext e : b = a) ▸ hb
    · intro ha
      exact (hc a.val).mpr ⟨(B.mem_levels j a.val).mpr ⟨h a ha,a.property⟩,a,rfl,ha⟩
  cofinal := by
    intro p i hd hn h hcf
    let prior := B.earlier i
    obtain ⟨c,hc⟩ := K.payloadSeparation p hd prior
    have hc' (q : PotentialLabel I U) : C.mem q c → O.lt q.1 i ∧ H.admitted q :=
      fun hq => (B.mem_earlier i q).mp ((hc q).mp hq).1
    have hi : O.IsLimit i := by
      obtain ⟨a,ha⟩ := hn
      exact ⟨⟨a.val.1,h a ha⟩,fun j hj => by
        obtain ⟨a,ha,hja⟩ := hcf j hj
        exact ⟨a.val.1,hja,h a ha⟩⟩
    have agreed (a : Label H) : C.mem a.val c ↔ p (A.contents a) := by
      constructor
      · intro ha
        obtain ⟨_,b,e,hb⟩ := (hc a.val).mp ha
        exact (Subtype.ext e : b = a) ▸ hb
      · intro ha
        exact (hc a.val).mpr ⟨(B.mem_earlier i a.val).mpr ⟨h a ha,a.property⟩,a,rfl,ha⟩
    have cofinal : C.StrictlyCofinal c i := by
      intro j hj
      obtain ⟨a,ha,hja⟩ := hcf j hj
      exact ⟨a.val,(agreed a).mpr ha,hja,h a ha⟩
    exact ⟨⟨(i,c),H.admitted_limit hi hc' cofinal⟩,rfl,agreed⟩
  bounded b p hd h :=
    K.boundedOrdinalImage b.val.2 p hd (fun _ h => (H.member_earlier b.property h).2) h

theorem reverse_core (K : AmbientClassOperations A) : Core M :=
  A.model (supplies A B K)

omit B

theorem root_label_unique (b : Label H) (hb : b.val.1 = O.zero) :
    b = emptyLabel H O.zero := by
  have eq : b.val = (O.zero,b.val.2) := Prod.ext hb rfl
  have h := (H.admitted_root_iff _).mp (eq ▸ b.property)
  exact Subtype.ext (Prod.ext hb h)

private theorem root_aggregate_unique {x : D} (hx : (A.structureOf).HasType x (A.marker O.zero)) :
    x = A.contents (emptyLabel H O.zero) := by
  obtain ⟨a,rfl,ha⟩ := A.typed_iff.mp hx
  exact congrArg A.contents (root_label_unique a ha)

private theorem contents_grade_one (b : Label H) (hb : b.val.1 = O.succ O.zero)
    {q : PotentialLabel I U} (hq : C.mem q b.val.2) : q = C.root := by
  have eq : b.val = (O.succ O.zero,b.val.2) := Prod.ext hb rfl
  exact H.admitted_first_successor (eq ▸ b.property) q hq

theorem aligned_grade_one (a b : Label H)
    (ha : a.val.1 = O.succ O.zero) (hb : b.val.1 = O.succ O.zero)
    (hOcc : ((A.structureOf).Member (A.contents (emptyLabel H O.zero)) (A.contents a)) ↔
      ((A.structureOf).Member (A.contents (emptyLabel H O.zero)) (A.contents b))) : a = b := by
  let a₀ := emptyLabel H O.zero
  have hOcc' : C.mem C.root a.val.2 ↔ C.mem C.root b.val.2 :=
    (A.member_iff (a := a₀) (b := a)).symm.trans
      (hOcc.trans (A.member_iff (a := a₀) (b := b)))
  apply Subtype.ext
  refine Prod.ext (ha.trans hb.symm) (C.ext ?_)
  intro q
  constructor
  · intro h
    have eq := contents_grade_one a ha h
    rw [eq] at h ⊢
    exact hOcc'.mp h
  · intro h
    have eq := contents_grade_one b hb h
    rw [eq] at h ⊢
    exact hOcc'.mpr h

private theorem grade_one_root_member (b : Label H) (hb : b.val.1 = O.succ O.zero)
    (h : ∃ y, (A.structureOf).Member y (A.contents b)) :
    (A.structureOf).Member (A.contents (emptyLabel H O.zero)) (A.contents b) := by
  obtain ⟨y,a,⟨l,rfl,rfl⟩,ha⟩ := h
  have hc := (A.label_contents b l).mp (A.single_part.mp ha)
  have eq := contents_grade_one b hb hc
  apply (A.member_iff (a := emptyLabel H O.zero)).mpr
  change C.mem C.root b.val.2
  rwa [← eq]

private theorem mixed_iff (b : Label H) :
    (A.structureOf).Mixed (A.contents b) ↔
      ∃ a c : Label H, C.mem a.val b.val.2 ∧ C.mem c.val b.val.2 ∧ a.val.1 ≠ c.val.1 := by
  constructor
  · rintro ⟨x,y,e,f,hx,hy,he,hf,hne⟩
    obtain ⟨i,rfl⟩ := A.empty_iff.mp he.2.1
    obtain ⟨j,rfl⟩ := A.empty_iff.mp hf.2.1
    obtain ⟨a,rfl,hea⟩ := A.typed_iff.mp he
    obtain ⟨c,rfl,hfc⟩ := A.typed_iff.mp hf
    refine ⟨a,c,A.member_iff.mp hx,A.member_iff.mp hy,?_⟩
    intro eq
    exact hne (congrArg A.marker (hea.symm.trans (eq.trans hfc)))
  · rintro ⟨a,c,ha,hc,hne⟩
    refine ⟨A.contents a,A.contents c,A.marker a.val.1,A.marker c.val.1,
      A.member_iff.mpr ha,A.member_iff.mpr hc,A.typed_iff.mpr ⟨a,rfl,rfl⟩,
      A.typed_iff.mpr ⟨c,rfl,rfl⟩,?_⟩
    intro eq
    exact hne (Sum.inl.inj (A.single_injective eq :
      (Sum.inl a.val.1 : I ⊕ Label H) = Sum.inl c.val.1))

theorem names (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true) (x : D) (hx : (A.structureOf).Labeled x) : PureEmptyNamed M x := by
  classical
  obtain ⟨q,b,_,rfl⟩ := hx
  let a₀ := emptyLabel H O.zero
  rcases O.trichotomy b.val.1 (O.succ O.zero) with hlow | hone | hhigh
  · have hb : b.val.1 = O.zero :=
      ((O.below_succ b.val.1 O.zero).mp hlow).resolve_right (O.zero_least _)
    have e := root_label_unique b hb
    subst b
    apply pure_name_of_unique_empty_payload (A.empty_marker O.zero)
      (A.typed_iff.mpr ⟨a₀,rfl,rfl⟩) _ (fun y hy _ => root_aggregate_unique A hy)
    rintro ⟨y,q,⟨c,rfl,rfl⟩,hc⟩
    exact C.mem_empty c.val ((A.label_contents a₀ c).mp (A.single_part.mp hc))
  · have typed : (A.structureOf).HasType (A.contents b) (A.marker (O.succ O.zero)) :=
      A.typed_iff.mpr ⟨b,rfl,hone⟩
    by_cases hn : ∃ y, (A.structureOf).Member y (A.contents b)
    · apply pure_name_of_unique_nonempty_payload (A.empty_marker _) typed hn
      intro y hy hy'
      obtain ⟨c,rfl,hc⟩ := A.typed_iff.mp hy
      apply congrArg A.contents
      apply aligned_grade_one A c b hc hone
      exact ⟨fun _ => grade_one_root_member A b hone hn,
        fun _ => grade_one_root_member A c hc hy'⟩
    · apply pure_name_of_unique_empty_payload (A.empty_marker _) typed hn
      intro y hy hy'
      obtain ⟨c,rfl,hc⟩ := A.typed_iff.mp hy
      apply congrArg A.contents
      apply aligned_grade_one A c b hc hone
      exact ⟨fun h => (hy' ⟨A.contents a₀,h⟩).elim,fun h => (hn ⟨A.contents a₀,h⟩).elim⟩
  · let c := tagLabel H b ⟨hEnabled,hhigh⟩
    have hzero : O.lt O.zero b.val.1 := O.trans (O.lt_succ O.zero) hhigh
    have hne : (emptyLabel H O.zero).val.1 ≠ b.val.1 :=
      fun e => O.irrefl _ (e ▸ hzero)
    have mix : (A.structureOf).Mixed (A.contents c) :=
      (mixed_iff A c).mpr ⟨a₀,b,(C.mem_pair _ _ _).mpr (Or.inl rfl),
        (C.mem_pair _ _ _).mpr (Or.inr rfl),hne⟩
    apply pure_name_of_private_tag (tag := A.marker (S.tag b.val)) (root := A.marker O.zero)
      (c := A.contents c) (a := A.contents a₀)
      (A.empty_marker _) (A.empty_marker _) (A.typed_iff.mpr ⟨c,rfl,rfl⟩) mix
    · intro u hu hmix
      obtain ⟨a,rfl,ha⟩ := A.typed_iff.mp hu
      obtain ⟨q,r,hq,hr,hne⟩ := (mixed_iff A a).mp hmix
      have e := H.tag_stage_mixed hSucc a.property ha ⟨q.val,r.val,hq,hr,hne⟩
      exact congrArg A.contents (Subtype.ext (Prod.ext ha e) : a = c)
    · exact A.typed_iff.mpr ⟨a₀,rfl,rfl⟩
    · exact fun _ => root_aggregate_unique A
    · exact fun e => hne (congrArg (fun a : Label H => a.val.1) (A.contents_injective e).symm)
    · exact A.member_iff.mpr ((C.mem_pair _ _ _).mpr (Or.inr rfl))
    · intro y
      rintro ⟨q,⟨a,eq,rfl⟩,hq⟩
      have h := A.member_iff.mp (show (A.structureOf).Member (A.contents a) (A.contents c) from
        ⟨q,⟨a,eq,rfl⟩,hq⟩)
      exact ((C.mem_pair _ _ _).mp h).imp
        (fun e => congrArg A.contents (Subtype.ext e : a = a₀))
        (fun e => congrArg A.contents (Subtype.ext e : a = b))

include B

/-- The coded ordinal recursion gives a model of the core and of the
empty-marker naming axiom, in a represented ambient class domain
satisfying the displayed set and class operations. -/
theorem reverse_full_model (K : AmbientClassOperations A) (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true) :
    Nonempty (FullTheory M) :=
  satisfaction_expansion (reverse_core A B K) (names A hSucc hEnabled)

omit B in
/-- Reverse model using set-coded initial histories and represented
ordinal least-element principles. No external well-foundedness hypothesis
is used by this endpoint. -/
theorem reverse_full_model_from_histories (G : HistoryAlgebra C)
    (P : G.HistoryPrinciples S)
    (B : ProfileAggregates (profileFrame (G.hierarchy S P)) D)
    (K : AmbientClassOperations B) (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true) : Nonempty (FullTheory B.structureOf) :=
  reverse_full_model B (G.codedStages S P) K hSucc hEnabled

end OrdinalStages
end Mereology
