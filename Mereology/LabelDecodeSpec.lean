import Mereology.CanonicalLabelGraph

namespace Mereology
open LanguageStructure OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable {D : Type u}

namespace LanguageStructure

def GradeAtMost (M : LanguageStructure D) (g x : D) : Prop :=
  ∃ h, M.HasType x h ∧ (h = g ∨ M.Below h g)

def DecodesThrough (M : LanguageStructure D) (pair : D → D → D → Prop) (d g f : D) : Prop :=
  ∀ x, M.GradeAtMost g x →
    (∃ q, M.EncodedValue f x q) ∧
    ∀ q, M.EncodedValue f x q →
      M.IsMarkerCode d q ∧
      ∃ h o u, M.HasType x h ∧ M.MarkerOrdinalCode d h o ∧
        M.IsMarkerCode d u ∧ pair q o u ∧
        ∀ s, M.IsMarkerCode d s →
          (M.CodeMember d s u ↔ ∃ y t, M.Member y x ∧ M.EncodedValue f y t ∧ M.EquivalentCodes d s t)

def LabelRead (M : LanguageStructure D) (pair : D → D → D → D → Prop) (d x q : D) : Prop :=
  ∃ g f r, M.HasType x g ∧ M.DecodesThrough (pair d) d g f ∧
    M.EncodedValue f x r ∧ M.IsMarkerCode d q ∧ M.EquivalentCodes d q r

end LanguageStructure

namespace RepresentedProfiles

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3000000

variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (K : Admission T E H)

local notation "A" => (aggregates T E H K)
local notation "D₀" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker
local notation "lab" => (fun a => (A).single (Sum.inr a))
local notation "ct" => (A).contents
local notation "gv" => GradedValues.value T E H K

theorem grade_at_most (i : N.Ordinal) (x : D₀) :
    (Met).GradeAtMost (mk i) x ↔
      ∃ a : Label H, x = ct a ∧ N.mem a.val.1.val (T.ordinalSucc i).val := by
  constructor
  · rintro ⟨g,hg,hi⟩
    obtain ⟨j,rfl⟩ := (A).empty_iff.mp hg.2.1
    obtain ⟨a,rfl,et⟩ := (A).typed_iff.mp hg
    change a.val.1 = j at et
    subst j
    refine ⟨a,rfl,(T.ordinalSucc_spec i _).mpr ?_⟩
    rcases hi with h | h
    · have eq : a.val.1 = i := Sum.inl.inj ((A).single_injective h)
      exact Or.inr (congrArg Subtype.val eq)
    · exact Or.inl ((A).below_iff.mp h)
  · rintro ⟨a,rfl,ha⟩
    refine ⟨mk a.val.1,(A).typed_iff.mpr ⟨a,rfl,rfl⟩,?_⟩
    rcases (T.ordinalSucc_spec i _).mp ha with h | h
    · exact Or.inr ((A).below_iff.mpr h)
    · exact Or.inl (congrArg mk (Subtype.ext h))

theorem contents_member_labels (x : D₀) (a : Label H) :
    (Met).Member x (ct a) ↔
      ∃ b : Label H, x = ct b ∧ N.mem (E.encode b.val) a.val.2 := by
  constructor
  · rintro ⟨r,⟨b,rfl,rfl⟩,h⟩
    exact ⟨b,rfl,(A).member_iff.mp ⟨lab b,⟨b,rfl,rfl⟩,h⟩⟩
  · rintro ⟨b,rfl,h⟩
    exact (A).member_iff.mpr h

theorem contents_encoded (f : D₀) (a : Label H) (q : D₀) :
    (Met).EncodedValue f (ct a) q ↔ (Met).Edge f (lab a) q := by
  constructor
  · rintro ⟨r,⟨b,rfl,eq⟩,h⟩
    exact (A).contents_injective eq ▸ h
  · exact fun h => ⟨lab a,⟨a,rfl,rfl⟩,h⟩

theorem exists_decoder (B : CodedStages H) (core : Core (Met)) {d : D₀} (hd : (Met).Empty d)
    (G : DefinableOrdinalEnumeration N) (pair : D₀ → D₀ → D₀ → Prop)
    (pairCorrect : ∀ {q g p : D₀} {z i b : U},
      CodeValue T E H K core hd q z → CodeValue T E H K core hd g i →
      CodeValue T E H K core hd p b → (pair q g p ↔ N.OrderedPair z i b))
    (i : N.Ordinal) :
    ∃ f, (Met).DecodesThrough pair d (mk i) f := by
  obtain ⟨f,ft,fv⟩ := canonical_label_graph T E H K B core hd G i
  have closed (a b : Label H) (ha : N.mem a.val.1.val (T.ordinalSucc i).val)
      (hb : N.mem (E.encode b.val) a.val.2) : N.mem b.val.1.val (T.ordinalSucc i).val :=
    (T.ordinalSucc i).property.1 _ _ (H.member_earlier a.property hb).1 ha
  refine ⟨f,?_⟩
  intro x hx
  obtain ⟨a,rfl,ha⟩ := (grade_at_most T E H K i x).mp hx
  refine ⟨(ft a ha).imp (fun q => (contents_encoded T E H K f a q).mpr),?_⟩
  intro q hq
  have vq := fv a q ((contents_encoded T E H K f a q).mp hq)
  obtain ⟨o,ho,vo⟩ := ordinal_code_exists T E H K core hd a.val.1
  obtain ⟨b,hb,hvalues⟩ := GradedValues.value_eqn T E H K a
  obtain ⟨p,vp⟩ := code_value_surjective T E H K core hd G b
  refine ⟨value_code T E H K core hd vq,mk a.val.1,o,p,(A).typed_iff.mpr ⟨a,rfl,rfl⟩,
    ho,value_code T E H K core hd vp,(pairCorrect vq vo vp).mpr hb,?_⟩
  intro s hs
  obtain ⟨w,vw,_⟩ := code_value_exists T E H K core hd hs
  rw [member_value T E H K core hd vw vp,hvalues]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨t,ht⟩ := ft c (closed a c ha hc)
    exact ⟨ct c,t,(A).member_iff.mpr hc,(contents_encoded T E H K f c t).mpr ht,
      (equivalent_value T E H K core hd vw (fv c t ht)).mpr rfl⟩
  · rintro ⟨y,t,hy,ht,eq⟩
    obtain ⟨c,rfl,hc⟩ := (contents_member_labels T E H K y a).mp hy
    exact ⟨c,hc,(equivalent_value T E H K core hd vw
      (fv c t ((contents_encoded T E H K f c t).mp ht))).mp eq⟩

end
end RepresentedProfiles
end Mereology
