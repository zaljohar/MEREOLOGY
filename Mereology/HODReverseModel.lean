import Mereology.LabelReadback

namespace Mereology
open LanguageStructure OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

namespace RepresentedProfiles

variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (K : Admission T E H)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

local notation "A" => (aggregates T E H K)
local notation "D₀" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker
local notation "ct" => (A).contents
local notation "gv" => GradedValues.value T E H K

private theorem markerOrdinal_is_empty {d e q : D₀} (h : (Met).MarkerOrdinalCode d e q) :
    (Met).Empty e := by
  obtain ⟨a,r,hn,ha,_⟩ := h
  exact ((ha e).mp hn.1.1).1

def readback (B : CodedStages H) (core : Core (Met)) {d : D₀} (hd : (Met).Empty d)
    (G : DefinableOrdinalEnumeration N) :
    GraphInterpretation.Readback d (markerInterpretation T E H K core hd G) where
  empty e i := e = mk i
  read x b := ∃ a : Label H, x = ct a ∧ b = gv a
  empty_exists i := ⟨mk i,(A).empty_marker i,rfl⟩
  empty_unique h₁ h₂ := Sum.inl.inj ((A).single_injective (h₁.symm.trans h₂))
  ordinal_exists := by
    rintro _ i rfl
    exact ordinal_code_exists T E H K core hd i
  ordinal_sound := by
    intro e q h
    obtain ⟨i,rfl⟩ := (A).empty_iff.mp (markerOrdinal_is_empty T E H K h)
    exact ⟨i,rfl,ordinal_code_value T E H K core hd i h⟩
  exists_read := by
    rintro _ ⟨r,a,_,rfl⟩
    exact ⟨gv a,a,rfl,rfl⟩
  read_injective := by
    rintro _ _ _ ⟨a,rfl,ea⟩ ⟨b,rfl,eb⟩
    exact congrArg ct (GradedValues.injective T E H K (ea.symm.trans eb))
  labelSyntax := (MarkerSyntax.readSyntax (Met)).formula
  labelBare := MarkerSyntax.read_bare _
  label_correct := by
    intro x q
    refine ((MarkerSyntax.readSyntax (Met)).correct _).trans ((labelRead_correct T E H K B core hd G x q).trans ?_)
    exact ⟨fun ⟨a,h,v⟩ => ⟨gv a,⟨a,h,rfl⟩,v⟩,fun ⟨_,⟨a,h,rfl⟩,v⟩ => ⟨a,h,v⟩⟩

end
end RepresentedProfiles

namespace KelleyMorse

/-- The reverse construction with the private successor stages disabled. -/
theorem reverse_model_untagged_uniform (T : KelleyMorse N) (G : DefinableOrdinalEnumeration N) :
    ∃ (M : LanguageStructure (RepresentedProfiles.Aggregate T.toAxioms
        (G.coding T.toAxioms) (G.hierarchy T.toAxioms))),
      Nonempty (FullTheory M) ∧
      ∃ p : OpenFormula _ 2, p.bare = true ∧ ∀ x, M.Labeled x →
        ∃ e, M.Empty e ∧ ∀ y, p.eval M (extend e (extend y Fin.elim0)) ↔ y = x := by
  let Q := T.toAxioms
  let E := G.coding Q
  let H := G.hierarchy Q
  let S := G.untagged Q
  let B : CodedStages H := (E.historyEncoding Q).codedStages Q S.scheme
    (RepresentedHistories.classRepresentations Q E S)
  obtain ⟨c,hc⟩ := RepresentedHistories.admittedClass Q E S
  let K : RepresentedProfiles.Admission Q E H := ⟨c,hc⟩
  obtain ⟨core⟩ := G.represented_core Q K
  let A := RepresentedProfiles.aggregates Q E H K
  let d := A.marker Q.ordinalFrame.zero
  have hd := A.empty_marker Q.ordinalFrame.zero
  let I := RepresentedProfiles.markerInterpretation Q E H K core hd G
  let R := RepresentedProfiles.readback Q E H K B core hd G
  have hd' : GraphInterpretation.LeastEmpty A.structureOf d := by
    refine ⟨hd,?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ := A.empty_iff.mp hf
    rcases Q.ordinalFrame.trichotomy i Q.ordinalFrame.zero with hi | hi | hi
    · exact (Q.ordinalFrame.zero_least i hi).elim
    · exact Or.inl (congrArg A.marker hi)
    · exact Or.inr (A.below_iff.mpr hi)
  have hu (x : _) (hx : GraphInterpretation.LeastEmpty A.structureOf x) : x = d := by
    rcases hx.2 d hd with h | h
    · exact h.symm
    · obtain ⟨i,hi⟩ := A.empty_iff.mp hx.1
      exact (Q.ordinalFrame.zero_least i (A.below_iff.mp (hi ▸ h))).elim
  exact ⟨A.structureOf,satisfaction_expansion core (fun x hx =>
    GraphInterpretation.named_of_readback I R G hd' hu x hx),
    GraphInterpretation.uniform_naming I R G hd' hu⟩

theorem reverse_model_untagged (T : KelleyMorse N) (G : DefinableOrdinalEnumeration N) :
    ∃ (M : LanguageStructure (RepresentedProfiles.Aggregate T.toAxioms
        (G.coding T.toAxioms) (G.hierarchy T.toAxioms))), Nonempty (FullTheory M) := by
  obtain ⟨M,h,_⟩ := T.reverse_model_untagged_uniform G
  exact ⟨M,h⟩

end KelleyMorse
end Mereology
