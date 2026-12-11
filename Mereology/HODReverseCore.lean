import Mereology.KelleyMorse
import Mereology.SetFormulas

namespace Mereology

open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

namespace DefinableOrdinalEnumeration

variable (T : TwoSortedSetAxioms N) (G : DefinableOrdinalEnumeration N)

theorem private_stage_disabled (i : PotentialLabel N.Ordinal U) : ¬ (G.untagged T).scheme.Eligible i := by
  intro h
  cases h.1

noncomputable def hierarchy :=
  RepresentedHistories.hierarchy T (G.coding T) (G.untagged T)

theorem represented_core
    (K : RepresentedProfiles.Admission T (G.coding T) (G.hierarchy T)) :
    Nonempty (Core (RepresentedProfiles.aggregates T (G.coding T) (G.hierarchy T) K).structureOf) := by
  let E := G.coding T
  let P := G.untagged T
  let A := RepresentedProfiles.aggregates T E (G.hierarchy T) K
  exact ⟨OrdinalStages.reverse_core A
    ((E.historyEncoding T).codedStages T P.scheme (RepresentedHistories.classRepresentations T E P))
    ((E.historyEncoding T).ambientClassOperations T T.ordinalPresentation_complete
      (RepresentedProfiles.translations T E (G.hierarchy T) K))⟩

theorem reverse_core :
    ∃ M : LanguageStructure (RepresentedProfiles.Aggregate T (G.coding T) (G.hierarchy T)),
      Nonempty (Core M) := by
  obtain ⟨c,hc⟩ := RepresentedHistories.admittedClass T (G.coding T) (G.untagged T)
  let K : RepresentedProfiles.Admission T (G.coding T) (G.hierarchy T) := ⟨c,hc⟩
  exact ⟨_,G.represented_core T K⟩

end DefinableOrdinalEnumeration

namespace KelleyMorse

/-- The full reverse interpretation from the ordinal-enumeration
consequence of V = HOD, using the private successor-stage construction. -/
theorem reverse_model_of_definableEnumeration (T : KelleyMorse N)
    (G : DefinableOrdinalEnumeration N) :
    ∃ (D : Type u) (M : LanguageStructure D), Nonempty (FullTheory M) := by
  let C := G.enumeration T.toAxioms
  exact T.reverse_model ⟨C.relation,C.forward,C.backward⟩

end KelleyMorse

end Mereology
