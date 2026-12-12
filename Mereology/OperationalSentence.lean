import Mereology.PairedAxioms
import Mereology.OperationalNames

namespace Mereology.Paired

universe u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Quote the operational naming sentence in the primitive paired language. -/
private def quotedOperationalNaming :
    {f : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      f.realize M v ↔ M.OperationalNaming} := by
  quote_paired_axiom ed

def operationalNamingSentence : Formula := (quotedOperationalNaming.{0}).val

theorem realize_operationalNamingSentence {D : Type u} (M : Structure D) (v : Nat → D) :
    operationalNamingSentence.realize M v ↔ M.OperationalNaming :=
  (quotedOperationalNaming.{u}).property D M v

private def slotsBound (bound : List Nat) : Formula → Bool
  | .equal i j | .part i j | .labels i j => bound.contains i && bound.contains j
  | .pair i j k => bound.contains i && bound.contains j && bound.contains k
  | .neg p => slotsBound bound p
  | .conj p q => slotsBound bound p && slotsBound bound q
  | .ex i p => slotsBound (i :: bound) p

private theorem mem_of_free_of_scoped (p : Formula) (i : Nat) (bound : List Nat)
    (h : slotsBound bound p = true) (hi : p.Free i) : i ∈ bound := by
  induction p generalizing bound with
  | equal a b | part a b | labels a b =>
    simp [slotsBound] at h
    rcases hi with rfl | rfl
    · exact h.1
    · exact h.2
  | pair a b c =>
    simp [slotsBound] at h
    rcases hi with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  | neg p ih => exact ih bound h hi
  | conj p q ihp ihq =>
    simp [slotsBound] at h
    exact hi.elim (ihp bound h.1) (ihq bound h.2)
  | ex a p ih =>
    have hm := ih (a :: bound) h hi.2
    exact (List.mem_cons.mp hm).resolve_left hi.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem operationalNamingSentence_closed (i : Nat) :
    ¬ operationalNamingSentence.Free i := by
  have h : slotsBound [] operationalNamingSentence = true := by decide
  intro hi
  exact List.not_mem_nil (mem_of_free_of_scoped _ _ _ h hi)

end Mereology.Paired

namespace Mereology.Paired

universe u

/-- All paired base axioms together with the original four-operation ON. -/
inductive OperationalAxiom : Formula → Prop where
  | base : BaseAxiom p → OperationalAxiom p
  | naming : OperationalAxiom operationalNamingSentence

theorem OperationalAxiom.closed {p : Formula} (h : OperationalAxiom p) (i : Nat) :
    ¬ p.Free i := by
  cases h with
  | base hb => exact hb.closed i
  | naming => exact operationalNamingSentence_closed i

theorem OperationalTheory.realize_axiom {D : Type u} {M : Structure D}
    (T : OperationalTheory M) {p : Formula} (h : OperationalAxiom p) (v : Nat → D) :
    p.realize M v := by
  cases h with
  | base hb => exact T.toBaseTheory.realize_base_axiom hb v
  | naming => exact (realize_operationalNamingSentence M v).mpr T.naming

end Mereology.Paired

namespace Mereology.KelleyMorse

universe u

theorem finite_tree_operational_consistency {U Cl : Type u} {N : TwoSortedModel U Cl}
    (T : KelleyMorse N) (hGC : N.GlobalChoice) :
    Paired.SyntacticallyConsistent Paired.OperationalAxiom := by
  obtain ⟨_, M, h⟩ := T.finite_tree_operational hGC
  exact Paired.syntactic_consistency_of_nonempty_model M h.inhabited fun _ hp v => h.realize_axiom hp v

end Mereology.KelleyMorse

namespace Mereology.KelleyMorse

open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

/-- The finite-tree construction validates the first-order translations of
the exact paired operational axioms in the same source structure. -/
theorem finite_tree_translates_operational_axioms (T : KelleyMorse N)
    (hGC : N.GlobalChoice) :
    ∃ (D : Type u) (M : Paired.Structure D) (I : Paired.ClassPairInterpretation N M),
      ∀ p, Paired.OperationalAxiom p → ∀ v : Nat → D,
        (I.translate (Γ := []) (fun i => .inr (I.repr (v i))) p).holds N.noParams := by
  obtain ⟨g, hf, hb⟩ := hGC
  let G : ReverseGlobalChoice.Enumeration (N := N) := ⟨g, hf, hb⟩
  let C := T.toAxioms
  let E := ReverseGlobalChoice.coding C G
  let S := ReverseGlobalChoice.tags C G
  let H := RepresentedHistories.hierarchy C E S
  obtain ⟨a, ha⟩ := RepresentedHistories.admittedClass C E S
  let A : RepresentedProfiles.Admission C E H := ⟨a, ha⟩
  let B := (E.historyEncoding C).codedStages C S.scheme
    (RepresentedHistories.classRepresentations C E S)
  let I := AmbientProfileTrees.interpretation C E H A
  have h := AmbientProfileTrees.tree_operational_theory C E H A B (ReverseGlobalChoice.tags_successor C G) rfl
  refine ⟨_, _, I, fun p hp v => ?_⟩
  exact (I.translate_correct p _ _ v (fun _ => rfl)).mpr (h.realize_axiom hp v)

end Mereology.KelleyMorse
