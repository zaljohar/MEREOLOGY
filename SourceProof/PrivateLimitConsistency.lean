import PrivateLimitSourceConsistency
import Mereology.PrivateLimitEquiInterpretability
import Mereology.PrivateLimitModelOfAxioms

namespace Mereology.KelleyMorse

/-- The checked source and target axiom presentations give the forward
relative consistency implication between the actual proof calculi. -/
theorem finite_tree_privateLimit_relative_consistency (h : SourceConsistent) :
    Paired.SyntacticallyConsistent Paired.PrivateLimitAxiom := by
  obtain ⟨_, _, _, T, hGC⟩ := source_model h
  obtain ⟨_, _, hModel⟩ := T.finite_tree_privateLimit hGC
  exact hModel.consistent_of_model

/-- Syntactic source consistency is equivalent to existence of a
private-limit paired model. -/
theorem source_consistent_iff_privateLimit_model :
    SourceConsistent ↔
      ∃ (D : Type) (M : Paired.Structure D), Paired.PrivateLimitTheory M := by
  constructor
  · intro h
    obtain ⟨_, _, _, T, hGC⟩ := source_model h
    exact T.finite_tree_privateLimit hGC
  · rintro ⟨_, _, T⟩
    exact source_consistent_of_privateLimit_model T

/-- A nonempty model of the closed paired private-limit sentences
witnesses consistency of the source LK theory. -/
theorem source_consistent_of_privateLimit_axiomModel
    {D : Type} {M : Paired.Structure D} (hne : Nonempty D)
    (h : ∀ p, Paired.PrivateLimitAxiom p → ∀ v, p.realize M v) : SourceConsistent :=
  source_consistent_of_privateLimit_model (Paired.privateLimitTheory_of_realize_axioms hne h)

end Mereology.KelleyMorse
