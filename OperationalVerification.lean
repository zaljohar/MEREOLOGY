import Mereology

open Mereology

universe u

theorem operational_sentence_model {U Cl : Type u} {N : TwoSortedModel U Cl}
    (T : KelleyMorse N) (choice : N.GlobalChoice) :
    ∃ (D : Type u) (M : Paired.Structure D),
      Paired.BaseTheory M ∧ ∀ v, Paired.operationalNamingSentence.realize M v := by
  obtain ⟨D, M, h⟩ := T.finite_tree_operational choice
  exact ⟨D, M, h.toBaseTheory,
    fun v => (Paired.realize_operationalNamingSentence M v).mpr h.naming⟩

#print axioms Mereology.Paired.operationalNamingSentence_closed
#print axioms Mereology.Paired.realize_operationalNamingSentence
#print axioms Mereology.KelleyMorse.finite_tree_operational
#print axioms Mereology.AmbientProfileTrees.operational_name_to_ED
#print axioms Mereology.Paired.BaseTheory.leastStageClosure_iff
#print axioms Mereology.AmbientProfileTrees.leastStageClosure_exists
#print axioms Mereology.Paired.BaseTheory.support_union
#print axioms Mereology.Paired.BaseTheory.support_intersection
#print axioms Mereology.Paired.BaseTheory.support_difference
#print axioms Mereology.Paired.BaseTheory.member_support_union
#print axioms Mereology.Paired.BaseTheory.support_product
#print axioms Mereology.Paired.BaseTheory.edge_domain
#print axioms Mereology.Paired.BaseTheory.edge_converse
#print axioms Mereology.Paired.BaseTheory.edge_composition
#print axioms operational_sentence_model
#print axioms Mereology.KelleyMorse.operationalAxiom_iff_globalChoice
#print axioms Mereology.KelleyMorse.finite_tree_of_operationalAxiom
#print axioms Mereology.Paired.BaseTheory.least_definable_types
#print axioms Mereology.KelleyMorse.holds_operationalAxiomSentence
#print axioms Mereology.Paired.BaseTheory.type_trichotomy
#print axioms Mereology.Paired.OperationalAxiom.closed
#print axioms Mereology.Paired.OperationalTheory.realize_axiom
#print axioms Mereology.KelleyMorse.finite_tree_operational_consistency
#print axioms Mereology.RudimentaryGraphs.read_operation
#print axioms Mereology.RudimentaryGraphs.pairing_on_codes
#print axioms Mereology.RudimentaryGraphs.difference_on_codes
#print axioms Mereology.KelleyMorse.finite_tree_translates_operational_axioms
#print axioms Mereology.Paired.CoreRestriction.step_iff
#print axioms Mereology.Paired.CoreRestriction.below_iff
#print axioms Mereology.Paired.CoreRestriction.core
#print axioms Mereology.Paired.CoreRestriction.quotient_is_KelleyMorse
#print axioms Mereology.OperationalRudimentary.selector_bounded
#print axioms Mereology.OperationalRudimentary.StageData.computes_stage
#print axioms Mereology.OperationalRudimentary.name_computes
#print axioms Mereology.SetLikeClassOrder.globalChoice
#print axioms Mereology.Paired.CoreRestriction.quotient_globalChoice_of_order
#print axioms Mereology.Paired.CoreRestriction.represented_key_order
#print axioms Mereology.Paired.CoreRestriction.quotient_globalChoice
#print axioms Mereology.Paired.operational_equi_interpretability
