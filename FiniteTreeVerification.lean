import Mereology

open Mereology

#print axioms AmbientFiniteTrees.leaf_ne_branch
#print axioms AmbientFiniteTrees.branch_injective
#print axioms AmbientFiniteTrees.tree_cases
#print axioms AmbientFiniteTrees.tree_set_exists
#print axioms AmbientTreeAggregates.stage_support_set
#print axioms AmbientTreeAggregates.stage_codes_from_support
#print axioms AmbientProfileTrees.stage_codes
#print axioms Paired.ClassPairInterpretation.translate_correct
#print axioms AmbientProfileTrees.atomic_comprehension
#print axioms AmbientProfileTrees.schema_successor
#print axioms AmbientProfileTrees.schema_limit
#print axioms AmbientProfileTrees.schema_size
#print axioms KelleyMorse.finite_tree_base
#print axioms AmbientProfileTrees.below_markers
#print axioms TwoSortedSetAxioms.exists_least_nonzero_limit
#print axioms AmbientProfileTrees.omega_of_least
#print axioms OrdinalFrame.below_numeral
#print axioms AmbientProfileTrees.finiteIndices
#print axioms AmbientTreeAggregates.fixedTuple_of_list
#print axioms AmbientTreeAggregates.tuple_tails
#print axioms AmbientTreeAggregates.tuple_assignment
#print axioms AmbientTreeAggregates.assignment_list
#print axioms AmbientTreeAggregates.tuple_parameters
#print axioms AmbientTreeAggregates.tupleSpec_correct
#print axioms AmbientTreeAggregates.tuple_injective
#print axioms AmbientTreeAggregates.positionSpec_correct
#print axioms AmbientTreeAggregates.agreeSpec_correct
#print axioms AmbientTreeAggregates.formula_code_of_lines
#print axioms AmbientTreeAggregates.represented_truth_rows
#print axioms AmbientTreeAggregates.truth_table_of_lines
#print axioms AmbientProfileTrees.bounded_root_name
#print axioms AmbientProfileTrees.bounded_first_grade_name
#print axioms AmbientProfileTrees.bounded_private_tag_name
#print axioms AmbientProfileTrees.stage_support_and_codes
#print axioms AmbientProfileTrees.decoder_correct
#print axioms AmbientProfileTrees.slot_correct
#print axioms AmbientTreeAggregates.agrees_except_iff_lists
#print axioms AmbientProfileTrees.numeric_program_table
#print axioms AmbientProfileTrees.programRow_realizes
#print axioms Paired.Formula.emit_valid
#print axioms Paired.Formula.emit_recovers
#print axioms AmbientProfileTrees.finite_satisfaction
#print axioms AmbientProfileTrees.every_profile_bounded_name
#print axioms AmbientProfileTrees.ED_of_bounded_name
#print axioms AmbientProfileTrees.full_tree_theory
#print axioms KelleyMorse.finite_tree_full
#print axioms KelleyMorse.finite_tree_full_of_definableEnumeration
#print axioms Paired.Derives.sound
#print axioms KelleyMorse.finite_tree_nonderivability

namespace FiniteTreeSemanticAudit
open Mereology.Paired

universe u

theorem membership_direction {D : Type u} (M : Structure D) (x y : D) :
    M.toLanguageStructure.Member x y ↔ ∃ a, M.labels a x ∧ M.part a y := Iff.rfl

theorem paired_binding {D : Type u} (M : Structure D) (v : Nat → D) :
    (Formula.ex 0 (.conj (.equal 0 1) (.ex 0 (.pair 0 1 2)))).realize M v ↔
      ∃ a, M.pair a (v 1) (v 2) := by
  simp only [Paired.Formula.realize, assign_same, assign_other _ _ _ _ (by decide : 1 ≠ 0),
    assign_other _ _ _ _ (by decide : 2 ≠ 0)]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v 1, rfl, h⟩⟩

theorem no_bottom_from_infinity {D : Type u} (M : Structure D) (h : Theory M) :
    ¬ ∃ b, ∀ x, M.part b x := by
  rintro ⟨b,hb⟩
  obtain ⟨e,he,⟨d,hd⟩,_⟩ := h.infinity
  exact hd.2 ((hd.1.1.1 b (hb d)).symm.trans (he.1 b (hb e)))

theorem one_finite_tree_model {U Cl : Type u} {N : TwoSortedModel U Cl}
    (T : KelleyMorse N) (G : N.GlobalChoice) :
    ∃ (D : Type u) (M : Structure D), BaseTheory M ∧
      ∀ X, M.toLanguageStructure.Labeled X → M.EmptyLabelDefinable X := by
  obtain ⟨D,M,hM⟩ := T.finite_tree_full G
  exact ⟨D,M,hM.toBaseTheory,hM.emptyLabelDefinability⟩

#print axioms membership_direction
#print axioms paired_binding
#print axioms no_bottom_from_infinity
#print axioms one_finite_tree_model

end FiniteTreeSemanticAudit
