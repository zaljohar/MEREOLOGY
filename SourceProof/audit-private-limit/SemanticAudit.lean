import SourceSolution

open Mereology

-- S1. Guarded binding and primitive-language realization.
#check Paired.ClassPairInterpretation.translate_correct
#check Paired.Formula.reindex_correct
#check Paired.reverseTranslate_correct

-- S2. Exact source and target axiom presentations, including both new sentences.
#check KelleyMorse.axioms_iff
#check Paired.PrivateLimitAxiom.closed
#check Paired.realize_homogeneitySentence
#check Paired.realize_privateLimitNamingSentence
#check OrdinalStages.privateLimitRule_homogeneity
#check OrdinalStages.privateLimitRule_tag_read

-- S3. All schema instances on both sides.
#check Paired.PrivateLimitTheory.realize_axiom
#check Paired.CoreRestriction.core
#check Core.quotient_axioms

-- S4. The finite-tree model and the represented enumeration in the graph quotient.
#check KelleyMorse.finite_tree_privateLimit_translates
#check Paired.PrivateLimit.QuotientOrder.represented_key_order
#check Paired.PrivateLimit.QuotientOrder.quotient_globalChoice
#check Paired.PrivateLimit.reverse_interpretation
#check Paired.PrivateLimit.equi_interpretability

-- S5. Internally represented ordinal histories, reverse name minimization,
-- and order types of predecessor segments. Also check FiniteTreeInduction.lean.
#check HistoryAlgebra.history_exists
#check RepresentedHistories.admittedClass
#check Paired.PrivateLimit.least_selected_label
#check SetLikeClassOrder.hasType

-- S6. Transitive dependency footprint of the exact audited theorem.
#print axioms SourceAudit.full

-- S7. Both syntactic implications in the exact audited theorem.
#check KelleyMorse.finite_tree_privateLimit_relative_consistency
#check Paired.model_of_syntacticallyConsistent
#check KelleyMorse.source_consistent_of_privateLimit_axiomModel
#check KelleyMorse.privateLimit_equiconsistent
#print axioms KelleyMorse.privateLimit_equiconsistent
