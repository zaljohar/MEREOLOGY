import SourceSolution
import Mereology.OperationalRudimentary

-- S1. Guarded binding and primitive-language realization
#check Mereology.Paired.ClassPairInterpretation.translate_correct
#check Mereology.Paired.Formula.reindex_correct
#check Mereology.Paired.reverseTranslate_correct

-- S2. Fidelity to the exact source and target axiom presentations
#check Mereology.KelleyMorse.axioms_iff
#check Mereology.Paired.OperationalAxiom.closed
#check Mereology.Paired.realize_operationalNamingSentence
#check Mereology.OperationalRudimentary.selector_bounded

-- S3. Transfer of all schema instances
#check Mereology.Paired.OperationalTheory.realize_axiom
#check Mereology.Paired.CoreRestriction.core
#check Mereology.Core.quotient_axioms

-- S4. The represented order and Global Choice in the same quotient
#check Mereology.Paired.CoreRestriction.key_order_formula
#check Mereology.Paired.CoreRestriction.represented_key_order
#check Mereology.Paired.CoreRestriction.quotient_globalChoice
#check Mereology.Paired.operational_equi_interpretability

-- S5. Reverse minimization. The separate induction fixture checks the
-- arbitrary-formula induction theorem in the finite-tree interpretation.
#check Mereology.Paired.OperationalTheory.least_selected_label
#check Mereology.SetLikeClassOrder.hasType

-- S6. Complete transitive dependency footprint
#print axioms SourceAudit.full

-- S7. Forward syntactic consistency for the exact ON axiom presentation
#check Mereology.KelleyMorse.finite_tree_operational_relative_consistency
#print axioms Mereology.KelleyMorse.finite_tree_operational_relative_consistency
