import Mereology.GraphAxioms
import Mereology.RankedModel
import Mereology.KelleyMorse
import Mereology.HODReverseModel
import Mereology.PairedExpansion
import Mereology.PairedTruth
import Mereology.AmbientTreeStageCodes
import Mereology.AmbientProfileTrees
import Mereology.AmbientTreeTuples
import Mereology.AmbientTupleSyntax
import Mereology.AmbientTreeTruthTable
import Mereology.AmbientTreeInterpretation
import Mereology.AmbientTreeBase
import Mereology.AmbientTreeIndices
import Mereology.AmbientTreeNames
import Mereology.AmbientStageDecode
import Mereology.AmbientInstructionRows
import Mereology.PairedProgram
import Mereology.AmbientFiniteSatisfaction
import Mereology.AmbientED
import Mereology.PairedSoundness
import Mereology.PairedAxioms
import Mereology.KelleyMorseAxioms

namespace Mereology.LanguageStructure

def ProperPart (M : LanguageStructure D) (x y : D) : Prop :=
  M.part x y ∧ x ≠ y

end Mereology.LanguageStructure
