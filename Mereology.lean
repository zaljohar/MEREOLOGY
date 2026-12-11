import Mereology.GraphAxioms
import Mereology.RankedModel
import Mereology.KelleyMorse
import Mereology.HODReverseModel

namespace Mereology.LanguageStructure

def ProperPart (M : LanguageStructure D) (x y : D) : Prop :=
  M.part x y ∧ x ≠ y

end Mereology.LanguageStructure
