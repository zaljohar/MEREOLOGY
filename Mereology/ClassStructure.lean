import Mereology.Replacement

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace Core
variable (T : Core M)
include T

theorem graph_class_extensionality {d a b : D} (ha : M.GraphClass d a) (hb : M.GraphClass d b)
    (he : ∀ q, M.IsGraphCode d q → (M.AtomicPart q a ↔ M.AtomicPart q b)) : a = b := by
  apply T.extensionality
  intro q
  constructor
  · intro h
    rcases ha.2.1 q h with rfl | hc
    · exact hb.1
    · exact (he q hc).mp h
  · intro h
    rcases hb.2.1 q h with rfl | hc
    · exact ha.1
    · exact (he q hc).mpr h

theorem graph_class_extensionality_by_presentation {d a b : D}
    (ha : M.GraphClass d a) (hb : M.GraphClass d b)
    (he : ∀ c e r q, M.GraphName d c e r q → (M.AtomicPart q a ↔ M.AtomicPart q b)) :
    a = b := by
  apply T.graph_class_extensionality ha hb
  rintro q ⟨c, e, r, h⟩
  exact he c e r q h

end Core
end Mereology
