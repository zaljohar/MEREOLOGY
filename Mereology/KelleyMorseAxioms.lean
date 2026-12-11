import Mereology.KelleyMorse

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

namespace ClassFormula

/-- Universal closure of every parameter in an intrinsically sorted context. -/
def closeContext : {Γ : List Kind} → ClassFormula Γ → ClassFormula []
  | [], p => p
  | s :: _, p => closeContext (.all s p)

theorem holds_closeContext {Γ : List Kind} (p : ClassFormula Γ) :
    p.closeContext.holds N N.noParams ↔ ∀ v, p.holds N v := by
  induction Γ with
  | nil =>
    have e (v : N.Valuation []) : N.noParams = v := by
      funext s i
      cases i
    exact ⟨fun h v => e v ▸ h,
      fun h => h _⟩
  | cons s Γ ih =>
    rw [closeContext, ih]
    constructor
    · intro h v
      let tail : N.Valuation Γ := fun _ i => v _ i.succ
      have e : tail.push (v s .zero) = v := by
        funext t i
        cases i <;> rfl
      exact e ▸ h tail (v s .zero)
    · intro h v x
      exact h (v.push x)

end ClassFormula

namespace KelleyMorse

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3

private def emptySentence : ClassFormula [] := .ex .set (ClassFormula.emptySpec v0)
private def extensionalitySentence : ClassFormula [] :=
  .all .set (.all .set (.imp (.all .set (.iff (.setMem v0 v2) (.setMem v0 v1)))
    (.setEq v1 v0)))

private def pairingSentence : ClassFormula [] :=
  .all .set (.all .set (.ex .set (.all .set
    (.iff (.setMem v0 v1) (.disj (.setEq v0 v3) (.setEq v0 v2))))))

private def unionSentence : ClassFormula [] :=
  .all .set (.ex .set (.all .set (.iff (.setMem v0 v1)
    (.ex .set (.conj (.setMem v0 v3) (.setMem v1 v0))))))

private def powerSentence : ClassFormula [] :=
  .all .set (.ex .set (.all .set (.iff (.setMem v0 v1) (ClassFormula.subsetSpec v0 v2))))

private def infinitySentence : ClassFormula [] := .ex .set (ClassFormula.inductiveSpec v0)

private def foundationSentence : ClassFormula [] :=
  .all .set (.imp (.ex .set (.setMem v0 v1))
    (.ex .set (.conj (.setMem v0 v1)
      (.all .set (.imp (.setMem v0 v2) (.neg (.setMem v0 v1)))))))

private def classExtensionalitySentence : ClassFormula [] :=
  .all .class (.all .class (.imp (.all .set (.iff (.classMem v0 v2) (.classMem v0 v1)))
    (.classEq v1 v0)))

private def relation (c : Variable .class Γ) (x y : Variable .set Γ) : ClassFormula Γ :=
  .ex .set (.conj (TwoSortedSetAxioms.orderedPairSpec v0 x.succ y.succ) (.classMem v0 c.succ))

private theorem holds_relation (c : Variable .class Γ) (x y : Variable .set Γ)
    (v : N.Valuation Γ) :
    (relation c x y).holds N v ↔ TwoSortedSetAxioms.ClassRelation N
      (v .class c) (v .set x) (v .set y) := Iff.rfl

private def replacementSentence : ClassFormula [] :=
  .all .class (.all .set
    (.imp (.all .set (.imp (.setMem v0 v1) (.ex .set (relation v3 v1 v0))))
      (.imp (.all .set (.all .set (.all .set
        (.imp (.setMem v2 v3) (.imp (relation v4 v2 v1)
          (.imp (relation v4 v2 v0) (.setEq v1 v0)))))))
        (.ex .set (.all .set (.iff (.setMem v0 v1)
          (.ex .set (.conj (.setMem v0 v3) (relation v4 v0 v1)))))))))

private def comprehensionBody (p : ClassFormula (.set :: Γ)) : ClassFormula Γ :=
  .ex .class (.all .set (.iff (.classMem v0 v1)
    (p.rename (VariableMap.lift (fun _ i => i.succ : VariableMap Γ (.class :: Γ)) .set))))

private theorem holds_comprehensionBody (p : ClassFormula (.set :: Γ))
    (v : N.Valuation Γ) :
    (comprehensionBody p).holds N v ↔
      ∃ c, ∀ x, N.inClass x c ↔ p.holds N (v.push x) := by
  simp only [comprehensionBody, ClassFormula.holds, ClassFormula.holds_rename]
  refine exists_congr fun c => forall_congr' fun x => iff_congr Iff.rfl ?_
  have e : ((v.push (s := .class) c).push (s := .set) x).pull
       (VariableMap.lift (fun _ i => i.succ : VariableMap Γ (.class :: Γ)) .set) =
       v.push (s := .set) x := by
    funext s i
    cases i <;> rfl
  rw [e]

private def globalChoiceSentence : ClassFormula [] :=
  .ex .class (.conj
    (.all .set (.imp (ClassFormula.ordinalSpec v0)
      (.ex .set (.conj (relation v2 v1 v0)
        (.all .set (.imp (relation v3 v2 v0) (.setEq v0 v1)))))))
    (.all .set (.ex .set (.conj (.conj (ClassFormula.ordinalSpec v0) (relation v2 v0 v1))
      (.all .set (.imp (.conj (ClassFormula.ordinalSpec v0) (relation v3 v0 v2))
        (.setEq v0 v1)))))))

private theorem holds_globalChoice :
    globalChoiceSentence.holds N N.noParams ↔ N.GlobalChoice := by
  unfold globalChoiceSentence TwoSortedModel.GlobalChoice
  simp only [ClassFormula.holds, ClassFormula.holds_ordinalSpec, holds_relation]
  change (∃ g, (∀ i, N.OrdinalSet i → ∃! x, TwoSortedSetAxioms.ClassRelation N g i x) ∧
      ∀ x, ∃! i, N.OrdinalSet i ∧ TwoSortedSetAxioms.ClassRelation N g i x) ↔ _
  constructor
  · rintro ⟨g, hf, hb⟩
    refine ⟨g, fun i => hf i.val i.property, fun x => ?_⟩
    obtain ⟨i, hi, hu⟩ := hb x
    exact ⟨⟨i, hi.1⟩, hi.2, fun j hj => Subtype.ext (hu j.val ⟨j.property, hj⟩)⟩
  · rintro ⟨g, hf, hb⟩
    refine ⟨g, fun i hi => hf ⟨i, hi⟩, fun x => ?_⟩
    obtain ⟨i, hi, hu⟩ := hb x
    exact ⟨i.val, ⟨i.property, hi⟩, fun j hj => congrArg Subtype.val (hu ⟨j, hj.1⟩ hj.2)⟩

/-- The two-sorted source sentences, with full impredicative comprehension
and Global Choice in the ordinal enumeration form used by the model proof. -/
inductive Axiom : ClassFormula [] → Prop
  | empty : Axiom emptySentence
  | extensionality : Axiom extensionalitySentence
  | pairing : Axiom pairingSentence
  | union : Axiom unionSentence
  | power : Axiom powerSentence
  | infinity : Axiom infinitySentence
  | foundation : Axiom foundationSentence
  | classExtensionality : Axiom classExtensionalitySentence
  | comprehension (p : ClassFormula (.set :: Γ)) : Axiom (comprehensionBody p).closeContext
  | classReplacement : Axiom replacementSentence
  | globalChoice : Axiom globalChoiceSentence

theorem axioms_iff :
    (∀ p, Axiom p → p.holds N N.noParams) ↔ KelleyMorse N ∧ N.GlobalChoice := by
  constructor
  · intro h
    exact ⟨{
      empty := h _ .empty
      extensionality := h _ .extensionality
      pairing := h _ .pairing
      union := h _ .union
      power := h _ .power
      infinity := h _ .infinity
      foundation := h _ .foundation
      classExtensionality := h _ .classExtensionality
      comprehension := fun p v => (holds_comprehensionBody p v).mp
        ((ClassFormula.holds_closeContext _).mp (h _ (.comprehension p)) v)
      classReplacement := h _ .classReplacement
    }, holds_globalChoice.mp (h _ .globalChoice)⟩
  · rintro ⟨T, hGC⟩ p h
    cases h with
    | empty => exact T.empty
    | extensionality => exact T.extensionality
    | pairing => exact T.pairing
    | union => exact T.union
    | power => exact T.power
    | infinity => exact T.infinity
    | foundation => exact T.foundation
    | classExtensionality => exact T.classExtensionality
    | comprehension p =>
      exact (ClassFormula.holds_closeContext _).mpr fun v =>
        (holds_comprehensionBody p v).mpr (T.comprehension p v)
    | classReplacement => exact T.classReplacement
    | globalChoice => exact holds_globalChoice.mpr hGC

end KelleyMorse
end Mereology
