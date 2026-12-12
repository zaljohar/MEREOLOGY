import Mereology.OperationalSentence
import Mereology.KelleyMorseAxioms

namespace Mereology
namespace KelleyMorse

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

open TwoSortedSetAxioms (ClassRelation)

/-- Run the singleton instruction on the operand in the indicated class row. -/
def SingletonRun (N : TwoSortedModel U Cl) (program : Cl) (i : U) (s : U) : Prop :=
  ∃ x, ClassRelation N program i x ∧ ∀ y, N.mem y s ↔ y = x

/-- An ordinal-indexed program names each singleton exactly once.
Every ordinal has a unique output. -/
def OperationalAxiom (N : TwoSortedModel U Cl) : Prop :=
  ∃ program : Cl,
    (∀ i : N.Ordinal, ∃! s, SingletonRun N program i.val s) ∧
    ∀ x : U, ExistsUnique (fun i : N.Ordinal => ∃ s,
      SingletonRun N program i.val s ∧ (∀ y, N.mem y s ↔ y = x))

theorem singletonRun_iff (T : KelleyMorse N) (program : Cl) (i x : U) :
    (∃ s, SingletonRun N program i s ∧ (∀ y, N.mem y s ↔ y = x)) ↔
      ClassRelation N program i x := by
  constructor
  · rintro ⟨s, ⟨z, hz, hs⟩, hx⟩
    have e := (hx z).mp ((hs z).mpr rfl)
    exact e ▸ hz
  · intro hx
    obtain ⟨s, hs⟩ := T.pairing x x
    have h (y : U) : N.mem y s ↔ y = x := (hs y).trans (by simp)
    exact ⟨s, ⟨x, hx, h⟩, h⟩

theorem operationalAxiom_iff_globalChoice (T : KelleyMorse N) :
    OperationalAxiom N ↔ N.GlobalChoice := by
  constructor
  · rintro ⟨program, hf, hb⟩
    refine ⟨program, ?_, ?_⟩
    · intro i
      obtain ⟨s, ⟨x, hx, hs⟩, hu⟩ := hf i
      refine ⟨x, hx, fun y hy => ?_⟩
      obtain ⟨r, hr, hry⟩ := (singletonRun_iff T program i.val y).mpr hy
      exact (hs y).mp ((hu r hr) ▸ (hry y).mpr rfl)
    · intro x
      simpa only [singletonRun_iff T] using hb x
  · rintro ⟨program, hf, hb⟩
    refine ⟨program, ?_, ?_⟩
    · intro i
      obtain ⟨x, hx, hu⟩ := hf i
      obtain ⟨s, hr, hs⟩ := (singletonRun_iff T program i.val x).mpr hx
      refine ⟨s, hr, ?_⟩
      rintro r ⟨y, hy, hry⟩
      have e := hu y hy
      exact T.extensionality r s fun z => (hry z).trans (e ▸ (hs z).symm)
    · intro x
      simpa only [singletonRun_iff T] using hb x

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2

private def singletonSpec (x s : Variable .set Γ) : ClassFormula Γ :=
  .all .set (.iff (.setMem v0 s.succ) (.setEq v0 x.succ))

private def runSpec (p : Variable .class Γ) (i s : Variable .set Γ) : ClassFormula Γ :=
  .ex .set (.conj
    (.ex .set (.conj (TwoSortedSetAxioms.orderedPairSpec v0 i.succ.succ v1)
      (.classMem v0 p.succ.succ)))
    (singletonSpec v0 s.succ))

private def namesSpec (p : Variable .class Γ) (i x : Variable .set Γ) : ClassFormula Γ :=
  .conj (ClassFormula.ordinalSpec i)
    (.ex .set (.conj (runSpec p.succ i.succ v0) (singletonSpec x.succ v0)))

/-- The closed, two-sorted first-order quotation of KM-ON. -/
def operationalAxiomSentence : ClassFormula [] :=
  .ex .class (.conj
    (.all .set (.imp (ClassFormula.ordinalSpec v0)
      (.ex .set (.conj (runSpec v2 v1 v0)
        (.all .set (.imp (runSpec v3 v2 v0) (.setEq v0 v1)))))))
    (.all .set (.ex .set (.conj (namesSpec v2 v0 v1)
      (.all .set (.imp (namesSpec v3 v0 v2) (.setEq v0 v1)))))))

theorem holds_operationalAxiomSentence :
    operationalAxiomSentence.holds N N.noParams ↔ OperationalAxiom N := by
  simp only [operationalAxiomSentence, namesSpec, ClassFormula.holds, ClassFormula.holds_ordinalSpec]
  change (∃ p, (∀ i, N.OrdinalSet i → ∃! s, SingletonRun N p i s) ∧
    ∀ x, ∃! i, N.OrdinalSet i ∧ ∃ s,
      SingletonRun N p i s ∧ (∀ y, N.mem y s ↔ y = x)) ↔ _
  constructor
  · rintro ⟨p, hf, hb⟩
    refine ⟨p, fun i => hf i.val i.property, fun x => ?_⟩
    obtain ⟨i, ⟨hi, hn⟩, hu⟩ := hb x
    exact ⟨⟨i, hi⟩, hn, fun j hj => Subtype.ext (hu j.val ⟨j.property, hj⟩)⟩
  · rintro ⟨p, hf, hb⟩
    refine ⟨p, fun i hi => hf ⟨i, hi⟩, fun x => ?_⟩
    obtain ⟨i, hn, hu⟩ := hb x
    exact ⟨i.val, ⟨i.property, hn⟩,
      fun j hj => congrArg Subtype.val (hu ⟨j, hj.1⟩ hj.2)⟩

theorem finite_tree_of_operationalAxiom (T : KelleyMorse N) (h : OperationalAxiom N) :
    ∃ (D : Type u) (M : Paired.Structure D), Paired.OperationalTheory M :=
  T.finite_tree_operational ((operationalAxiom_iff_globalChoice T).mp h)

end KelleyMorse
end Mereology
