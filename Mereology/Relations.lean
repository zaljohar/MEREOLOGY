import Mereology.CanonicalCodes

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def Edge (e a b : D) : Prop :=
  ∃ q, M.PairName a b q ∧ M.AtomicPart q e

def EncodedValue (r x e : D) : Prop := ∃ a, M.labels a x ∧ M.Edge r a e

def RelationOn (d a b e : D) : Prop :=
  M.AtomicPart d e ∧ ∀ q, M.AtomicPart q e →
    q = d ∨ ∃ x y, M.AtomicPart x a ∧ M.AtomicPart y b ∧ M.PairName x y q

end LanguageStructure

namespace Core
variable (T : Core M)
include T

omit T in
theorem pair_name_label {a b q : D} (h : M.PairName a b q) : ∃ x, M.labels q x := by
  obtain ⟨_, _, _, _, _, x, _, _, _, h⟩ := h
  exact ⟨x, h⟩

theorem pair_name_atom {a b q : D} (h : M.PairName a b q) : M.Atom q := by
  obtain ⟨x, hx⟩ := pair_name_label h
  exact T.labelAtomic hx

omit T in
theorem empty_not_pair_name {d a b : D} (hd : M.Empty d) : ¬ M.PairName a b d :=
  fun h => hd.2 (pair_name_label h)

theorem relation_carrier {d a b e x y : D}
    (h : M.RelationOn d a b e) (hd : M.Empty d) (he : M.Edge e x y) :
    M.AtomicPart x a ∧ M.AtomicPart y b := by
  obtain ⟨q, hq, hqa⟩ := he
  rcases h.2 q hqa with rfl | ⟨u, v, hu, hv, hq'⟩
  · exact (empty_not_pair_name hd hq).elim
  · obtain ⟨eu, ev⟩ := T.pair_name_injective hq hq'
    exact ⟨eu.symm ▸ hu, ev.symm ▸ hv⟩

theorem relation_fusion {d a b : D} (hd : M.Empty d) (p : D → D → Prop)
    (hf : Definable₁ M (fun q => q = d ∨ ∃ x y, M.AtomicPart x a ∧
      M.AtomicPart y b ∧ p x y ∧ M.PairName x y q)) :
    ∃ e, M.RelationOn d a b e ∧
      ∀ x y, M.Edge e x y ↔ M.AtomicPart x a ∧ M.AtomicPart y b ∧ p x y := by
  obtain ⟨e, he⟩ := T.atomicComprehension _ hf (Exists.intro d ⟨hd.1, Or.inl rfl⟩)
  have hde : M.AtomicPart d e := (he d).mpr ⟨hd.1, Or.inl rfl⟩
  refine ⟨e, ⟨hde, ?_⟩, ?_⟩
  · intro q hq
    rcases ((he q).mp hq).2 with e | ⟨x, y, hx, hy, _, h⟩
    · exact Or.inl e
    · exact Or.inr ⟨x, y, hx, hy, h⟩
  · intro x y
    constructor
    · rintro ⟨q, hq, hqe⟩
      rcases ((he q).mp hqe).2 with rfl | ⟨u, v, hu, hv, hp, hq'⟩
      · exact (empty_not_pair_name hd hq).elim
      · obtain ⟨eu, ev⟩ := T.pair_name_injective hq hq'
        exact ⟨eu.symm ▸ hu, ev.symm ▸ hv, eu.symm ▸ (ev.symm ▸ hp)⟩
    · rintro ⟨hx, hy, hp⟩
      obtain ⟨q, hq, _⟩ := T.pair_name_exists hx.1 hy.1
      exact ⟨q, hq, (he q).mpr ⟨T.pair_name_atom hq, Or.inr ⟨x, y, hx, hy, hp, hq⟩⟩⟩

theorem relation_bounded {d a b e l t u h k k' : D}
    (hw : M.CodingWindow l t u h k) (hkk : M.Below k k')
    (hd : M.Empty d) (hd' : M.Below d k')
    (hra : M.Bounded a l) (hrb : M.Bounded b l) (hr : M.RelationOn d a b e) : M.Bounded e k' := by
  intro q hq
  rcases hr.2 q hq with rfl | ⟨x, y, hx, hy, hname⟩
  · exact ⟨q, Or.inl ⟨hd, rfl⟩, hd'⟩
  · exact T.pair_name_below hw (hra x hx) (hrb y hy) hname hkk

/-- A parameter naming the relation suffices to apply the Size schema.
The aggregate carrying the function graph can be unbounded. -/
theorem encoded_function_bounded {s r : D} (hs : M.Labeled s)
    (h : ∀ x, M.Member x s → ∃! e, M.Empty e ∧ M.EncodedValue r x e) :
    ∃ b, M.Empty b ∧ ∀ x e, M.Member x s → M.Empty e →
      M.EncodedValue r x e → M.Below e b := by
  have hd : Definable₂ M (M.EncodedValue r) := by first_order
  exact T.cofinalBoundedness _ hd s hs h

end Core
end Mereology
