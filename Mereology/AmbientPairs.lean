import Mereology.RepresentedCoding

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

/-- The relational definition of the Kuratowski ordered pair. -/
def TwoSortedModel.OrderedPair (N : TwoSortedModel U Cl) (p a b : U) : Prop :=
  ∀ z, N.mem z p ↔ (∀ x, N.mem x z ↔ x = a) ∨ (∀ x, N.mem x z ↔ x = a ∨ x = b)

namespace TwoSortedSetAxioms
variable (T : TwoSortedSetAxioms N)
include T

omit T in
theorem orderedPair_exists_of
    (pairing : ∀ x y, ∃ z, ∀ a, N.mem a z ↔ a = x ∨ a = y)
    (extensionality : ∀ (x y : U), (∀ z, N.mem z x ↔ N.mem z y) → x = y)
    (a b : U) : ∃ p, N.OrderedPair p a b := by
  obtain ⟨x,hx⟩ := pairing a a
  obtain ⟨y,hy⟩ := pairing a b
  obtain ⟨p,hp⟩ := pairing x y
  have hx' (z : U) : N.mem z x ↔ z = a := (hx z).trans ⟨fun h => h.elim id id,Or.inl⟩
  refine ⟨p,fun z => (hp z).trans ?_⟩
  exact or_congr ⟨fun e => e.symm ▸ hx',fun h => extensionality z x fun k =>
    (h k).trans (hx' k).symm⟩ ⟨fun e => e.symm ▸ hy,fun h => extensionality z y fun k =>
      (h k).trans (hy k).symm⟩

theorem orderedPair_exists (a b : U) : ∃ p, N.OrderedPair p a b :=
  orderedPair_exists_of T.pairing T.extensionality a b

theorem orderedPair_unique {p q a b : U} (hp : N.OrderedPair p a b)
    (hq : N.OrderedPair q a b) : p = q :=
  T.extensionality p q (fun z => (hp z).trans (hq z).symm)

omit T in
private theorem pair_common
    (pairing : ∀ x y, ∃ z, ∀ a, N.mem a z ↔ a = x ∨ a = y) {p a b x : U} (h : N.OrderedPair p a b) :
    (∀ z, N.mem z p → N.mem x z) ↔ x = a := by
  constructor
  · intro hx
    obtain ⟨s,hs⟩ := pairing a a
    have hsingle (y : U) := (hs y).trans ⟨fun h => h.elim id id,Or.inl⟩
    exact (hsingle x).mp (hx s ((h s).mpr (Or.inl hsingle)))
  · intro e z hz
    subst x
    exact ((h z).mp hz).elim (fun k => (k a).mpr rfl)
      (fun k => (k a).mpr (Or.inl rfl))

omit T in
private theorem pair_union_mem
    (pairing : ∀ x y, ∃ z, ∀ a, N.mem a z ↔ a = x ∨ a = y) {p a b x : U} (h : N.OrderedPair p a b) :
    (∃ z, N.mem z p ∧ N.mem x z) ↔ x = a ∨ x = b := by
  constructor
  · rintro ⟨z,hz,hxz⟩
    exact ((h z).mp hz).elim (fun k => Or.inl ((k x).mp hxz)) (fun k => (k x).mp hxz)
  · intro hx
    obtain ⟨s,hs⟩ := pairing a b
    exact ⟨s,(h s).mpr (Or.inr hs),(hs x).mpr hx⟩

omit T in
theorem orderedPair_coordinates_of
    (pairing : ∀ x y, ∃ z, ∀ a, N.mem a z ↔ a = x ∨ a = y) {p a b c d : U} (hp : N.OrderedPair p a b)
    (hq : N.OrderedPair p c d) : a = c ∧ b = d := by
  have hFirst : a = c := (pair_common pairing hq).mp ((pair_common pairing hp).mpr rfl)
  subst c
  have hSecond (x : U) : x = a ∨ x = b ↔ x = a ∨ x = d :=
    (pair_union_mem pairing hp).symm.trans (pair_union_mem pairing hq)
  refine ⟨rfl,?_⟩
  rcases (hSecond b).mp (Or.inr rfl) with he | he
  · rcases (hSecond d).mpr (Or.inr rfl) with hd | hd
    · exact he.trans hd.symm
    · exact hd.symm
  · exact he

theorem orderedPair_coordinates {p a b c d : U} (hp : N.OrderedPair p a b)
    (hq : N.OrderedPair p c d) : a = c ∧ b = d :=
  orderedPair_coordinates_of T.pairing hp hq

noncomputable def orderedPair (a b : U) : U := Classical.choose (T.orderedPair_exists a b)

theorem orderedPair_spec (a b : U) : N.OrderedPair (T.orderedPair a b) a b :=
  Classical.choose_spec (T.orderedPair_exists a b)

end TwoSortedSetAxioms

namespace ClassTemplate

def pair (p a b : Variable .set Γ) : ClassTemplate N Γ :=
  .atom (TwoSortedSetAxioms.orderedPairSpec p a b)

@[simp] theorem holds_pair (p a b : Variable .set Γ) (v : N.Valuation Γ) :
    (pair p a b).holds v ↔ N.OrderedPair (v .set p) (v .set a) (v .set b) :=
  holds_atom ..

def classRelation (c : Variable .class Γ) (a b : Variable .set Γ) : ClassTemplate N Γ :=
  ((pair .zero a.succ b.succ).conj (.atom (.classMem .zero c.succ))).ex .set

@[simp] theorem holds_classRelation (c : Variable .class Γ) (a b : Variable .set Γ)
    (v : N.Valuation Γ) : (classRelation c a b).holds v ↔
      TwoSortedSetAxioms.ClassRelation N (v .class c) (v .set a) (v .set b) := by
  simp only [classRelation,holds_ex,holds_conj,holds_pair,holds_atom,ClassFormula.holds,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  rfl

end ClassTemplate
end Mereology
