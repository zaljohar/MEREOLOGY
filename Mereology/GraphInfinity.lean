import Mereology.RootExtension

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem graph_initial_segment {d l : D} (hd : M.Empty d) (hl : M.Empty l) :
    ∃ a e, M.Graph d a e l ∧
      (∀ y, M.AtomicPart y a ↔ M.Cut y l) ∧
      ∀ y z, M.Edge e y z ↔ M.Cut y l ∧ M.Below z y := by
  let p (y : D) : Prop := M.Cut y l
  have hDef : Definable₁ M p := by first_order
  obtain ⟨a, ha⟩ := T.atomicComprehension _ hDef (Exists.intro l ⟨hl.1, Or.inl rfl⟩)
  have hpart (y : D) : M.AtomicPart y a ↔ M.Cut y l := by
    exact ⟨fun h => ((ha y).mp h).2, fun h => (ha y).mpr
      ⟨h.elim (fun eq => eq.symm ▸ hl.1) (fun h => h.1.1.1), h⟩⟩
  let q (y z : D) : Prop := M.Below z y
  have hDef' : Definable₁ M (fun w => w = d ∨ ∃ y z, M.AtomicPart y a ∧
      M.AtomicPart z a ∧ q y z ∧ M.PairName y z w) := by first_order
  obtain ⟨e, he, he'⟩ := T.relation_fusion hd q hDef'
  have hEdge (y z : D) : M.Edge e y z ↔ M.Cut y l ∧ M.Below z y := by
    constructor
    · intro h
      obtain ⟨hy, _, hzy⟩ := (he' y z).mp h
      exact ⟨(hpart y).mp hy, hzy⟩
    · intro ⟨hy, hzy⟩
      have hz : M.Cut z l := Or.inr (hy.elim (fun e => e ▸ hzy) (T.below_trans hzy))
      exact (he' y z).mpr ⟨(hpart y).mpr hy, (hpart z).mpr hz, hzy⟩
  obtain ⟨k, hk⟩ := T.marker_above hl
  have bound (y : D) (hy : M.AtomicPart y a) : M.AtomBelow y k := by
    rcases (hpart y).mp hy with rfl | h
    · exact ⟨y, Or.inl ⟨hl, rfl⟩, hk⟩
    · exact ⟨y, Or.inl ⟨h.1.1, rfl⟩, T.below_trans h hk⟩
  refine ⟨a, e, ⟨(hpart l).mpr (Or.inl rfl), ⟨k, hk.1.2.1, bound⟩, he, ?_⟩, hpart, hEdge⟩
  intro w hw
  have isEmpty : M.EmptyAggregate w := by
    intro y hy
    rcases (hpart y).mp ⟨hy.1, T.partTrans hy.2 hw⟩ with rfl | h
    · exact hl
    · exact h.1.1
  obtain ⟨y, hy, _⟩ := T.leastEmptyPart w isEmpty
  refine ⟨y, hy.1, ?_⟩
  intro z hz h
  have hzy := ((hEdge y z).mp h).2
  exact T.below_asymm hzy (hy.2 z hz hzy.2)

theorem graph_infinity {d : D} (hd : M.Empty d) :
    ∃ a e l, M.Graph d a e l ∧ M.GraphMember d d d d a e l ∧
    ∀ b f x, M.GraphMember d b f x a e l →
      ∃ j, M.Graph d a e j ∧ M.GraphMember d a e j a e l ∧
        ∀ c g z, M.GraphMember d c g z a e j ↔
          (M.GraphMember d c g z b f x ∨ M.Related d c g z b f x) := by
  obtain ⟨l, hl⟩ := T.least_limit_exists
  obtain ⟨i, hi⟩ := T.first_exists
  have hil := T.first_below_limit hi hl.1
  obtain ⟨a, e, hg, hp, he⟩ := T.graph_initial_segment hd hl.1.1
  have hgraph (j : D) (hj : M.Below j l) : M.Graph d a e j :=
    ⟨(hp j).mpr (Or.inr hj), hg.2⟩
  have no_members (c g z : D) : ¬ M.GraphMember d c g z a e i := by
    rintro ⟨y, hy, _⟩
    exact T.first_no_below hi ((he i y).mp hy).2
  have hEmpty := T.graph_extensionality hd (T.graph_empty hd).1 (hgraph i hil)
    (fun c g z _ => ⟨fun h => ((T.graph_empty hd).2 c g z h).elim,
      fun h => (no_members c g z h).elim⟩)
  refine ⟨a, e, l, hg, ⟨i, (he l i).mpr ⟨Or.inl rfl, hil⟩, hEmpty⟩, ?_⟩
  rintro b f x ⟨y, hy, hr⟩
  have hyl := ((he l y).mp hy).2
  obtain ⟨j, hj⟩ := T.next_exists hyl.1.1
  have hjl := T.next_below_limit hl.1 hyl hj
  have hjg := hgraph j hjl
  have hmem : M.GraphMember d a e j a e l :=
    ⟨j, (he l j).mpr ⟨Or.inl rfl, hjl⟩, T.bisim_refl hd hg.2.2.1 hjg.1⟩
  refine ⟨j, hjg, hmem, fun c g z => ?_⟩
  have hyz (u : D) : M.Below u j ↔ M.Below u y ∨ u = y := by
    constructor
    · intro hu
      rcases T.below_trichotomy hu.1.1 hyl.1.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (T.next_no_between hj h hu).elim
    · rintro (hu | rfl)
      · exact T.below_trans hu hj.1
      · exact hj.1
  constructor
  · rintro ⟨u, hu, hu'⟩
    rcases (hyz u).mp ((he j u).mp hu).2 with huy | rfl
    · have hm : M.GraphMember d c g z a e y :=
        ⟨u, (he y u).mpr ⟨Or.inr hyl, huy⟩, hu'⟩
      obtain ⟨v, hv, hv'⟩ := hm
      obtain ⟨s, hs, hxy⟩ := hr
      obtain ⟨w, hw, hw'⟩ := hs.2.2 x y v hxy hv
      exact Or.inl ⟨w, hw, T.bisim_trans hd hv' (T.bisim_symm hd ⟨s, hs, hw'⟩)⟩
    · exact Or.inr (T.bisim_trans hd hu' (T.bisim_symm hd hr))
  · rintro (⟨u, hu, hu'⟩ | hu)
    · obtain ⟨s, hs, hxy⟩ := hr
      obtain ⟨v, hv, hv'⟩ := hs.2.1 x y u hxy hu
      exact ⟨v, (he j v).mpr ⟨Or.inr hjl, (hyz v).mpr (Or.inl ((he y v).mp hv).2)⟩,
        T.bisim_trans hd hu' ⟨s, hs, hv'⟩⟩
    · exact ⟨y, (he j y).mpr ⟨Or.inr hjl, hj.1⟩, T.bisim_trans hd hu hr⟩

end Core
end Mereology
