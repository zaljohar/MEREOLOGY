import Mereology.Graphs

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def IsGraphCode (d q : D) : Prop := ∃ a e r, M.GraphName d a e r q

def EquivalentCodes (d q s : D) : Prop :=
  ∃ a e x b f y, M.GraphName d a e x q ∧ M.GraphName d b f y s ∧
    M.Related d a e x b f y

def GraphClass (d c : D) : Prop :=
  M.AtomicPart d c ∧
  (∀ q, M.AtomicPart q c → q = d ∨ M.IsGraphCode d q) ∧
  ∀ q s, M.EquivalentCodes d q s → (M.AtomicPart q c ↔ M.AtomicPart s c)

def BoundedSubsetProfile (a h t u k x : D) : Prop :=
  ∃ z, M.part z a ∧ M.AggregateCode h t u k z x

end LanguageStructure

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem graph_foundation {d a e x : D} (hd : M.Empty d) (hg : M.Graph d a e x)
    (hn : ∃ y, M.Edge e x y) :
    ∃ y, M.Edge e x y ∧
      ∀ b f z, M.Graph d b f z → M.GraphMember d b f z a e x →
        ¬ M.GraphMember d b f z a e y := by
  let p (v : D) : Prop := M.AtomicPart v a ∧
    ∃ y, M.Edge e x y ∧ M.Related d a e v a e y
  have hf : Definable₁ M p := by first_order
  obtain ⟨y, hy⟩ := hn
  have hpa := (T.relation_carrier hg.2.2.1 hd hy).2
  obtain ⟨b, hb⟩ := T.atomicComprehension p hf (Exists.intro y
    ⟨hpa.1, hpa, y, hy, T.bisim_refl hd hg.2.2.1 hpa⟩)
  have hba : M.part b a :=
    T.part_iff_atomicParts.mpr fun v hv => ((hb v).mp hv).2.1
  obtain ⟨v, hv, hmin⟩ := hg.2.2.2 b hba
  obtain ⟨_, y, hy, hvy⟩ := ((hb v).mp hv).2
  refine ⟨y, hy, ?_⟩
  intro c g z _ hzx hzy
  obtain ⟨y', hy', hzy'⟩ := hzx
  obtain ⟨w, hw, hzw⟩ := hzy
  obtain ⟨r, hr, hvr⟩ := hvy
  obtain ⟨v', hvv', hv'w⟩ := hr.2.2 v y w hvr hw
  have hv'y' := T.bisim_trans hd ⟨r, hr, hv'w⟩
    (T.bisim_trans hd (T.bisim_symm hd hzw) hzy')
  have hpart := (T.relation_carrier hg.2.2.1 hd hvv').2
  exact hmin v' ((hb v').mpr ⟨hpart.1, hpart, y', hy', hv'y'⟩) hvv'

theorem graph_class_comprehension {d : D} (hd : M.Empty d) (p : D → Prop)
    (hf : Definable₁ M (fun q => q = d ∨ (M.IsGraphCode d q ∧ p q)))
    (hs : ∀ q s, M.EquivalentCodes d q s → (p q ↔ p s)) :
    ∃ c, M.GraphClass d c ∧ ∀ q, M.IsGraphCode d q → (M.AtomicPart q c ↔ p q) := by
  obtain ⟨c, hc⟩ := T.atomicComprehension _ hf (Exists.intro d ⟨hd.1, Or.inl rfl⟩)
  have name (q : D) (h : M.IsGraphCode d q) : M.Atom q ∧ q ≠ d := by
    obtain ⟨a, e, r, _, ac, ec, p, hq⟩ := h
    exact ⟨T.pair_name_atom hq.2.2.2, fun eq => empty_not_pair_name hd (eq ▸ hq.2.2.2)⟩
  have mem_iff (q : D) (h : M.IsGraphCode d q) : M.AtomicPart q c ↔ p q := by
    obtain ⟨ha, hne⟩ := name q h
    exact ⟨fun hq => ((((hc q).mp hq).2).resolve_left hne).2,
      fun hp => (hc q).mpr ⟨ha, Or.inr ⟨h, hp⟩⟩⟩
  refine ⟨c, ⟨(hc d).mpr ⟨hd.1, Or.inl rfl⟩, ?_, ?_⟩, mem_iff⟩
  · intro q hq
    exact (((hc q).mp hq).2).imp id And.left
  · intro q s h
    obtain ⟨a, e, x, b, f, y, hq, hs', hrel⟩ := h
    exact (mem_iff q ⟨a, e, x, hq⟩).trans ((hs q s ⟨a, e, x, b, f, y, hq, hs', hrel⟩).trans (mem_iff s ⟨b, f, y, hs'⟩).symm)

theorem bounded_subset_collection {a l t u h k : D}
    (hw : M.AtomCodingWindow l t u h) (hk : M.Limit k) (hhk : M.Below h k)
    (_ha : M.Bounded a l) :
    ∃ s, M.Labeled s ∧
      (∀ x, M.Member x s ↔ ∃ z, M.part z a ∧ M.AggregateCode h t u k z x) ∧
      ∀ z, M.part z a → ∃! x, M.Member x s ∧ M.AggregateCode h t u k z x := by
  have hf : Definable₁ M (M.BoundedSubsetProfile a h t u k) := by first_order
  obtain ⟨s, hs, hs'⟩ := T.successorComprehension _ hf
    (Exists.intro k ⟨hk.1, fun _ ⟨_, _, hp⟩ => hp.1⟩)
  refine ⟨s, hs, hs', ?_⟩
  intro z hz
  obtain ⟨x, hx, hxu⟩ := T.aggregate_code_exists (z := z) hw hk hhk
  exact ⟨x, ⟨(hs' x).mpr ⟨z, hz, hx⟩, hx⟩, fun y hy => hxu y hy.2⟩

theorem bounded_subset_codes_injective {a l t u h k z z' x : D}
    (hw : M.AtomCodingWindow l t u h) (ha : M.Bounded a l)
    (hz : M.part z a) (hz' : M.part z' a)
    (hx : M.AggregateCode h t u k z x) (hx' : M.AggregateCode h t u k z' x) : z = z' :=
  T.aggregate_code_injective hw (fun q hq => ha q ⟨hq.1, T.partTrans hq.2 hz⟩)
    (fun q hq => ha q ⟨hq.1, T.partTrans hq.2 hz'⟩) hx hx'

end Core
end Mereology
