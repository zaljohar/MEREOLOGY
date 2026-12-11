import Mereology.GraphPower

namespace Mereology
open LanguageStructure
universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def FamilyCopy (d s q : D) : Prop :=
  ∃ i a e r y, M.AtomicPart i s ∧ M.GraphName d a e r i ∧
    M.AtomicPart y a ∧ M.PairName i y q

def FamilyRoot (d s q : D) : Prop :=
  ∃ i a e r, M.AtomicPart i s ∧ M.GraphName d a e r i ∧ M.PairName i r q

def FamilyEdge (d s q q' : D) : Prop :=
  ∃ i a e r y z, M.AtomicPart i s ∧ M.GraphName d a e r i ∧ M.Edge e y z ∧
    M.PairName i y q ∧ M.PairName i z q'

end LanguageStructure

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem collect_bounded_graph_family {d s l : D} (hd : M.Empty d) (hl : M.Limit l)
    (hs : M.Bounded s l)
    (hn : ∀ i, M.AtomicPart i s → M.IsGraphCode d i)
    (hb : ∀ i a e r, M.AtomicPart i s → M.GraphName d a e r i → M.Bounded a l) :
    ∃ b f r, M.Graph d b f r ∧ ∀ c g z, M.GraphMember d c g z b f r ↔
      ∃ i a e x, M.AtomicPart i s ∧ M.GraphName d a e x i ∧ M.Related d c g z a e x := by
  obtain ⟨t, u, h, k, hw⟩ := T.canonical_window hl
  obtain ⟨m, hkm⟩ := T.marker_above (T.window_valid hw).2.2.1
  obtain ⟨i, hi⟩ := T.atomicity s
  obtain ⟨a, e, r, hname⟩ := hn i hi
  obtain ⟨q, hq, _⟩ := T.pair_name_exists hi.1 hname.1.1.1
  have qroot : M.FamilyRoot d s q := ⟨i, a, e, r, hi, hname, hq⟩
  have qcopy : M.FamilyCopy d s q := ⟨i, a, e, r, r, hi, hname, hname.1.1, hq⟩
  have hcD : Definable₁ M (M.FamilyCopy d s) := by first_order
  obtain ⟨a', ha'⟩ := T.atomicComprehension _ hcD (Exists.intro q ⟨T.pair_name_atom hq, qcopy⟩)
  have nodes (q : D) : M.AtomicPart q a' ↔ M.FamilyCopy d s q := by
    refine ⟨fun h => ((ha' q).mp h).2, ?_⟩
    intro h
    obtain ⟨i, a, e, r, y, hi, hn, hy, he⟩ := h
    exact (ha' q).mpr ⟨T.pair_name_atom he, i, a, e, r, y, hi, hn, hy, he⟩
  have bound (q : D) (hq : M.AtomicPart q a') : M.AtomBelow q m := by
    obtain ⟨i, a, e, r, y, hi, hn, hy, hq⟩ := (nodes q).mp hq
    exact T.pair_name_below hw (hs i hi) (hb i a e r hi hn y hy) hq hkm
  have heD : Definable₁ M (fun v => v = d ∨ ∃ q q', M.AtomicPart q a' ∧
      M.AtomicPart q' a' ∧ M.FamilyEdge d s q q' ∧ M.PairName q q' v) := by first_order
  obtain ⟨e', he', hEdges⟩ := T.relation_fusion hd (M.FamilyEdge d s) heD
  have edge (q q' : D) : M.Edge e' q q' ↔ M.FamilyEdge d s q q' := by
    refine ⟨fun h => ((hEdges q q').mp h).2.2, ?_⟩
    rintro ⟨i, a, e, r, y, z, hi, hn, he, hq, hq'⟩
    obtain ⟨hy, hz⟩ := T.relation_carrier hn.1.2.2.1 hd he
    exact (hEdges q q').mpr ⟨(nodes q).mpr ⟨i, a, e, r, y, hi, hn, hy, hq⟩,
      (nodes q').mpr ⟨i, a, e, r, z, hi, hn, hz, hq'⟩, i, a, e, r, y, z, hi, hn, he, hq, hq'⟩
  have original (i a e r x y : D) (hn : M.GraphName d a e r i)
      (hx : M.PairName i x y) (v : D) (hv : M.Edge e' y v) :
      ∃ z, M.Edge e x z ∧ M.PairName i z v := by
    obtain ⟨j, b, f, w, p, q, hj, hn', he, hleft, hright⟩ := (edge y v).mp hv
    obtain ⟨ei, ex⟩ := T.pair_name_injective hleft hx
    subst j
    subst p
    have ee := (T.graph_name_injective hn' hn).2.1
    subst f
    exact ⟨q, he, hright⟩
  have wf : ∀ B, M.part B a' → ∃ y, M.AtomicPart y B ∧
      ∀ z, M.AtomicPart z B → ¬ M.Edge e' y z := by
    intro B hB
    obtain ⟨q, hq⟩ := T.atomicity B
    obtain ⟨i, a, e, r, y, hi, hn, hy, hname⟩ :=
      (nodes q).mp ⟨hq.1, T.partTrans hq.2 hB⟩
    let p (z : D) : Prop := M.AtomicPart z a ∧
      ∃ q, M.AtomicPart q B ∧ M.PairName i z q
    have hp : Definable₁ M p := by first_order
    obtain ⟨A, hA⟩ := T.atomicComprehension _ hp (Exists.intro y ⟨hy.1, hy, q, hq, hname⟩)
    obtain ⟨v, hv, hmin⟩ := hn.1.2.2.2 A
      (T.part_iff_atomicParts.mpr fun z hz => ((hA z).mp hz).2.1)
    obtain ⟨_, _, w, hw, hcode⟩ := (hA v).mp hv
    refine ⟨w, hw, ?_⟩
    intro w' hw' he
    obtain ⟨z, hvz, hz⟩ := original i a e r v w hn hcode w' he
    have hza := (T.relation_carrier hn.1.2.2.1 hd hvz).2
    exact hmin z ((hA z).mpr ⟨hza.1, hza, w', hw', hz⟩) hvz
  have graph (q : D) (hq : M.AtomicPart q a') : M.Graph d a' e' q :=
    ⟨hq, ⟨m, hkm.1.2.1, bound⟩, he', wf⟩
  have copied (i a e r x q : D) (hi : M.AtomicPart i s) (hn : M.GraphName d a e r i)
      (hx : M.AtomicPart x a) (hq : M.PairName i x q) : M.Related d a e x a' e' q := by
    let p (y z : D) : Prop := M.PairName i y z
    have hf : Definable₁ M (fun v => v = d ∨ ∃ y z, M.AtomicPart y a ∧
      M.AtomicPart z a' ∧ p y z ∧ M.PairName y z v) := by first_order
    obtain ⟨r', hr', hR⟩ := T.relation_fusion hd p hf
    have related (y z : D) (hy : M.AtomicPart y a) (hz : M.PairName i y z) : M.Edge r' y z :=
      (hR y z).mpr ⟨hy, (nodes z).mpr ⟨i, a, e, r, y, hi, hn, hy, hz⟩, hz⟩
    refine ⟨r', ⟨hr', ?_, ?_⟩, related x q hx hq⟩
    · intro y z y' hyz hyy'
      have hy' := (T.relation_carrier hn.1.2.2.1 hd hyy').2
      obtain ⟨z', hz', _⟩ := T.pair_name_exists hi.1 hy'.1
      exact ⟨z', (edge z z').mpr ⟨i, a, e, r, y, y', hi, hn, hyy', ((hR y z).mp hyz).2.2, hz'⟩,
        related y' z' hy' hz'⟩
    · intro y z z' hyz hzz'
      obtain ⟨y', hy', hz'⟩ := original i a e r y z hn ((hR y z).mp hyz).2.2 z' hzz'
      exact ⟨y', hy', related y' z' (T.relation_carrier hn.1.2.2.1 hd hy').2 hz'⟩
  have hrootD : Definable₁ M (M.FamilyRoot d s) := by first_order
  obtain ⟨s', hs'⟩ := T.atomicComprehension _ hrootD (Exists.intro q ⟨T.pair_name_atom hq, qroot⟩)
  obtain ⟨b, f, r, hg, hm⟩ := T.collect_nodes (s := s') hd (graph q ((nodes q).mpr qcopy))
  refine ⟨b, f, r, hg, fun c g z => (hm c g z).trans ?_⟩
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨i, a, e, x, hi, hn, hcode⟩ := ((hs' v).mp hv.2).2
    exact ⟨i, a, e, x, hi, hn, T.bisim_trans hd he
      (T.bisim_symm hd (copied i a e x x v hi hn hn.1.1 hcode))⟩
  · rintro ⟨i, a, e, x, hi, hn, he⟩
    obtain ⟨v, hv, _⟩ := T.pair_name_exists hi.1 hn.1.1.1
    have hsel : M.SelectedNode a' s' v := ⟨(nodes v).mpr
      ⟨i, a, e, x, x, hi, hn, hn.1.1, hv⟩,
      (hs' v).mpr ⟨T.pair_name_atom hv, i, a, e, x, hi, hn, hv⟩⟩
    exact ⟨v, hsel, T.bisim_trans hd he (copied i a e x x v hi hn hn.1.1 hv)⟩

theorem graph_pairing {d a e x b f y : D} (hd : M.Empty d)
    (hx : M.Graph d a e x) (hy : M.Graph d b f y) :
    ∃ c g z, M.Graph d c g z ∧ ∀ A E R, M.GraphMember d A E R c g z ↔
      (M.Related d A E R a e x ∨ M.Related d A E R b f y) := by
  obtain ⟨p, hp⟩ := T.graph_name_exists hd hx
  obtain ⟨q, hq⟩ := T.graph_name_exists hd hy
  have named_atom (a e x p : D) (hp : M.GraphName d a e x p) : M.Atom p := by
    obtain ⟨_, ac, ec, i, _, _, _, h⟩ := hp
    exact T.pair_name_atom h
  have hpA := named_atom a e x p hp
  have hqA := named_atom b f y q hq
  have hdef : Definable₁ M (fun i => i = p ∨ i = q) := by first_order
  obtain ⟨s, hs⟩ := T.atomicComprehension _ hdef (Exists.intro p ⟨hpA, Or.inl rfl⟩)
  obtain ⟨l, hl, hal⟩ := hx.2.1
  obtain ⟨m, hm, hbm⟩ := hy.2.1
  obtain ⟨k, hk, _⟩ := T.least_pair_bound hpA hqA
  have together (u v : D) (hu : M.Empty u) (hv : M.Empty v) :
      ∃ t, M.Limit t ∧ M.Below u t ∧ M.Below v t := by
    rcases T.below_trichotomy hu hv with huv | e | hvu
    · obtain ⟨t, ht, hvt⟩ := T.cofinal_limits v hv
      exact ⟨t, ht, T.below_trans huv hvt, hvt⟩
    · obtain ⟨t, ht, hvt⟩ := T.cofinal_limits v hv
      exact ⟨t, ht, e.symm ▸ hvt, hvt⟩
    · obtain ⟨t, ht, hut⟩ := T.cofinal_limits u hu
      exact ⟨t, ht, hut, T.below_trans hvu hut⟩
  obtain ⟨t, ht, hlt, hmt⟩ := together l m hl hm
  obtain ⟨u, hu, htu, hku⟩ := together t k ht.1 hk.1.1
  have s_bound : M.Bounded s u := by
    intro i hi
    rcases ((hs i).mp hi).2 with rfl | rfl
    · exact T.atom_below_mono hk.2.1 hku
    · exact T.atom_below_mono hk.2.2.1 hku
  have s_name (i : D) (hi : M.AtomicPart i s) : M.IsGraphCode d i := by
    rcases ((hs i).mp hi).2 with rfl | rfl
    · exact ⟨a, e, x, hp⟩
    · exact ⟨b, f, y, hq⟩
  have families (i A E R : D) (hi : M.AtomicPart i s) (hn : M.GraphName d A E R i) :
      M.Bounded A u := by
    rcases ((hs i).mp hi).2 with rfl | rfl
    · have ea := (T.graph_name_injective hn hp).1
      exact fun v hv => T.atom_below_mono (hal v (ea ▸ hv)) (T.below_trans hlt htu)
    · have ea := (T.graph_name_injective hn hq).1
      exact fun v hv => T.atom_below_mono (hbm v (ea ▸ hv)) (T.below_trans hmt htu)
  obtain ⟨c, g, z, hz, he⟩ := T.collect_bounded_graph_family hd hu s_bound s_name families
  refine ⟨c, g, z, hz, fun A E R => (he A E R).trans ?_⟩
  constructor
  · rintro ⟨i, B, F, Z, hi, hn, hrel⟩
    rcases ((hs i).mp hi).2 with rfl | rfl
    · obtain ⟨ea, ee, ex⟩ := T.graph_name_injective hn hp
      exact Or.inl (ea ▸ (ee ▸ (ex ▸ hrel)))
    · obtain ⟨eb, ef, ey⟩ := T.graph_name_injective hn hq
      exact Or.inr (eb ▸ (ef ▸ (ey ▸ hrel)))
  · rintro (h | h)
    · exact ⟨p, a, e, x, (hs p).mpr ⟨hpA, Or.inl rfl⟩, hp, h⟩
    · exact ⟨q, b, f, y, (hs q).mpr ⟨hqA, Or.inr rfl⟩, hq, h⟩

end Core
end Mereology
