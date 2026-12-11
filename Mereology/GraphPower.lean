import Mereology.GraphInfinity

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def ChildSubset (a e x z : D) : Prop :=
  M.part z a ∧ ∀ y, M.AtomicPart y z → M.Edge e x y

def SubsetName (a e x h t u k z i : D) : Prop :=
  M.ChildSubset a e x z ∧ ∃ w, M.AggregateCode h t u k z w ∧ M.labels i w

def SelectedChild (a e x h t u k i y : D) : Prop :=
  ∃ z, M.SubsetName a e x h t u k z i ∧ M.AtomicPart y z

end LanguageStructure

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem attach_layer {d a e x s t k : D} (hd : M.Empty d)
    (hg : M.Graph d a e x)
    (hdis : ∀ y, M.AtomicPart y a → ¬ M.AtomicPart y s)
    (hk : M.Empty k) (ha : M.Bounded a k) (hs : M.Bounded s k)
    (ht : M.RelationOn d s a t) :
    ∃ b f, (∀ y, M.AtomicPart y b ↔ M.AtomicPart y a ∨ M.AtomicPart y s) ∧
      (∀ y z, M.Edge f y z ↔ M.Edge e y z ∨ M.Edge t y z) ∧
      (∀ y, M.AtomicPart y b → M.Graph d b f y) ∧
      ∀ y, M.AtomicPart y a → M.Related d a e y b f y := by
  have hDef : Definable₁ M (fun y => M.AtomicPart y a ∨ M.AtomicPart y s) := by first_order
  obtain ⟨b, hb⟩ := T.atomicComprehension _ hDef (Exists.intro x ⟨hg.1.1, Or.inl hg.1⟩)
  have hb' (y : D) : M.AtomicPart y b ↔ M.AtomicPart y a ∨ M.AtomicPart y s :=
    ⟨fun h => ((hb y).mp h).2, fun h => (hb y).mpr ⟨h.elim And.left And.left, h⟩⟩
  let p (y z : D) : Prop := M.Edge e y z ∨ M.Edge t y z
  have hDef' : Definable₁ M (fun q => q = d ∨ ∃ y z, M.AtomicPart y b ∧
    M.AtomicPart z b ∧ p y z ∧ M.PairName y z q) := by first_order
  obtain ⟨f, hf, hf'⟩ := T.relation_fusion hd p hDef'
  have hEdge (y z : D) : M.Edge f y z ↔ p y z := by
    refine ⟨fun h => ((hf' y z).mp h).2.2, ?_⟩
    intro h
    rcases h with h | h
    · obtain ⟨hy, hz⟩ := T.relation_carrier hg.2.2.1 hd h
      exact (hf' y z).mpr ⟨(hb' y).mpr (Or.inl hy), (hb' z).mpr (Or.inl hz), Or.inl h⟩
    · obtain ⟨hy, hz⟩ := T.relation_carrier ht hd h
      exact (hf' y z).mpr ⟨(hb' y).mpr (Or.inr hy), (hb' z).mpr (Or.inl hz), Or.inr h⟩
  have target (y z : D) (h : M.Edge f y z) : M.AtomicPart z a :=
    ((hEdge y z).mp h).elim (fun h => (T.relation_carrier hg.2.2.1 hd h).2)
      (fun h => (T.relation_carrier ht hd h).2)
  have old (y z : D) (hy : M.AtomicPart y a) : M.Edge f y z ↔ M.Edge e y z :=
    ⟨fun h => ((hEdge y z).mp h).resolve_right (fun h => hdis y hy (T.relation_carrier ht hd h).1),
      fun h => (hEdge y z).mpr (Or.inl h)⟩
  have wellfounded : ∀ z, M.part z b → ∃ y, M.AtomicPart y z ∧
      ∀ w, M.AtomicPart w z → ¬ M.Edge f y w := by
    intro z _
    by_cases he : ∃ w, M.AtomicPart w z ∧ M.AtomicPart w a
    · obtain ⟨w, hw, hwa⟩ := he
      have hd' : Definable₁ M (fun v => M.AtomicPart v z ∧ M.AtomicPart v a) := by first_order
      obtain ⟨c, hc⟩ := T.atomicComprehension _ hd' (Exists.intro w ⟨hw.1, hw, hwa⟩)
      obtain ⟨y, hy, hmin⟩ := hg.2.2.2 c
        (T.part_iff_atomicParts.mpr fun q hq => ((hc q).mp hq).2.2)
      have hya := ((hc y).mp hy).2.2
      exact ⟨y, ((hc y).mp hy).2.1, fun v hv hv' =>
        hmin v ((hc v).mpr ⟨hv.1, hv, target y v hv'⟩) ((old y v hya).mp hv')⟩
    · obtain ⟨y, hy⟩ := T.atomicity z
      exact ⟨y, hy, fun v hv hv' => he ⟨v, hv, target y v hv'⟩⟩
  refine ⟨b, f, hb', hEdge, fun y hy =>
    ⟨hy, ⟨k, hk, fun z hz => ((hb' z).mp hz).elim (ha z) (hs z)⟩, hf, wellfounded⟩, ?_⟩
  have hI : Definable₁ M (fun q => q = d ∨ ∃ y z, M.AtomicPart y a ∧
      M.AtomicPart z b ∧ y = z ∧ M.PairName y z q) := by first_order
  obtain ⟨I, hI', hI''⟩ := T.relation_fusion hd (fun y z => y = z) hI
  have ident (y : D) (hy : M.AtomicPart y a) : M.Edge I y y :=
    (hI'' y y).mpr ⟨hy, (hb' y).mpr (Or.inl hy), rfl⟩
  intro y hy
  refine ⟨I, ⟨hI', ?_, ?_⟩, ident y hy⟩
  · intro u v u' huv huu'
    have eq := ((hI'' u v).mp huv).2.2
    subst v
    obtain ⟨hu, hu'⟩ := T.relation_carrier hg.2.2.1 hd huu'
    exact ⟨u', (old u u' hu).mpr huu', ident u' hu'⟩
  · intro u v v' huv hvv'
    have eq := ((hI'' u v).mp huv).2.2
    subst v
    have he := (old u v' ((hI'' u u).mp huv).1).mp hvv'
    exact ⟨v', he, ident v' (T.relation_carrier hg.2.2.1 hd he).2⟩

def GraphSubset (M : LanguageStructure D) (d a e x b f y : D) : Prop :=
  ∀ c g z, M.Graph d c g z → M.GraphMember d c g z a e x → M.GraphMember d c g z b f y

theorem graph_power {d a e x : D} (hd : M.Empty d) (hg : M.Graph d a e x) :
    ∃ b f r, M.Graph d b f r ∧ ∀ c g z, M.Graph d c g z →
      (M.GraphMember d c g z b f r ↔ GraphSubset M d c g z a e x) := by
  obtain ⟨l, hl, hal⟩ := hg.2.1
  obtain ⟨t, u, h, k, hw, hhk, hk⟩ := T.coding_window_exists hl
  have hlk := T.below_trans hw.1 (T.below_trans hw.2.1 (T.below_trans hw.2.2.1 hhk))
  obtain ⟨j, hkj⟩ := T.marker_above hk.1
  let selector (i : D) : Prop := i = k ∨ ∃ z, M.SubsetName a e x h t u k z i
  have hdS : Definable₁ M selector := by first_order
  obtain ⟨s, hs⟩ := T.atomicComprehension _ hdS (Exists.intro k ⟨hk.1.1, Or.inl rfl⟩)
  have hks : M.AtomicPart k s := (hs k).mpr ⟨hk.1.1, Or.inl rfl⟩
  have hSgrade (i : D) (hi : M.AtomicPart i s) : M.AtomGrade i k := by
    rcases ((hs i).mp hi).2 with eq | ⟨z, _, w, hw, hlabel⟩
    · exact Or.inl ⟨eq.symm ▸ hk.1, eq⟩
    · exact Or.inr ⟨w, hlabel, hw.1⟩
  have hdis (i : D) (hi : M.AtomicPart i a) (his : M.AtomicPart i s) : False := by
    obtain ⟨g, hg, hgl⟩ := hal i hi
    have un := (T.atom_grade hi.1).choose_spec.2
    have eq : g = k := (un g hg).trans (un k (hSgrade i his)).symm
    exact (T.below_trans hgl hlk).2 eq
  have hDef : Definable₁ M (fun q => q = d ∨ ∃ i y, M.AtomicPart i s ∧
      M.AtomicPart y a ∧ M.SelectedChild a e x h t u k i y ∧ M.PairName i y q) := by first_order
  obtain ⟨p, hp, hp'⟩ := T.relation_fusion hd (M.SelectedChild a e x h t u k) hDef
  have select (i y : D) : M.Edge p i y ↔ M.SelectedChild a e x h t u k i y := by
    refine ⟨fun he => ((hp' i y).mp he).2.2, ?_⟩
    rintro ⟨z, hz, hy⟩
    have hys : M.AtomicPart y a := ⟨hy.1, T.partTrans hy.2 hz.1.1⟩
    obtain ⟨w, hw, hlabel⟩ := hz.2
    have his := (hs i).mpr ⟨T.labelAtomic hlabel, Or.inr ⟨z, hz.1, w, hw, hlabel⟩⟩
    exact (hp' i y).mpr ⟨his, hys, z, ⟨hz.1, w, hw, hlabel⟩, hy⟩
  obtain ⟨b, f, hb, hf, hGraph, incl⟩ := T.attach_layer hd hg hdis hkj.1.2.1
    (fun y hy => T.atom_below_mono (hal y hy) (T.below_trans hlk hkj))
    (fun y hy => ⟨k, hSgrade y hy, hkj⟩) hp
  have selectorEdge (i y : D) (hi : M.AtomicPart i s) :
      M.Edge f i y ↔ M.SelectedChild a e x h t u k i y :=
    ⟨fun he => (select i y).mp (((hf i y).mp he).resolve_left (fun old =>
      hdis i (T.relation_carrier hg.2.2.1 hd old).1 hi)),
      fun h => (hf i y).mpr (Or.inr ((select i y).mpr h))⟩
  have selectorGraph (i : D) (hi : M.AtomicPart i s) : M.Graph d b f i :=
    hGraph i ((hb i).mpr (Or.inr hi))
  obtain ⟨c, g, r, htop, htop'⟩ := T.collect_nodes (s := s) hd (selectorGraph k hks)
  refine ⟨c, g, r, htop, fun A E R HR => (htop' A E R).trans ?_⟩
  constructor
  · rintro ⟨i, hi, hEq⟩ U V W HW ⟨w, hw, hWw⟩
    obtain ⟨q, hq, hqi⟩ := hEq
    obtain ⟨y, hy, hwy⟩ := hq.2.1 R i w hqi hw
    obtain ⟨z, hz, hzy⟩ := (selectorEdge i y hi.2).mp hy
    have hya : M.AtomicPart y a := ⟨hzy.1, T.partTrans hzy.2 hz.1.1⟩
    exact ⟨y, hz.1.2 y hzy,
      T.bisim_trans hd (T.bisim_trans hd hWw ⟨q, hq, hwy⟩) (T.bisim_symm hd (incl y hya))⟩
  · intro Hsub
    let Q (y : D) : Prop := M.Edge e x y ∧ ∃ w, M.Edge E R w ∧ M.Related d a e y A E w
    by_cases hQ : ∃ y, Q y
    · obtain ⟨y, hy⟩ := hQ
      have hDef : Definable₁ M Q := by first_order
      obtain ⟨z, hz⟩ := T.atomicComprehension _ hDef (Exists.intro y
        ⟨(T.relation_carrier hg.2.2.1 hd hy.1).2.1, hy⟩)
      have matchQ (y : D) : M.AtomicPart y z ↔ Q y :=
        ⟨fun h => ((hz y).mp h).2, fun h => (hz y).mpr
          ⟨(T.relation_carrier hg.2.2.1 hd h.1).2.1, h⟩⟩
      have hza : M.part z a := T.part_iff_atomicParts.mpr fun y hy =>
        (T.relation_carrier hg.2.2.1 hd ((matchQ y).mp hy).1).2
      obtain ⟨w, hw', _⟩ := T.aggregate_code_exists (z := z) hw hk hhk
      obtain ⟨i, hi⟩ := hw'.1.1
      have hname : M.SubsetName a e x h t u k z i :=
        ⟨⟨hza, fun y hy => ((matchQ y).mp hy).1⟩, w, hw', hi⟩
      have his := (hs i).mpr ⟨T.labelAtomic hi, Or.inr ⟨z, hname⟩⟩
      have reads (y : D) : M.Edge f i y ↔ M.AtomicPart y z := by
        refine (selectorEdge i y his).trans ⟨?_, fun hy => ⟨z, hname, hy⟩⟩
        rintro ⟨z', ⟨hz', w', hw'', hlabel⟩, hy⟩
        have ew := (T.labelBijective hlabel hi).mp rfl
        subst w'
        have e := T.aggregate_code_injective hw
          (fun y hy => hal y ⟨hy.1, T.partTrans hy.2 hz'.1⟩)
          (fun y hy => hal y ⟨hy.1, T.partTrans hy.2 hza⟩) hw'' hw'
        exact e ▸ hy
      refine ⟨i, ⟨(hb i).mpr (Or.inr his), his⟩,
        T.graph_extensionality hd HR (selectorGraph i his) ?_⟩
      intro U V W HW
      constructor
      · rintro ⟨w, hw, hWw⟩
        have HW' : M.Graph d A E w := ⟨(T.relation_carrier HR.2.2.1 hd hw).2, HR.2⟩
        have hww : M.GraphMember d A E w A E R :=
          ⟨w, hw, T.bisim_refl hd HR.2.2.1 HW'.1⟩
        obtain ⟨v, hv, hwv⟩ := Hsub A E w HW' hww
        have hvA := (T.relation_carrier hg.2.2.1 hd hv).2
        have hvz := (matchQ v).mpr ⟨hv, w, hw, T.bisim_symm hd hwv⟩
        exact ⟨v, (reads v).mpr hvz, T.bisim_trans hd (T.bisim_trans hd hWw hwv) (incl v hvA)⟩
      · rintro ⟨y, hy, hWy⟩
        obtain ⟨he, w, hw, hyw⟩ := (matchQ y).mp ((reads y).mp hy)
        have hyA := (T.relation_carrier hg.2.2.1 hd he).2
        exact ⟨w, hw, T.bisim_trans hd (T.bisim_trans hd hWy (T.bisim_symm hd (incl y hyA))) hyw⟩
    · refine ⟨k, ⟨(hb k).mpr (Or.inr hks), hks⟩,
        T.graph_extensionality hd HR (selectorGraph k hks) ?_⟩
      intro U V W HW
      constructor
      · rintro ⟨w, hw, hWw⟩
        have HW' : M.Graph d A E w := ⟨(T.relation_carrier HR.2.2.1 hd hw).2, HR.2⟩
        have hww : M.GraphMember d A E w A E R :=
          ⟨w, hw, T.bisim_refl hd HR.2.2.1 HW'.1⟩
        obtain ⟨y, hy, hwy⟩ := Hsub A E w HW' hww
        exact (hQ ⟨y, hy, w, hw, T.bisim_symm hd hwy⟩).elim
      · rintro ⟨y, hy, hrel⟩
        obtain ⟨z, ⟨_, w, _, hlabel⟩, _⟩ := (selectorEdge k y hks).mp hy
        exact (hk.1.2 ⟨w, hlabel⟩).elim

end Core
end Mereology
