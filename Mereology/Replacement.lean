import Mereology.GraphFamilies

namespace Mereology
open LanguageStructure
universe u
variable {D : Type u} {M : LanguageStructure D}

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem graph_names_bound {d l : D} (hl : M.Limit l) (hd : M.Below d l) :
    ∃ b, M.Limit b ∧ M.Below l b ∧
      ∀ a e x q, M.Bounded a l → M.GraphName d a e x q → M.AtomBelow q b := by
  obtain ⟨t, u, h, k, hw⟩ := T.canonical_window hl
  have hlk := T.below_trans hw.2.2.1.2.2.1 hw.2.2.2.2.2.1
  obtain ⟨l₂, hl₂, hkl₂⟩ := T.cofinal_limits k hw.2.2.2.2.1.1
  obtain ⟨t₂, u₂, h₂, k₂, hw₂⟩ := T.canonical_window hl₂
  have hl₂k₂ := T.below_trans hw₂.2.2.1.2.2.1 hw₂.2.2.2.2.2.1
  obtain ⟨l₃, hl₃, hk₂l₃⟩ := T.cofinal_limits k₂ hw₂.2.2.2.2.1.1
  obtain ⟨t₃, u₃, h₃, k₃, hw₃⟩ := T.canonical_window hl₃
  have hl₃k₃ := T.below_trans hw₃.2.2.1.2.2.1 hw₃.2.2.2.2.2.1
  obtain ⟨l₄, hl₄, hk₃l₄⟩ := T.cofinal_limits k₃ hw₃.2.2.2.2.1.1
  obtain ⟨t₄, u₄, h₄, k₄, hw₄⟩ := T.canonical_window hl₄
  have hl₄k₄ := T.below_trans hw₄.2.2.1.2.2.1 hw₄.2.2.2.2.2.1
  obtain ⟨l₅, hl₅, hk₄l₅⟩ := T.cofinal_limits k₄ hw₄.2.2.2.2.1.1
  have h12 := T.below_trans hlk hkl₂
  have h23 := T.below_trans hl₂k₂ hk₂l₃
  have h34 := T.below_trans hl₃k₃ hk₃l₄
  have h45 := T.below_trans hl₄k₄ hk₄l₅
  refine ⟨l₅, hl₅, T.below_trans (T.below_trans h12 h23) (T.below_trans h34 h45), ?_⟩
  intro a e x q ha ⟨hg, ac, ec, p, hac, hec, hp, hq⟩
  have heb := T.relation_bounded hw hkl₂ hd.1.1 (T.below_trans hd h12) ha ha hg.2.2.1
  have hacb := T.aggregate_name_below hw₂ (fun y hy => T.atom_below_mono (ha y hy) h12) hac hk₂l₃
  have hecb := T.aggregate_name_below hw₂ heb hec hk₂l₃
  have hpb := T.pair_name_below hw₃ hacb hecb hp hk₃l₄
  have hxb := T.atom_below_mono (ha x hg.1) (T.below_trans h12 (T.below_trans h23 h34))
  exact T.pair_name_below hw₄ hpb hxb hq hk₄l₅

/-- The predicates below are semantic abbreviations for the first-order
instances used in Replacement. The theorem takes their definability
witnesses explicitly, as in graph Separation. -/
def OutputAt (M : LanguageStructure D) (d : D) (F : D → D → D → D → Prop) (y l : D) : Prop :=
  M.Empty l ∧ ∃ a e r, M.Graph d a e r ∧ F y a e r ∧ M.Bounded a l

def LeastOutputAt (M : LanguageStructure D) (d : D) (F : D → D → D → D → Prop)
    (y l : D) : Prop :=
  OutputAt M d F y l ∧ ∀ k, OutputAt M d F y k → k ≠ l → M.Below l k

def OutputCode (M : LanguageStructure D) (d e x l : D) (F : D → D → D → D → Prop)
    (q : D) : Prop :=
  ∃ y a g r, M.Edge e x y ∧ M.GraphName d a g r q ∧ F y a g r ∧ M.Bounded a l

def ReplacementMap (M : LanguageStructure D) (d e x h t u : D)
    (F : D → D → D → D → Prop) (w l : D) : Prop :=
  ∃ y, M.Edge e x y ∧ M.AtomCode h t u t y w ∧ LeastOutputAt M d F y l

theorem graph_replacement {d a e x : D} (hd : M.Empty d) (hg : M.Graph d a e x)
    (F : D → D → D → D → Prop)
    (hDefBound : ∀ y, Definable₁ M (OutputAt M d F y))
    (hDefMap : ∀ h t u, Definable₂ M (ReplacementMap M d e x h t u F))
    (hDefRange : ∀ l, Definable₁ M (OutputCode M d e x l F))
    (hTotal : ∀ y, M.Edge e x y → ∃ b g r, M.Graph d b g r ∧ F y b g r)
    (hFun : ∀ y b g r b' g' r', M.Edge e x y → M.Graph d b g r → M.Graph d b' g' r' →
      F y b g r → F y b' g' r' → M.Related d b g r b' g' r') :
    ∃ b f r, M.Graph d b f r ∧ ∀ c g z, M.GraphMember d c g z b f r ↔
      ∃ y b' f' r', M.Edge e x y ∧ M.Graph d b' f' r' ∧ F y b' f' r' ∧
        M.Related d c g z b' f' r' := by
  by_cases hnonempty : ∃ y, M.Edge e x y
  · obtain ⟨l, hl, hal⟩ := hg.2.1
    obtain ⟨t, u, h, k, hw, hhk, hk⟩ := T.coding_window_exists hl
    let inputs (w : D) : Prop := ∃ y, M.Edge e x y ∧ M.AtomCode h t u t y w
    have hI : Definable₁ M inputs := by first_order
    obtain ⟨S, hS, hS'⟩ := T.successorComprehension _ hI
      (Exists.intro h ⟨hw.2.2.2.1, fun _ ⟨_, _, hw⟩ => hw.1⟩)
    have minimal (y : D) (hy : M.Edge e x y) : ∃! l, LeastOutputAt M d F y l := by
      obtain ⟨a, g, r, hg, hF⟩ := hTotal y hy
      obtain ⟨l, hl, hal⟩ := hg.2.1
      exact T.least_of_definable _ (hDefBound y) (Exists.intro l ⟨hl, a, g, r, hg, hF, hal⟩)
        (fun _ h => h.1)
    have hFunction : ∀ w, M.Member w S →
        ∃! l, M.Empty l ∧ ReplacementMap M d e x h t u F w l := by
      intro w hw'
      obtain ⟨y, hy, hcode⟩ := (hS' w).mp hw'
      obtain ⟨l, hl, hlu⟩ := minimal y hy
      refine ⟨l, ⟨hl.1.1, y, hy, hcode, hl⟩, ?_⟩
      rintro j ⟨_, z, hz, hzcode, hj⟩
      have hya := (T.relation_carrier hg.2.2.1 hd hy).2
      have hza := (T.relation_carrier hg.2.2.1 hd hz).2
      have he := (T.atom_code_injective hw (hal y hya) (hal z hza) hcode hzcode).1
      exact hlu j (he.symm ▸ hj)
    obtain ⟨v, hv, hv'⟩ := T.cofinalBoundedness _ (hDefMap h t u) S hS hFunction
    obtain ⟨L, hL, hvL, hdL⟩ := T.common_limit_bound hv hd
    have gain (y : D) (hy : M.Edge e x y) :
        ∃ a g r, M.Graph d a g r ∧ F y a g r ∧ M.Bounded a L := by
      obtain ⟨w, hw', _⟩ := T.atom_code_exists (r := t) hw
        (hal y (T.relation_carrier hg.2.2.1 hd hy).2)
      obtain ⟨b, hb, _⟩ := minimal y hy
      have hbv := hv' w b ((hS' w).mpr ⟨y, hy, hw'⟩) hb.1.1 ⟨y, hy, hw', hb⟩
      obtain ⟨_, a, g, r, hG, hF, hbound⟩ := hb.1
      exact ⟨a, g, r, hG, hF, fun q hq => T.atom_below_mono (hbound q hq) (T.below_trans hbv hvL)⟩
    obtain ⟨y, hy⟩ := hnonempty
    obtain ⟨B, G, R, hGr, hF, hBound⟩ := gain y hy
    obtain ⟨q, hq⟩ := T.graph_name_exists hd hGr
    have qAtom : M.Atom q := by
      obtain ⟨_, ac, ec, p, _, _, _, h⟩ := hq
      exact T.pair_name_atom h
    obtain ⟨Q, hQ⟩ := T.atomicComprehension _ (hDefRange L)
      (Exists.intro q ⟨qAtom, y, B, G, R, hy, hq, hF, hBound⟩)
    obtain ⟨J, hJ, hLJ, hNames⟩ := T.graph_names_bound hL hdL
    have hQb : M.Bounded Q J := by
      intro q hq
      obtain ⟨y, b, g, r, hy, hn, hF, hb⟩ := ((hQ q).mp hq).2
      exact hNames b g r q hb hn
    have hQn (q : D) (hq : M.AtomicPart q Q) : M.IsGraphCode d q := by
      obtain ⟨y, b, g, r, hy, hn, hF, hb⟩ := ((hQ q).mp hq).2
      exact ⟨b, g, r, hn⟩
    have hQfamily (q a g r : D) (hq : M.AtomicPart q Q) (hn : M.GraphName d a g r q) :
        M.Bounded a J := by
      obtain ⟨y, b, g', r', hy, hn', hF, hb⟩ := ((hQ q).mp hq).2
      have he := (T.graph_name_injective hn hn').1
      exact fun z hz => T.atom_below_mono (hb z (he ▸ hz)) hLJ
    obtain ⟨b, f, r, hr, hr'⟩ := T.collect_bounded_graph_family hd hJ hQb hQn hQfamily
    refine ⟨b, f, r, hr, fun c g z => (hr' c g z).trans ?_⟩
    constructor
    · rintro ⟨q, B, G, R, hq, hn, hrel⟩
      obtain ⟨y, b, f, r, hy, hname, hF, hb⟩ := ((hQ q).mp hq).2
      obtain ⟨ea, ee, er⟩ := T.graph_name_injective hn hname
      exact ⟨y, b, f, r, hy, hname.1, hF, ea ▸ (ee ▸ (er ▸ hrel))⟩
    · rintro ⟨y, B, G, R, hy, hG, hF, hrel⟩
      obtain ⟨b, g', r, hg', hF', hb⟩ := gain y hy
      obtain ⟨q, hq⟩ := T.graph_name_exists hd hg'
      have qa : M.Atom q := by
        obtain ⟨_, ac, ec, p, _, _, _, h⟩ := hq
        exact T.pair_name_atom h
      exact ⟨q, b, g', r, (hQ q).mpr ⟨qa, y, b, g', r, hy, hq, hF', hb⟩, hq,
        T.bisim_trans hd hrel (hFun y B G R b g' r hy hG hg' hF hF')⟩
  · refine ⟨d, d, d, (T.graph_empty hd).1, fun c g z => ⟨?_, ?_⟩⟩
    · intro h
      exact ((T.graph_empty hd).2 c g z h).elim
    · rintro ⟨y, _, _, _, hy, _, _⟩
      exact (hnonempty ⟨y, hy⟩).elim

end Core
end Mereology
