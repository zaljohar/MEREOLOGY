import Mereology.Collections

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def SelectedNode (a s y : D) : Prop := M.AtomicPart y a ∧ M.AtomicPart y s

def ExtendingEdge (a e s r x y : D) : Prop :=
  M.Edge e x y ∨ (x = r ∧ M.SelectedNode a s y)

def SepNodes (e x s y : D) : Prop :=
  M.Edge e x y ∧ M.AtomicPart y s

end LanguageStructure

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem new_root {d a e x s : D} (hd : M.Empty d) (hg : M.Graph d a e x) :
    ∃ b f r, M.Graph d b f r ∧
      (∀ y, M.Edge f r y ↔ M.SelectedNode a s y) ∧
      ∀ y, M.AtomicPart y a → M.Related d a e y b f y := by
  obtain ⟨r, hr, hbound⟩ := hg.2.1
  obtain ⟨k, hrk⟩ := T.marker_above hr
  have outside : ¬ M.AtomicPart r a := by
    intro h
    obtain ⟨z, hz, hb⟩ := hbound r h
    have hq := (T.atom_grade hr.1).choose_spec.2
    exact hb.2 ((hq z hz).trans (hq r (Or.inl ⟨hr, rfl⟩)).symm)
  have hca : Definable₁ M (fun z => z = r ∨ M.AtomicPart z a) := by first_order
  obtain ⟨b, hb⟩ := T.atomicComprehension _ hca (Exists.intro r ⟨hr.1, Or.inl rfl⟩)
  have hroot : M.AtomicPart r b := (hb r).mpr ⟨hr.1, Or.inl rfl⟩
  have old (y : D) (hy : M.AtomicPart y a) : M.AtomicPart y b :=
    (hb y).mpr ⟨hy.1, Or.inr hy⟩
  have hbnd : M.Bounded b k := by
    intro y hy
    rcases ((hb y).mp hy).2 with eq | ha
    · exact ⟨r, Or.inl ⟨eq.symm ▸ hr, eq⟩, hrk⟩
    · exact T.atom_below_mono (hbound y ha) hrk
  have hd' : Definable₁ M (fun q => q = d ∨ ∃ y z, M.AtomicPart y b ∧
      M.AtomicPart z b ∧ M.ExtendingEdge a e s r y z ∧ M.PairName y z q) := by first_order
  obtain ⟨f, hf, hfs⟩ := T.relation_fusion hd (M.ExtendingEdge a e s r) hd'
  have edge (y z : D) : M.Edge f y z ↔ M.ExtendingEdge a e s r y z := by
    constructor
    · exact fun h => ((hfs y z).mp h).2.2
    · intro h
      rcases h with he | ⟨eq, hz⟩
      · obtain ⟨hy, hz⟩ := T.relation_carrier hg.2.2.1 hd he
        exact (hfs y z).mpr ⟨old y hy, old z hz, Or.inl he⟩
      · exact (hfs y z).mpr ⟨eq.symm ▸ hroot, old z hz.1, Or.inr ⟨eq, hz⟩⟩
  have fromOld (y z : D) (hy : M.AtomicPart y a) : M.Edge f y z ↔ M.Edge e y z :=
    ⟨fun h => ((edge y z).mp h).resolve_right (fun he => outside (he.1 ▸ hy)),
      fun h => (edge y z).mpr (Or.inl h)⟩
  have fromRoot (z : D) : M.Edge f r z ↔ M.SelectedNode a s z :=
    ⟨fun h => (((edge r z).mp h).resolve_left (fun h =>
      outside (T.relation_carrier hg.2.2.1 hd h).1)).2,
      fun h => (edge r z).mpr (Or.inr ⟨rfl, h⟩)⟩
  have targetOld (y z : D) (h : M.Edge f y z) : M.AtomicPart z a := by
    rcases (edge y z).mp h with old | ⟨_, hz⟩
    · exact (T.relation_carrier hg.2.2.1 hd old).2
    · exact hz.1
  have newWF : ∀ z, M.part z b → ∃ y, M.AtomicPart y z ∧
      ∀ w, M.AtomicPart w z → ¬ M.Edge f y w := by
    intro z hz
    by_cases he : ∃ w, M.AtomicPart w z ∧ M.AtomicPart w a
    · obtain ⟨w, hw, hwa⟩ := he
      have hDef : Definable₁ M (fun v => M.AtomicPart v z ∧ M.AtomicPart v a) := by first_order
      obtain ⟨c, hc⟩ := T.atomicComprehension _ hDef (Exists.intro w ⟨hw.1, hw, hwa⟩)
      have hpart : M.part c a := T.part_iff_atomicParts.mpr (fun q hq => ((hc q).mp hq).2.2)
      obtain ⟨y, hy, hmin⟩ := hg.2.2.2 c hpart
      obtain ⟨_, hyz, hya⟩ := (hc y).mp hy
      exact ⟨y, hyz, fun v hv hv' =>
        hmin v ((hc v).mpr ⟨hv.1, hv, targetOld y v hv'⟩) ((fromOld y v hya).mp hv')⟩
    · obtain ⟨y, hy⟩ := T.atomicity z
      exact ⟨y, hy, fun v hv hv' => he ⟨v, hv, targetOld y v hv'⟩⟩
  refine ⟨b, f, r, ⟨hroot, ⟨k, hrk.1.2.1, hbnd⟩, hf, newWF⟩, fromRoot, ?_⟩
  let p (y z : D) : Prop := y = z
  have hj : Definable₁ M (fun q => q = d ∨ ∃ y z, M.AtomicPart y a ∧
      M.AtomicPart z b ∧ p y z ∧ M.PairName y z q) := by first_order
  obtain ⟨v, hv, hv'⟩ := T.relation_fusion hd p hj
  have identity (y : D) (hy : M.AtomicPart y a) : M.Edge v y y :=
    (hv' y y).mpr ⟨hy, old y hy, rfl⟩
  intro y hy
  refine ⟨v, ⟨hv, ?_, ?_⟩, identity y hy⟩
  · intro y z y' hyz hyy'
    have eq : y = z := ((hv' y z).mp hyz).2.2
    subst z
    have he := T.relation_carrier hg.2.2.1 hd hyy'
    exact ⟨y', (fromOld y y' he.1).mpr hyy', identity y' he.2⟩
  · intro y z z' hyz hzz'
    have eq : y = z := ((hv' y z).mp hyz).2.2
    subst z
    have hay := ((hv' y y).mp hyz).1
    have he := (fromOld y z' hay).mp hzz'
    exact ⟨z', he, identity z' (T.relation_carrier hg.2.2.1 hd he).2⟩

theorem collect_nodes {d a e x s : D} (hd : M.Empty d) (hg : M.Graph d a e x) :
    ∃ b f r, M.Graph d b f r ∧
      ∀ c g z, M.GraphMember d c g z b f r ↔
        ∃ y, M.SelectedNode a s y ∧ M.Related d c g z a e y := by
  obtain ⟨b, f, r, hn, hroot, hin⟩ := T.new_root (s := s) hd hg
  refine ⟨b, f, r, hn, fun c g z => ?_⟩
  constructor
  · rintro ⟨y, hey, hrel⟩
    have hy := (hroot y).mp hey
    exact ⟨y, hy, T.bisim_trans hd hrel (T.bisim_symm hd (hin y hy.1))⟩
  · rintro ⟨y, hy, hrel⟩
    exact ⟨y, (hroot y).mpr hy, T.bisim_trans hd hrel (hin y hy.1)⟩

theorem graph_separation {d a e x s : D} (hd : M.Empty d) (hg : M.Graph d a e x)
    :
    ∃ b f r, M.Graph d b f r ∧ ∀ c g z, M.GraphMember d c g z b f r ↔
      M.GraphMember d c g z a e x ∧
        ∃ y, M.SepNodes e x s y ∧ M.Related d c g z a e y := by
  obtain ⟨m, hm, hb⟩ := hg.2.1
  have outside : ¬ M.AtomicPart m a := by
    intro h
    obtain ⟨z, hz, hb⟩ := hb m h
    have hq := (T.atom_grade hm.1).choose_spec.2
    exact hb.2 ((hq z hz).trans (hq m (Or.inl ⟨hm, rfl⟩)).symm)
  have hd' : Definable₁ M (fun y => y = m ∨ M.SepNodes e x s y) := by first_order
  obtain ⟨s', hs'⟩ := T.atomicComprehension _ hd' (Exists.intro m ⟨hm.1, Or.inl rfl⟩)
  obtain ⟨b, f, r, hr, he⟩ := T.collect_nodes (s := s') hd hg
  refine ⟨b, f, r, hr, fun c g z => (he c g z).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hrel⟩
    have hp := (((hs' y).mp hy.2).2).resolve_left (fun eq => outside (eq ▸ hy.1))
    exact ⟨⟨y, hp.1, hrel⟩, y, hp, hrel⟩
  · rintro ⟨_, y, hy, hrel⟩
    have hay := (T.relation_carrier hg.2.2.1 hd hy.1).2
    exact ⟨y, ⟨hay, (hs' y).mpr ⟨hay.1, Or.inr hy⟩⟩, hrel⟩

theorem graph_separation_schema {d a e x : D} (hd : M.Empty d) (hg : M.Graph d a e x)
    (p : D → D → D → Prop)
    (hDef : ∀ m, Definable₁ M (fun y => y = m ∨ (M.Edge e x y ∧ p a e y)))
    (hInv : ∀ b f v c g w, M.Graph d b f v → M.Graph d c g w →
      M.Related d b f v c g w → (p b f v ↔ p c g w)) :
    ∃ b f r, M.Graph d b f r ∧ ∀ c g z, M.Graph d c g z →
      (M.GraphMember d c g z b f r ↔ M.GraphMember d c g z a e x ∧ p c g z) := by
  obtain ⟨m, hm, hbound⟩ := hg.2.1
  have outside : ¬ M.AtomicPart m a := by
    intro h
    obtain ⟨n, hn, hnm⟩ := hbound m h
    have hq := (T.atom_grade hm.1).choose_spec.2
    exact hnm.2 ((hq n hn).trans (hq m (Or.inl ⟨hm, rfl⟩)).symm)
  obtain ⟨s, hs⟩ := T.atomicComprehension _ (hDef m) (Exists.intro m ⟨hm.1, Or.inl rfl⟩)
  obtain ⟨b, f, r, hr, he⟩ := T.collect_nodes (s := s) hd hg
  refine ⟨b, f, r, hr, fun c g z hz => (he c g z).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hrel⟩
    have hp := (((hs y).mp hy.2).2).resolve_left (fun eq => outside (eq ▸ hy.1))
    exact ⟨⟨y, hp.1, hrel⟩, (hInv c g z a e y hz ⟨hy.1, hg.2⟩ hrel).mpr hp.2⟩
  · rintro ⟨⟨y, hy, hrel⟩, hp⟩
    have hay := (T.relation_carrier hg.2.2.1 hd hy).2
    have hpy := (hInv c g z a e y hz ⟨hay, hg.2⟩ hrel).mp hp
    exact ⟨y, ⟨hay, (hs y).mpr ⟨hay.1, Or.inr ⟨hy, hpy⟩⟩⟩, hrel⟩

theorem graph_union {d a e x : D} (hd : M.Empty d) (hg : M.Graph d a e x) :
    ∃ b f r, M.Graph d b f r ∧ ∀ c g z,
      M.GraphMember d c g z b f r ↔
        ∃ v j w, M.Graph d v j w ∧ M.GraphMember d v j w a e x ∧
          M.GraphMember d c g z v j w := by
  obtain ⟨m, hm, hb⟩ := hg.2.1
  have outside : ¬ M.AtomicPart m a := by
    intro h
    obtain ⟨z, hz, hb⟩ := hb m h
    have hq := (T.atom_grade hm.1).choose_spec.2
    exact hb.2 ((hq z hz).trans (hq m (Or.inl ⟨hm, rfl⟩)).symm)
  let p (y : D) : Prop := y = m ∨ ∃ j, M.Edge e x j ∧ M.Edge e j y
  have hp : Definable₁ M p := by first_order
  obtain ⟨s, hs⟩ := T.atomicComprehension _ hp (Exists.intro m ⟨hm.1, Or.inl rfl⟩)
  obtain ⟨b, f, r, hr, hc⟩ := T.collect_nodes (s := s) hd hg
  refine ⟨b, f, r, hr, fun c g z => (hc c g z).trans ?_⟩
  constructor
  · rintro ⟨y, hy, hrel⟩
    obtain ⟨j, hxj, hjy⟩ := (((hs y).mp hy.2).2).resolve_left (fun eq => outside (eq ▸ hy.1))
    have hja := (T.relation_carrier hg.2.2.1 hd hxj).2
    exact ⟨a, e, j, ⟨hja, hg.2⟩,
      ⟨j, hxj, T.bisim_refl hd hg.2.2.1 hja⟩, y, hjy, hrel⟩
  · rintro ⟨v, j, w, _, ⟨i, hxi, r₀, hr₀, hrwi⟩, u, hwu, hzu⟩
    obtain ⟨y, hiy, huy⟩ := hr₀.2.1 w i u hrwi hwu
    have hy := (T.relation_carrier hg.2.2.1 hd hiy).2
    exact ⟨y, ⟨hy, (hs y).mpr ⟨hy.1, Or.inr ⟨i, hxi, hiy⟩⟩⟩,
      T.bisim_trans hd hzu ⟨r₀, hr₀, huy⟩⟩

end Core
end Mereology
