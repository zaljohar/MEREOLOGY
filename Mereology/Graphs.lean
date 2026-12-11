import Mereology.Relations

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def Graph (d a e r : D) : Prop :=
  M.AtomicPart r a ∧ (∃ b, M.Empty b ∧ M.Bounded a b) ∧ M.RelationOn d a a e ∧
    ∀ z, M.part z a → ∃ x, M.AtomicPart x z ∧
      ∀ y, M.AtomicPart y z → ¬ M.Edge e x y

def Forth (r e f : D) : Prop :=
  ∀ x y x', M.Edge r x y → M.Edge e x x' →
    ∃ y', M.Edge f y y' ∧ M.Edge r x' y'

def Back (r e f : D) : Prop :=
  ∀ x y y', M.Edge r x y → M.Edge f y y' →
    ∃ x', M.Edge e x x' ∧ M.Edge r x' y'

def Bisim (d a e b f r : D) : Prop :=
  M.RelationOn d a b r ∧ M.Forth r e f ∧ M.Back r e f

def Related (d a e x b f y : D) : Prop :=
  ∃ r, M.Bisim d a e b f r ∧ M.Edge r x y

def GraphMember (d a e x b f y : D) : Prop :=
  ∃ y', M.Edge f y y' ∧ M.Related d a e x b f y'

def GraphName (d a e r q : D) : Prop :=
  M.Graph d a e r ∧ ∃ ac ec p, M.AggregateName a ac ∧ M.AggregateName e ec ∧
    M.PairName ac ec p ∧ M.PairName p r q

end LanguageStructure

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem bisim_refl {d a e x : D} (hd : M.Empty d) (h : M.RelationOn d a a e)
    (hx : M.AtomicPart x a) : M.Related d a e x a e x := by
  let p (x y : D) : Prop := x = y
  have hf : Definable₁ M (fun q => q = d ∨ ∃ x y, M.AtomicPart x a ∧
      M.AtomicPart y a ∧ p x y ∧ M.PairName x y q) := by first_order
  obtain ⟨r, hr, hs⟩ := T.relation_fusion hd p hf
  refine ⟨r, ⟨hr, ?_, ?_⟩, (hs x x).mpr ⟨hx, hx, rfl⟩⟩
  · intro x y x' hxy hxx'
    have he := ((hs x y).mp hxy).2.2
    change x = y at he
    subst y
    have hpart := (T.relation_carrier h hd hxx').2
    exact ⟨x', hxx', (hs x' x').mpr ⟨hpart, hpart, rfl⟩⟩
  · intro x y y' hxy hyy'
    have he := ((hs x y).mp hxy).2.2
    change x = y at he
    subst y
    have hpart := (T.relation_carrier h hd hyy').2
    exact ⟨y', hyy', (hs y' y').mpr ⟨hpart, hpart, rfl⟩⟩

theorem bisim_symm {d a e x b f y : D} (hd : M.Empty d)
    (h : M.Related d a e x b f y) : M.Related d b f y a e x := by
  obtain ⟨r, h, hxy⟩ := h
  let p (x y : D) : Prop := M.Edge r y x
  have hf : Definable₁ M (fun q => q = d ∨ ∃ x y, M.AtomicPart x b ∧
      M.AtomicPart y a ∧ p x y ∧ M.PairName x y q) := by first_order
  obtain ⟨s, hs, ht⟩ := T.relation_fusion hd p hf
  have flip (x y : D) : M.Edge s y x ↔ M.Edge r x y := by
    refine ⟨fun h => ((ht y x).mp h).2.2, ?_⟩
    intro h'
    obtain ⟨hx, hy⟩ := T.relation_carrier h.1 hd h'
    exact (ht y x).mpr ⟨hy, hx, h'⟩
  refine ⟨s, ⟨hs, ?_, ?_⟩, (flip x y).mpr hxy⟩
  · intro y x y' hyx hyy'
    obtain ⟨x', hxx', hxy'⟩ := h.2.2 x y y' ((flip x y).mp hyx) hyy'
    exact ⟨x', hxx', (flip x' y').mpr hxy'⟩
  · intro y x x' hyx hxx'
    obtain ⟨y', hyy', hxy'⟩ := h.2.1 x y x' ((flip x y).mp hyx) hxx'
    exact ⟨y', hyy', (flip x' y').mpr hxy'⟩

theorem bisim_trans {d a e x b f y c g z : D} (hd : M.Empty d)
    (h : M.Related d a e x b f y) (h' : M.Related d b f y c g z) :
    M.Related d a e x c g z := by
  obtain ⟨r, hr, hxy⟩ := h
  obtain ⟨s, hs, hyz⟩ := h'
  let p (x z : D) : Prop := ∃ y, M.Edge r x y ∧ M.Edge s y z
  have hf : Definable₁ M (fun q => q = d ∨ ∃ x z, M.AtomicPart x a ∧
      M.AtomicPart z c ∧ p x z ∧ M.PairName x z q) := by first_order
  obtain ⟨t, ht, hu⟩ := T.relation_fusion hd p hf
  have comp (x z : D) : M.Edge t x z ↔ ∃ y, M.Edge r x y ∧ M.Edge s y z := by
    refine ⟨fun h => ((hu x z).mp h).2.2, ?_⟩
    rintro ⟨y, hxy, hyz⟩
    exact (hu x z).mpr ⟨(T.relation_carrier hr.1 hd hxy).1,
      (T.relation_carrier hs.1 hd hyz).2, y, hxy, hyz⟩
  refine ⟨t, ⟨ht, ?_, ?_⟩, (comp x z).mpr ⟨y, hxy, hyz⟩⟩
  · intro x z x' hxz hxx'
    obtain ⟨y, hxy, hyz⟩ := (comp x z).mp hxz
    obtain ⟨y', hyy', hx'y'⟩ := hr.2.1 x y x' hxy hxx'
    obtain ⟨z', hzz', hy'z'⟩ := hs.2.1 y z y' hyz hyy'
    exact ⟨z', hzz', (comp x' z').mpr ⟨y', hx'y', hy'z'⟩⟩
  · intro x z z' hxz hzz'
    obtain ⟨y, hxy, hyz⟩ := (comp x z).mp hxz
    obtain ⟨y', hyy', hy'z'⟩ := hs.2.2 y z z' hyz hzz'
    obtain ⟨x', hxx', hx'y'⟩ := hr.2.2 x y y' hxy hyy'
    exact ⟨x', hxx', (comp x' z').mpr ⟨y', hx'y', hy'z'⟩⟩

theorem graph_member_respects {d a e x a' e' x' b f y b' f' y' : D} (hd : M.Empty d)
    (hx : M.Related d a e x a' e' x') (hy : M.Related d b f y b' f' y') :
    M.GraphMember d a e x b f y ↔ M.GraphMember d a' e' x' b' f' y' := by
  have move (a e x a' e' x' b f y b' f' y' : D)
      (hx : M.Related d a e x a' e' x') (hy : M.Related d b f y b' f' y')
      (hm : M.GraphMember d a e x b f y) : M.GraphMember d a' e' x' b' f' y' := by
    obtain ⟨z, hz, hz'⟩ := hm
    obtain ⟨r, hr, hyy'⟩ := hy
    obtain ⟨z', hzz', hrzz'⟩ := hr.2.1 y y' z hyy' hz
    exact ⟨z', hzz', T.bisim_trans hd (T.bisim_trans hd (T.bisim_symm hd hx) hz')
      ⟨r, hr, hrzz'⟩⟩
  exact ⟨move a e x a' e' x' b f y b' f' y' hx hy,
    move a' e' x' a e x b' f' y' b f y (T.bisim_symm hd hx) (T.bisim_symm hd hy)⟩

theorem graph_extensionality {d a e x b f y : D} (hd : M.Empty d)
    (hx : M.Graph d a e x) (hy : M.Graph d b f y)
    (hm : ∀ c g z, M.Graph d c g z →
      (M.GraphMember d c g z a e x ↔ M.GraphMember d c g z b f y)) :
    M.Related d a e x b f y := by
  let p (u v : D) : Prop := (u = x ∧ v = y) ∨ M.Related d a e u b f v
  have hf : Definable₁ M (fun q => q = d ∨ ∃ u v, M.AtomicPart u a ∧
      M.AtomicPart v b ∧ p u v ∧ M.PairName u v q) := by first_order
  obtain ⟨r, hr, hs⟩ := T.relation_fusion hd p hf
  have edge (u v : D) : M.Related d a e u b f v → M.Edge r u v := by
    intro h
    obtain ⟨t, ht, huv⟩ := h
    obtain ⟨hu, hv⟩ := T.relation_carrier ht.1 hd huv
    exact (hs u v).mpr ⟨hu, hv, Or.inr ⟨t, ht, huv⟩⟩
  refine ⟨r, ⟨hr, ?_, ?_⟩, (hs x y).mpr ⟨hx.1, hy.1, Or.inl ⟨rfl, rfl⟩⟩⟩
  · intro u v u' huv huu'
    rcases ((hs u v).mp huv).2.2 with ⟨he, hf⟩ | ⟨s, hs, hsuv⟩
    · subst u
      subst v
      have hu' := (T.relation_carrier hx.2.2.1 hd huu').2
      have hgraph : M.Graph d a e u' := ⟨hu', hx.2⟩
      have hrel := T.bisim_refl hd hx.2.2.1 hu'
      obtain ⟨v', hv', hv''⟩ := (hm a e u' hgraph).mp ⟨u', huu', hrel⟩
      exact ⟨v', hv', edge u' v' hv''⟩
    · obtain ⟨v', hvv', hu'v'⟩ := hs.2.1 u v u' hsuv huu'
      exact ⟨v', hvv', edge u' v' ⟨s, hs, hu'v'⟩⟩
  · intro u v v' huv hvv'
    rcases ((hs u v).mp huv).2.2 with ⟨he, hf⟩ | ⟨s, hs, hsuv⟩
    · subst u
      subst v
      have hv' := (T.relation_carrier hy.2.2.1 hd hvv').2
      have hgraph : M.Graph d b f v' := ⟨hv', hy.2⟩
      have hrel := T.bisim_refl hd hy.2.2.1 hv'
      obtain ⟨u', hu', hu''⟩ := (hm b f v' hgraph).mpr ⟨v', hvv', hrel⟩
      exact ⟨u', hu', edge u' v' (T.bisim_symm hd hu'')⟩
    · obtain ⟨u', huu', hu'v'⟩ := hs.2.2 u v v' hsuv hvv'
      exact ⟨u', huu', edge u' v' ⟨s, hs, hu'v'⟩⟩

theorem graph_empty {d : D} (hd : M.Empty d) :
    M.Graph d d d d ∧ ∀ a e x, ¬ M.GraphMember d a e x d d d := by
  have no_edge (x y : D) : ¬ M.Edge d x y := by
    rintro ⟨q, hq, hqa⟩
    exact empty_not_pair_name hd ((hd.1 q hqa.2) ▸ hq)
  obtain ⟨b, hb⟩ := T.marker_above hd
  refine ⟨⟨T.atomicPart_self hd.1, ⟨b, hb.1.2.1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro a ha
    have e := hd.1 a ha.2
    exact ⟨d, Or.inl ⟨e.symm ▸ hd, e⟩, hb⟩
  · exact ⟨T.atomicPart_self hd.1, fun q hq => Or.inl (hd.1 q hq.2)⟩
  · intro z hz
    have e := hd.1 z hz
    exact ⟨d, e.symm ▸ T.atomicPart_self hd.1, fun y _ => no_edge d y⟩
  · rintro a e x ⟨y, hy, _⟩
    exact no_edge d y hy

theorem graph_name_exists {d a e r : D} (hd : M.Empty d) (hg : M.Graph d a e r) :
    ∃ q, M.GraphName d a e r q := by
  obtain ⟨b, hb, hab⟩ := hg.2.1
  obtain ⟨l, hl, hbl⟩ := T.cofinal_limits b hb
  obtain ⟨t, u, h, k, hw⟩ := T.canonical_window hl
  obtain ⟨j, hj⟩ := T.marker_above hd
  have hk := (T.window_valid hw).2.2
  obtain ⟨k', hkk'⟩ := T.marker_above hk.1
  have nonempty_bound : ∃ n, M.Below k n ∧ M.Below d n := by
    rcases T.below_trichotomy hk.1 hj.1.2.1 with hkj | e | hjk
    · exact ⟨j, hkj, hj⟩
    · exact ⟨k', hkk', T.below_trans (e.symm ▸ hj) hkk'⟩
    · exact ⟨k', hkk', T.below_trans (T.below_trans hj hjk) hkk'⟩
  obtain ⟨n, hkn, hdn⟩ := nonempty_bound
  have hal : M.Bounded a l := fun q hq => T.atom_below_mono (hab q hq) hbl
  have hen := T.relation_bounded hw hkn hd hdn hal hal hg.2.2.1
  obtain ⟨ac, hac, _⟩ := T.aggregate_name_exists hb hab
  obtain ⟨ec, hec, _⟩ := T.aggregate_name_exists hkn.1.2.1 hen
  obtain ⟨l, t, u, h, k, x, _, _, _, hac'⟩ := (show M.AggregateName a ac from hac)
  obtain ⟨l', t', u', h', k', y, _, _, _, hec'⟩ := (show M.AggregateName e ec from hec)
  obtain ⟨p, hp, _⟩ := T.pair_name_exists (T.labelAtomic hac') (T.labelAtomic hec')
  obtain ⟨q, hq, _⟩ := T.pair_name_exists (T.pair_name_atom hp) hg.1.1
  exact ⟨q, hg, ac, ec, p, hac, hec, hp, hq⟩

theorem graph_name_injective {d a e r a' e' r' q : D}
    (h : M.GraphName d a e r q) (h' : M.GraphName d a' e' r' q) :
    a = a' ∧ e = e' ∧ r = r' := by
  obtain ⟨_, ac, ec, p, ha, he, hp, hq⟩ := h
  obtain ⟨_, ac', ec', p', ha', he', hp', hq'⟩ := h'
  obtain ⟨ep, er⟩ := T.pair_name_injective hq hq'
  subst p'
  obtain ⟨ea, ee⟩ := T.pair_name_injective hp hp'
  subst ac'
  subst ec'
  exact ⟨T.aggregate_name_injective ha ha', T.aggregate_name_injective he he', er⟩

end Core
end Mereology
