import Mereology.Packing

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def NextLimit (a b : D) : Prop :=
  M.Limit a ∧ M.Limit b ∧ M.Below a b ∧
    ∀ c, M.Limit c → M.Below a c → c ≠ b → M.Below b c

def CodingWindow (l t u h k : D) : Prop :=
  M.Next l t ∧ M.Next t u ∧ M.NextLimit l h ∧ M.NextLimit h k

def LeastAggregateBound (z l : D) : Prop :=
  M.Limit l ∧ M.Bounded z l ∧
    ∀ b, M.Limit b → M.Bounded z b → b ≠ l → M.Below l b

def LeastPairBound (a b l : D) : Prop :=
  M.Limit l ∧ M.AtomBelow a l ∧ M.AtomBelow b l ∧
    ∀ c, M.Limit c → M.AtomBelow a c → M.AtomBelow b c → c ≠ l → M.Below l c

def AggregateName (z q : D) : Prop :=
  ∃ l t u h k x, M.LeastAggregateBound z l ∧ M.CodingWindow l t u h k ∧
    M.AggregateCode h t u k z x ∧ M.labels q x

def PairName (a b q : D) : Prop :=
  ∃ l t u h k x, M.LeastPairBound a b l ∧ M.CodingWindow l t u h k ∧
    M.PairCode h t u k a b x ∧ M.labels q x

end LanguageStructure

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096

theorem next_limit {a : D} (ha : M.Limit a) : ∃ b, M.NextLimit a b := by
  have hd : Definable₁ M (fun b => M.Limit b ∧ M.Below a b) := by first_order
  obtain ⟨b, hb, _⟩ := T.least_of_definable _ hd (T.cofinal_limits a ha.1)
    (fun _ h => h.1.1)
  exact ⟨b, ha, hb.1.1, hb.1.2, fun c hc hac => hb.2 c ⟨hc, hac⟩⟩

private theorem next_limit_unique {a b c : D} (hb : M.NextLimit a b) (hc : M.NextLimit a c) :
    b = c := by
  apply Classical.byContradiction
  intro h
  exact T.below_asymm (hb.2.2.2 c hc.2.1 hc.2.2.1 (Ne.symm h))
    (hc.2.2.2 b hb.2.1 hb.2.2.1 h)

private theorem prev_limit_unique {a b c : D} (ha : M.NextLimit a c) (hb : M.NextLimit b c) :
    a = b := by
  rcases T.below_trichotomy ha.1.1 hb.1.1 with h | e | h
  · exact (T.below_asymm hb.2.2.1 (ha.2.2.2 b hb.1 h hb.2.2.1.2)).elim
  · exact e
  · exact (T.below_asymm ha.2.2.1 (hb.2.2.2 a ha.1 h ha.2.2.1.2)).elim

theorem canonical_window {l : D} (hl : M.Limit l) : ∃ t u h k, M.CodingWindow l t u h k := by
  obtain ⟨t, ht⟩ := T.next_exists hl.1
  obtain ⟨u, hu⟩ := T.next_exists ht.1.1.2.1
  obtain ⟨h, hh⟩ := T.next_limit hl
  obtain ⟨k, hk⟩ := T.next_limit hh.2.1
  exact ⟨t, u, h, k, ht, hu, hh, hk⟩

theorem window_valid {l t u h k : D} (hw : M.CodingWindow l t u h k) :
    M.AtomCodingWindow l t u h ∧ M.Below h k ∧ M.Limit k := by
  have hlh := hw.2.2.1.2.2.1
  have hh := hw.2.2.1.2.1
  have hth := T.next_below_limit hh hlh hw.1
  have huh := T.next_below_limit hh hth hw.2.1
  exact ⟨⟨hw.1.1, hw.2.1.1, huh, hh⟩, hw.2.2.2.2.2.1, hw.2.2.2.2.1⟩

private theorem window_from_left {l t u h k t' u' h' k' : D}
    (hw : M.CodingWindow l t u h k) (hw' : M.CodingWindow l t' u' h' k') :
    t = t' ∧ u = u' ∧ h = h' ∧ k = k' := by
  have et := T.next_unique hw.1 hw'.1
  have eu := T.next_unique hw.2.1 (et.symm ▸ hw'.2.1)
  have eh := T.next_limit_unique hw.2.2.1 hw'.2.2.1
  exact ⟨et, eu, eh, T.next_limit_unique hw.2.2.2 (eh.symm ▸ hw'.2.2.2)⟩

private theorem window_from_right {l t u h k l' t' u' h' : D}
    (hw : M.CodingWindow l t u h k) (hw' : M.CodingWindow l' t' u' h' k) :
    l = l' ∧ t = t' ∧ u = u' ∧ h = h' := by
  have eh := T.prev_limit_unique hw.2.2.2 hw'.2.2.2
  have el := T.prev_limit_unique hw.2.2.1 (eh.symm ▸ hw'.2.2.1)
  obtain ⟨et, eu, _, _⟩ := T.window_from_left hw (el.symm ▸ hw')
  exact ⟨el, et, eu, eh⟩

theorem atom_below_mono {a l h : D} (ha : M.AtomBelow a l) (hlh : M.Below l h) :
    M.AtomBelow a h :=
  ⟨ha.choose, ha.choose_spec.1, T.below_trans ha.choose_spec.2 hlh⟩

theorem least_aggregate_bound {z b : D} (hb : M.Empty b) (hz : M.Bounded z b) :
    ∃! l, M.LeastAggregateBound z l := by
  have hd : Definable₁ M (fun l => M.Limit l ∧ M.Bounded z l) := by first_order
  obtain ⟨a, ha, hba⟩ := T.cofinal_limits b hb
  obtain ⟨l, hl, hlu⟩ := T.least_of_definable _ hd (Exists.intro a ⟨ha, fun q hq =>
    T.atom_below_mono (hz q hq) hba⟩) (fun _ h => h.1.1)
  exact ⟨l, ⟨hl.1.1, hl.1.2, fun q hq hg => hl.2 q ⟨hq, hg⟩⟩, fun i hi =>
    hlu i ⟨⟨hi.1, hi.2.1⟩, fun j hj => hi.2.2 j hj.1 hj.2⟩⟩

theorem least_pair_bound {a b : D} (ha : M.Atom a) (hb : M.Atom b) :
    ∃! l, M.LeastPairBound a b l := by
  obtain ⟨g, hg, _⟩ := T.atom_grade ha
  obtain ⟨h, hh, _⟩ := T.atom_grade hb
  have empty_grade (a g : D) (h : M.AtomGrade a g) : M.Empty g := by
    rcases h with ⟨he, rfl⟩ | ⟨x, _, hx⟩
    · exact he
    · exact hx.2.1
  have hex : ∃ l, M.Limit l ∧ M.AtomBelow a l ∧ M.AtomBelow b l := by
    rcases T.below_trichotomy (empty_grade _ _ hg) (empty_grade _ _ hh) with hgh | e | hhg
    · obtain ⟨l, hl, hhl⟩ := T.cofinal_limits h hgh.1.2.1
      exact ⟨l, hl, ⟨g, hg, T.below_trans hgh hhl⟩, h, hh, hhl⟩
    · obtain ⟨l, hl, hhl⟩ := T.cofinal_limits h (empty_grade _ _ hh)
      exact ⟨l, hl, ⟨g, hg, e.symm ▸ hhl⟩, h, hh, hhl⟩
    · obtain ⟨l, hl, hgl⟩ := T.cofinal_limits g hhg.1.2.1
      exact ⟨l, hl, ⟨g, hg, hgl⟩, h, hh, T.below_trans hhg hgl⟩
  have hd : Definable₁ M (fun l => M.Limit l ∧ M.AtomBelow a l ∧ M.AtomBelow b l) := by
    first_order
  obtain ⟨l, hl, hlu⟩ := T.least_of_definable _ hd hex (fun _ h => h.1.1)
  exact ⟨l, ⟨hl.1.1, hl.1.2.1, hl.1.2.2, fun q hq hg hh => hl.2 q ⟨hq, hg, hh⟩⟩,
    fun i hi => hlu i ⟨⟨hi.1, hi.2.1, hi.2.2.1⟩, fun j hj => hi.2.2.2 j hj.1 hj.2.1 hj.2.2⟩⟩

theorem aggregate_name_exists {z b : D} (hb : M.Empty b) (hz : M.Bounded z b) :
    ∃! q, M.AggregateName z q := by
  obtain ⟨l, hl, hlu⟩ := T.least_aggregate_bound hb hz
  obtain ⟨t, u, h, k, hw⟩ := T.canonical_window hl.1
  obtain ⟨hw', hhk, hk⟩ := T.window_valid hw
  obtain ⟨x, hx, hxu⟩ := T.aggregate_code_exists (z := z) hw' hk hhk
  obtain ⟨q, hq⟩ := hx.1.1
  refine ⟨q, ⟨l, t, u, h, k, x, hl, hw, hx, hq⟩, ?_⟩
  intro q' ⟨l', t', u', h', k', x', hl', hw', hx', hq'⟩
  have el := hlu l' hl'
  obtain ⟨et, eu, eh, ek⟩ := T.window_from_left hw (el ▸ hw')
  subst l'
  subst t'
  subst u'
  subst h'
  subst k'
  exact (T.labelBijective hq' hq).mpr (hxu x' hx')

theorem aggregate_name_injective {z z' q : D}
    (hn : M.AggregateName z q) (hn' : M.AggregateName z' q) : z = z' := by
  obtain ⟨l, t, u, h, k, x, hl, hw, hx, hq⟩ := hn
  obtain ⟨l', t', u', h', k', x', hl', hw', hx', hq'⟩ := hn'
  have ex := (T.labelBijective hq hq').mp rfl
  subst x'
  have ek := T.same_empty hx'.1 hx.1
  subst k'
  obtain ⟨el, et, eu, eh⟩ := T.window_from_right hw hw'
  subst l'
  subst t'
  subst u'
  subst h'
  exact T.aggregate_code_injective (T.window_valid hw).1 hl.2.1 hl'.2.1 hx hx'

theorem pair_name_exists {a b : D} (ha : M.Atom a) (hb : M.Atom b) :
    ∃! q, M.PairName a b q := by
  obtain ⟨l, hl, hlu⟩ := T.least_pair_bound ha hb
  obtain ⟨t, u, h, k, hw⟩ := T.canonical_window hl.1
  obtain ⟨hw', hhk, hk⟩ := T.window_valid hw
  obtain ⟨x, hx, hxu⟩ := T.pair_code_exists (a := a) (b := b) hw' hk hhk
  obtain ⟨q, hq⟩ := hx.1.1
  refine ⟨q, ⟨l, t, u, h, k, x, hl, hw, hx, hq⟩, ?_⟩
  intro q' ⟨l', t', u', h', k', x', hl', hw', hx', hq'⟩
  have el := hlu l' hl'
  obtain ⟨et, eu, eh, ek⟩ := T.window_from_left hw (el ▸ hw')
  subst l'
  subst t'
  subst u'
  subst h'
  subst k'
  exact (T.labelBijective hq' hq).mpr (hxu x' hx')

theorem pair_name_injective {a a' b b' q : D}
    (hn : M.PairName a b q) (hn' : M.PairName a' b' q) : a = a' ∧ b = b' := by
  obtain ⟨l, t, u, h, k, x, hl, hw, hx, hq⟩ := hn
  obtain ⟨l', t', u', h', k', x', hl', hw', hx', hq'⟩ := hn'
  have ex := (T.labelBijective hq hq').mp rfl
  subst x'
  have ek := T.same_empty hx'.1 hx.1
  subst k'
  obtain ⟨el, et, eu, eh⟩ := T.window_from_right hw hw'
  subst l'
  subst t'
  subst u'
  subst h'
  exact T.pair_code_injective (T.window_valid hw).1 hl.2.1 hl'.2.1 hl.2.2.1 hl'.2.2.1 hx hx'

private theorem next_limit_mono {l l' h h' : D}
    (hw : M.NextLimit l h) (hw' : M.NextLimit l' h') (hle : M.Cut l l') :
    M.Cut h h' := by
  rcases hle with rfl | hle
  · exact Or.inl (T.next_limit_unique hw hw')
  by_cases e : h' = h
  · exact Or.inl e.symm
  · exact Or.inr (hw.2.2.2 h' hw'.2.1 (T.below_trans hle hw'.2.2.1) e)

theorem pair_name_below {b t u h k a a' q d : D} (hw : M.CodingWindow b t u h k)
    (ha : M.AtomBelow a b) (ha' : M.AtomBelow a' b)
    (hq : M.PairName a a' q) (hkd : M.Below k d) : M.AtomBelow q d := by
  obtain ⟨l, t', u', h', k', x, hl, hw', hx, hlab⟩ := hq
  have hlb : M.Cut l b := by
    by_cases e : b = l
    · exact Or.inl e.symm
    · exact Or.inr (hl.2.2.2 b hw.2.2.1.1 ha ha' e)
  have kh := T.next_limit_mono hw'.2.2.1 hw.2.2.1 hlb
  have kk := T.next_limit_mono hw'.2.2.2 hw.2.2.2 kh
  refine ⟨k', Or.inr ⟨x, hlab, hx.1⟩, ?_⟩
  rcases kk with e | h
  · exact e.symm ▸ hkd
  · exact T.below_trans h hkd

theorem aggregate_name_below {b t u h k a q d : D} (hw : M.CodingWindow b t u h k)
    (ha : M.Bounded a b) (hq : M.AggregateName a q) (hkd : M.Below k d) : M.AtomBelow q d := by
  obtain ⟨l, t', u', h', k', x, hl, hw', hx, hlab⟩ := hq
  have hlb : M.Cut l b := by
    by_cases e : b = l
    · exact Or.inl e.symm
    · exact Or.inr (hl.2.2 b hw.2.2.1.1 ha e)
  have kh := T.next_limit_mono hw'.2.2.1 hw.2.2.1 hlb
  have kk := T.next_limit_mono hw'.2.2.2 hw.2.2.2 kh
  refine ⟨k', Or.inr ⟨x, hlab, hx.1⟩, ?_⟩
  rcases kk with e | h
  · exact e.symm ▸ hkd
  · exact T.below_trans h hkd

theorem common_limit_bound {a b : D} (ha : M.Empty a) (hb : M.Empty b) :
    ∃ l, M.Limit l ∧ M.Below a l ∧ M.Below b l := by
  rcases T.below_trichotomy ha hb with hab | e | hba
  · obtain ⟨l, hl, hbl⟩ := T.cofinal_limits b hb
    exact ⟨l, hl, T.below_trans hab hbl, hbl⟩
  · obtain ⟨l, hl, hbl⟩ := T.cofinal_limits b hb
    exact ⟨l, hl, e.symm ▸ hbl, hbl⟩
  · obtain ⟨l, hl, hal⟩ := T.cofinal_limits a ha
    exact ⟨l, hl, hal, T.below_trans hba hal⟩

end Core
end Mereology
