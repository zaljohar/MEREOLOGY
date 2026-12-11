import Mereology.CofinalLimits

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def AtomGrade (a g : D) : Prop :=
  (M.Empty a ∧ a = g) ∨ ∃ x, M.labels a x ∧ M.HasType x g

def AtomBelow (a l : D) : Prop := ∃ g, M.AtomGrade a g ∧ M.Below g l

def LabeledBetween (l h x : D) : Prop :=
  ∃ e, M.HasType x e ∧ M.Below l e ∧ M.Below e h

def Payload (a x : D) : Prop :=
  (M.Empty a ∧ M.HasType x a) ∨ M.labels a x

def AtomProfile (r t u h a x : D) : Prop :=
  M.Payload a x ∨ (M.Empty a ∧ M.HasType x t) ∨
    (r = t ∧ M.HasType x u) ∨ M.LabeledBetween u h x

def AtomCode (h t u r a x : D) : Prop :=
  M.HasType x h ∧ M.Extension (M.AtomProfile r t u h a) x

def AtomCodingWindow (l t u h : D) : Prop :=
  M.Below l t ∧ M.Below t u ∧ M.Below u h ∧ M.Limit h

def Bounded (z l : D) : Prop := ∀ a, M.AtomicPart a z → M.AtomBelow a l

def AggregateProfile (h t u k z x : D) : Prop :=
  (∃ a, M.AtomicPart a z ∧ M.AtomCode h t u t a x) ∨ M.LabeledBetween h k x

def AggregateCode (h t u k z x : D) : Prop :=
  M.HasType x k ∧ M.Extension (M.AggregateProfile h t u k z) x

def PairProfile (h t u k a b x : D) : Prop :=
  M.AtomCode h t u t a x ∨ M.AtomCode h t u u b x ∨ M.LabeledBetween h k x

def PairCode (h t u k a b x : D) : Prop :=
  M.HasType x k ∧ M.Extension (M.PairProfile h t u k a b) x

end LanguageStructure

namespace Core
variable (T : Core M)
include T

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem atom_grade {a : D} (ha : M.Atom a) : ∃! g, M.AtomGrade a g := by
  by_cases h : M.Empty a
  · refine ⟨a, Or.inl ⟨h, rfl⟩, ?_⟩
    intro g hg
    rcases hg with ⟨_, hg⟩ | ⟨x, hx, _⟩
    · exact hg.symm
    · exact (h.2 ⟨x, hx⟩).elim
  · have hl : ∃ x, M.labels a x := Classical.byContradiction fun hl => h ⟨ha, hl⟩
    obtain ⟨x, hax⟩ := hl
    obtain ⟨e, he, heu⟩ := T.type_exists ⟨a, hax⟩
    refine ⟨e, Or.inr ⟨x, hax, he⟩, ?_⟩
    intro g hg
    rcases hg with ⟨ha, _⟩ | ⟨y, hay, hg⟩
    · exact (h ha).elim
    · exact heu g (((T.labelBijective hay hax).mp rfl) ▸ hg)

private theorem payload_below {a l x : D} (ha : M.AtomBelow a l) (hx : M.Payload a x) :
    ∃ g, M.HasType x g ∧ M.Below g l := by
  obtain ⟨g, hg, hgl⟩ := ha
  rcases hx with ⟨he, hx⟩ | hax
  · have heq := (T.atom_grade he.1).choose_spec.2
    exact ⟨a, hx, ((heq g hg).trans (heq a (Or.inl ⟨he, rfl⟩)).symm) ▸ hgl⟩
  · obtain ⟨e, he, _⟩ := T.type_exists ⟨a, hax⟩
    have heq := (T.atom_grade (T.labelAtomic hax)).choose_spec.2
    exact ⟨e, he, ((heq g hg).trans (heq e (Or.inr ⟨x, hax, he⟩)).symm) ▸ hgl⟩

private theorem padding_cofinal {l h : D} (hh : M.Limit h) (hl : M.Below l h)
    {a : D} (ha : M.Below a h) :
    ∃ x b, M.LabeledBetween l h x ∧ M.HasType x b ∧ M.Below a b := by
  obtain ⟨x, hax, hxh⟩ := hh.2.2 a ha
  obtain ⟨y, hly, hyh⟩ := hh.2.2 l hl
  rcases T.below_trichotomy hxh.1.1 hyh.1.1 with hxy | e | hyx
  · obtain ⟨b, hb⟩ := T.restriction y hyh.1.1
    exact ⟨b, y, ⟨y, hb, hly, hyh⟩, hb, T.below_trans hax hxy⟩
  · obtain ⟨b, hb⟩ := T.restriction y hyh.1.1
    exact ⟨b, y, ⟨y, hb, hly, hyh⟩, hb, e ▸ hax⟩
  · obtain ⟨b, hb⟩ := T.restriction x hxh.1.1
    exact ⟨b, x, ⟨x, hb, T.below_trans hly hyx, hxh⟩, hb, hax⟩

private theorem padded_comprehension {l h : D} (hh : M.Limit h) (hl : M.Below l h)
    (p : D → Prop) (hd : Definable₁ M p)
    (hgrades : ∀ x, p x → ∃ e, M.HasType x e ∧ M.Below e h)
    (hpad : ∀ x, M.LabeledBetween l h x → p x) :
    ∃! x, M.HasType x h ∧ M.Extension p x := by
  obtain ⟨x, _, hx, _, _⟩ := T.padding_cofinal hh hl hl
  obtain ⟨y, hy, hyp⟩ := T.limitComprehension p h hd hh.1
    (Exists.intro x (hpad x hx)) hgrades (by
      intro a ha
      obtain ⟨x, b, hp, hx, hab⟩ := T.padding_cofinal hh hl ha
      exact ⟨x, b, hpad x hp, hx, hab⟩)
  exact ⟨y, ⟨hy, hyp⟩, fun z hz => T.labeled_extensionality hz.1 hy
    (fun q => (hz.2 q).trans (hyp q).symm)⟩

theorem coding_window_exists {l : D} (hl : M.Empty l) :
    ∃ t u h k, M.AtomCodingWindow l t u h ∧ M.Below h k ∧ M.Limit k := by
  obtain ⟨h, hh, hlh⟩ := T.cofinal_limits l hl
  obtain ⟨t, hlt⟩ := T.next_exists hl
  have hth := T.next_below_limit hh hlh hlt
  obtain ⟨u, htu⟩ := T.next_exists hlt.1.1.2.1
  have huh := T.next_below_limit hh hth htu
  obtain ⟨k, hk, hhk⟩ := T.cofinal_limits h hh.1
  exact ⟨t, u, h, k, ⟨hlt.1, htu.1, huh, hh⟩, hhk, hk⟩

theorem atom_code_exists {l t u h r a : D} (hw : M.AtomCodingWindow l t u h)
    (ha : M.AtomBelow a l) : ∃! x, M.AtomCode h t u r a x := by
  have hd : Definable₁ M (M.AtomProfile r t u h a) := by first_order
  exact T.padded_comprehension hw.2.2.2 hw.2.2.1 _ hd (by
    intro x hx
    rcases hx with hx | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨e, hx, _, heh⟩
    · obtain ⟨e, he, hel⟩ := T.payload_below ha hx
      exact ⟨e, he, T.below_trans hel (T.below_trans hw.1
        (T.below_trans hw.2.1 hw.2.2.1))⟩
    · exact ⟨t, hx, T.below_trans hw.2.1 hw.2.2.1⟩
    · exact ⟨u, hx, hw.2.2.1⟩
    · exact ⟨e, hx, heh⟩) (fun _ hp => Or.inr (Or.inr (Or.inr hp)))

private theorem atom_profile_low {l t u h r a x e : D} (hw : M.AtomCodingWindow l t u h)
    (hx : M.HasType x e) (he : M.Below e l) :
    M.AtomProfile r t u h a x ↔ M.Payload a x := by
  constructor
  · intro hp
    rcases hp with hp | ⟨_, ht⟩ | ⟨_, hu⟩ | ⟨g, hg, hug, _⟩
    · exact hp
    · exact ((T.below_trans he hw.1).2 (T.same_empty hx ht)).elim
    · exact ((T.below_trans he (T.below_trans hw.1 hw.2.1)).2 (T.same_empty hx hu)).elim
    · exact T.below_asymm hug ((T.same_empty hx hg) ▸
        T.below_trans he (T.below_trans hw.1 hw.2.1)) |>.elim
  · exact Or.inl

private theorem atom_profile_kind {l t u h r a x : D}
    (hw : M.AtomCodingWindow l t u h) (ha : M.AtomBelow a l) (hx : M.HasType x t) :
    M.AtomProfile r t u h a x ↔ M.Empty a := by
  constructor
  · intro hp
    rcases hp with hp | ⟨he, _⟩ | ⟨_, hu⟩ | ⟨g, hg, hug, _⟩
    · obtain ⟨e, he, hel⟩ := T.payload_below ha hp
      exact (T.below_asymm hw.1 ((T.same_empty he hx) ▸ hel)).elim
    · exact he
    · exact (hw.2.1.2 (T.same_empty hx hu)).elim
    · exact (T.below_asymm hug ((T.same_empty hx hg) ▸ hw.2.1)).elim
  · exact fun he => Or.inr (Or.inl ⟨he, hx⟩)

private theorem atom_profile_side {l t u h r a x : D}
    (hw : M.AtomCodingWindow l t u h) (ha : M.AtomBelow a l) (hx : M.HasType x u) :
    M.AtomProfile r t u h a x ↔ r = t := by
  constructor
  · intro hp
    rcases hp with hp | ⟨_, ht⟩ | ⟨he, _⟩ | ⟨g, hg, hug, _⟩
    · obtain ⟨e, he, hel⟩ := T.payload_below ha hp
      exact (T.below_asymm (T.below_trans hw.1 hw.2.1) ((T.same_empty he hx) ▸ hel)).elim
    · exact (hw.2.1.2 (T.same_empty ht hx)).elim
    · exact he
    · exact (hug.2 (T.same_empty hx hg)).elim
  · exact fun he => Or.inr (Or.inr (Or.inl ⟨he, hx⟩))

theorem atom_code_injective {l t u h r s a b x : D}
    (hw : M.AtomCodingWindow l t u h) (ha : M.AtomBelow a l) (hb : M.AtomBelow b l)
    (hx : M.AtomCode h t u r a x) (hy : M.AtomCode h t u s b x) :
    a = b ∧ (r = t ↔ s = t) := by
  have he (z : D) : M.AtomProfile r t u h a z ↔ M.AtomProfile s t u h b z :=
    (hx.2 z).symm.trans (hy.2 z)
  obtain ⟨v, hv⟩ := T.restriction t hw.2.1.1.1
  obtain ⟨w, hw'⟩ := T.restriction u hw.2.1.1.2.1
  have hkind := (T.atom_profile_kind hw ha hv).symm.trans
    ((he v).trans (T.atom_profile_kind hw hb hv))
  have hside := (T.atom_profile_side hw ha hw').symm.trans
    ((he w).trans (T.atom_profile_side hw hb hw'))
  have hp (z : D) (h : M.Payload a z) : M.Payload b z := by
    obtain ⟨e, hx, hel⟩ := T.payload_below ha h
    exact (T.atom_profile_low hw hx hel).mp ((he z).mp ((T.atom_profile_low hw hx hel).mpr h))
  refine ⟨?_, hside⟩
  by_cases h : M.Empty a
  · obtain ⟨y, hy⟩ := T.restriction a h
    rcases hp y (Or.inl ⟨h, hy⟩) with ⟨_, hyb⟩ | hl
    · exact T.same_empty hy hyb
    · exact ((hkind.mp h).2 ⟨y, hl⟩).elim
  · obtain ⟨g, hga, _⟩ := ha
    rcases hga with ⟨ha, _⟩ | ⟨y, hay, _⟩
    · exact (h ha).elim
    · rcases hp y (Or.inr hay) with ⟨hb, _⟩ | hby
      · exact (h (hkind.mpr hb)).elim
      · exact (T.labelBijective hay hby).mpr rfl

theorem aggregate_code_exists {l t u h k z : D}
    (_hw : M.AtomCodingWindow l t u h) (hk : M.Limit k) (hhk : M.Below h k) :
    ∃! x, M.AggregateCode h t u k z x := by
  have hd : Definable₁ M (M.AggregateProfile h t u k z) := by first_order
  exact T.padded_comprehension hk hhk _ hd (by
    intro x hx
    rcases hx with ⟨a, ha, hc⟩ | ⟨e, he, _, hek⟩
    · exact ⟨h, hc.1, hhk⟩
    · exact ⟨e, he, hek⟩) (fun _ hp => Or.inr hp)

theorem aggregate_code_injective {l t u h k z z' x : D}
    (hw : M.AtomCodingWindow l t u h) (hz : M.Bounded z l) (hz' : M.Bounded z' l)
    (hx : M.AggregateCode h t u k z x) (hx' : M.AggregateCode h t u k z' x) : z = z' := by
  have move (p q : D) (hp : M.Bounded p l) (hq : M.Bounded q l)
      (hxp : M.AggregateCode h t u k p x) (hxq : M.AggregateCode h t u k q x) :
      ∀ a, M.AtomicPart a p → M.AtomicPart a q := by
    intro a ha
    obtain ⟨y, hy, _⟩ := T.atom_code_exists (r := t) hw (hp a ha)
    have hm := (hxp.2 y).mpr (Or.inl ⟨a, ha, hy⟩)
    rcases (hxq.2 y).mp hm with ⟨b, hb, hbCode⟩ | ⟨e, he, hhe, _⟩
    · exact (T.atom_code_injective hw (hp a ha) (hq b hb) hy hbCode).1.symm ▸ hb
    · exact (hhe.2 (T.same_empty hy.1 he)).elim
  exact T.extensionality fun a => ⟨move z z' hz hz' hx hx' a, move z' z hz' hz hx' hx a⟩

theorem pair_code_exists {l t u h k a b : D}
    (_hw : M.AtomCodingWindow l t u h) (hk : M.Limit k) (hhk : M.Below h k) :
    ∃! x, M.PairCode h t u k a b x := by
  have hd : Definable₁ M (M.PairProfile h t u k a b) := by first_order
  exact T.padded_comprehension hk hhk _ hd (by
    intro x hx
    rcases hx with hx | hx | ⟨e, he, _, hek⟩
    · exact ⟨h, hx.1, hhk⟩
    · exact ⟨h, hx.1, hhk⟩
    · exact ⟨e, he, hek⟩) (fun _ hp => Or.inr (Or.inr hp))

theorem pair_code_injective {l t u h k a a' b b' x : D}
    (hw : M.AtomCodingWindow l t u h)
    (ha : M.AtomBelow a l) (ha' : M.AtomBelow a' l)
    (hb : M.AtomBelow b l) (hb' : M.AtomBelow b' l)
    (hx : M.PairCode h t u k a b x) (hx' : M.PairCode h t u k a' b' x) :
    a = a' ∧ b = b' := by
  constructor
  · obtain ⟨y, hy, _⟩ := T.atom_code_exists (r := t) hw ha
    have hm := (hx.2 y).mpr (Or.inl hy)
    rcases (hx'.2 y).mp hm with h' | h' | ⟨e, he, hhe, _⟩
    · exact (T.atom_code_injective hw ha ha' hy h').1
    · exact ((Ne.symm hw.2.1.2) ((T.atom_code_injective hw ha hb' hy h').2.mp rfl)).elim
    · exact (hhe.2 (T.same_empty hy.1 he)).elim
  · obtain ⟨y, hy, _⟩ := T.atom_code_exists (r := u) hw hb
    have hm := (hx.2 y).mpr (Or.inr (Or.inl hy))
    rcases (hx'.2 y).mp hm with h' | h' | ⟨e, he, hhe, _⟩
    · exact ((Ne.symm hw.2.1.2) ((T.atom_code_injective hw hb ha' hy h').2.mpr rfl)).elim
    · exact (T.atom_code_injective hw hb hb' hy h').1
    · exact (hhe.2 (T.same_empty hy.1 he)).elim

end Core
end Mereology
