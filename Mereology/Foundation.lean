import Mereology.Definability

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace Core
variable (T : Core M)
include T

theorem atomicPart_self {a : D} (ha : M.Atom a) : M.AtomicPart a a :=
  ⟨ha, T.partRefl a⟩

theorem part_iff_atomicParts {x y : D} :
    M.part x y ↔ ∀ a, M.AtomicPart a x → M.AtomicPart a y := by
  constructor
  · intro h a ha
    exact ⟨ha.1, T.partTrans ha.2 h⟩
  · intro h
    classical
    apply Classical.byContradiction
    intro hn
    obtain ⟨z, hzx, hz⟩ := T.supplementation hn
    obtain ⟨a, ha⟩ := T.atomicity z
    exact hz ⟨a, ha.2, (h a ⟨ha.1, T.partTrans ha.2 hzx⟩).2⟩

theorem extensionality {x y : D} (h : ∀ a, M.AtomicPart a x ↔ M.AtomicPart a y) :
    x = y :=
  T.partAntisymm (T.part_iff_atomicParts.mpr fun a ha => (h a).mp ha)
    (T.part_iff_atomicParts.mpr fun a ha => (h a).mpr ha)

theorem same_empty {x e f : D} (he : M.HasType x e) (hf : M.HasType x f) : e = f := by
  obtain ⟨a, ha⟩ := he.1
  obtain ⟨g, _, hg⟩ := T.uniqueEmpty ha
  exact (hg e he.2).trans (hg f hf.2).symm

theorem type_exists {x : D} (hx : M.Labeled x) : ∃! e, M.HasType x e := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨e, he, he'⟩ := T.uniqueEmpty ha
  exact ⟨e, ⟨⟨a, ha⟩, he⟩, fun f hf => he' f hf.2⟩

theorem labeled_extensionality {x y e : D}
    (hx : M.HasType x e) (hy : M.HasType y e)
    (h : ∀ w, M.Member w x ↔ M.Member w y) : x = y := by
  apply T.extensionality
  intro a
  have move (z z' : D) (hz : M.HasType z e) (hz' : M.HasType z' e)
      (hm : ∀ w, M.Member w z → M.Member w z') (ha : M.AtomicPart a z) :
      M.AtomicPart a z' := by
    by_cases hl : ∃ w, M.labels a w
    · obtain ⟨w, hw⟩ := hl
      obtain ⟨b, hb, hp⟩ := hm w ⟨a, hw, ha.2⟩
      have hab := (T.labelBijective hw hb).mpr rfl
      exact ⟨ha.1, hab ▸ hp⟩
    · have htype : M.HasType z a := ⟨hz.1, ⟨ha.1, hl⟩, ha.2⟩
      exact ⟨ha.1, (T.same_empty htype hz).symm ▸ hz'.2.2⟩
  exact ⟨move x y hx hy (fun w => (h w).mp), move y x hy hx (fun w => (h w).mpr)⟩

omit T in
theorem step_reach {a b : D} (h : M.Step a b) : M.Reach a b := by
  obtain ⟨x, y, hx, hy, hm⟩ := h
  exact ⟨hx.2.1, hy.2.1, fun z hz hb => hz.2 b a hb ⟨x, y, hx, hy, hm⟩⟩

theorem step_below {a b : D} (h : M.Step a b) : M.Below a b := by
  refine ⟨step_reach h, ?_⟩
  intro e
  subst b
  exact T.irreflexiveDescent a h

omit T in
theorem reach_refl {a : D} (ha : M.Empty a) : M.Reach a a :=
  ⟨ha, ha, fun _ _ h => h⟩

omit T in
theorem reach_trans {a b c : D} (hab : M.Reach a b) (hbc : M.Reach b c) : M.Reach a c :=
  ⟨hab.1, hbc.2.1, fun z hz hc => hab.2.2 z hz (hbc.2.2 z hz hc)⟩

theorem least_of_definable (p : D → Prop) (hp : Definable₁ M p)
    (he : ∃ a, p a) (hempty : ∀ a, p a → M.Empty a) :
    ∃! r, p r ∧ ∀ a, p a → a ≠ r → M.Below r a := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨z, hz⟩ := T.atomicComprehension p hp ⟨a, (hempty a ha).1, ha⟩
  have hz' (b : D) : M.AtomicPart b z ↔ p b :=
    ⟨fun hb => ((hz b).mp hb).2, fun hb => (hz b).mpr ⟨(hempty b hb).1, hb⟩⟩
  obtain ⟨r, hr, huniq⟩ := T.leastEmptyPart z (fun b hb => hempty b ((hz' b).mp hb))
  refine ⟨r, ⟨(hz' r).mp hr.1, fun b hb => hr.2 b ((hz' b).mpr hb)⟩, ?_⟩
  intro b hb
  exact huniq b ⟨(hz' b).mpr hb.1, fun c hc => hb.2 c ((hz' c).mp hc)⟩

theorem below_trichotomy {a b : D} (ha : M.Empty a) (hb : M.Empty b) :
    M.Below a b ∨ a = b ∨ M.Below b a := by
  classical
  have hd : Definable₁ M (fun x => x = a ∨ x = b) := by first_order
  obtain ⟨r, hr, _⟩ := T.least_of_definable
    (fun x => x = a ∨ x = b) hd (Exists.intro a (Or.inl rfl)) (by
      intro x hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
  by_cases e : a = b
  · exact Or.inr (Or.inl e)
  rcases hr.1 with rfl | rfl
  · exact Or.inl (hr.2 b (Or.inr rfl) (Ne.symm e))
  · exact Or.inr (Or.inr (hr.2 a (Or.inl rfl) e))

theorem below_asymm {a b : D} (hab : M.Below a b) : ¬ M.Below b a := by
  intro hba
  have hd : Definable₁ M (fun x => x = a ∨ x = b) := by first_order
  obtain ⟨r, _, hu⟩ := T.least_of_definable
    (fun x => x = a ∨ x = b) hd (Exists.intro a (Or.inl rfl)) (by
      intro x hx
      rcases hx with rfl | rfl
      · exact hab.1.1
      · exact hab.1.2.1)
  have aLeast : a = r := by
    apply hu
    refine ⟨Or.inl rfl, ?_⟩
    intro x hx hn
    rcases hx with rfl | rfl
    · exact (hn rfl).elim
    · exact hab
  have bLeast : b = r := by
    apply hu
    refine ⟨Or.inr rfl, ?_⟩
    intro x hx hn
    rcases hx with rfl | rfl
    · exact hba
    · exact (hn rfl).elim
  exact hab.2 (aLeast.trans bLeast.symm)

theorem below_trans {a b c : D} (hab : M.Below a b) (hbc : M.Below b c) : M.Below a c := by
  refine ⟨reach_trans hab.1 hbc.1, ?_⟩
  intro e
  subst c
  exact T.below_asymm hab hbc

theorem member_descends {x y a b : D} (hx : M.HasType x a)
    (hy : M.HasType y b) (h : M.Member x y) : M.Below a b :=
  T.step_below ⟨x, y, hx, hy, h⟩

theorem marker_above {e : D} (he : M.Empty e) : ∃ f, M.Below e f := by
  obtain ⟨x, hx⟩ := T.restriction e he
  have hd : Definable₁ M (fun y => y = x) := by first_order
  obtain ⟨s, hs, hs'⟩ := T.successorComprehension (fun y => y = x) hd
    (Exists.intro e ⟨he, fun y h => h.symm ▸ hx⟩)
  obtain ⟨f, hf, _⟩ := T.type_exists hs
  exact ⟨f, T.member_descends hx hf ((hs' x).mpr rfl)⟩

end Core
end Mereology
