import Mereology.Order

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def Singleton (x y : D) : Prop :=
  M.Labeled y ∧ ∀ w, M.Member w y ↔ w = x

def CanonicalSingleton (x y : D) : Prop :=
  M.Singleton x y ∧ ∃ a, M.HasType y a ∧
    ∀ z b, M.Singleton x z → M.HasType z b → b ≠ a → M.Below a b

def HasLabelIn (x z : D) : Prop :=
  ∃ a, M.labels a x ∧ M.part a z

def OrbitClosed (z : D) : Prop :=
  ∀ x y, M.HasLabelIn x z → M.CanonicalSingleton x y → M.HasLabelIn y z

def Orbit (x y : D) : Prop :=
  M.Labeled x ∧ M.Labeled y ∧
    ∀ z, M.OrbitClosed z → M.HasLabelIn x z → M.HasLabelIn y z

def HasOrbitMarker (x a : D) : Prop :=
  ∃ y, M.Orbit x y ∧ M.HasType y a

end LanguageStructure

namespace Core
variable (T : Core M)
include T

theorem canonical_singleton {x : D} (hx : M.Labeled x) : ∃! y, M.CanonicalSingleton x y := by
  obtain ⟨a, ha, _⟩ := T.type_exists hx
  have hd : Definable₁ M (fun w => w = x) := by first_order
  obtain ⟨z, hz, hz'⟩ := T.successorComprehension _ hd
    (Exists.intro a ⟨ha.2.1, fun w h => h.symm ▸ ha⟩)
  obtain ⟨b, hb, _⟩ := T.type_exists hz
  have hf : Definable₁ M (fun a => ∃ y, M.Singleton x y ∧ M.HasType y a) := by first_order
  obtain ⟨c, hc, huniq⟩ := T.least_of_definable _ hf
    (Exists.intro b ⟨z, ⟨hz, hz'⟩, hb⟩) (fun _ ⟨_, _, h⟩ => h.2.1)
  obtain ⟨y, hys, hyc⟩ := hc.1
  refine ⟨y, ⟨hys, c, hyc, fun w d hw hd => hc.2 d ⟨w, hw, hd⟩⟩, ?_⟩
  intro w hw
  obtain ⟨d, hwd, hmin⟩ := hw.2
  have hdc : d = c := huniq d ⟨⟨w, hw.1, hwd⟩,
    fun _ ⟨v, hv, hv'⟩ => hmin v _ hv hv'⟩
  exact T.labeled_extensionality (hdc ▸ hwd) hyc (fun v =>
    (hw.1.2 v).trans (hys.2 v).symm)

omit T in
theorem singleton_injective {x x' y : D} (hx : M.CanonicalSingleton x y)
    (hx' : M.CanonicalSingleton x' y) : x = x' :=
  (hx'.1.2 x).mp ((hx.1.2 x).mpr rfl)

omit T in
theorem orbit_refl {x : D} (hx : M.Labeled x) : M.Orbit x x :=
  ⟨hx, hx, fun _ _ h => h⟩

omit T in
theorem orbit_trans {x y z : D} (h : M.Orbit x y) (h' : M.Orbit y z) : M.Orbit x z :=
  ⟨h.1, h'.2.1, fun w hw hx => h'.2.2 w hw (h.2.2 w hw hx)⟩

omit T in
theorem orbit_step {x y z : D} (h : M.Orbit x y) (hs : M.CanonicalSingleton y z) :
    M.Orbit x z :=
  ⟨h.1, hs.1.1, fun w hw hx => hw y z (h.2.2 w hw hx) hs⟩

theorem orbit_induction {x : D} (hx : M.Labeled x) (p : D → Prop)
    (hd : Definable₁ M (fun a => ∃ y, M.labels a y ∧ p y))
    (hbase : p x)
    (hstep : ∀ y z, M.Labeled y → p y → M.CanonicalSingleton y z → p z) :
    ∀ y, M.Orbit x y → p y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨w, hw⟩ := T.atomicComprehension _ hd
    (Exists.intro a ⟨T.labelAtomic ha, x, ha, hbase⟩)
  have parts (y : D) (hy : M.Labeled y) : M.HasLabelIn y w ↔ p y := by
    constructor
    · rintro ⟨b, hb, hbp⟩
      obtain ⟨v, hv, hpv⟩ := ((hw b).mp ⟨T.labelAtomic hb, hbp⟩).2
      exact ((T.labelBijective hv hb).mp rfl) ▸ hpv
    · intro hpy
      obtain ⟨b, hb⟩ := hy
      exact ⟨b, hb, ((hw b).mpr ⟨T.labelAtomic hb, y, hb, hpy⟩).2⟩
  have closed : M.OrbitClosed w := by
    intro y z hy hz
    have hly : M.Labeled y := ⟨hy.choose, hy.choose_spec.1⟩
    exact (parts z hz.1.1).mpr (hstep y z hly ((parts y hly).mp hy) hz)
  intro y hy
  exact (parts y hy.2.1).mp (hy.2.2 w closed ((parts x ⟨a, ha⟩).mpr hbase))

theorem orbit_cases {x y : D} (h : M.Orbit x y) :
    y = x ∨ ∃ v, M.Orbit x v ∧ M.CanonicalSingleton v y := by
  have hd : Definable₁ M (fun a => ∃ y, M.labels a y ∧
    (y = x ∨ ∃ v, M.Orbit x v ∧ M.CanonicalSingleton v y)) := by first_order
  apply T.orbit_induction h.1 _ hd (Or.inl rfl) _ y h
  intro y z hy h' hs
  right
  refine ⟨y, ?_, hs⟩
  rcases h' with rfl | ⟨v, hv, hv'⟩
  · exact orbit_refl hy
  · exact orbit_step hv hv'

theorem orbit_after_first {x s y : D} (hx : M.Labeled x)
    (hs : M.CanonicalSingleton x s) (hy : M.Orbit x y) : y = x ∨ M.Orbit s y := by
  have hd : Definable₁ M (fun a => ∃ y, M.labels a y ∧ (y = x ∨ M.Orbit s y)) := by
    first_order
  apply T.orbit_induction hx _ hd (Or.inl rfl) _ y hy
  intro y z _ hy' hz
  right
  rcases hy' with rfl | ho
  · have e := (T.canonical_singleton hx).choose_spec
    have he := (e.2 z hz).trans (e.2 s hs).symm
    exact he.symm ▸ orbit_refl hs.1.1
  · exact orbit_step ho hz

theorem orbit_marker_increases {x y a b : D} (hx : M.HasType x a)
    (hy : M.HasType y b) (h : M.Orbit x y) (hne : y ≠ x) : M.Below a b := by
  have hd : Definable₁ M (fun d => ∃ y, M.labels d y ∧
    (y = x ∨ ∃ c, M.HasType y c ∧ M.Below a c)) := by first_order
  have h' := T.orbit_induction hx.1 _ hd (Or.inl rfl) (by
    intro v w hv ho hs
    have hm : M.Member v w := (hs.1.2 v).mpr rfl
    obtain ⟨e, he, _⟩ := T.type_exists hs.1.1
    right
    refine ⟨e, he, ?_⟩
    rcases ho with rfl | ⟨c, hc, hac⟩
    · exact T.member_descends hx he hm
    · exact T.below_trans hac (T.member_descends hc he hm)) y h
  rcases h' with e | ⟨c, hc, hac⟩
  · exact (hne e).elim
  · exact (T.same_empty hc hy) ▸ hac

theorem orbit_comparable {x y z : D} (hy : M.Orbit x y) (hz : M.Orbit x z) :
    M.Orbit y z ∨ M.Orbit z y := by
  have hd : Definable₁ M (fun a => ∃ z, M.labels a z ∧ (M.Orbit y z ∨ M.Orbit z y)) := by
    first_order
  apply T.orbit_induction hy.1 _ hd (Or.inr hy) _ z hz
  intro v w hv h hs
  rcases h with hv' | hv'
  · exact Or.inl (orbit_step hv' hs)
  · rcases T.orbit_after_first hv hs hv' with rfl | ho
    · exact Or.inl (orbit_step (orbit_refl hv) hs)
    · exact Or.inr ho

theorem orbit_same_marker {x y z a : D} (hy : M.Orbit x y) (hz : M.Orbit x z)
    (hya : M.HasType y a) (hza : M.HasType z a) : y = z := by
  apply Classical.byContradiction
  intro h
  rcases T.orbit_comparable hy hz with ho | ho
  · exact (T.orbit_marker_increases hya hza ho (Ne.symm h)).2 rfl
  · exact (T.orbit_marker_increases hza hya ho h).2 rfl

theorem orbits_disjoint {x x' a : D} (hx : M.HasType x a) (hx' : M.HasType x' a)
    (hne : x ≠ x') : ∀ y, M.Orbit x y → ¬ M.Orbit x' y := by
  intro y hy hy'
  obtain ⟨b, hb, _⟩ := T.type_exists hy.2.1
  have hd : Definable₁ M (fun e => ∃ z, M.HasType z e ∧ M.Orbit x z ∧ M.Orbit x' z) := by
    first_order
  obtain ⟨e, he, _⟩ := T.least_of_definable _ hd
    (Exists.intro b ⟨y, hb, hy, hy'⟩) (fun _ ⟨_, h, _, _⟩ => h.2.1)
  obtain ⟨z, hz, hzx, hzx'⟩ := he.1
  have hzX : z ≠ x := fun eq => hne (eq ▸ T.orbit_same_marker hzx'
    (orbit_refl hx'.1) (eq.symm ▸ hx) hx')
  have hzX' : z ≠ x' := fun eq => hne ((eq ▸ T.orbit_same_marker hzx
    (orbit_refl hx.1) (eq.symm ▸ hx') hx).symm)
  rcases T.orbit_cases hzx with h | ⟨v, hv, hs⟩
  · exact hzX h
  rcases T.orbit_cases hzx' with h | ⟨w, hw, hs'⟩
  · exact hzX' h
  have eq := singleton_injective hs hs'
  subst w
  obtain ⟨c, hc, _⟩ := T.type_exists hv.2.1
  have hce := T.member_descends hc hz ((hs.1.2 v).mpr rfl)
  exact T.below_asymm hce (he.2 c ⟨v, hc, hv, hw⟩ hce.2)

theorem orbit_cofinal_of_last {x l : D} (hx : M.HasType x l) (hl : M.LastLimit l) :
    ∀ a, M.Empty a → ∃ b, M.HasOrbitMarker x b ∧ M.Below a b := by
  intro a ha
  apply Classical.byContradiction
  intro hnone
  have hmore (b : D) (hb : M.HasOrbitMarker x b) :
      ∃ c, M.HasOrbitMarker x c ∧ M.Below b c := by
    obtain ⟨y, hy, hyb⟩ := hb
    obtain ⟨z, hz, _⟩ := T.canonical_singleton hy.2.1
    obtain ⟨c, hc, _⟩ := T.type_exists hz.1.1
    exact ⟨c, ⟨z, orbit_step hy hz, hc⟩, T.member_descends hyb hc ((hz.1.2 y).mpr rfl)⟩
  obtain ⟨b, hb⟩ := T.marker_above ha
  have hbound (c : D) (hc : M.HasOrbitMarker x c) : M.Below c b := by
    obtain ⟨y, hy, hyc⟩ := hc
    rcases T.below_trichotomy hyc.2.1 ha with hca | e | hac
    · exact T.below_trans hca hb
    · exact e.symm ▸ hb
    · exact (hnone ⟨c, ⟨y, hy, hyc⟩, hac⟩).elim
  have hd : Definable₁ M (fun b => M.Empty b ∧
    ∀ c, M.HasOrbitMarker x c → M.Below c b) := by first_order
  have hex : M.HasOrbitMarker x l := ⟨x, orbit_refl hx.1, hx⟩
  obtain ⟨d, hd', hupper, _⟩ := T.supremum_limit _ hd (Exists.intro l hex) hmore
    (Exists.intro b ⟨hb.1.2.1, hbound⟩)
  have hld := hupper l hex
  exact T.below_asymm hld (hl.2 d hd' (Ne.symm hld.2))

end Core
end Mereology
