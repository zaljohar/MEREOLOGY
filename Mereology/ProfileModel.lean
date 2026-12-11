import Mereology.Core

namespace Mereology

universe u v w
variable {I : Type u} {L : Type v} {D : Type w}

/-- The part of a profile system needed for membership descent. Each
earlier grade is reached directly or lies below a witnessed member grade. -/
structure ProfileFrame (I : Type u) (L : Type v) where
  lt : I → I → Prop
  irrefl : ∀ i, ¬ lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ i j, lt i j ∨ i = j ∨ lt j i
  higher : ∀ i, ∃ j, lt i j
  limit : ∃ i, (∃ j, lt j i) ∧ ∀ j, lt j i → ∃ k, lt j k ∧ lt k i
  grade : L → I
  elements : L → L → Prop
  descent : ∀ {a b}, elements a b → lt (grade a) (grade b)
  extensional : ∀ {a b}, grade a = grade b →
    (∀ x, elements x a ↔ elements x b) → a = b
  cover : ∀ i j, lt i j → ∃ a b, grade b = j ∧ elements a b ∧
    (i = grade a ∨ lt i (grade a))

/-- A domain of represented nonempty aggregates over marker and label
tokens. There is no requirement that all predicates be represented. -/
structure ProfileAggregates (R : ProfileFrame I L) (D : Type w) where
  atoms : D → (I ⊕ L) → Prop
  ext : ∀ {x y}, (∀ a, atoms x a ↔ atoms y a) → x = y
  nonempty : ∀ x, ∃ a, atoms x a
  single : I ⊕ L → D
  single_atoms : ∀ a b, atoms (single a) b ↔ b = a
  contents : L → D
  marker_contents : ∀ a i, atoms (contents a) (.inl i) ↔ i = R.grade a
  label_contents : ∀ a b, atoms (contents a) (.inr b) ↔ R.elements b a
  initial : I → D
  initial_markers : ∀ i j, atoms (initial i) (.inl j) ↔ j = i ∨ R.lt j i
  initial_no_labels : ∀ i b, ¬ atoms (initial i) (.inr b)
  leastMarkers : ∀ x, (∃ i, atoms x (.inl i)) →
    ∃ i, atoms x (.inl i) ∧ ∀ j, atoms x (.inl j) → j ≠ i → R.lt i j
  leastMarkersAfter : ∀ x lo, (∃ i, (lo = i ∨ R.lt lo i) ∧ atoms x (.inl i)) →
    ∃ i, (lo = i ∨ R.lt lo i) ∧ atoms x (.inl i) ∧
      ∀ j, (lo = j ∨ R.lt lo j) → atoms x (.inl j) → j ≠ i → R.lt i j

namespace ProfileAggregates

variable {R : ProfileFrame I L} (A : ProfileAggregates R D)

def structureOf : LanguageStructure D where
  part x y := ∀ a, A.atoms x a → A.atoms y a
  labels a x := ∃ b, a = A.single (.inr b) ∧ x = A.contents b

local notation "M" => A.structureOf

def marker (i : I) := A.single (.inl i)

theorem single_injective {a b : I ⊕ L} (h : A.single a = A.single b) : a = b :=
  (A.single_atoms b a).mp (h ▸ (A.single_atoms a a).mpr rfl)

theorem contents_injective {a b : L} (h : A.contents a = A.contents b) : a = b := by
  apply R.extensional
  · exact (A.marker_contents b (R.grade a)).mp (h ▸ (A.marker_contents a _).mpr rfl)
  · intro x
    rw [← A.label_contents a x, ← A.label_contents b x, h]

theorem atom_single (a : I ⊕ L) : (A.structureOf).Atom (A.single a) := by
  intro x hx
  apply A.ext
  intro b
  refine ⟨hx b,?_⟩
  intro hb
  obtain ⟨c,hc⟩ := A.nonempty x
  have e := (A.single_atoms a c).mp (hx c hc)
  exact (e.trans ((A.single_atoms a b).mp hb).symm) ▸ hc

theorem single_part {a : I ⊕ L} {x : D} : (A.structureOf).part (A.single a) x ↔ A.atoms x a :=
  ⟨fun h => h a ((A.single_atoms a a).mpr rfl),
    fun h b hb => ((A.single_atoms a b).mp hb).symm ▸ h⟩

theorem atoms_iff {a : D} : (A.structureOf).Atom a ↔ ∃ t, a = A.single t := by
  constructor
  · intro ha
    obtain ⟨t,ht⟩ := A.nonempty a
    exact ⟨t,(ha (A.single t) (A.single_part.mpr ht)).symm⟩
  · rintro ⟨t,rfl⟩
    exact A.atom_single t

theorem empty_iff {a : D} : (A.structureOf).Empty a ↔ ∃ i, a = A.marker i := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := A.atoms_iff.mp h.1
    cases t with
    | inl i => exact ⟨i,rfl⟩
    | inr b => exact (h.2 ⟨A.contents b,b,rfl,rfl⟩).elim
  · rintro ⟨i,rfl⟩
    refine ⟨A.atom_single _,?_⟩
    rintro ⟨x,b,e,_⟩
    cases A.single_injective e

theorem empty_marker (i : I) : (A.structureOf).Empty (A.marker i) := A.empty_iff.mpr ⟨i,rfl⟩

theorem labeled_contents (b : L) : (A.structureOf).Labeled (A.contents b) :=
  ⟨A.single (.inr b),b,rfl,rfl⟩

theorem typed_iff {x : D} {i : I} :
    (A.structureOf).HasType x (A.marker i) ↔ ∃ b, x = A.contents b ∧ R.grade b = i := by
  constructor
  · intro h
    obtain ⟨a,b,_,rfl⟩ := h.1
    exact ⟨b,rfl,((A.marker_contents b i).mp (A.single_part.mp h.2.2)).symm⟩
  · rintro ⟨b,rfl,e⟩
    exact ⟨A.labeled_contents b,A.empty_marker i,A.single_part.mpr
      ((A.marker_contents b i).mpr e.symm)⟩

theorem member_iff {a b : L} : (A.structureOf).Member (A.contents a) (A.contents b) ↔ R.elements a b := by
  constructor
  · rintro ⟨q,⟨c,rfl,e⟩,hp⟩
    exact (A.contents_injective e).symm ▸ (A.label_contents b c).mp (A.single_part.mp hp)
  · intro h
    exact ⟨A.single (.inr a),⟨a,rfl,rfl⟩,A.single_part.mpr ((A.label_contents b a).mpr h)⟩

private theorem step_lt {i j : I} (h : (A.structureOf).Step (A.marker i) (A.marker j)) : R.lt i j := by
  obtain ⟨x,y,hx,hy,hm⟩ := h
  obtain ⟨a,rfl,ha⟩ := A.typed_iff.mp hx
  obtain ⟨b,rfl,hb⟩ := A.typed_iff.mp hy
  exact ha ▸ (hb ▸ R.descent (A.member_iff.mp hm))

private theorem step_of_members {a b : L} (h : R.elements a b) :
    (A.structureOf).Step (A.marker (R.grade a)) (A.marker (R.grade b)) :=
  ⟨A.contents a,A.contents b,A.typed_iff.mpr ⟨a,rfl,rfl⟩,
    A.typed_iff.mpr ⟨b,rfl,rfl⟩,A.member_iff.mpr h⟩

theorem below_iff {i j : I} : (A.structureOf).Below (A.marker i) (A.marker j) ↔ R.lt i j := by
  constructor
  · intro h
    have hDown : (A.structureOf).Down (A.initial j) := by
      constructor
      · intro a ha
        obtain ⟨t,rfl⟩ := A.atoms_iff.mp ha.1
        cases t with
        | inl i => exact A.empty_marker i
        | inr b => exact (A.initial_no_labels j b (A.single_part.mp ha.2)).elim
      · intro a b ha hs
        obtain ⟨m,rfl⟩ := A.empty_iff.mp hs.choose_spec.choose_spec.2.1.2.1
        obtain ⟨n,rfl⟩ := A.empty_iff.mp hs.choose_spec.choose_spec.1.2.1
        have hnm := A.step_lt hs
        have hj := (A.initial_markers j m).mp (A.single_part.mp ha.2)
        refine ⟨A.atom_single _,A.single_part.mpr ((A.initial_markers j n).mpr (Or.inr ?_))⟩
        exact hj.elim (fun e => e ▸ hnm) (R.trans hnm)
    have hj : (A.structureOf).AtomicPart (A.marker j) (A.initial j) :=
      ⟨A.atom_single _,A.single_part.mpr ((A.initial_markers j j).mpr (Or.inl rfl))⟩
    exact ((A.initial_markers j i).mp (A.single_part.mp (h.1.2.2 _ hDown hj).2)).resolve_left
      (fun e => h.2 (congrArg A.marker e))
  · intro hij
    refine ⟨⟨A.empty_marker i,A.empty_marker j,?_⟩,?_⟩
    · intro z hz hj
      obtain ⟨k,hik,hk,hmin⟩ := A.leastMarkersAfter z i
        ⟨j,Or.inr hij,A.single_part.mp hj.2⟩
      rcases hik with e | hik
      · exact ⟨A.atom_single _,A.single_part.mpr (e.symm ▸ hk)⟩
      · obtain ⟨a,b,hb,hab,hcover⟩ := R.cover i k hik
        have hbefore := hb ▸ R.descent hab
        have hp := hz.2 _ _ ⟨A.atom_single _,A.single_part.mpr hk⟩
          (hb ▸ A.step_of_members hab)
        exact (R.irrefl k (R.trans
          (hmin (R.grade a) hcover (A.single_part.mp hp.2)
            (fun e => R.irrefl k (e ▸ hbefore))) hbefore)).elim
    · intro e
      have he := Sum.inl.inj (A.single_injective e : (Sum.inl i : I ⊕ L) = .inl j)
      exact R.irrefl j (he ▸ hij)

/-- The set/class closure conditions needed after the profile recursion
and the represented domain have been fixed. -/
structure Supplies where
  fusion : ∀ p, Definable₁ M p → (∃ a, p (A.single a)) →
    ∃ z, ∀ a, A.atoms z a ↔ p (A.single a)
  emptyAt : ∀ i, ∃ b, R.grade b = i
  homogeneous : ∀ p i, Definable₁ M p →
    (∀ a, p (A.contents a) → R.grade a = i) →
    ∃ b, ∀ a, R.elements a b ↔ p (A.contents a)
  cofinal : ∀ p i, Definable₁ M p → (∃ a, p (A.contents a)) →
    (∀ a, p (A.contents a) → R.lt (R.grade a) i) →
    (∀ j, R.lt j i → ∃ a, p (A.contents a) ∧ R.lt j (R.grade a)) →
    ∃ b, R.grade b = i ∧ ∀ a, R.elements a b ↔ p (A.contents a)
  bounded : ∀ b p, Definable₂ M p →
    (∀ a, R.elements a b → ∃! i, p (A.contents a) (A.marker i)) →
    ∃ j, ∀ a i, R.elements a b → p (A.contents a) (A.marker i) → R.lt i j

/-- Converts the closure of a profile family into the mereological axioms. -/
theorem model (S : A.Supplies) : Core M where
  partRefl := fun _ _ h => h
  partAntisymm := fun h h' => A.ext fun a => ⟨h a,h' a⟩
  partTrans := fun h h' a ha => h' a (h a ha)
  supplementation := by
    intro x y h
    classical
    have hn : ∃ a, A.atoms x a ∧ ¬ A.atoms y a := by
      apply Classical.byContradiction
      intro hn
      exact h (fun a ha => Classical.byContradiction fun hb => hn ⟨a,ha,hb⟩)
    obtain ⟨a,ha,hn⟩ := hn
    refine ⟨A.single a,A.single_part.mpr ha,?_⟩
    rintro ⟨z,hz,hz'⟩
    exact hn (A.single_part.mp ((A.atom_single a z hz) ▸ hz'))
  atomicity := by
    intro x
    obtain ⟨a,ha⟩ := A.nonempty x
    exact ⟨A.single a,A.atom_single a,A.single_part.mpr ha⟩
  noBottom := by
    rintro ⟨b,hb⟩
    obtain ⟨i,_,_⟩ := R.limit
    obtain ⟨j,hij⟩ := R.higher i
    obtain ⟨a,ha⟩ := A.nonempty b
    have hi := (A.single_atoms (.inl i) a).mp (hb (A.marker i) a ha)
    have hj := (A.single_atoms (.inl j) a).mp (hb (A.marker j) a ha)
    exact R.irrefl j ((Sum.inl.inj (hi.symm.trans hj)) ▸ hij)
  atomicComprehension := by
    rintro p hd ⟨a,ha,hpa⟩
    obtain ⟨t,rfl⟩ := A.atoms_iff.mp ha
    obtain ⟨z,hz⟩ := S.fusion p hd ⟨t,hpa⟩
    refine ⟨z,?_⟩
    intro b
    constructor
    · intro hb
      obtain ⟨t,rfl⟩ := A.atoms_iff.mp hb.1
      exact ⟨hb.1,(hz t).mp (A.single_part.mp hb.2)⟩
    · rintro ⟨hb,hp⟩
      obtain ⟨t,rfl⟩ := A.atoms_iff.mp hb
      exact ⟨hb,A.single_part.mpr ((hz t).mpr hp)⟩
  labelBijective := by
    rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨fun e => congrArg A.contents (Sum.inr.inj (A.single_injective e)),
      fun e => congrArg (fun l => A.single (.inr l)) (A.contents_injective e)⟩
  labelAtomic := by
    rintro _ _ ⟨_,rfl,_⟩
    exact A.atom_single _
  uniqueEmpty := by
    rintro _ x ⟨a,_,rfl⟩
    refine ⟨A.marker (R.grade a),⟨A.empty_marker _,
      A.single_part.mpr ((A.marker_contents a _).mpr rfl)⟩,?_⟩
    rintro b ⟨hb,hp⟩
    obtain ⟨i,rfl⟩ := A.empty_iff.mp hb
    exact congrArg A.marker ((A.marker_contents a i).mp (A.single_part.mp hp))
  irreflexiveDescent := by
    rintro a h
    obtain ⟨i,rfl⟩ := A.empty_iff.mp h.choose_spec.choose_spec.1.2.1
    exact R.irrefl i (A.step_lt h)
  leastEmptyPart := by
    intro z hz
    obtain ⟨a,ha⟩ := A.nonempty z
    obtain ⟨i,hi⟩ := A.empty_iff.mp (hz _ ⟨A.atom_single a,A.single_part.mpr ha⟩)
    have e : a = Sum.inl i := A.single_injective hi
    obtain ⟨j,hj,hmin⟩ := A.leastMarkers z
      (Exists.intro i (Eq.mp (congrArg (A.atoms z) e) ha))
    have hp : (A.structureOf).AtomicPart (A.marker j) z := ⟨A.atom_single _,A.single_part.mpr hj⟩
    refine ⟨A.marker j,⟨hp,?_⟩,?_⟩
    · intro b hb hne
      obtain ⟨k,rfl⟩ := A.empty_iff.mp (hz b hb)
      exact A.below_iff.mpr (hmin k (A.single_part.mp hb.2) (fun e => hne (congrArg A.marker e)))
    · intro b hb
      obtain ⟨k,rfl⟩ := A.empty_iff.mp (hz b hb.1)
      by_cases he : k = j
      · exact congrArg A.marker he
      · have h := hmin k (A.single_part.mp hb.1.2) he
        have h' := A.below_iff.mp (hb.2 _ hp (fun e => he
          (Sum.inl.inj (A.single_injective e : (Sum.inl j : I ⊕ L) = .inl k)).symm))
        exact (R.irrefl j (R.trans h h')).elim
  successorComprehension := by
    rintro p hd ⟨e,he,h⟩
    obtain ⟨i,rfl⟩ := A.empty_iff.mp he
    obtain ⟨b,hb⟩ := S.homogeneous p i hd (fun a ha => by
      obtain ⟨c,e,hc⟩ := A.typed_iff.mp (h (A.contents a) ha)
      exact (A.contents_injective e).symm ▸ hc)
    refine ⟨A.contents b,A.labeled_contents b,?_⟩
    intro x
    constructor
    · rintro ⟨q,⟨a,rfl,rfl⟩,hq⟩
      exact (hb a).mp ((A.label_contents b a).mp (A.single_part.mp hq))
    · intro hx
      obtain ⟨a,rfl,_⟩ := A.typed_iff.mp (h x hx)
      exact A.member_iff.mpr ((hb a).mpr hx)
  limitComprehension := by
    intro p e hd he hex h hc
    obtain ⟨i,rfl⟩ := A.empty_iff.mp he
    have source : ∀ x, p x → ∃ a, x = A.contents a ∧ R.lt (R.grade a) i := by
      intro x hx
      obtain ⟨e,he,hb⟩ := h x hx
      obtain ⟨j,rfl⟩ := A.empty_iff.mp he.2.1
      obtain ⟨a,ea,ga⟩ := A.typed_iff.mp he
      exact ⟨a,ea,ga.symm ▸ A.below_iff.mp hb⟩
    obtain ⟨x,hx⟩ := hex
    obtain ⟨a,rfl,_⟩ := source x hx
    obtain ⟨b,hbi,hb⟩ := S.cofinal p i hd ⟨a,hx⟩ (fun a ha => by
      obtain ⟨c,ec,hc⟩ := source (A.contents a) ha
      exact (A.contents_injective ec).symm ▸ hc) (by
      intro j hj
      obtain ⟨x,e,hx,he,hje⟩ := hc (A.marker j) (A.below_iff.mpr hj)
      obtain ⟨k,rfl⟩ := A.empty_iff.mp he.2.1
      obtain ⟨a,rfl,ha⟩ := A.typed_iff.mp he
      exact ⟨a,hx,ha.symm ▸ A.below_iff.mp hje⟩)
    refine ⟨A.contents b,A.typed_iff.mpr ⟨b,rfl,hbi⟩,?_⟩
    intro x
    constructor
    · rintro ⟨q,⟨a,rfl,rfl⟩,hq⟩
      exact (hb a).mp ((A.label_contents b a).mp (A.single_part.mp hq))
    · intro hx
      obtain ⟨a,rfl,_⟩ := source x hx
      exact A.member_iff.mpr ((hb a).mpr hx)
  infinity := by
    obtain ⟨i,⟨j,hj⟩,hi⟩ := R.limit
    refine ⟨A.marker i,A.empty_marker i,⟨A.marker j,A.below_iff.mpr hj⟩,?_⟩
    intro e he
    obtain ⟨l,rfl⟩ := A.empty_iff.mp he.1.1
    obtain ⟨k,hk,hki⟩ := hi l (A.below_iff.mp he)
    exact ⟨A.marker k,A.below_iff.mpr hk,A.below_iff.mpr hki⟩
  restriction := by
    intro e he
    obtain ⟨i,rfl⟩ := A.empty_iff.mp he
    obtain ⟨a,ha⟩ := S.emptyAt i
    exact ⟨A.contents a,A.typed_iff.mpr ⟨a,rfl,ha⟩⟩
  cofinalBoundedness := by
    rintro p hd s ⟨q,⟨b,_,rfl⟩⟩ h
    obtain ⟨j,hj⟩ := S.bounded b p hd (by
      intro a ha
      obtain ⟨e,he,huniq⟩ := h (A.contents a) (A.member_iff.mpr ha)
      obtain ⟨i,rfl⟩ := A.empty_iff.mp he.1
      refine ⟨i,he.2,fun k hk => ?_⟩
      have e := A.single_injective (huniq (A.marker k) ⟨A.empty_marker k,hk⟩)
      exact Sum.inl.inj (show (Sum.inl k : I ⊕ L) = .inl i from e))
    refine ⟨A.marker j,A.empty_marker j,?_⟩
    intro x e hx he hp
    obtain ⟨i,rfl⟩ := A.empty_iff.mp he
    obtain ⟨q,⟨a,rfl,rfl⟩,hq⟩ := hx
    exact A.below_iff.mpr (hj a i ((A.label_contents b a).mp (A.single_part.mp hq)) hp)

end ProfileAggregates
end Mereology
