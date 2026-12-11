import Mereology.AmbientTreeInterpretation

namespace Mereology.AmbientProfileTrees

open OrdinalStages
open ClassTemplate (val1 val2)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "L" => Paired.Structure.toLanguageStructure (model T E H A)
local notation "R" => RepresentedProfiles.aggregates T E H A
local notation "mark" => marker T E H A

noncomputable def setOf (a : Label H) : Aggregate T E H A :=
  copy T E H A ((RepresentedProfiles.aggregates T E H A).contents a)

theorem set_labeled (a : Label H) : LanguageStructure.Labeled L (setOf T E H A a) :=
  (copied_labeled T E H A).mpr ((RepresentedProfiles.aggregates T E H A).labeled_contents a)

theorem labeled_eq_set {X : Aggregate T E H A} (h : LanguageStructure.Labeled L X) :
    ∃ a, X = setOf T E H A a := by
  obtain ⟨b,c,Y,⟨a,_,rfl⟩,_,rfl⟩ := h
  exact ⟨a,rfl⟩

theorem typed_set (a : Label H) : LanguageStructure.HasType L (setOf T E H A a) (mark a.val.1) :=
  (copied_type T E H A).mpr ((RepresentedProfiles.aggregates T E H A).typed_iff.mpr ⟨a,rfl,rfl⟩)

theorem typed_set_iff {X e : Aggregate T E H A} :
    LanguageStructure.HasType L X e ↔ ∃ a : Label H, X = setOf T E H A a ∧ e = mark a.val.1 := by
  constructor
  · intro h
    obtain ⟨Y,i,hi,rfl,rfl⟩ := (hasType_iff T E H A).mp h
    obtain ⟨j,rfl⟩ := (RepresentedProfiles.aggregates T E H A).empty_iff.mp hi.2.1
    obtain ⟨a,rfl,he⟩ := (RepresentedProfiles.aggregates T E H A).typed_iff.mp hi
    exact ⟨a,rfl,congrArg mark he.symm⟩
  · rintro ⟨a,rfl,rfl⟩
    exact typed_set T E H A a

theorem marker_injective : Function.Injective mark := by
  intro i j h
  have he := copy_injective T E H A h
  exact Sum.inl.inj ((RepresentedProfiles.aggregates T E H A).single_injective he)

theorem member_of_set {a b : Label H} :
    LanguageStructure.Member L (setOf T E H A a) (setOf T E H A b) ↔ ((E.historyEncoding T).payloadCodes T).mem a.val b.val.2 :=
  (copied_member T E H A).trans (RepresentedProfiles.aggregates T E H A).member_iff

theorem member_in_set {X Y : Aggregate T E H A} (h : LanguageStructure.Member L X Y) :
    ∃ a, X = setOf T E H A a := by
  obtain ⟨p,hp,_⟩ := h
  exact labeled_eq_set T E H A ⟨p,hp⟩

theorem pair_atoms {a b p : Aggregate T E H A} (h : (K).pair a b p) :
    LanguageStructure.Atom L a ∧ LanguageStructure.Atom L b ∧ LanguageStructure.Atom L p := by
  obtain ⟨x,y,hx,hy,hp⟩ := h
  have singleAtom (X : Aggregate T E H A) (x : U) (hX : ∀ y,
      AmbientTreeAggregates.covers T (leaves T E H A) X y ↔ y = x) :
      LanguageStructure.Atom L X := by
    have ht := X.property.2 x ((hX x).mpr rfl)
    have e := AmbientTreeAggregates.ext T _ (fun y => (hX y).trans
      (AmbientTreeAggregates.singleton_covers T _ ht y).symm)
    exact e.symm ▸ AmbientTreeAggregates.singleton_atom (labels T E H A) ht
  exact ⟨singleAtom a x hx,singleAtom b y hy,singleAtom p _ hp⟩

theorem pair_total {a b : Aggregate T E H A}
    (ha : LanguageStructure.Atom L a) (hb : LanguageStructure.Atom L b) :
    ∃ p, (K).pair a b p := by
  obtain ⟨x,hx,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha
  obtain ⟨y,hy,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) hb
  have hz := AmbientFiniteTrees.tree_branch T hx hy
  exact ⟨_,(AmbientTreeAggregates.pair_singleton (labels T E H A) hx hy hz).mpr rfl⟩

theorem pair_identity {a b c d p q : Aggregate T E H A}
    (hp : (K).pair a b p) (hq : (K).pair c d q) : p = q ↔ a = c ∧ b = d := by
  have ⟨x,y,hx,hy,h⟩ := hp
  have ⟨z,w,hz,hw,h'⟩ := hq
  constructor
  · rintro rfl
    have e := (h' _).mp ((h _).mpr rfl)
    obtain ⟨rfl,rfl⟩ := AmbientFiniteTrees.branch_injective T e
    exact ⟨AmbientTreeAggregates.ext T _ (fun u => (hx u).trans (hz u).symm),
      AmbientTreeAggregates.ext T _ (fun u => (hy u).trans (hw u).symm)⟩
  · rintro ⟨rfl,rfl⟩
    have ez := (hz x).mp ((hx x).mpr rfl)
    have ew := (hw y).mp ((hy y).mpr rfl)
    subst z
    subst w
    exact AmbientTreeAggregates.ext T _ (fun u => (h u).trans (h' u).symm)

theorem pair_excluded {a b p : Aggregate T E H A} (hp : (K).pair a b p) :
    ¬ (K).InSet p := by
  rintro ⟨X,hX,hpart⟩
  obtain ⟨c,rfl⟩ := labeled_eq_set T E H A hX
  obtain ⟨u,v,_,_,h⟩ := hp
  obtain ⟨x,_,he⟩ := (copy_spec T E H A _ _).mp (hpart _ ((h _).mpr rfl))
  exact AmbientFiniteTrees.leaf_ne_branch T x u v he.symm

theorem empty_cases {a : Aggregate T E H A} (ha : LanguageStructure.Empty L a) :
    (∃ i, a = mark i) ∨ ∃ x y, (K).pair x y a := by
  obtain ⟨p,hp,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha.1
  rcases AmbientFiniteTrees.tree_cases T hp with hl | ⟨x,y,hx,hy,rfl⟩
  · obtain ⟨t,rfl⟩ := (leaves_correct T E H A p).mp hl
    cases t with
    | inl i => exact Or.inl ⟨i,(copied_single T E H A (.inl i)).symm⟩
    | inr b =>
      have h : (K).labels (copy T E H A ((RepresentedProfiles.aggregates T E H A).single (.inr b))) (setOf T E H A b) :=
        (copied_label T E H A).mpr ⟨b,rfl,rfl⟩
      exact (ha.2 ⟨_,copied_single T E H A (.inr b) ▸ h⟩).elim
  · exact Or.inr ⟨_,_,(AmbientTreeAggregates.pair_singleton (labels T E H A) hx hy hp).mpr rfl⟩

private theorem initial_down (i : N.Ordinal) :
    LanguageStructure.Down (RepresentedProfiles.aggregates T E H A).structureOf ((RepresentedProfiles.aggregates T E H A).initial i) := by
  constructor
  · intro a ha
    obtain ⟨t,rfl⟩ := (RepresentedProfiles.aggregates T E H A).atoms_iff.mp ha.1
    cases t with
    | inl j => exact (RepresentedProfiles.aggregates T E H A).empty_marker j
    | inr b => exact ((RepresentedProfiles.aggregates T E H A).initial_no_labels i b ((RepresentedProfiles.aggregates T E H A).single_part.mp ha.2)).elim
  · intro a b ha hs
    obtain ⟨j,rfl⟩ := (RepresentedProfiles.aggregates T E H A).empty_iff.mp (Mereology.Core.step_reach hs).2.1
    obtain ⟨k,rfl⟩ := (RepresentedProfiles.aggregates T E H A).empty_iff.mp (Mereology.Core.step_reach hs).1
    have hj := ((RepresentedProfiles.aggregates T E H A).initial_markers i j).mp ((RepresentedProfiles.aggregates T E H A).single_part.mp ha.2)
    have hkj := (RepresentedProfiles.aggregates T E H A).step_lt hs
    exact ⟨(RepresentedProfiles.aggregates T E H A).atom_single _,(RepresentedProfiles.aggregates T E H A).single_part.mpr (((RepresentedProfiles.aggregates T E H A).initial_markers i k).mpr
      (Or.inr (hj.elim (fun e => e ▸ hkj) (T.ordinalFrame.trans hkj))))⟩

theorem below_markers {a b : Aggregate T E H A} (h : LanguageStructure.Below L a b) :
    ∃ i j, a = mark i ∧ b = mark j ∧ T.ordinalFrame.lt i j := by
  obtain ⟨j,rfl⟩ : ∃ j, b = mark j := by
    rcases empty_cases T E H A h.1.2.1 with hm | ⟨u,v,hp⟩
    · exact hm
    · have hat := h.1.2.1.1
      have hd : LanguageStructure.Down L b := by
        constructor
        · intro x hx
          exact (hat x hx.2).symm ▸ h.1.2.1
        · intro x y hx hstep
          have eq := hat x hx.2
          obtain ⟨X,Y,hX,hY,_⟩ := hstep
          have htype : (K).IsType b := eq ▸ ⟨hY.2.1,Y,hY.1,hY.2.2⟩
          exact (pair_excluded T E H A hp htype.2).elim
      exact (h.2 (hat _ (h.1.2.2 b hd ⟨hat,fun _ h => h⟩).2)).elim
  let Y := (RepresentedProfiles.aggregates T E H A).initial j
  have hDown := copied_down T E H A (initial_down T E H A j)
  have hPart : LanguageStructure.AtomicPart L (mark j) (copy T E H A Y) :=
    (copied_atomicPart T E H A).mpr ⟨(RepresentedProfiles.aggregates T E H A).atom_single _,(RepresentedProfiles.aggregates T E H A).single_part.mpr
      (((RepresentedProfiles.aggregates T E H A).initial_markers j j).mpr (Or.inl rfl))⟩
  obtain ⟨b,_,rfl⟩ := copied_part_atom_is_copy T E H A (h.1.2.2 _ hDown hPart)
  obtain ⟨i,rfl⟩ := (RepresentedProfiles.aggregates T E H A).empty_iff.mp ((copied_empty T E H A).mp h.1.1)
  exact ⟨i,j,rfl,rfl,(marker_below T E H A).mp h⟩

theorem schema_successor (B : CodedStages H) (f : Paired.Formula) (v : Nat → Aggregate T E H A)
    (h : ∃ e, LanguageStructure.Empty L e ∧
      ∀ X, f.realize K (assign v 0 X) → LanguageStructure.HasType L X e) :
    ∃ Y, LanguageStructure.Labeled L Y ∧
      LanguageStructure.Extension L (fun X => f.realize K (assign v 0 X)) Y := by
  classical
  let predicate := fun X => f.realize K (assign v 0 X)
  obtain ⟨e,_,he⟩ := h
  have hgrade : ∃ i : N.Ordinal, ∀ a : Label H, predicate (setOf T E H A a) → a.val.1 = i := by
    by_cases h : ∃ a : Label H, predicate (setOf T E H A a)
    · obtain ⟨a,ha⟩ := h
      obtain ⟨b,_,rfl⟩ := (typed_set_iff T E H A).mp (he _ ha)
      refine ⟨b.val.1,fun c hc => marker_injective T E H A ?_⟩
      obtain ⟨d,ed,eg⟩ := (typed_set_iff T E H A).mp (he _ hc)
      have ecd := (RepresentedProfiles.aggregates T E H A).contents_injective (copy_injective T E H A ed)
      exact ecd.symm ▸ eg.symm
    · exact ⟨T.ordinalFrame.zero,fun a ha => (h ⟨a,ha⟩).elim⟩
  obtain ⟨i,hi⟩ := hgrade
  let F := payloadSelector T E H A f v
  obtain ⟨p,hp⟩ := T.separate_definable (B.levels i) _ F.unary
  have payload (a : Label H) : ((E.historyEncoding T).payloadCodes T).mem a.val p ↔ predicate (setOf T E H A a) := by
    constructor
    · intro ha
      obtain ⟨b,hb,h⟩ := (payloadSelector_correct T E H A f v a.val).mp ((hp _).mp ha).2
      exact (show b = a from Subtype.ext hb) ▸ h
    · intro ha
      exact (hp _).mpr ⟨(B.mem_levels i a.val).mpr ⟨hi a ha,a.property⟩,
        (payloadSelector_correct T E H A f v a.val).mpr ⟨a,rfl,ha⟩⟩
  have hAdmit : H.admitted (T.ordinalFrame.succ i,p) := H.admitted_successor (by
    intro q hq
    exact (B.mem_levels i q).mp ((hp _).mp hq).1)
  let b : Label H := ⟨(T.ordinalFrame.succ i,p),hAdmit⟩
  refine ⟨setOf T E H A b,set_labeled T E H A b,fun X => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨a,rfl⟩ := member_in_set T E H A h
    exact (payload a).mp ((member_of_set T E H A).mp h)
  · intro h
    obtain ⟨a,rfl,_⟩ := (typed_set_iff T E H A).mp (he X h)
    exact (member_of_set T E H A).mpr ((payload a).mpr h)

theorem schema_limit (B : CodedStages H) (f : Paired.Formula) (v : Nat → Aggregate T E H A)
    (e : Aggregate T E H A) (_ : LanguageStructure.Empty L e)
    (hNonempty : ∃ X, f.realize K (assign v 0 X))
    (hType : ∀ X, f.realize K (assign v 0 X) →
      ∃ b, LanguageStructure.HasType L X b ∧ LanguageStructure.Below L b e)
    (hCofinal : ∀ a, LanguageStructure.Below L a e → ∃ X b,
      f.realize K (assign v 0 X) ∧ LanguageStructure.HasType L X b ∧
        LanguageStructure.Below L a b ∧ LanguageStructure.Below L b e)
    (hBelow : ∀ a b, LanguageStructure.Below L a b →
      ∃ i j, a = mark i ∧ b = mark j ∧ T.ordinalFrame.lt i j) :
    ∃ Y, LanguageStructure.HasType L Y e ∧
      LanguageStructure.Extension L (fun X => f.realize K (assign v 0 X)) Y := by
  obtain ⟨X,hX⟩ := hNonempty
  obtain ⟨b,hb,hbe⟩ := hType X hX
  obtain ⟨j,i,_,rfl,_⟩ := hBelow b e hbe
  let F := payloadSelector T E H A f v
  obtain ⟨p,hp⟩ := T.separate_definable (B.earlier i) _ F.unary
  have earlier (a : Label H) (ha : f.realize K (assign v 0 (setOf T E H A a))) :
      T.ordinalFrame.lt a.val.1 i := by
    obtain ⟨b,hb,he⟩ := hType _ ha
    obtain ⟨c,hc,rfl⟩ := (typed_set_iff T E H A).mp hb
    have eac := (RepresentedProfiles.aggregates T E H A).contents_injective (copy_injective T E H A hc)
    exact eac.symm ▸ (marker_below T E H A).mp he
  have payload (a : Label H) : ((E.historyEncoding T).payloadCodes T).mem a.val p ↔ f.realize K (assign v 0 (setOf T E H A a)) := by
    constructor
    · intro ha
      obtain ⟨b,hb,h⟩ := (payloadSelector_correct T E H A f v a.val).mp ((hp _).mp ha).2
      exact (show b = a from Subtype.ext hb) ▸ h
    · intro ha
      exact (hp _).mpr ⟨(B.mem_earlier i a.val).mpr ⟨earlier a ha,a.property⟩,
        (payloadSelector_correct T E H A f v a.val).mpr ⟨a,rfl,ha⟩⟩
  have cofinal : ((E.historyEncoding T).payloadCodes T).StrictlyCofinal p i := by
    intro j hj
    obtain ⟨Y,b,hY,hb,hjb,hbi⟩ := hCofinal _ ((marker_below T E H A).mpr hj)
    obtain ⟨a,rfl,rfl⟩ := (typed_set_iff T E H A).mp hb
    exact ⟨a.val,(payload a).mpr hY,(marker_below T E H A).mp hjb,(marker_below T E H A).mp hbi⟩
  have hi : T.ordinalFrame.IsLimit i := ⟨by
    obtain ⟨a,rfl,_⟩ := (typed_set_iff T E H A).mp hb
    exact ⟨a.val.1,earlier a hX⟩,
    fun k hk => by
      obtain ⟨a,_,hka,hai⟩ := cofinal k hk
      exact ⟨a.1,hka,hai⟩⟩
  have hAdmit : H.admitted (i,p) := H.admitted_limit hi
    (fun q hq => (B.mem_earlier i q).mp ((hp _).mp hq).1) cofinal
  let a : Label H := ⟨(i,p),hAdmit⟩
  refine ⟨setOf T E H A a,typed_set T E H A a,fun Y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨b,rfl⟩ := member_in_set T E H A h
    exact (payload b).mp ((member_of_set T E H A).mp h)
  · intro h
    obtain ⟨b,hb,_⟩ := hType Y h
    obtain ⟨c,rfl,_⟩ := (typed_set_iff T E H A).mp hb
    exact (member_of_set T E H A).mpr ((payload c).mpr h)

theorem schema_size (f : Paired.Formula) (v : Nat → Aggregate T E H A)
    (X : Aggregate T E H A) (hx : LanguageStructure.Labeled L X)
    (h : ∀ x, LanguageStructure.Member L x X →
      ∃! e, (K).IsType e ∧ f.realize K (assign (assign v 0 x) 1 e)) :
    ∃ b, (K).IsType b ∧ ∀ x e, LanguageStructure.Member L x X →
      (K).IsType e → f.realize K (assign (assign v 0 x) 1 e) →
      LanguageStructure.Below L e b := by
  obtain ⟨a,rfl⟩ := labeled_eq_set T E H A hx
  let F := ordinalSelector T E H A f v
  have total (x : U) (hx : N.mem x a.val.2) : ∃! y, F.holds (val2 N x y) := by
    obtain ⟨q,rfl⟩ := E.surjective x
    let b : Label H := ⟨q,(H.member_earlier a.property hx).2⟩
    obtain ⟨e,⟨he,hf⟩,hu⟩ := h (setOf T E H A b) ((member_of_set T E H A).mpr hx)
    obtain ⟨i,rfl⟩ := (type_iff_marker T E H A).mp he
    refine ⟨i.val,(ordinalSelector_correct T E H A f v q _).mpr ⟨b,i,rfl,rfl,hf⟩,?_⟩
    intro y hy
    obtain ⟨c,j,hc,rfl,hj⟩ := (ordinalSelector_correct T E H A f v q y).mp hy
    have ec : c = b := Subtype.ext hc
    have ej := marker_injective T E H A (hu _ ⟨(type_iff_marker T E H A).mpr ⟨j,rfl⟩,ec ▸ hj⟩)
    exact congrArg Subtype.val ej
  obtain ⟨r,hr⟩ := T.image_definable a.val.2 _ F.binarySet total
  have hOrd (x : U) (hx : N.mem x r) : ∃ i : N.Ordinal, x = i.val := by
    obtain ⟨y,_,hy⟩ := (hr x).mp hx
    obtain ⟨q,rfl⟩ := E.surjective y
    obtain ⟨c,i,_,hi,_⟩ := (ordinalSelector_correct T E H A f v q x).mp hy
    exact ⟨i,hi⟩
  obtain ⟨j,hj⟩ := T.ordinalPresentation.bounded_set T T.ordinalPresentation_complete r hOrd
  refine ⟨mark j,(type_iff_marker T E H A).mpr ⟨j,rfl⟩,?_⟩
  intro x e hx he hf
  obtain ⟨b,rfl⟩ := member_in_set T E H A hx
  obtain ⟨i,rfl⟩ := (type_iff_marker T E H A).mp he
  exact (marker_below T E H A).mpr (hj i ((hr i.val).mpr
    ⟨E.encode b.val,(member_of_set T E H A).mp hx,
      (ordinalSelector_correct T E H A f v _ _).mpr ⟨b,i,rfl,rfl,hf⟩⟩))

private theorem foundation (C : Core (RepresentedProfiles.aggregates T E H A).structureOf) (Z : Aggregate T E H A)
    (hZ : ∀ a, LanguageStructure.AtomicPart L a Z → (K).IsType a) :
    ∃! r, LanguageStructure.AtomicPart L r Z ∧
      ∀ a, LanguageStructure.AtomicPart L a Z → a ≠ r → LanguageStructure.Below L r a := by
  obtain ⟨p,hp⟩ := Z.property.1
  let hpt := Z.property.2 p hp
  have hA := (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) hpt).mpr hp
  obtain ⟨i,hi⟩ := (type_iff_marker T E H A).mp (hZ _ hA)
  have hPart : LanguageStructure.AtomicPart L (mark i) Z := hi ▸ hA
  obtain ⟨Q,hQ⟩ := atomic_projection T E H A Z hPart
  obtain ⟨r,⟨hr,hmin⟩,hu⟩ := C.leastEmptyPart Q
    (fun a ha => (copied_empty T E H A).mp (hZ _ ((hQ a).mp ha)).1)
  refine ⟨copy T E H A r,⟨(hQ r).mp hr,?_⟩,?_⟩
  · intro x hx hn
    obtain ⟨j,rfl⟩ := (type_iff_marker T E H A).mp (hZ _ hx)
    exact (copied_below T E H A).mpr (hmin _ ((hQ _).mpr hx)
      (fun he => hn (congrArg (copy T E H A) he)))
  · rintro x ⟨hx,hxmin⟩
    obtain ⟨j,rfl⟩ := (type_iff_marker T E H A).mp (hZ _ hx)
    have eq := hu ((RepresentedProfiles.aggregates T E H A).marker j)
      ⟨(hQ _).mpr hx,fun a ha hne => (copied_below T E H A).mp
        (hxmin _ ((hQ _).mp ha) (fun e => hne (copy_injective T E H A e)))⟩
    exact congrArg (copy T E H A) eq

theorem treeBase (B : CodedStages H) : Paired.BaseTheory K := by
  let C : Core (RepresentedProfiles.aggregates T E H A).structureOf :=
    OrdinalStages.reverse_core R B
      ((E.historyEncoding T).ambientClassOperations T T.ordinalPresentation_complete
        (RepresentedProfiles.translations T E H A))
  refine {
    inhabited := ⟨mark T.ordinalFrame.zero⟩
    partRefl := fun _ _ h => h
    partAntisymm := fun h g => AmbientTreeAggregates.ext T _ (fun p => ⟨h p,g p⟩)
    partTrans := fun h g p hp => g p (h p hp)
    supplementation := ?_
    atomicity := ?_
    atomicComprehension := atomic_comprehension T E H A
    labelIdentity := ?_
    atomicLabels := ?_
    uniqueEmpty := ?_
    rawIrreflexive := ?_
    foundation := foundation T E H A C
    successor := schema_successor T E H A B
    limit := fun f v e h₁ h₂ h₃ h₄ => schema_limit T E H A B f v e h₁ h₂ h₃ h₄
      (fun _ _ => below_markers T E H A)
    infinity := ?_
    restriction := ?_
    pairFunctional := ?_
    pairIdentity := pair_identity T E H A
    pairAtomicity := pair_atoms T E H A
    pairExclusion := pair_excluded T E H A
    pairTotality := pair_total T E H A
    size := schema_size T E H A }
  · intro X Y h
    classical
    have hn : ∃ p, AmbientTreeAggregates.covers T (leaves T E H A) X p ∧
        ¬ AmbientTreeAggregates.covers T (leaves T E H A) Y p := by
      apply Classical.byContradiction
      intro hn
      exact h (fun p hx => Classical.byContradiction (fun hy => hn ⟨p,hx,hy⟩))
    obtain ⟨p,hp,hY⟩ := hn
    let ht := X.property.2 p hp
    refine ⟨_,(AmbientTreeAggregates.singleton_part (labels T E H A) ht).mpr hp,?_⟩
    rintro ⟨W,hW,hWY⟩
    obtain ⟨q,hq⟩ := W.property.1
    have eq := (AmbientTreeAggregates.singleton_covers T (leaves T E H A) ht q).mp (hW q hq)
    exact hY (eq ▸ hWY q hq)
  · intro X
    obtain ⟨p,hp⟩ := X.property.1
    exact ⟨_,(AmbientTreeAggregates.singleton_atomicPart (labels T E H A) (X.property.2 p hp)).mpr hp⟩
  · intro a b X Y hX hY
    obtain ⟨p,U,hp,rfl,rfl⟩ := hX
    obtain ⟨q,V,hq,rfl,rfl⟩ := hY
    exact ⟨fun e => congrArg (copy T E H A) ((C.labelBijective hp hq).mp (copy_injective T E H A e)),
      fun e => congrArg (copy T E H A) ((C.labelBijective hp hq).mpr (copy_injective T E H A e))⟩
  · intro a X h
    obtain ⟨b,Y,hb,rfl,rfl⟩ := h
    exact (copied_atom T E H A).mpr (C.labelAtomic hb)
  · intro a X h
    obtain ⟨p,Y,hp,rfl,rfl⟩ := h
    obtain ⟨e,⟨he,hpart⟩,hu⟩ := C.uniqueEmpty hp
    refine ⟨copy T E H A e,⟨(copied_empty T E H A).mpr he,(copied_part T E H A).mpr hpart⟩,?_⟩
    intro b hb
    obtain ⟨_,i,_,_,rfl⟩ := (hasType_iff T E H A).mp
      (show LanguageStructure.HasType L (copy T E H A Y) b from
        ⟨⟨_,(copied_label T E H A).mpr hp⟩,hb⟩)
    exact congrArg (copy T E H A) (hu i ⟨(copied_empty T E H A).mp hb.1,(copied_part T E H A).mp hb.2⟩)
  · intro a ha
    obtain ⟨i,j,hij,ei,ej⟩ := (step_iff T E H A).mp ha
    exact C.irreflexiveDescent i ((copy_injective T E H A (ej.symm.trans ei)) ▸ hij)
  · let w := T.ordinalFrame.firstLimit
    have hw := T.ordinalFrame.firstLimit_limit
    obtain ⟨d,hd⟩ := hw.1
    refine ⟨mark w,(type_iff_marker T E H A).mpr ⟨w,rfl⟩ |>.1,
      ⟨mark d,(marker_below T E H A).mpr hd⟩,?_⟩
    intro a ha
    obtain ⟨i,j,rfl,hj,hij⟩ := below_markers T E H A ha
    have e := marker_injective T E H A hj
    subst j
    obtain ⟨k,hik,hkw⟩ := hw.2 i hij
    exact ⟨mark k,(marker_below T E H A).mpr hik,(marker_below T E H A).mpr hkw⟩
  · intro a ha
    rcases empty_cases T E H A ha with ⟨i,rfl⟩ | h
    · exact Or.inl ((type_iff_marker T E H A).mpr ⟨i,rfl⟩).2
    · exact Or.inr h
  · intro a b p q hp hq
    exact (pair_identity T E H A hp hq).mpr ⟨rfl,rfl⟩

end Mereology.AmbientProfileTrees

namespace Mereology.KelleyMorse

open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

/-- The finite-tree reverse construction, with the labeled profiles of
the verified reverse model and all expanded-language base schemata. -/
theorem finite_tree_base (T : KelleyMorse N) (hGC : N.GlobalChoice) :
    ∃ (D : Type u) (M : Paired.Structure D), Paired.BaseTheory M := by
  obtain ⟨g,hf,hb⟩ := hGC
  let G : ReverseGlobalChoice.Enumeration (N := N) := ⟨g,hf,hb⟩
  let C := T.toAxioms
  let E := ReverseGlobalChoice.coding C G
  let S := ReverseGlobalChoice.tags C G
  let H := RepresentedHistories.hierarchy C E S
  obtain ⟨a,ha⟩ := RepresentedHistories.admittedClass C E S
  let A : RepresentedProfiles.Admission C E H := ⟨a,ha⟩
  let B := (E.historyEncoding C).codedStages C S.scheme (RepresentedHistories.classRepresentations C E S)
  exact ⟨_,_,AmbientProfileTrees.treeBase C E H A B⟩

end Mereology.KelleyMorse

