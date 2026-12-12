import Mereology.OperationalNames
import Mereology.KelleyMorse

namespace Mereology.Paired.CoreRestriction

universe u
variable {D : Type u} {M : Structure D}

def Valid (M : Structure D) (X : D) : Prop :=
  ∀ a, M.toLanguageStructure.AtomicPart a X → M.InSet a

abbrev Domain (M : Structure D) := {X : D // Valid M X}

def model (M : Structure D) : LanguageStructure (Domain M) where
  part X Y := M.part X.val Y.val
  labels a X := M.labels a.val X.val

def guard (i : Nat) : Formula :=
  .neg (.ex (i+1) (.conj
    (.conj (.part (i+1) i)
      (.neg (.ex (i+2) (.conj (.part (i+2) (i+1)) (.neg (.equal (i+2) (i+1)))))))
    (.neg (.ex (i+2) (.conj (.ex (i+3) (.labels (i+3) (i+2))) (.part (i+1) (i+2)))))))

theorem guard_correct (v : Nat → D) (i : Nat) :
    (guard i).realize M v ↔ Valid M (v i) := by
  classical
  simp only [guard, Formula.realize, assign, show i + 3 ≠ i + 2 by omega,
    show i + 3 ≠ i + 1 by omega, show i + 2 ≠ i + 1 by omega,
    show i ≠ i + 1 by omega, show i + 1 ≠ i + 2 by omega, show i + 2 ≠ i + 3 by omega, if_false, if_true, eq_self, not_exists, not_and, Classical.not_not,
    LanguageStructure.AtomicPart, LanguageStructure.Atom, Valid]
  unfold Structure.InSet LanguageStructure.Labeled
  grind

def translate : Mereology.Formula → Formula
  | .falsum => .neg (.equal 0 0)
  | .equal i j => .equal i j
  | .part i j => .part i j
  | .labels i j => .labels i j
  | .conj f g => .conj (translate f) (translate g)
  | .disj f g => .neg (.conj (.neg (translate f)) (.neg (translate g)))
  | .imp f g => .neg (.conj (translate f) (.neg (translate g)))
  | .iff f g => .conj (.neg (.conj (translate f) (.neg (translate g))))
                       (.neg (.conj (translate g) (.neg (translate f))))
  | .neg f => .neg (translate f)
  | .ex i f => .ex i (.conj (guard i) (translate f))
  | .all i f => .neg (.ex i (.conj (guard i) (.neg (translate f))))

private theorem val_assign (v : Nat → Domain M) (i : Nat) (x : Domain M) :
    (fun j => (assign v i x j).val) = assign (fun j => (v j).val) i x.val := by
  funext j
  by_cases h : j = i <;> simp [assign, h]

theorem translate_correct (f : Mereology.Formula) (v : Nat → Domain M) :
    (translate f).realize M (fun j => (v j).val) ↔ f.realize (model M) v := by
  classical
  induction f generalizing v with
  | falsum => simp [translate, Formula.realize, Mereology.Formula.realize]
  | equal => exact Subtype.ext_iff.symm
  | part | labels => rfl
  | conj f g hf hg | disj f g hf hg | imp f g hf hg | iff f g hf hg =>
    simp only [translate, Formula.realize, Mereology.Formula.realize, hf v, hg v]
    <;> grind
  | neg f hf => exact not_congr (hf v)
  | ex i f hf =>
    simp only [translate, Formula.realize, Mereology.Formula.realize, guard_correct, assign_same]
    have h (x : Domain M) := hf (assign v i x)
    exact ⟨fun ⟨x, hx, hp⟩ => ⟨⟨x, hx⟩, (h ⟨x, hx⟩).mp (by rwa [val_assign])⟩,
      fun ⟨x, hx⟩ => ⟨x.val, x.property, by simpa only [val_assign] using (h x).mpr hx⟩⟩
  | all i f hf =>
    simp only [translate, Formula.realize, Mereology.Formula.realize, guard_correct, assign_same,
      not_exists, not_and, Classical.not_not]
    have h (x : Domain M) := hf (assign v i x)
    exact ⟨fun hp x => (h x).mp (by rw [val_assign]; exact hp x.val x.property),
      fun hp x hx => by simpa only [val_assign] using (h ⟨x,hx⟩).mpr (hp ⟨x,hx⟩)⟩

variable (T : BaseTheory M)
include T

theorem down {X Y : D} (hy : Valid M Y) (h : M.part X Y) : Valid M X :=
  fun a ha => hy a ⟨ha.1, T.partTrans ha.2 h⟩

omit T in
theorem labeled_valid {X : D} (h : M.toLanguageStructure.Labeled X) : Valid M X :=
  fun _ ha => ⟨X, h, ha.2⟩

omit T in
theorem atom_valid {a : D} (ha : M.toLanguageStructure.Atom a) (hs : M.InSet a) :
    Valid M a :=
  fun _ h => (ha _ h.2).symm ▸ hs

theorem atom_iff (a : Domain M) :
    (model M).Atom a ↔ M.toLanguageStructure.Atom a.val := by
  constructor
  · intro h x hx
    exact congrArg Subtype.val (h ⟨x, down T a.property hx⟩ hx)
  · intro h x hx
    exact Subtype.ext (h _ hx)

theorem atomicPart_iff (a X : Domain M) :
    (model M).AtomicPart a X ↔ M.toLanguageStructure.AtomicPart a.val X.val :=
  and_congr (atom_iff T a) Iff.rfl

theorem labeled_iff (X : Domain M) :
    (model M).Labeled X ↔ M.toLanguageStructure.Labeled X.val := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, atom_valid (T.atomicLabels ha) (T.label_inSet ha)⟩, ha⟩

theorem empty_iff (a : Domain M) :
    (model M).Empty a ↔ M.IsType a.val := by
  constructor
  · rintro ⟨h, hn⟩
    have ha := (atom_iff T a).mp h
    exact ⟨⟨ha, fun ⟨X, hX⟩ => hn ⟨⟨X, labeled_valid ⟨a.val, hX⟩⟩, hX⟩⟩,
      a.property a.val ⟨ha, T.partRefl a.val⟩⟩
  · rintro ⟨⟨ha, hn⟩, _⟩
    exact ⟨(atom_iff T a).mpr ha, fun ⟨X, hX⟩ => hn ⟨X.val, hX⟩⟩

theorem member_iff (X Y : Domain M) :
    (model M).Member X Y ↔ M.toLanguageStructure.Member X.val Y.val := by
  constructor
  · rintro ⟨a, ha, hp⟩
    exact ⟨a.val, ha, hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨⟨a, down T Y.property hp⟩, ha, hp⟩

theorem type_iff (X a : Domain M) :
    (model M).HasType X a ↔ M.toLanguageStructure.HasType X.val a.val := by
  constructor
  · rintro ⟨hX, ha, hp⟩
    exact ⟨(labeled_iff T X).mp hX, ((empty_iff T a).mp ha).1, hp⟩
  · rintro ⟨hX, ha, hp⟩
    exact ⟨(labeled_iff T X).mpr hX, (empty_iff T a).mpr ⟨ha, X.val, hX, hp⟩, hp⟩

theorem step_iff (a b : Domain M) :
    (model M).Step a b ↔ M.toLanguageStructure.Step a.val b.val := by
  constructor
  · rintro ⟨X, Y, hX, hY, hXY⟩
    exact ⟨X.val, Y.val, (type_iff T X a).mp hX, (type_iff T Y b).mp hY,
      (member_iff T X Y).mp hXY⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    let X : Domain M := ⟨x, labeled_valid hx.1⟩
    let Y : Domain M := ⟨y, labeled_valid hy.1⟩
    exact ⟨X, Y, (type_iff T X a).mpr hx, (type_iff T Y b).mpr hy,
      (member_iff T X Y).mpr hxy⟩

theorem down_test_iff (Z : Domain M) :
    (model M).Down Z ↔ M.toLanguageStructure.Down Z.val := by
  constructor
  · rintro ⟨hEmpty, hStep⟩
    refine ⟨?_, ?_⟩
    · intro a ha
      let A : Domain M := ⟨a, down T Z.property ha.2⟩
      exact ((empty_iff T A).mp (hEmpty A ((atomicPart_iff T A Z).mpr ha))).1
    · intro a b ha hs
      let A : Domain M := ⟨a, down T Z.property ha.2⟩
      obtain ⟨X, Y, hX, hY, hm⟩ := hs
      let B : Domain M := ⟨b, atom_valid hX.2.1.1 ⟨X, hX.1, hX.2.2⟩⟩
      exact (atomicPart_iff T B Z).mp (hStep A B ((atomicPart_iff T A Z).mpr ha)
        ((step_iff T B A).mpr ⟨X, Y, hX, hY, hm⟩))
  · rintro ⟨hEmpty, hStep⟩
    refine ⟨?_, ?_⟩
    · intro A hA
      have ha := (atomicPart_iff T A Z).mp hA
      exact (empty_iff T A).mpr ⟨hEmpty A.val ha, Z.property _ ha⟩
    · intro A B hA hB
      exact (atomicPart_iff T B Z).mpr (hStep A.val B.val
        ((atomicPart_iff T A Z).mp hA) ((step_iff T B A).mp hB))

theorem below_of_full (a b : Domain M)
    (ha : M.IsType a.val) (hb : M.IsType b.val)
    (h : M.toLanguageStructure.Below a.val b.val) : (model M).Below a b := by
  refine ⟨⟨(empty_iff T a).mpr ha, (empty_iff T b).mpr hb, ?_⟩,
    fun he => h.2 (congrArg Subtype.val he)⟩
  intro Z hZ hbZ
  exact (atomicPart_iff T a Z).mpr
    (h.1.2.2 Z.val ((down_test_iff T Z).mp hZ) ((atomicPart_iff T b Z).mp hbZ))

private def typeTrace : Formula :=
  .conj (.part 0 1)
    (.conj (.neg (.ex 2 (.labels 0 2))) (.ex 2 (.conj (.ex 3 (.labels 3 2)) (.part 0 2))))

omit T in
private theorem typeTrace_correct (Z a : D) :
    typeTrace.realize M (assign (fun _ => Z) 0 a) ↔
      M.part a Z ∧ (¬ ∃ X, M.labels a X) ∧ M.InSet a := by
  simp [typeTrace, Formula.realize, assign]
  intros
  rfl

/-- Strict type order has the same downward-closure tests in the restriction. -/
theorem below_iff (a b : Domain M) :
    (model M).Below a b ↔ M.toLanguageStructure.Below a.val b.val := by
  constructor
  · intro h
    have ha := (empty_iff T a).mp h.1.1
    have hb := (empty_iff T b).mp h.1.2.1
    refine ⟨⟨ha.1, hb.1, ?_⟩, fun he => h.2 (Subtype.ext he)⟩
    intro Z hZ hbZ
    let v : Nat → D := fun _ => Z
    obtain ⟨W, hW⟩ := T.atomicComprehension typeTrace v
      ⟨b.val, hb.1.1, (typeTrace_correct Z b.val).mpr ⟨hbZ.2, hb.1.2, hb.2⟩⟩
    have hTrace (x : D) :
        M.toLanguageStructure.AtomicPart x W ↔ M.toLanguageStructure.AtomicPart x Z ∧ M.IsType x := by
      rw [hW]
      change (M.toLanguageStructure.Atom x ∧ typeTrace.realize M (assign (fun _ => Z) 0 x)) ↔ _
      rw [typeTrace_correct]
      exact ⟨fun ⟨hat, hp, hn, hi⟩ => ⟨⟨hat, hp⟩, ⟨hat, hn⟩, hi⟩,
        fun ⟨hp, ht⟩ => ⟨hp.1, hp.2, ht.1.2, ht.2⟩⟩
    let W' : Domain M := ⟨W, fun x hx => ((hTrace x).mp hx).2.2⟩
    have hDown : M.toLanguageStructure.Down W := by
      refine ⟨fun x hx => ((hTrace x).mp hx).2.1, ?_⟩
      intro x y hx hs
      have hyZ := hZ.2 x y ((hTrace x).mp hx).1 hs
      obtain ⟨X, Y, hX, hY, hm⟩ := hs
      exact (hTrace y).mpr ⟨hyZ, hX.2.1, X, hX.1, hX.2.2⟩
    have hbW := (atomicPart_iff T b W').mpr ((hTrace b.val).mpr ⟨hbZ, hb⟩)
    exact ((hTrace a.val).mp ((atomicPart_iff T a W').mp
      (h.1.2.2 W' ((down_test_iff T W').mpr hDown) hbW))).1
  · intro h
    have ha : M.IsType a.val := ⟨h.1.1, a.property _ ⟨h.1.1.1, T.partRefl _⟩⟩
    have hb : M.IsType b.val := ⟨h.1.2.1, b.property _ ⟨h.1.2.1.1, T.partRefl _⟩⟩
    exact below_of_full T a b ha hb h

private theorem below_types {a b : D} (h : M.toLanguageStructure.Below a b) :
    M.IsType a ∧ M.IsType b := by
  classical
  have hb : M.IsType b := by
    refine ⟨h.1.2.1, ?_⟩
    apply Classical.byContradiction
    intro hn
    have hs : M.toLanguageStructure.Down b := by
      refine ⟨fun c hc => (h.1.2.1.1 c hc.2).symm ▸ h.1.2.1, ?_⟩
      intro c d hc hd
      obtain rfl := h.1.2.1.1 c hc.2
      obtain ⟨X,Y,_,hY,_⟩ := hd
      exact (hn ⟨Y,hY.1,hY.2.2⟩).elim
    exact h.2 (h.1.2.1.1 a (h.1.2.2 b hs ⟨h.1.2.1.1,T.partRefl b⟩).2)
  let f : Formula :=
    .conj (.neg (.ex 2 (.labels 0 2))) (.ex 2 (.conj (.ex 3 (.labels 3 2)) (.part 0 2)))
  let v : Nat → D := fun _ => b
  have hf (x : D) : f.realize M (assign v 0 x) ↔ (¬ ∃ X, M.labels x X) ∧ M.InSet x := by
    simp [f, v, Formula.realize, assign]
    intros
    rfl
  obtain ⟨W,hW⟩ := T.atomicComprehension f v ⟨b,hb.1.1,(hf b).mpr ⟨hb.1.2,hb.2⟩⟩
  have ht (x : D) : M.toLanguageStructure.AtomicPart x W ↔ M.IsType x := by
    rw [hW]
    change (_ ∧ f.realize M (assign v 0 x)) ↔ _
    rw [hf]
    exact ⟨fun ⟨ha,hn,hi⟩ => ⟨⟨ha,hn⟩,hi⟩, fun ⟨⟨ha,hn⟩,hi⟩ => ⟨ha,hn,hi⟩⟩
  have hd : M.toLanguageStructure.Down W := by
    refine ⟨fun x hx => ((ht x).mp hx).1, ?_⟩
    rintro x y _ ⟨X,Y,hX,_,_⟩
    exact (ht y).mpr ⟨hX.2.1,X,hX.1,hX.2.2⟩
  exact ⟨(ht a).mp (h.1.2.2 W hd ((ht b).mpr hb)),hb⟩

theorem infinity : ∃ e, (model M).Limit e := by
  obtain ⟨e, _, ⟨d, hd⟩, hLim⟩ := T.infinity
  obtain ⟨hdt,het⟩ := below_types T hd
  let E : Domain M := ⟨e, atom_valid het.1.1 het.2⟩
  let d' : Domain M := ⟨d, atom_valid hdt.1.1 hdt.2⟩
  refine ⟨E,(empty_iff T E).mpr het,⟨d',(below_iff T d' E).mpr hd⟩,?_⟩
  intro a ha
  obtain ⟨b,hab,hbe⟩ := hLim a.val ((below_iff T a E).mp ha)
  have ht := (below_types T hbe).1
  let B : Domain M := ⟨b,atom_valid ht.1.1 ht.2⟩
  exact ⟨B,(below_iff T a B).mpr hab,(below_iff T B E).mpr hbe⟩

omit T in
private theorem unary_correct {p : Domain M → Prop} {f : Mereology.Formula}
    {v : Nat → Domain M} (h : ∀ x, p x ↔ f.realize (model M) (assign v 0 x)) (x : D) :
    (Formula.conj (guard 0) (translate f)).realize M (assign (fun j => (v j).val) 0 x) ↔
      ∃ hx : Valid M x, p ⟨x,hx⟩ := by
  simp only [Formula.realize, guard_correct, assign_same]
  constructor
  · rintro ⟨hx,hf⟩
    exact ⟨hx,(h _).mpr ((translate_correct f (assign v 0 ⟨x,hx⟩)).mp (by rwa [val_assign]))⟩
  · rintro ⟨hx,hp⟩
    exact ⟨hx,by simpa only [val_assign] using
      (translate_correct f (assign v 0 ⟨x,hx⟩)).mpr ((h _).mp hp)⟩

omit T in
private theorem binary_correct {p : Domain M → Domain M → Prop} {f : Mereology.Formula}
    {v : Nat → Domain M} (h : ∀ x y, p x y ↔ f.realize (model M) (assign (assign v 0 x) 1 y))
    (x y : Domain M) :
    (translate f).realize M (assign (assign (fun j => (v j).val) 0 x.val) 1 y.val) ↔ p x y := by
  simpa only [val_assign] using (translate_correct f (assign (assign v 0 x) 1 y)).trans (h x y).symm

omit T in
private theorem member_valid {X Y : D} (h : M.toLanguageStructure.Member X Y) : Valid M X :=
  labeled_valid (by obtain ⟨a,ha,_⟩ := h; exact ⟨a,ha⟩)

/-- The old two-relation core is interpreted by the aggregates supported in sets. -/
theorem core : Core (model M) where
  partRefl X := T.partRefl X.val
  partAntisymm h k := Subtype.ext (T.partAntisymm h k)
  partTrans h k := T.partTrans h k
  supplementation := by
    intro X Y h
    obtain ⟨z,hz,hn⟩ := T.supplementation h
    exact ⟨⟨z,down T X.property hz⟩,hz,fun ⟨w,hw,hwy⟩ => hn ⟨w.val,hw,hwy⟩⟩
  atomicity := by
    intro X
    obtain ⟨a,ha⟩ := T.atomicity X.val
    let A : Domain M := ⟨a,down T X.property ha.2⟩
    exact ⟨A,(atomicPart_iff T A X).mpr ha⟩
  noBottom := by
    rintro ⟨X,hX⟩
    obtain ⟨e,he,⟨d,hd⟩,_⟩ := infinity T
    have xe := he.1 X (hX e)
    have xd := hd.1.1.1 X (hX d)
    exact hd.2 (xd.symm.trans xe)
  atomicComprehension := by
    rintro p ⟨f,v,hf⟩ ⟨a,ha,hp⟩
    let F := Formula.conj (guard 0) (translate f)
    obtain ⟨Z,hZ⟩ := T.atomicComprehension F (fun i => (v i).val)
      ⟨a.val,(atom_iff T a).mp ha,(unary_correct hf a.val).mpr ⟨a.property,hp⟩⟩
    let Z' : Domain M := ⟨Z,fun x hx => by
      obtain ⟨hv,_⟩ := (unary_correct hf x).mp ((hZ x).mp hx).2
      exact hv x ⟨hx.1,T.partRefl _⟩⟩
    refine ⟨Z',fun x => ?_⟩
    rw [atomicPart_iff T, hZ]
    exact and_congr (atom_iff T x).symm
      ((unary_correct hf x.val).trans ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨x.property,hp⟩⟩)
  labelBijective h k := (Subtype.ext_iff.trans (T.labelIdentity h k)).trans Subtype.ext_iff.symm
  labelAtomic := fun {a _} h => (atom_iff T a).mpr (T.atomicLabels h)
  uniqueEmpty := by
    intro a X h
    obtain ⟨e,he,hu⟩ := T.uniqueEmpty h
    have ht : M.IsType e := ⟨he.1,X.val,⟨a.val,h⟩,he.2⟩
    let E : Domain M := ⟨e,atom_valid he.1.1 ht.2⟩
    exact ⟨E,⟨(empty_iff T E).mpr ht,he.2⟩,
      fun z hz => Subtype.ext (hu z.val ⟨((empty_iff T z).mp hz.1).1,hz.2⟩)⟩
  irreflexiveDescent := fun a h => T.rawIrreflexive a.val ((step_iff T a a).mp h)
  leastEmptyPart := by
    intro Z hZ
    have hTypes (a : D) (ha : M.toLanguageStructure.AtomicPart a Z.val) : M.IsType a := by
      let A : Domain M := ⟨a,down T Z.property ha.2⟩
      exact (empty_iff T A).mp (hZ A ((atomicPart_iff T A Z).mpr ha))
    obtain ⟨r,⟨hr,hl⟩,hu⟩ := T.foundation Z.val hTypes
    let R : Domain M := ⟨r,down T Z.property hr.2⟩
    refine ⟨R,⟨(atomicPart_iff T R Z).mpr hr,?_⟩,?_⟩
    · intro a ha hn
      exact (below_iff T R a).mpr (hl a.val ((atomicPart_iff T a Z).mp ha)
        (fun he => hn (Subtype.ext he)))
    · rintro a ⟨ha,hm⟩
      apply Subtype.ext
      exact hu a.val ⟨(atomicPart_iff T a Z).mp ha, fun x hx hn => by
        let X : Domain M := ⟨x,down T Z.property hx.2⟩
        exact (below_iff T a X).mp (hm X ((atomicPart_iff T X Z).mpr hx)
          (fun he => hn (congrArg Subtype.val he)))⟩
  successorComprehension := by
    rintro p ⟨f,v,hf⟩ ⟨e,he,hTypes⟩
    obtain ⟨Y,hY,hExt⟩ := T.successor (.conj (guard 0) (translate f)) (fun j => (v j).val)
      ⟨e.val,((empty_iff T e).mp he).1,fun x hx => by
        obtain ⟨hv,hp⟩ := (unary_correct hf x).mp hx
        exact (type_iff T ⟨x,hv⟩ e).mp (hTypes ⟨x,hv⟩ hp)⟩
    let Y' : Domain M := ⟨Y,labeled_valid hY⟩
    exact ⟨Y',(labeled_iff T Y').mpr hY,fun x =>
      (member_iff T x Y').trans ((hExt x.val).trans
        ((unary_correct hf x.val).trans ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨x.property,hp⟩⟩))⟩
  limitComprehension := by
    rintro p e ⟨f,v,hf⟩ he ⟨x,hx⟩ hBelow hCofinal
    obtain ⟨Y,hY,hExt⟩ := T.limit (.conj (guard 0) (translate f)) (fun j => (v j).val)
      e.val ((empty_iff T e).mp he).1 ⟨x.val,(unary_correct hf x.val).mpr ⟨x.property,hx⟩⟩
      (fun y hy => by
        obtain ⟨hv,hp⟩ := (unary_correct hf y).mp hy
        obtain ⟨b,hb,hle⟩ := hBelow ⟨y,hv⟩ hp
        exact ⟨b.val,(type_iff T ⟨y,hv⟩ b).mp hb,(below_iff T b e).mp hle⟩)
      (fun a ha => by
        have ht := (below_types T ha).1
        let A : Domain M := ⟨a,atom_valid ht.1.1 ht.2⟩
        obtain ⟨z,b,hz,hb,hab⟩ := hCofinal A ((below_iff T A e).mpr ha)
        obtain ⟨c,hc,hce⟩ := hBelow z hz
        have ebc : b = c := by
          obtain ⟨a,ha⟩ := (labeled_iff T z).mp hb.1
          obtain ⟨j,_,hj⟩ := T.uniqueEmpty ha
          apply Subtype.ext
          exact (hj b.val ((type_iff T z b).mp hb).2).trans
            (hj c.val ((type_iff T z c).mp hc).2).symm
        exact ⟨z.val,b.val,(unary_correct hf z.val).mpr ⟨z.property,hz⟩,
          (type_iff T z b).mp hb,(below_iff T A b).mp hab,(below_iff T b e).mp (ebc.symm ▸ hce)⟩)
    let Y' : Domain M := ⟨Y,labeled_valid hY.1⟩
    exact ⟨Y',(type_iff T Y' e).mpr hY,fun z =>
      (member_iff T z Y').trans ((hExt z.val).trans
        ((unary_correct hf z.val).trans ⟨fun ⟨_,hp⟩ => hp,fun hp => ⟨z.property,hp⟩⟩))⟩
  infinity := infinity T
  restriction := by
    intro e he
    obtain ⟨hem,X,hX,heX⟩ := (empty_iff T e).mp he
    let X' : Domain M := ⟨X,labeled_valid hX⟩
    exact ⟨X',(type_iff T X' e).mpr ⟨hX,hem,heX⟩⟩
  cofinalBoundedness := by
    rintro p ⟨f,v,hf⟩ S hS h
    obtain ⟨b,hb,hBound⟩ := T.size (translate f) (fun j => (v j).val) S.val
      ((labeled_iff T S).mp hS) (fun x hx => by
        let X : Domain M := ⟨x,member_valid hx⟩
        obtain ⟨e,⟨he,hp⟩,hu⟩ := h X ((member_iff T X S).mpr hx)
        refine ⟨e.val,⟨(empty_iff T e).mp he,(binary_correct hf X e).mpr hp⟩,?_⟩
        rintro y ⟨hy,hF⟩
        let Y : Domain M := ⟨y,atom_valid hy.1.1 hy.2⟩
        exact congrArg Subtype.val (hu Y ⟨(empty_iff T Y).mpr hy,(binary_correct hf X Y).mp hF⟩))
    let B : Domain M := ⟨b,atom_valid hb.1.1 hb.2⟩
    exact ⟨B,(empty_iff T B).mpr hb,fun x e hx he hp =>
      (below_iff T e B).mpr (hBound x.val e.val ((member_iff T x S).mp hx)
        ((empty_iff T e).mp he) ((binary_correct hf x e).mpr hp))⟩

theorem quotient_is_KelleyMorse {d : Domain M} (hd : (model M).Empty d) :
    KelleyMorse ((core T).quotientModel hd) :=
  KelleyMorse.ofAxioms ((core T).quotient_axioms hd)

theorem exists_KelleyMorse :
    ∃ (S C : Type u) (N : TwoSortedModel S C), KelleyMorse N :=
  (core T).exists_KelleyMorse

omit T in
theorem paired_unary {p : Domain M → Prop} (h : Definable₁ (model M) p) :
    ∃ f : Formula, ∃ v : Nat → D, ∀ x, f.realize M (assign v 0 x) ↔
      ∃ hx : Valid M x, p ⟨x,hx⟩ := by
  obtain ⟨f,v,h⟩ := h
  exact ⟨.conj (guard 0) (translate f), fun i => (v i).val, unary_correct h⟩

end Mereology.Paired.CoreRestriction
