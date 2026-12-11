import Mereology.AmbientProfileTrees
import Mereology.PairedClassInterpretation

namespace Mereology.AmbientProfileTrees

open OrdinalStages
open ClassTemplate (val1 val2 val3)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4

private def elem (a : Variable .set Γ) (C : Variable .class Γ) : ClassTemplate N Γ :=
  .atom (.classMem a C)

@[simp] private theorem holds_elem (a : Variable .set Γ) (C : Variable .class Γ)
    (v : N.Valuation Γ) : (elem a C).holds v ↔ N.inClass (v .set a) (v .class C) :=
  ClassTemplate.holds_atom ..

private noncomputable def domainSpec : ClassTemplate N [.class] :=
  ((elem v0 v1).ex .set).conj
    (((elem v0 v1).imp ((AmbientFiniteTrees.treeSpec T (leaves T E H A)).at1 v0)).all .set)

private theorem domainSpec_correct (C : Cl) :
    (domainSpec T E H A).holds (val1 N (s := .class) C) ↔
      ∃ X : Aggregate T E H A, X.val = C := by
  simp only [domainSpec, ClassTemplate.holds_conj, ClassTemplate.holds_ex, ClassTemplate.holds_all,
    ClassTemplate.holds_imp, holds_elem, ClassTemplate.holds_at1, val1,
    TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨hna,h⟩
    exact ⟨⟨C,hna,fun x hx => (AmbientFiniteTrees.treeSpec_correct T _ x).mp (h x hx)⟩,rfl⟩
  · rintro ⟨X,rfl⟩
    exact ⟨X.property.1,fun x hx => (AmbientFiniteTrees.treeSpec_correct T _ x).mpr (X.property.2 x hx)⟩

private def partSpec : ClassTemplate N [.class,.class] :=
  ((elem v0 v1).imp (elem v0 v2)).all .set

private theorem partSpec_correct (X Y : Aggregate T E H A) :
    (partSpec (N := N)).holds (val2 N (s := .class) (t := .class) X.val Y.val) ↔
      (model T E H A).part X Y := by
  simp only [partSpec, ClassTemplate.holds_all, ClassTemplate.holds_imp, holds_elem,
    val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  exact Iff.rfl

private noncomputable def copySpec : ClassTemplate N [.class,.class] :=
  let witness : ClassTemplate N [.set,.set,.class,.class] :=
    (elem v0 v2).conj ((AmbientFiniteTrees.leafGraph T).at2 v0 v1)
  (((elem v0 v2).iff (witness.ex .set))).all .set

private theorem copySpec_correct (X : RepresentedProfiles.Aggregate T E H) (Y : Aggregate T E H A) :
    (copySpec T).holds (val2 N (s := .class) (t := .class) X.val Y.val) ↔
      copy T E H A X = Y := by
  simp only [copySpec, ClassTemplate.holds_all, ClassTemplate.holds_iff, ClassTemplate.holds_ex,
    ClassTemplate.holds_conj, ClassTemplate.holds_at2, holds_elem, val2,
    TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  have h (p : U) : (∃ x, N.inClass x X.val ∧
    (AmbientFiniteTrees.leafGraph T).holds (val2 N x p)) ↔
      AmbientTreeAggregates.covers T (leaves T E H A) (copy T E H A X) p :=
    (exists_congr fun x => and_congr Iff.rfl (AmbientFiniteTrees.leafGraph_correct T x p)).trans
      (copy_spec T E H A X p).symm
  exact ⟨fun g => AmbientTreeAggregates.ext T (leaves T E H A) (fun p => ((g p).trans (h p)).symm),
    fun e p => e ▸ (h p).symm⟩

private noncomputable def labelSpec : ClassTemplate N [.class,.class] :=
  let I := RepresentedProfiles.interpretation T E H A
  let body : ClassTemplate N [.class,.class,.class,.class] :=
    ((I.domain.at1 v1).conj (I.domain.at1 v0)).conj
      ((I.labels.at2 v1 v0).conj (((copySpec T).at2 v1 v2).conj ((copySpec T).at2 v0 v3)))
  (body.ex .class).ex .class

private theorem labelSpec_correct (X Y : Aggregate T E H A) :
    (labelSpec T E H A).holds (val2 N (s := .class) (t := .class) X.val Y.val) ↔
      (model T E H A).labels X Y := by
  simp only [labelSpec, ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_at1,
    ClassTemplate.holds_at2, val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  let I := RepresentedProfiles.interpretation T E H A
  constructor
  · rintro ⟨c,d,⟨hc,hd⟩,hcd,hcX,hdY⟩
    obtain ⟨x,rfl⟩ := (I.domain_correct c).mp hc
    obtain ⟨y,rfl⟩ := (I.domain_correct d).mp hd
    exact ⟨x,y,(I.labels_correct x y).mp hcd,(copySpec_correct T E H A x X).mp hcX |>.symm,
      (copySpec_correct T E H A y Y).mp hdY |>.symm⟩
  · rintro ⟨x,y,hxy,rfl,rfl⟩
    exact ⟨x.val,y.val,⟨(I.domain_correct _).mpr ⟨x,rfl⟩,(I.domain_correct _).mpr ⟨y,rfl⟩⟩,
      (I.labels_correct x y).mpr hxy,(copySpec_correct T E H A x _).mpr rfl,
      (copySpec_correct T E H A y _).mpr rfl⟩

private noncomputable def pairSpec : ClassTemplate N [.class,.class,.class] :=
  let body : ClassTemplate N [.set,.set,.set,.class,.class,.class] :=
    ((AmbientFiniteTrees.branchGraph T).at3 v2 v1 v0).conj
      ((RepresentedProfiles.singleton v2 v3).conj
        ((RepresentedProfiles.singleton v1 v4).conj (RepresentedProfiles.singleton v0 v5)))
  ((body.ex .set).ex .set).ex .set

private theorem pairSpec_correct (X Y Q : Aggregate T E H A) :
    (pairSpec T).holds (val3 N (s := .class) (t := .class) (k := .class) X.val Y.val Q.val) ↔
      (model T E H A).pair X Y Q := by
  simp only [pairSpec, ClassTemplate.holds_ex, ClassTemplate.holds_conj,
    ClassTemplate.holds_at3, RepresentedProfiles.holds_singleton,
    val3, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨a,b,p,hp,ha,hb,hq⟩
    exact ⟨a,b,ha,hb,((AmbientFiniteTrees.branchGraph_correct T a b p).mp hp) ▸ hq⟩
  · rintro ⟨a,b,ha,hb,hq⟩
    exact ⟨a,b,_,(AmbientFiniteTrees.branchGraph_correct T a b _).mpr rfl,ha,hb,hq⟩

/-- Interpretation of all three primitive relations in the same ambient
class model, so formulas mentioning branches can use class comprehension. -/
noncomputable def interpretation : Paired.ClassPairInterpretation N (model T E H A) where
  repr := Subtype.val
  injective := Subtype.ext
  domain := domainSpec T E H A
  domain_correct := domainSpec_correct T E H A
  part := partSpec
  part_correct := partSpec_correct T E H A
  labels := labelSpec T E H A
  labels_correct := labelSpec_correct T E H A
  pair := pairSpec T
  pair_correct := pairSpec_correct T E H A

theorem atomic_comprehension (f : Paired.Formula) (v : Nat → Aggregate T E H A)
    (h : ∃ a, (model T E H A).toLanguageStructure.Atom a ∧ f.realize (model T E H A) (assign v 0 a)) :
    ∃ Z, (model T E H A).toLanguageStructure.Fusion
      (fun a => f.realize (model T E H A) (assign v 0 a)) Z := by
  let I := interpretation T E H A
  let body : ClassTemplate N [.class,.set] :=
    (RepresentedProfiles.singleton v1 v0).conj ((I.unaryFormula f v).at1 v0)
  let F := (AmbientFiniteTrees.treeSpec T (leaves T E H A)).conj (body.ex .class)
  have hf (x : U) : F.holds (val1 N x) ↔
      ∃ hx : AmbientFiniteTrees.Tree T (leaves T E H A) x,
        f.realize (model T E H A) (assign v 0 (AmbientTreeAggregates.singleton T (leaves T E H A) hx)) := by
    simp only [F,body,ClassTemplate.holds_conj,ClassTemplate.holds_ex,ClassTemplate.holds_at1,
      RepresentedProfiles.holds_singleton,val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨hx,C,hC,hVal⟩
      have htree := (AmbientFiniteTrees.treeSpec_correct T _ x).mp hx
      let a := AmbientTreeAggregates.singleton T (leaves T E H A) htree
      have e : C = a.val := T.classExtensionality _ _ (fun y => (hC y).trans
        (AmbientTreeAggregates.singleton_covers T _ htree y).symm)
      refine ⟨htree,(I.unary_correct f v a).mp ?_⟩
      change (I.unaryFormula f v).holds (N.noParams.push (s := .class) a.val)
      rw [← e]
      exact hVal
    · rintro ⟨hx,h⟩
      let a := AmbientTreeAggregates.singleton T (leaves T E H A) hx
      exact ⟨(AmbientFiniteTrees.treeSpec_correct T _ x).mpr hx,a.val,
        AmbientTreeAggregates.singleton_covers T _ hx,(I.unary_correct f v a).mpr h⟩
  obtain ⟨a,ha,hfa⟩ := h
  obtain ⟨x,hx,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha
  obtain ⟨Z,hZ⟩ := AmbientTreeAggregates.represent T (leaves T E H A) F
    ⟨x,(hf x).mpr ⟨hx,hfa⟩⟩ (fun x h => ((hf x).mp h).choose)
  refine ⟨Z,fun a => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) h.1
    have ht := (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) hx).mp h
    obtain ⟨_,hval⟩ := (hf x).mp ((hZ x).mp ht)
    exact ⟨h.1,hval⟩
  · rintro ⟨ha,hfA⟩
    obtain ⟨x,hx,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha
    exact (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) hx).mpr
      ((hZ x).mpr ((hf x).mpr ⟨hx,hfA⟩))

private noncomputable def alongCopy (F : ClassTemplate N [.class]) : ClassTemplate N [.class] :=
  ((((domainSpec T E H A).at1 v0).conj ((copySpec T).at2 v1 v0)).conj (F.at1 v0)).ex .class

private theorem alongCopy_correct (F : ClassTemplate N [.class])
    (X : RepresentedProfiles.Aggregate T E H) :
    (alongCopy T E H A F).holds (val1 N (s := .class) X.val) ↔
      F.holds (val1 N (s := .class) (copy T E H A X).val) := by
  simp only [alongCopy, ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_at1,
    ClassTemplate.holds_at2, val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨c,⟨hc,hcopy⟩,hf⟩
    obtain ⟨Y,rfl⟩ := (domainSpec_correct T E H A c).mp hc
    have e := (copySpec_correct T E H A X Y).mp hcopy
    exact e.symm ▸ hf
  · intro h
    exact ⟨(copy T E H A X).val,
      ⟨(domainSpec_correct T E H A _).mpr ⟨_,rfl⟩,(copySpec_correct T E H A X _).mpr rfl⟩,h⟩

private noncomputable def alongCopies (F : ClassTemplate N [.class,.class]) :
    ClassTemplate N [.class,.class] :=
  let body : ClassTemplate N [.class,.class,.class,.class] :=
    (((domainSpec T E H A).at1 v1).conj ((domainSpec T E H A).at1 v0)).conj
      ((((copySpec T).at2 v2 v1).conj ((copySpec T).at2 v3 v0)).conj (F.at2 v1 v0))
  (body.ex .class).ex .class

private theorem alongCopies_correct (F : ClassTemplate N [.class,.class])
    (X Y : RepresentedProfiles.Aggregate T E H) :
    (alongCopies T E H A F).holds (val2 N (s := .class) (t := .class) X.val Y.val) ↔
      F.holds (val2 N (s := .class) (t := .class) (copy T E H A X).val (copy T E H A Y).val) := by
  simp only [alongCopies, ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_at1,
    ClassTemplate.holds_at2, val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨c,d,⟨hc,hd⟩,⟨hcx,hdy⟩,hF⟩
    obtain ⟨C,rfl⟩ := (domainSpec_correct T E H A c).mp hc
    obtain ⟨D,rfl⟩ := (domainSpec_correct T E H A d).mp hd
    have hC := (copySpec_correct T E H A X C).mp hcx
    have hD := (copySpec_correct T E H A Y D).mp hdy
    exact hC.symm ▸ hD.symm ▸ hF
  · intro h
    exact ⟨(copy T E H A X).val,(copy T E H A Y).val,
      ⟨(domainSpec_correct T E H A _).mpr ⟨_,rfl⟩,(domainSpec_correct T E H A _).mpr ⟨_,rfl⟩⟩,
      ⟨(copySpec_correct T E H A X _).mpr rfl,(copySpec_correct T E H A Y _).mpr rfl⟩,h⟩

noncomputable def payloadSelector (f : Paired.Formula) (v : Nat → Aggregate T E H A) :
    ClassTemplate N [.set] :=
  RepresentedProfiles.onContents T E H A (alongCopy T E H A
    ((interpretation T E H A).unaryFormula f v))

theorem payloadSelector_correct (f : Paired.Formula) (v : Nat → Aggregate T E H A)
    (q : N.Ordinal × U) :
    (payloadSelector T E H A f v).holds (val1 N (E.encode q)) ↔
      ∃ a : Label H, a.val = q ∧ f.realize (model T E H A)
        (assign v 0 (copy T E H A ((RepresentedProfiles.aggregates T E H A).contents a))) := by
  unfold payloadSelector
  refine (RepresentedProfiles.onContents_correct T E H A _ q).trans (exists_congr fun a =>
    and_congr Iff.rfl ?_)
  exact (alongCopy_correct T E H A _ _).trans ((interpretation T E H A).unary_correct f v _)

noncomputable def ordinalSelector (f : Paired.Formula) (v : Nat → Aggregate T E H A) :
    ClassTemplate N [.set,.set] :=
  RepresentedProfiles.onContentsMarker T E H A (alongCopies T E H A
    ((interpretation T E H A).binaryFormula f v))

theorem ordinalSelector_correct (f : Paired.Formula) (v : Nat → Aggregate T E H A)
    (q : N.Ordinal × U) (y : U) :
    (ordinalSelector T E H A f v).holds (val2 N (E.encode q) y) ↔
      ∃ (a : Label H) (i : N.Ordinal), a.val = q ∧ y = i.val ∧ f.realize (model T E H A)
        (assign (assign v 0 (copy T E H A ((RepresentedProfiles.aggregates T E H A).contents a)))
          1 (marker T E H A i)) := by
  unfold ordinalSelector
  refine (RepresentedProfiles.onContentsMarker_correct T E H A _ q y).trans
    (exists_congr fun a => exists_congr fun i => and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact (alongCopies_correct T E H A _ _ _).trans ((interpretation T E H A).binary_correct f v _ _)

end Mereology.AmbientProfileTrees
