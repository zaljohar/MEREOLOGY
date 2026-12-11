import Mereology.AmbientRecursion

namespace Mereology.AmbientFiniteTrees

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N)

open ClassTemplate (val1 val2 val3)
local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4

private def mem (a b : Variable .set Γ) : ClassTemplate N Γ := .atom (.setMem a b)
private def inClass (a : Variable .set Γ) (C : Variable .class Γ) : ClassTemplate N Γ :=
  .atom (.classMem a C)

@[simp] private theorem holds_mem (a b : Variable .set Γ) (v : N.Valuation Γ) :
    (mem a b).holds v ↔ N.mem (v .set a) (v .set b) := ClassTemplate.holds_atom ..

@[simp] private theorem holds_inClass (a : Variable .set Γ) (C : Variable .class Γ)
    (v : N.Valuation Γ) :
    (inClass a C).holds v ↔ N.inClass (v .set a) (v .class C) := ClassTemplate.holds_atom ..

noncomputable def leaf (x : U) : U := T.orderedPair T.ordinalZero.val x

noncomputable def branch (x y : U) : U :=
  T.orderedPair (T.ordinalSucc T.ordinalZero).val (T.orderedPair x y)

theorem leaf_injective : Function.Injective (leaf T) := fun {_ _} h =>
  (T.orderedPair_coordinates (T.orderedPair_spec T.ordinalZero.val _)
    (show N.OrderedPair (leaf T _) T.ordinalZero.val _ from h.symm ▸ T.orderedPair_spec T.ordinalZero.val _)).2

theorem branch_injective {a b c d : U} (h : branch T a b = branch T c d) : a = c ∧ b = d := by
  have p := (T.orderedPair_coordinates
    (T.orderedPair_spec (T.ordinalSucc T.ordinalZero).val (T.orderedPair a b))
    (show N.OrderedPair (branch T a b) (T.ordinalSucc T.ordinalZero).val (T.orderedPair c d) from
      h.symm ▸ T.orderedPair_spec _ _)).2
  exact T.orderedPair_coordinates (T.orderedPair_spec a b) (p.symm ▸ T.orderedPair_spec c d)

theorem leaf_ne_branch (x a b : U) : leaf T x ≠ branch T a b := by
  intro h
  have e := (T.orderedPair_coordinates (T.orderedPair_spec T.ordinalZero.val x)
    (show N.OrderedPair (leaf T x) (T.ordinalSucc T.ordinalZero).val (T.orderedPair a b) from
      h.symm ▸ T.orderedPair_spec _ _)).1
  exact T.ordinalZero_empty _ (e.symm ▸ (T.ordinalSucc_spec T.ordinalZero _).mpr (Or.inr rfl))

/-- The graph of the leaf constructor, with input token first. -/
noncomputable def leafGraph : ClassTemplate N [.set,.set] :=
  (ClassTemplate.pair v2 v0 v1).fix (s := .set) T.ordinalZero.val

theorem leafGraph_correct (a p : U) :
    (leafGraph T).holds (val2 N a p) ↔ p = leaf T a := by
  simp only [leafGraph, ClassTemplate.holds_fix, ClassTemplate.holds_pair, val2,
    TwoSortedModel.Valuation.push]
  exact ⟨fun h => T.orderedPair_unique h (T.orderedPair_spec _ _),
    fun e => e.symm ▸ T.orderedPair_spec _ _⟩

/-- Branch graph with arguments in left-child, right-child, result order. -/
noncomputable def branchGraph : ClassTemplate N [.set,.set,.set] :=
  ((ClassTemplate.pair v0 v2 v3).conj (ClassTemplate.pair v4 v1 v0)).ex .set
    |>.fix (s := .set) (T.ordinalSucc T.ordinalZero).val

theorem branchGraph_correct (a b p : U) :
    (branchGraph T).holds (val3 N a b p) ↔ p = branch T a b := by
  simp only [branchGraph, ClassTemplate.holds_fix, ClassTemplate.holds_ex,
    ClassTemplate.holds_conj, ClassTemplate.holds_pair, val3,
    TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨q, hq, hp⟩
    have e := T.orderedPair_unique hq (T.orderedPair_spec a b)
    exact T.orderedPair_unique (e ▸ hp) (T.orderedPair_spec _ _)
  · rintro rfl
    exact ⟨T.orderedPair a b, T.orderedPair_spec _ _, T.orderedPair_spec _ _⟩

/-- The smallest represented branch-closed class containing the given leaves.
The predicate is impredicative in the ambient class sort. -/
def Closed (P : ClassTemplate N [.set]) (C : Cl) : Prop :=
  (∀ x, P.holds (val1 N x) → N.inClass x C) ∧
  ∀ a b, N.inClass a C → N.inClass b C → N.inClass (branch T a b) C

noncomputable def closedSpec (P : ClassTemplate N [.set]) : ClassTemplate N [.class] :=
  let closure : ClassTemplate N [.set,.set,.set,.class] :=
    (((inClass v2 v3).conj ((inClass v1 v3).conj ((branchGraph T).at3 v2 v1 v0))).imp
      (inClass v0 v3))
  (((P.at1 v0).imp (inClass v0 v1)).all .set).conj
    (((closure.all .set).all .set).all .set)

theorem closedSpec_correct (P : ClassTemplate N [.set]) (C : Cl) :
    (closedSpec T P).holds (val1 N (s := .class) C) ↔ Closed T P C := by
  simp only [closedSpec, Closed, ClassTemplate.holds_all, ClassTemplate.holds_conj,
    ClassTemplate.holds_imp, ClassTemplate.holds_at1, ClassTemplate.holds_at3, holds_inClass,
    val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  exact and_congr Iff.rfl ⟨fun h a b ha hb => h a b _ ⟨ha, hb, (branchGraph_correct T ..).mpr rfl⟩,
    fun h a b p ⟨ha, hb, hp⟩ => ((branchGraph_correct T a b p).mp hp).symm ▸ h a b ha hb⟩

def Tree (P : ClassTemplate N [.set]) (x : U) : Prop :=
  ∀ C, Closed T P C → N.inClass x C

noncomputable def treeSpec (P : ClassTemplate N [.set]) : ClassTemplate N [.set] :=
  (((closedSpec T P).at1 v0).imp (inClass v1 v0)).all .class

theorem treeSpec_correct (P : ClassTemplate N [.set]) (x : U) :
    (treeSpec T P).holds (val1 N x) ↔ Tree T P x := by
  simp only [treeSpec, Tree, ClassTemplate.holds_all, ClassTemplate.holds_imp,
    ClassTemplate.holds_at1, holds_inClass, val1,
    TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  exact forall_congr' fun C => imp_congr (closedSpec_correct T P C) Iff.rfl

theorem tree_base {P : ClassTemplate N [.set]} {x : U} (hx : P.holds (val1 N x)) :
    Tree T P x := fun _ h => h.1 x hx

theorem tree_branch {P : ClassTemplate N [.set]} {a b : U}
    (ha : Tree T P a) (hb : Tree T P b) : Tree T P (branch T a b) :=
  fun C h => h.2 _ _ (ha C h) (hb C h)

theorem tree_cases {P : ClassTemplate N [.set]} {x : U} (hx : Tree T P x) :
    P.holds (val1 N x) ∨ ∃ a b, Tree T P a ∧ Tree T P b ∧ x = branch T a b := by
  let step : ClassTemplate N [.set,.set,.set] :=
    ((treeSpec T P).at1 v1).conj
      (((treeSpec T P).at1 v0).conj ((branchGraph T).at3 v1 v0 v2))
  let S := P.disj ((step.ex .set).ex .set)
  obtain ⟨C,hC⟩ := ClassTemplate.comprehension T S
  have spec (x : U) : N.inClass x C ↔
      P.holds (val1 N x) ∨ ∃ a b, Tree T P a ∧ Tree T P b ∧ x = branch T a b := by
    rw [hC]
    simp only [S, step, ClassTemplate.holds_disj, ClassTemplate.holds_ex, ClassTemplate.holds_at1,
      ClassTemplate.holds_at3, ClassTemplate.holds_conj,
      val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
    exact or_congr Iff.rfl (exists_congr fun a => exists_congr fun b =>
      and_congr (treeSpec_correct T P a)
        (and_congr (treeSpec_correct T P b) (branchGraph_correct T a b x)))
  have inTree (x : U) (h : N.inClass x C) : Tree T P x := by
    rcases (spec x).mp h with h | ⟨a,b,ha,hb,rfl⟩
    · exact tree_base T h
    · exact tree_branch T ha hb
  exact (spec x).mp (hx C
    ⟨fun y hy => (spec y).mpr (Or.inl hy),
     fun a b ha hb => (spec _).mpr (Or.inr ⟨a,b,inTree a ha,inTree b hb,rfl⟩)⟩)

include T in
private theorem union_exists (a b : U) : ∃ c, ∀ x, N.mem x c ↔ N.mem x a ∨ N.mem x b := by
  obtain ⟨p,hp⟩ := T.pairing a b
  obtain ⟨c,hc⟩ := T.union p
  refine ⟨c,fun x => (hc x).trans ⟨?_,?_⟩⟩
  · rintro ⟨y,hy,hx⟩
    rcases (hp y).mp hy with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h | h)
    · exact ⟨a,(hp a).mpr (Or.inl rfl),h⟩
    · exact ⟨b,(hp b).mpr (Or.inr rfl),h⟩

private theorem pair_bound {a b x y p q : U}
    (hp : ∀ z, N.mem z p ↔ ∀ w, N.mem w z → N.mem w a)
    (hq : ∀ z, N.mem z q ↔ ∀ w, N.mem w z → N.mem w p)
    (hx : N.mem x a) (hy : N.mem y a) (hb : N.OrderedPair b x y) :
    N.mem b q := by
  apply (hq b).mpr
  intro z hz
  apply (hp z).mpr
  intro w hw
  rcases (hb z).mp hz with hs | hs
  · exact ((hs w).mp hw).symm ▸ hx
  · rcases (hs w).mp hw with rfl | rfl
    · exact hx
    · exact hy

private noncomputable def branchImageSpec (a : U) : ClassTemplate N [.set] :=
  let body : ClassTemplate N [.set,.set,.set,.set] :=
    ((mem v1 v2).conj (mem v0 v2)).conj ((branchGraph T).at3 v1 v0 v3)
  ((body.ex .set).ex .set).fix (s := .set) a

private theorem branchImageSpec_correct (a p : U) :
    (branchImageSpec T a).holds (val1 N p) ↔
      ∃ x y, N.mem x a ∧ N.mem y a ∧ p = branch T x y := by
  simp only [branchImageSpec, ClassTemplate.holds_fix,
    ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_at3,
    holds_mem, val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain,
    ]
  exact exists_congr fun x => exists_congr fun y =>
    ⟨fun ⟨⟨hx,hy⟩,hp⟩ => ⟨hx,hy,(branchGraph_correct T x y p).mp hp⟩,
     fun ⟨hx,hy,hp⟩ => ⟨⟨hx,hy⟩,(branchGraph_correct T x y p).mpr hp⟩⟩

/-- Branching across an ambient set has a set-sized image. -/
theorem branch_image_exists (a : U) :
    ∃ b, ∀ p, N.mem p b ↔ ∃ x y, N.mem x a ∧ N.mem y a ∧ p = branch T x y := by
  obtain ⟨p,hp⟩ := T.power a
  obtain ⟨q,hq⟩ := T.power p
  let tag := (T.ordinalSucc T.ordinalZero).val
  obtain ⟨s,hs⟩ := T.pairing tag tag
  obtain ⟨u,hu⟩ := union_exists T q s
  obtain ⟨v,hv⟩ := T.power u
  obtain ⟨w,hw⟩ := T.power v
  let F := branchImageSpec T a
  obtain ⟨b,hb⟩ := T.separation F.formula F.values w
  refine ⟨b,fun z => ?_⟩
  have he : N.mem z b ↔ N.mem z w ∧ F.holds (val1 N z) := by
    simpa [ClassTemplate.holds,val1] using hb z
  rw [he, branchImageSpec_correct]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  apply pair_bound hv hw ((hu tag).mpr (Or.inr ((hs tag).mpr (Or.inl rfl)))) _ (T.orderedPair_spec _ _)
  exact (hu _).mpr (Or.inl (pair_bound hp hq hx hy (T.orderedPair_spec x y)))

private def unionMemSpec : ClassTemplate N [.set,.set] :=
  ((mem v1 v0).conj (mem v0 v2)).ex .set

private theorem unionMemSpec_correct (x a : U) :
    (unionMemSpec (N := N)).holds (val2 N x a) ↔ ∃ y, N.mem y a ∧ N.mem x y := by
  simp only [unionMemSpec, ClassTemplate.holds_ex, ClassTemplate.holds_conj, holds_mem,
    val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  exact exists_congr fun _ => and_comm

private noncomputable def stepSpec (base : U) : ClassTemplate N [.set,.set,.set] :=
  let branches : ClassTemplate N [.set,.set,.set,.set,.set,.set,.set] :=
    (((unionMemSpec (N := N)).at2 v1 v5).conj ((unionMemSpec (N := N)).at2 v0 v5)).conj
      ((branchGraph T).at3 v1 v0 v2)
  let body : ClassTemplate N [.set,.set,.set,.set,.set] :=
    ((mem v0 v4).iff
      ((mem v0 v1).disj (((unionMemSpec (N := N)).at2 v0 v3).disj ((branches.ex .set).ex .set))))
  (body.all .set).fix (s := .set) base

private theorem stepSpec_correct (base i prior result : U) :
    (stepSpec T base).holds (val3 N i prior result) ↔
      ∀ x, N.mem x result ↔ N.mem x base ∨ (∃ y, N.mem y prior ∧ N.mem x y) ∨
        ∃ a b, (∃ y, N.mem y prior ∧ N.mem a y) ∧ (∃ y, N.mem y prior ∧ N.mem b y) ∧
          x = branch T a b := by
  simp only [stepSpec, ClassTemplate.holds_fix, ClassTemplate.holds_all,
    ClassTemplate.holds_iff, ClassTemplate.holds_at2, ClassTemplate.holds_at3,
    ClassTemplate.holds_disj, ClassTemplate.holds_conj, ClassTemplate.holds_ex, holds_mem,
    val3, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  exact or_congr Iff.rfl (or_congr (unionMemSpec_correct x prior)
    (exists_congr fun a => exists_congr fun b =>
      ⟨fun ⟨⟨ha,hb⟩,hp⟩ => ⟨(unionMemSpec_correct a prior).mp ha,
        (unionMemSpec_correct b prior).mp hb,(branchGraph_correct T a b x).mp hp⟩,
       fun ⟨ha,hb,hp⟩ => ⟨⟨(unionMemSpec_correct a prior).mpr ha,
        (unionMemSpec_correct b prior).mpr hb⟩,(branchGraph_correct T a b x).mpr hp⟩⟩))

private def ordinalSpec : ClassTemplate N [.set] := .atom (.ordinalSpec v0)

private theorem ordinalSpec_correct (x : U) :
    (ordinalSpec (N := N)).holds (val1 N x) ↔ N.OrdinalSet x :=
  (ClassTemplate.holds_atom ..).trans (ClassFormula.holds_ordinalSpec ..)

include T in
private theorem ordinalLeast (P : ClassTemplate N [.set])
    (h : ∃ x, N.OrdinalSet x ∧ P.holds (val1 N x)) :
    ∃ x, N.OrdinalSet x ∧ P.holds (val1 N x) ∧
      ∀ y, N.mem y x → ¬ P.holds (val1 N y) := by
  obtain ⟨x,hx,hp⟩ := h
  obtain ⟨i,hi,hmin⟩ := ClassTemplate.ordinalPredicate_least T P ⟨⟨x,hx⟩,hp⟩
  refine ⟨i.val,i.property,hi,fun y hy hpy => ?_⟩
  let j : N.Ordinal := ⟨y,T.ordinal_member i.property hy⟩
  have hne : j ≠ i := fun e => T.mem_irrefl i.val ((congrArg Subtype.val e) ▸ hy)
  exact T.mem_irrefl i.val (i.property.1 _ _ (hmin j hpy hne) hy)

private noncomputable def growth (base : U) : AmbientRecursion N where
  node := ordinalSpec
  edge := (mem v0 v1).conj ((ordinalSpec (N := N)).at1 v1)
  result := stepSpec T base
  edge_nodes := by
    intro a b h
    have h' : N.mem a b ∧ N.OrdinalSet b := by
      exact ⟨((ClassTemplate.holds_conj ..).mp h).1,
        (ordinalSpec_correct b).mp ((ClassTemplate.holds_at1 ..).mp ((ClassTemplate.holds_conj ..).mp h).2)⟩
    exact ⟨(ordinalSpec_correct a).mpr (T.ordinal_member h'.2 h'.1),(ordinalSpec_correct b).mpr h'.2⟩
  children := by
    intro y hy
    refine ⟨y,fun x => ?_⟩
    simp only [ClassTemplate.holds_conj, holds_mem, ClassTemplate.holds_at1,
      val2, TwoSortedModel.Valuation.push]
    exact ⟨fun hx => ⟨hx,hy⟩,And.left⟩
  least := by
    intro P h
    obtain ⟨x,hx,hp,hmin⟩ := ordinalLeast T P
      (h.imp fun x hx => ⟨(ordinalSpec_correct x).mp hx.1,hx.2⟩)
    exact ⟨x,(ordinalSpec_correct x).mpr hx,hp,fun y hy => hmin y ((ClassTemplate.holds_conj ..).mp hy).1⟩
  result_unique := by
    intro i prior
    obtain ⟨a,ha⟩ := T.union prior
    obtain ⟨b,hb⟩ := branch_image_exists T a
    obtain ⟨c,hc⟩ := union_exists T a b
    obtain ⟨d,hd⟩ := union_exists T base c
    have h (x : U) := (hd x).trans (or_congr Iff.rfl ((hc x).trans (or_congr (ha x)
      ((hb x).trans (exists_congr fun y => exists_congr fun z =>
        and_congr (ha y) (and_congr (ha z) Iff.rfl))))))
    exact ⟨d,(stepSpec_correct T base i prior d).mpr h,fun y hy =>
      T.extensionality y d (fun x => ((stepSpec_correct T base i prior y).mp hy x).trans (h x).symm)⟩

private noncomputable def level (base : U) (i : N.Ordinal) : U :=
  Classical.choose ((growth T base).value_exists T ((ordinalSpec_correct i.val).mpr i.property))

private theorem level_value (base : U) (i : N.Ordinal) :
    (growth T base).Value i.val (level T base i) :=
  (Classical.choose_spec ((growth T base).value_exists T
    ((ordinalSpec_correct i.val).mpr i.property))).1

private def Earlier (base : U) (i : N.Ordinal) (x : U) : Prop :=
  ∃ j : N.Ordinal, N.mem j.val i.val ∧ N.mem x (level T base j)

private theorem level_spec (base : U) (i : N.Ordinal) (x : U) :
    N.mem x (level T base i) ↔ N.mem x base ∨ Earlier T base i x ∨
      ∃ a b, Earlier T base i a ∧ Earlier T base i b ∧ x = branch T a b := by
  obtain ⟨prior,hprior,hresult⟩ := (growth T base).value_equation T (level_value T base i)
  have he (x : U) : (∃ y, N.mem y prior ∧ N.mem x y) ↔ Earlier T base i x := by
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨z,hz,hv⟩ := (hprior y).mp hy
      have hzi : N.mem z i.val := ((ClassTemplate.holds_conj ..).mp hz).1
      let j : N.Ordinal := ⟨z,T.ordinal_member i.property hzi⟩
      have hEq := (growth T base).value_unique T hv (level_value T base j)
      exact ⟨j,hzi,hEq ▸ hxy⟩
    · rintro ⟨j,hj,hx⟩
      have edge : (growth T base).Child j.val i.val := by
        apply (ClassTemplate.holds_conj ..).mpr
        exact ⟨hj,(ClassTemplate.holds_at1 ..).mpr ((ordinalSpec_correct i.val).mpr i.property)⟩
      exact ⟨level T base j,(hprior _).mpr ⟨j.val,edge,level_value T base j⟩,hx⟩
  exact ((stepSpec_correct T base i.val prior _).mp hresult x).trans
    (or_congr Iff.rfl (or_congr (he x) (exists_congr fun a => exists_congr fun b =>
      and_congr (he a) (and_congr (he b) Iff.rfl))))

private theorem earlier_mono (base : U) {i j : N.Ordinal} {x : U}
    (h : N.mem i.val j.val) (hx : Earlier T base i x) : Earlier T base j x := by
  obtain ⟨k,hk,hm⟩ := hx
  exact ⟨k,j.property.1 _ _ hk h,hm⟩

private theorem at_limit (base : U) (i : N.Ordinal) (hi : T.ordinalFrame.IsLimit i) (x : U) :
    N.mem x (level T base i) ↔ Earlier T base i x := by
  refine ⟨?_,fun h => (level_spec T base i x).mpr (Or.inr (Or.inl h))⟩
  intro hx
  rcases (level_spec T base i x).mp hx with hx | hx | ⟨a,b,ha,hb,rfl⟩
  · obtain ⟨j,hj⟩ := hi.1
    exact ⟨j,hj,(level_spec T base j x).mpr (Or.inl hx)⟩
  · exact hx
  · obtain ⟨j,hj,hja⟩ := ha
    obtain ⟨k,hk,hkb⟩ := hb
    have h (l : N.Ordinal) (hl : N.mem l.val i.val) (ha' : Earlier T base l a)
        (hb' : Earlier T base l b) : Earlier T base i (branch T a b) :=
      ⟨l,hl,(level_spec T base l _).mpr (Or.inr (Or.inr ⟨a,b,ha',hb',rfl⟩))⟩
    rcases T.ordinalFrame.trichotomy j k with hjk | rfl | hkj
    · obtain ⟨l,hkl,hli⟩ := hi.2 k hk
      exact h l hli ⟨j,l.property.1 _ _ hjk hkl,hja⟩ ⟨k,hkl,hkb⟩
    · obtain ⟨l,hjl,hli⟩ := hi.2 j hj
      exact h l hli ⟨j,hjl,hja⟩ ⟨j,hjl,hkb⟩
    · obtain ⟨l,hjl,hli⟩ := hi.2 j hj
      exact h l hli ⟨j,hjl,hja⟩ ⟨k,l.property.1 _ _ hkj hjl,hkb⟩

def setMemSpec (a : U) : ClassTemplate N [.set] :=
  (mem v1 v0).fix (s := .set) a

theorem setMemSpec_correct (a x : U) :
    (setMemSpec (N := N) a).holds (val1 N x) ↔ N.mem x a := by
  simp only [setMemSpec, ClassTemplate.holds_fix, holds_mem, val1, TwoSortedModel.Valuation.push]

/-- Every ambient set of initial leaves is contained in an ambient set
closed under the tagged branch constructor. The recursion uses the
model's own ordinal limit, so external well-foundedness is unnecessary. -/
theorem closed_set_bound (base : U) :
    ∃ bound, (∀ x, N.mem x base → N.mem x bound) ∧
      ∀ a b, N.mem a bound → N.mem b bound → N.mem (branch T a b) bound := by
  let i := T.ordinalFrame.firstLimit
  have hi : T.ordinalFrame.IsLimit i := T.ordinalFrame.firstLimit_limit
  refine ⟨level T base i,fun x hx => (level_spec T base i x).mpr (Or.inl hx),?_⟩
  intro a b ha hb
  exact (level_spec T base i _).mpr (Or.inr (Or.inr
    ⟨a,b,(at_limit T base i hi a).mp ha,(at_limit T base i hi b).mp hb,rfl⟩))

/-- The impredicative tree closure of a set of base leaves is itself a
set. This identifies the ambient set with the exact class closure. -/
theorem tree_set_exists (base : U) :
    ∃ trees, ∀ x, N.mem x trees ↔ Tree T (setMemSpec base) x := by
  obtain ⟨b,hbase,hbranch⟩ := closed_set_bound T base
  obtain ⟨C,hC⟩ := ClassTemplate.comprehension T (setMemSpec b)
  have hCb (x : U) : N.inClass x C ↔ N.mem x b :=
    (hC x).trans (setMemSpec_correct b x)
  have hClosed : Closed T (setMemSpec base) C :=
    ⟨fun x hx => (hCb x).mpr (hbase x ((setMemSpec_correct base x).mp hx)),
     fun a b ha hb => (hCb _).mpr (hbranch a b ((hCb a).mp ha) ((hCb b).mp hb))⟩
  let P := treeSpec T (setMemSpec base)
  obtain ⟨trees,htrees⟩ := T.separation P.formula P.values b
  refine ⟨trees,fun x => ?_⟩
  have h : N.mem x trees ↔ N.mem x b ∧ P.holds (val1 N x) := by
    simpa [ClassTemplate.holds,val1] using htrees x
  exact h.trans ((and_congr Iff.rfl (treeSpec_correct T _ x)).trans
    ⟨And.right,fun hx => ⟨(hCb x).mp (hx C hClosed),hx⟩⟩)

end Mereology.AmbientFiniteTrees
