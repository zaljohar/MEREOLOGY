import Mereology.OperationalNames
import Mereology.ClassTemplates

namespace Mereology.OperationalRudimentary

open TwoSortedSetAxioms

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4

private def someIn (s : Variable .set Γ) (p : ClassFormula (.set :: Γ)) : ClassFormula Γ :=
  .ex .set (.conj (.setMem v0 s.succ) p)

private def allIn (s : Variable .set Γ) (p : ClassFormula (.set :: Γ)) : ClassFormula Γ :=
  .all .set (.imp (.setMem v0 s.succ) p)

private def singleton (s a : Variable .set Γ) : ClassFormula Γ :=
  .conj (.setMem a s) (allIn s (.setEq v0 a.succ))

private def two (s a b : Variable .set Γ) : ClassFormula Γ :=
  .conj (.conj (.setMem a s) (.setMem b s))
    (allIn s (.disj (.setEq v0 a.succ) (.setEq v0 b.succ)))

private def ordered (p a b : Variable .set Γ) : ClassFormula Γ :=
  .conj
    (.conj (someIn p (singleton v0 a.succ)) (someIn p (two v0 a.succ b.succ)))
    (allIn p (.disj (singleton v0 a.succ) (two v0 a.succ b.succ)))

private def edge (r a b : Variable .set Γ) : ClassFormula Γ :=
  someIn r (ordered v0 a.succ b.succ)

def Edge (N : TwoSortedModel U Cl) (r a b : U) : Prop :=
  ∃ p, N.mem p r ∧ (∀ z, N.mem z p ↔
    (∀ w, N.mem w z ↔ w = a) ∨ (∀ w, N.mem w z ↔ w = a ∨ w = b))

private theorem holds_singleton (v : N.Valuation Γ) (s a : Variable .set Γ) :
    (singleton s a).holds N v ↔ ∀ w, N.mem w (v .set s) ↔ w = v .set a := by
  change (_ ∧ ∀ w, N.mem w (v .set s) → w = v .set a) ↔ _
  exact ⟨fun ⟨ha,hu⟩ w => ⟨hu w,fun e => e.symm ▸ ha⟩,fun h => ⟨(h _).mpr rfl,fun w => (h w).mp⟩⟩

private theorem holds_two (v : N.Valuation Γ) (s a b : Variable .set Γ) :
    (two s a b).holds N v ↔ ∀ w, N.mem w (v .set s) ↔ w = v .set a ∨ w = v .set b := by
  change ((_ ∧ _) ∧ ∀ w, N.mem w (v .set s) → w = v .set a ∨ w = v .set b) ↔ _
  constructor
  · rintro ⟨⟨ha,hb⟩,hu⟩ w
    exact ⟨hu w, fun e => e.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩
  · intro h
    exact ⟨⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl)⟩,fun w => (h w).mp⟩

private theorem holds_edge (T : TwoSortedSetAxioms N)
    (v : N.Valuation Γ) (r a b : Variable .set Γ) :
    (edge r a b).holds N v ↔ Edge N (v .set r) (v .set a) (v .set b) := by
  simp only [edge, someIn, ordered, allIn, ClassFormula.holds, holds_singleton, holds_two,
    TwoSortedModel.Valuation.push, TwoSortedModel.domain, Edge]
  constructor
  · rintro ⟨p,hp,⟨⟨s,hs,hsa⟩,⟨t,ht,htab⟩⟩,hu⟩
    refine ⟨p,hp,fun z => ⟨hu z,?_⟩⟩
    rintro (hz | hz)
    · exact (T.extensionality z s (fun w => (hz w).trans (hsa w).symm)).symm ▸ hs
    · exact (T.extensionality z t (fun w => (hz w).trans (htab w).symm)).symm ▸ ht
  · rintro ⟨p,hp,hu⟩
    obtain ⟨s,hs⟩ := T.pairing (v .set a) (v .set a)
    obtain ⟨t,ht⟩ := T.pairing (v .set a) (v .set b)
    have hs' (w : U) : N.mem w s ↔ w = v .set a := (hs w).trans (by simp)
    exact ⟨p,hp,⟨⟨s,(hu s).mpr (.inl hs'),hs'⟩,⟨t,(hu t).mpr (.inr ht),ht⟩⟩,
      fun z => (hu z).mp⟩

private def fibre (s h e x : Variable .set Γ) : ClassFormula Γ :=
  .conj (.conj (.setMem e s) (.setMem x s)) (edge h x e)

private def occupied (s r x : Variable .set Γ) : ClassFormula Γ :=
  someIn s (edge r.succ v0 x.succ)

private def mixed (s h r c : Variable .set Γ) : ClassFormula Γ :=
  someIn s (someIn s.succ (someIn s.succ.succ (someIn s.succ.succ.succ
    (.conj (fibre s.succ.succ.succ.succ h.succ.succ.succ.succ v1 v3)
      (.conj (fibre s.succ.succ.succ.succ h.succ.succ.succ.succ v0 v2)
        (.conj (.neg (.setEq v1 v0))
          (.conj (edge r.succ.succ.succ.succ v3 c.succ.succ.succ.succ)
            (edge r.succ.succ.succ.succ v2 c.succ.succ.succ.succ))))))))

private def tag (s h r e z x : Variable .set Γ) : ClassFormula Γ :=
  .conj (.setMem x s) (someIn s (someIn s.succ
    (.conj (fibre s.succ.succ h.succ.succ e.succ.succ v1)
      (.conj (mixed s.succ.succ h.succ.succ r.succ.succ v1)
        (.conj (fibre s.succ.succ h.succ.succ z.succ.succ v0)
          (.conj (.neg (.setEq x.succ.succ v0))
            (edge r.succ.succ x.succ.succ v1)))))))

inductive Operation where
  | typeFibre
  | emptyFibre
  | nonemptyFibre
  | tagRead

/-- The open variable is the output candidate. The parameters are the stage,
type relation, membership relation, carrier type, and root type. -/
def selector : Operation → ClassFormula [.set,.set,.set,.set,.set,.set]
  | .typeFibre => fibre v1 v2 v4 v0
  | .emptyFibre => .conj (fibre v1 v2 v4 v0) (.neg (occupied v1 v3 v0))
  | .nonemptyFibre => .conj (fibre v1 v2 v4 v0) (occupied v1 v3 v0)
  | .tagRead => tag v1 v2 v3 v4 v5 v0

/-- The membership-language fragment with set-bounded quantifiers. -/
inductive Bounded : {Γ : List Kind} → ClassFormula Γ → Prop
  | eq (a b : Variable .set Γ) : Bounded (.setEq a b)
  | mem (a b : Variable .set Γ) : Bounded (.setMem a b)
  | and {p q : ClassFormula Γ} : Bounded p → Bounded q → Bounded (.conj p q)
  | or {p q : ClassFormula Γ} : Bounded p → Bounded q → Bounded (.disj p q)
  | not {p : ClassFormula Γ} : Bounded p → Bounded (.neg p)
  | any (s : Variable .set Γ) {p} : Bounded p → Bounded (someIn s p)
  | every (s : Variable .set Γ) {p} : Bounded p → Bounded (allIn s p)

private theorem edge_bounded (r a b : Variable .set Γ) : Bounded (edge r a b) := by
  unfold edge ordered singleton two
  repeat first | apply Bounded.any | apply Bounded.every | apply Bounded.and |
    apply Bounded.or | apply Bounded.eq | apply Bounded.mem

/-- All four selectors use only set-bounded quantification. -/
theorem selector_bounded (op : Operation) : Bounded (selector op) := by
  cases op <;> unfold selector <;> unfold tag mixed occupied fibre
  all_goals
    repeat first | apply edge_bounded | apply Bounded.any | apply Bounded.and |
      apply Bounded.not | apply Bounded.eq | apply Bounded.mem

variable (N)

def Fibre (s h e x : U) : Prop := N.mem e s ∧ N.mem x s ∧ Edge N h x e
def Occupied (s r x : U) : Prop := ∃ y, N.mem y s ∧ Edge N r y x
def Mixed (s h r c : U) : Prop :=
  ∃ a b e f, Fibre N s h e a ∧ Fibre N s h f b ∧ e ≠ f ∧ Edge N r a c ∧ Edge N r b c

def Output (op : Operation) (s h r e z x : U) : Prop :=
  match op with
  | .typeFibre => Fibre N s h e x
  | .emptyFibre => Fibre N s h e x ∧ ¬ Occupied N s r x
  | .nonemptyFibre => Fibre N s h e x ∧ Occupied N s r x
  | .tagRead => N.mem x s ∧ ∃ c a, Fibre N s h e c ∧ Mixed N s h r c ∧
      Fibre N s h z a ∧ x ≠ a ∧ Edge N r x c

variable {N}

private theorem holds_fibre (T : TwoSortedSetAxioms N) (v : N.Valuation Γ) (s h e x : Variable .set Γ) :
    (fibre s h e x).holds N v ↔ Fibre N (v .set s) (v .set h) (v .set e) (v .set x) := by
  simp only [fibre, Fibre, ClassFormula.holds, holds_edge T]
  exact and_assoc

private theorem holds_occupied (T : TwoSortedSetAxioms N) (v : N.Valuation Γ) (s r x : Variable .set Γ) :
    (occupied s r x).holds N v ↔ Occupied N (v .set s) (v .set r) (v .set x) := by
  simp only [occupied, someIn, ClassFormula.holds, holds_edge T]
  rfl

private theorem holds_mixed (T : TwoSortedSetAxioms N) (v : N.Valuation Γ) (s h r c : Variable .set Γ) :
    (mixed s h r c).holds N v ↔ Mixed N (v .set s) (v .set h) (v .set r) (v .set c) := by
  simp only [mixed, someIn, ClassFormula.holds, holds_fibre T, holds_edge T, Mixed,
    TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨a, _, b, _, e, _, f, _, ha, hb, hn, h1, h2⟩
    exact ⟨a,b,e,f,ha,hb,hn,h1,h2⟩
  · rintro ⟨a,b,e,f,ha,hb,hn,h1,h2⟩
    exact ⟨a,ha.2.1,b,hb.2.1,e,ha.1,f,hb.1,ha,hb,hn,h1,h2⟩

private theorem holds_tag (T : TwoSortedSetAxioms N) (v : N.Valuation Γ) (s h r e z x : Variable .set Γ) :
    (tag s h r e z x).holds N v ↔ Output N .tagRead
      (v .set s) (v .set h) (v .set r) (v .set e) (v .set z) (v .set x) := by
  simp only [tag, someIn, ClassFormula.holds, holds_fibre T, holds_edge T, holds_mixed T, Output,
    TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨hx,c,_,a,_,hc,hm,ha,hn,he⟩
    exact ⟨hx,c,a,hc,hm,ha,hn,he⟩
  · rintro ⟨hx,c,a,hc,hm,ha,hn,he⟩
    exact ⟨hx,c,hc.2.1,a,ha.2.1,hc,hm,ha,hn,he⟩

private def params (s h r e z : U) : N.Valuation [.set,.set,.set,.set,.set] :=
  ((((N.noParams.push (s := .set) z).push (s := .set) e).push (s := .set) r).push
    (s := .set) h).push (s := .set) s

theorem selector_correct (T : TwoSortedSetAxioms N) (op : Operation) (s h r e z x : U) :
    (selector op).holds N ((params (N := N) s h r e z).push (s := .set) x) ↔
      Output N op s h r e z x := by
  cases op <;> simp only [selector, ClassFormula.holds, holds_fibre T, holds_occupied T, holds_tag T]
  all_goals rfl

theorem output_supported (op : Operation) (s h r e z x : U)
    (ho : Output N op s h r e z x) : N.mem x s := by
  cases op
  · exact ho.2.1
  · exact ho.1.2.1
  · exact ho.1.2.1
  · exact ho.1

/-- Each operation returns the subset selected by its bounded stage search. -/
theorem computes (T : TwoSortedSetAxioms N) (op : Operation) (s h r e z : U) :
    ExistsUnique (fun y => ∀ x, N.mem x y ↔ Output N op s h r e z x) := by
  obtain ⟨y,hy⟩ := T.separation (selector op) (params s h r e z) s
  have hy' (x : U) : N.mem x y ↔ Output N op s h r e z x :=
    (hy x).trans ⟨fun hp => (selector_correct T op s h r e z x).mp hp.2,
      fun hp => ⟨output_supported op s h r e z x hp,(selector_correct T op s h r e z x).mpr hp⟩⟩
  exact ⟨y,hy',fun w hw => T.extensionality w y fun x => (hw x).trans (hy' x).symm⟩

section StageComputation

variable {D : Type u} {M : Paired.Structure D} {t : D}

/-- Set codes for a stage and its two relations. The type and membership
relations are stored as sets of ordinary Kuratowski pairs. -/
structure StageData (N : TwoSortedModel U Cl) (M : Paired.Structure D) (t : D) where
  support : U
  types : U
  membership : U
  encode : {x // M.Stage t x} → {x // N.mem x support}
  injective : Function.Injective encode
  surjective : Function.Surjective encode
  type_spec : ∀ x e, Edge N types (encode x).val (encode e).val ↔
    M.toLanguageStructure.HasType x.val e.val
  member_spec : ∀ x y, Edge N membership (encode x).val (encode y).val ↔
    M.toLanguageStructure.Member x.val y.val

namespace StageData
variable (S : StageData N M t)

theorem fibre_iff (e x : {x // M.Stage t x}) :
    Fibre N S.support S.types (S.encode e).val (S.encode x).val ↔ M.TypeFibre t e.val x.val :=
  ⟨fun h => ⟨e.property,x.property,(S.type_spec x e).mp h.2.2⟩,
    fun h => ⟨(S.encode e).property,(S.encode x).property,(S.type_spec x e).mpr h.2.2⟩⟩

private theorem occupied_iff (x : {x // M.Stage t x}) :
    Occupied N S.support S.membership (S.encode x).val ↔ M.Occupied t x.val := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨y,hy⟩ := S.surjective ⟨u,hu⟩
    exact ⟨y.val,y.property,(S.member_spec y x).mp (by simpa only [hy] using h)⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨(S.encode ⟨y,hy⟩).val,(S.encode ⟨y,hy⟩).property,(S.member_spec ⟨y,hy⟩ x).mpr h⟩

private theorem mixed_iff (c : {x // M.Stage t x}) :
    Mixed N S.support S.types S.membership (S.encode c).val ↔ M.StageMixed t c.val := by
  constructor
  · rintro ⟨a,b,e,f,ha,hb,hn,h1,h2⟩
    obtain ⟨A,hA⟩ := S.surjective ⟨a,ha.2.1⟩
    obtain ⟨B,hB⟩ := S.surjective ⟨b,hb.2.1⟩
    obtain ⟨E,hE⟩ := S.surjective ⟨e,ha.1⟩
    obtain ⟨F,hF⟩ := S.surjective ⟨f,hb.1⟩
    refine ⟨A.val,B.val,E.val,F.val,(S.fibre_iff E A).mp (by simpa only [hE,hA] using ha),
      (S.fibre_iff F B).mp (by simpa only [hF,hB] using hb),?_,
      (S.member_spec A c).mp (by simpa only [hA] using h1),
      (S.member_spec B c).mp (by simpa only [hB] using h2)⟩
    intro eq
    have eq' : E = F := Subtype.ext eq
    exact hn (congrArg Subtype.val (hE.symm.trans ((congrArg S.encode eq').trans hF)))
  · rintro ⟨a,b,e,f,ha,hb,hn,h1,h2⟩
    let A : {x // M.Stage t x} := ⟨a,ha.2.1⟩
    let B : {x // M.Stage t x} := ⟨b,hb.2.1⟩
    let E : {x // M.Stage t x} := ⟨e,ha.1⟩
    let F : {x // M.Stage t x} := ⟨f,hb.1⟩
    exact ⟨(S.encode A).val,(S.encode B).val,(S.encode E).val,(S.encode F).val,
      (S.fibre_iff E A).mpr ha,(S.fibre_iff F B).mpr hb,
      fun eq => hn (congrArg Subtype.val (S.injective (Subtype.ext eq))),
      (S.member_spec A c).mpr h1,(S.member_spec B c).mpr h2⟩

def MereoOutput (op : Operation) (e z x : D) : Prop :=
  match op with
  | .typeFibre => M.TypeFibre t e x
  | .emptyFibre => M.EmptyFibre t e x
  | .nonemptyFibre => M.NonemptyFibre t e x
  | .tagRead => M.TagRead t e z x

theorem output_iff (op : Operation) (e z x : {x // M.Stage t x}) :
    Output N op S.support S.types S.membership (S.encode e).val (S.encode z).val (S.encode x).val ↔
      MereoOutput (M := M) (t := t) op e.val z.val x.val := by
  cases op with
  | typeFibre => exact S.fibre_iff e x
  | emptyFibre => exact and_congr (S.fibre_iff e x) (not_congr (S.occupied_iff x))
  | nonemptyFibre => exact and_congr (S.fibre_iff e x) (S.occupied_iff x)
  | tagRead =>
    change (N.mem (S.encode x).val S.support ∧ ∃ c a,
      Fibre N S.support S.types (S.encode e).val c ∧ Mixed N S.support S.types S.membership c ∧
      Fibre N S.support S.types (S.encode z).val a ∧ (S.encode x).val ≠ a ∧
      Edge N S.membership (S.encode x).val c) ↔ M.TagRead t e.val z.val x.val
    constructor
    · rintro ⟨_,c,a,hc,hm,ha,hn,he⟩
      obtain ⟨C,hC⟩ := S.surjective ⟨c,hc.2.1⟩
      obtain ⟨A,hA⟩ := S.surjective ⟨a,ha.2.1⟩
      refine ⟨x.property,C.val,A.val,(S.fibre_iff e C).mp (by simpa only [hC] using hc),
        (S.mixed_iff C).mp (by simpa only [hC] using hm),
        (S.fibre_iff z A).mp (by simpa only [hA] using ha),?_,
        (S.member_spec x C).mp (by simpa only [hC] using he)⟩
      intro eq
      exact hn (congrArg Subtype.val ((congrArg S.encode (Subtype.ext eq)).trans hA))
    · rintro ⟨_,c,a,hc,hm,ha,hn,he⟩
      let C : {x // M.Stage t x} := ⟨c,hc.2.1⟩
      let A : {x // M.Stage t x} := ⟨a,ha.2.1⟩
      exact ⟨(S.encode x).property,(S.encode C).val,(S.encode A).val,
        (S.fibre_iff e C).mpr hc,(S.mixed_iff C).mpr hm,(S.fibre_iff z A).mpr ha,
        fun eq => hn (congrArg Subtype.val (S.injective (Subtype.ext eq))),
        (S.member_spec x C).mpr he⟩

theorem computes_stage (T : TwoSortedSetAxioms N) (op : Operation)
    (e z : {x // M.Stage t x}) :
    ∃ y, ∀ x : {x // M.Stage t x}, N.mem (S.encode x).val y ↔
        MereoOutput (M := M) (t := t) op e.val z.val x.val := by
  obtain ⟨y,hy,_⟩ := computes T op S.support S.types S.membership
    (S.encode e).val (S.encode z).val
  exact ⟨y,fun x => (hy _).trans (S.output_iff op e z x)⟩

theorem computes_singleton (T : TwoSortedSetAxioms N) (op : Operation)
    (e z x : {y // M.Stage t y})
    (h : ∀ y, MereoOutput (M := M) (t := t) op e.val z.val y ↔ y = x.val) :
    ∃ result, (∀ u, N.mem u result ↔ Output N op S.support S.types S.membership
      (S.encode e).val (S.encode z).val u) ∧
      ∀ u, N.mem u result ↔ u = (S.encode x).val := by
  obtain ⟨result,hr,_⟩ := computes T op S.support S.types S.membership
    (S.encode e).val (S.encode z).val
  refine ⟨result,hr,fun u => ⟨?_,?_⟩⟩
  · intro hu
    have hout := (hr u).mp hu
    have hs := output_supported op S.support S.types S.membership
      (S.encode e).val (S.encode z).val u hout
    obtain ⟨y,hy⟩ := S.surjective ⟨u,hs⟩
    have hm := (S.output_iff op e z y).mp (by simpa only [hy] using hout)
    obtain rfl : y = x := Subtype.ext ((h y.val).mp hm)
    exact congrArg Subtype.val hy.symm
  · rintro rfl
    exact (hr _).mpr ((S.output_iff op e z x).mpr ((h x.val).mpr rfl))

end StageData
/-- An actual ON witness becomes a singleton result of a bounded selector
whenever the stage support and its relations are given as sets. -/
theorem name_computes (T : TwoSortedSetAxioms N) (B : Paired.BaseTheory M) {x : D}
    (S : ∀ q, Nonempty (StageData N M q)) (h : M.OperationalName x) :
    ∃ (q : D) (stage : StageData N M q) (e z y : {u // M.Stage q u})
      (op : Operation) (result : U), y.val = x ∧
      (∀ u, N.mem u result ↔ Output N op stage.support stage.types stage.membership
        (stage.encode e).val (stage.encode z).val u) ∧
      ∀ u, N.mem u result ↔ u = (stage.encode y).val := by
  obtain ⟨q,e,z,_,he,hz,het,hzt,hx,hName⟩ := h
  obtain ⟨stage⟩ := S q
  let E : {u // M.Stage q u} := ⟨e,Paired.BaseTheory.stage_of_atom ((B.stageAtom_type he).mpr het)⟩
  let Z : {u // M.Stage q u} := ⟨z,Paired.BaseTheory.stage_of_atom ((B.stageAtom_type hz.1).mpr hzt)⟩
  let X : {u // M.Stage q u} := ⟨x,hx⟩
  have hOp : ∃ op, ∀ y, StageData.MereoOutput (M := M) (t := q) op e z y ↔ y = x := by
    rcases hName with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | h
    · exact ⟨.typeFibre,h⟩
    · exact ⟨.emptyFibre,h⟩
    · exact ⟨.nonemptyFibre,h⟩
    · exact ⟨.tagRead,h⟩
  obtain ⟨op,hop⟩ := hOp
  obtain ⟨result,hr,hs⟩ := stage.computes_singleton T op E Z X hop
  exact ⟨q,stage,E,Z,X,op,result,rfl,hr,hs⟩

end StageComputation

end Mereology.OperationalRudimentary
