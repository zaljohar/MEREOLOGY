import Mereology.AmbientTransitive
import Mereology.RepresentedProfiles

namespace Mereology

open OrdinalStages ClassTemplate

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (K : RepresentedProfiles.Admission T E H)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3

namespace GradedValues

noncomputable section

set_option quotPrecheck false

def live : ClassTemplate N [.set] :=
  (ClassTemplate.atom (.classMem v1 v0)).fix (s := .class) K.valid

theorem live_iff (z : U) :
    (live T E H K).holds (val1 N (s := .set) z) ↔ ∃ a : Label H, z = E.encode a.val := by
  simp only [live,holds_fix,holds_atom,ClassFormula.holds,val1,TwoSortedModel.Valuation.push]
  constructor
  · intro h
    obtain ⟨q,rfl⟩ := E.surjective z
    exact ⟨⟨q,(K.correct q).mp h⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact (K.correct _).mpr a.property

def grade : ClassTemplate N [.set,.set] :=
  ((E.graph.at3 v2 v0 v1).ex .set)

theorem grade_iff (a : N.Ordinal × U) (i : U) :
    (grade E).holds (val2 N (s := .set) (t := .set) (E.encode a) i) ↔ i = a.1.val := by
  simp only [grade,holds_ex,E.graph_at,val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact ⟨fun ⟨p,j,hi,he⟩ => hi.trans (congrArg (fun q : N.Ordinal × U => q.1.val)
      (E.injective he).symm),fun h => ⟨a.2,a.1,h,rfl⟩⟩

def child : ClassTemplate N [.set,.set] :=
  ((live T E H K).at1 v1).conj
    ((((E.graph.at3 v1 v0 v3).conj (.atom (.setMem v2 v0))).ex .set).ex .set)

theorem child_iff (x y : U) :
    (child T E H K).holds (val2 N (s := .set) (t := .set) x y) ↔
      ∃ b : Label H, y = E.encode b.val ∧ N.mem x b.val.2 := by
  simp only [child,holds_conj,holds_ex,holds_at1,E.graph_at,holds_atom,ClassFormula.holds,
    val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨h,_,p,⟨j,_,e⟩,hp⟩
    have hb := (live_iff T E H K y).mp h
    obtain ⟨b,eb⟩ := hb
    have eq := E.injective (eb.symm.trans e)
    exact ⟨b,eb,(congrArg Prod.snd eq).symm ▸ hp⟩
  · rintro ⟨b,rfl,hb⟩
    exact ⟨(live_iff T E H K _).mpr ⟨b,rfl⟩,b.val.1.val,b.val.2,⟨b.val.1,rfl,rfl⟩,hb⟩

private def result : ClassTemplate N [.set,.set,.set] :=
  (((grade E).at2 v1 v0).conj (ClassTemplate.pair v3 v0 v2)).ex .set

theorem result_iff (a : N.Ordinal × U) (b y : U) :
    (result E).holds (val3 N (s := .set) (t := .set) (k := .set) (E.encode a) b y) ↔
      N.OrderedPair y a.1.val b := by
  simp only [result,holds_ex,holds_conj,holds_at2,holds_pair,val3,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact ⟨fun ⟨x,hx,h⟩ => (grade_iff E a x).mp hx ▸ h,
    fun h => ⟨a.1.val,(grade_iff E a _).mpr rfl,h⟩⟩

def gradeProjection (p : ClassTemplate N [.set]) : ClassTemplate N [.set] :=
  (((live T E H K).at1 v0).conj (((grade E).at2 v0 v1).conj (p.at1 v0))).ex .set

theorem gradeProjection_iff (p : ClassTemplate N [.set]) (i : N.Ordinal) :
    (gradeProjection T E H K p).holds (val1 N (s := .set) i.val) ↔
      ∃ a : Label H, i = a.val.1 ∧ p.holds (val1 N (s := .set) (E.encode a.val)) := by
  simp only [gradeProjection,holds_ex,holds_conj,holds_at1,holds_at2,val1,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨x,hx,hi,hp⟩
    obtain ⟨a,rfl⟩ := (live_iff T E H K x).mp hx
    exact ⟨a,Subtype.ext ((grade_iff E a.val i.val).mp hi),hp⟩
  · rintro ⟨a,rfl,hp⟩
    exact ⟨E.encode a.val,(live_iff T E H K _).mpr ⟨a,rfl⟩,
      (grade_iff E a.val _).mpr rfl,hp⟩

def recursion : AmbientRecursion N where
  node := live T E H K
  edge := child T E H K
  result := result E
  edge_nodes x y h := by
    obtain ⟨b,rfl,hb⟩ := (child_iff T E H K x y).mp h
    obtain ⟨q,rfl⟩ := E.surjective x
    exact ⟨(live_iff T E H K _).mpr ⟨⟨q,(H.member_earlier b.property hb).2⟩,rfl⟩,
      (live_iff T E H K _).mpr ⟨b,rfl⟩⟩
  children y hy := by
    obtain ⟨b,rfl⟩ := (live_iff T E H K y).mp hy
    refine ⟨b.val.2,fun x => ⟨fun h => (child_iff T E H K x _).mpr ⟨b,rfl,h⟩,?_⟩⟩
    rintro h
    obtain ⟨a,e,h⟩ := (child_iff T E H K x _).mp h
    exact (congrArg Prod.snd (E.injective e)).symm ▸ h
  least p hex := by
    obtain ⟨x,hx,hp⟩ := hex
    obtain ⟨a,rfl⟩ := (live_iff T E H K x).mp hx
    obtain ⟨i,hi,hmin⟩ := ClassTemplate.ordinalPredicate_least T (gradeProjection T E H K p)
      ⟨a.val.1,(gradeProjection_iff T E H K p _).mpr ⟨a,rfl,hp⟩⟩
    obtain ⟨b,rfl,hb⟩ := (gradeProjection_iff T E H K p i).mp hi
    refine ⟨E.encode b.val,(live_iff T E H K _).mpr ⟨b,rfl⟩,hb,?_⟩
    intro y hy hpy
    obtain ⟨b',e,hm⟩ := (child_iff T E H K y _).mp hy
    have eb : b = b' := Subtype.ext (E.injective e)
    subst b'
    obtain ⟨q,rfl⟩ := E.surjective y
    obtain ⟨h,ha⟩ := H.member_earlier b.property hm
    have hn : q.1 ≠ b.val.1 := fun e => T.mem_irrefl _ (e ▸ h)
    exact T.mem_asymm h (hmin q.1
      ((gradeProjection_iff T E H K p _).mpr ⟨⟨q,ha⟩,rfl,hpy⟩) hn)
  result_unique x b := by
    obtain ⟨q,rfl⟩ := E.surjective x
    exact ⟨T.orderedPair q.1.val b,(result_iff E q b _).mpr (T.orderedPair_spec _ _),
      fun y h => T.orderedPair_unique ((result_iff E q b y).mp h) (T.orderedPair_spec _ _)⟩

local notation "RG" => (recursion T E H K)

def solution : Cl := ((RG).solution T).choose

theorem solution_correct (a : Label H) :
    ∃! y, TwoSortedSetAxioms.ClassRelation N (solution T E H K) (E.encode a.val) y :=
  ((RG).solution T).choose_spec.2.1 _ ((live_iff T E H K _).mpr ⟨a,rfl⟩)

def value (a : Label H) : U := (solution_correct T E H K a).choose

theorem solution_iff (a : Label H) (y : U) :
    TwoSortedSetAxioms.ClassRelation N (solution T E H K) (E.encode a.val) y ↔ y = value T E H K a :=
  ⟨(solution_correct T E H K a).choose_spec.2 y,
    fun h => h.symm ▸ (solution_correct T E H K a).choose_spec.1⟩

theorem value_eqn (a : Label H) :
    ∃ b, N.OrderedPair (value T E H K a) a.val.1.val b ∧
      ∀ z, N.mem z b ↔ ∃ c : Label H, N.mem (E.encode c.val) a.val.2 ∧ z = value T E H K c := by
  have h := (solution_iff T E H K a _).mpr rfl
  obtain ⟨_,_,b,hb,hr⟩ := ((RG).solution T).choose_spec.1 _ _ h
  refine ⟨b,(result_iff E a.val b _).mp hr,fun z => (hb z).trans ?_⟩
  constructor
  · rintro ⟨u,hu,hv⟩
    obtain ⟨a',e,hm⟩ := (child_iff T E H K u _).mp hu
    have eq : a = a' := Subtype.ext (E.injective e)
    subst a'
    obtain ⟨q,rfl⟩ := E.surjective u
    let c : Label H := ⟨q,(H.member_earlier a.property hm).2⟩
    exact ⟨c,hm,(solution_iff T E H K c z).mp hv⟩
  · rintro ⟨c,hc,he⟩
    exact ⟨E.encode c.val,(child_iff T E H K _ _).mpr ⟨a,rfl,hc⟩,
      (solution_iff T E H K c z).mpr he⟩

theorem injective {a b : Label H} (h : value T E H K a = value T E H K b) : a = b := by
  classical
  let f : ClassTemplate N [.set] :=
    ((((live T E H K).at1 v1).conj (((ClassTemplate.mapSpec v2 v3 v0).conj
      (ClassTemplate.mapSpec v2 v1 v0)).conj (.atom (.neg (.setEq v3 v1))))).ex .set
      |>.ex .set |>.fix (s := .class) (solution T E H K))
  have hbad (a : Label H) : f.holds (val1 N (s := .set) (E.encode a.val)) ↔
      ∃ b : Label H, value T E H K a = value T E H K b ∧ a ≠ b := by
    simp only [f,holds_fix,holds_ex,holds_conj,holds_at1,holds_mapSpec,holds_atom,
      ClassFormula.holds,val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨b,v,hb,⟨h₁,h₂⟩,hn⟩
      obtain ⟨b,rfl⟩ := (live_iff T E H K b).mp hb
      exact ⟨b,((solution_iff T E H K a v).mp h₁).symm.trans ((solution_iff T E H K b v).mp h₂),
        fun e => hn (congrArg (fun c : Label H => E.encode c.val) e)⟩
    · rintro ⟨b,e,hn⟩
      exact ⟨E.encode b.val,value T E H K a,(live_iff T E H K _).mpr ⟨b,rfl⟩,
        ⟨(solution_iff T E H K a _).mpr rfl,(solution_iff T E H K b _).mpr e⟩,
        fun h => hn (Subtype.ext (E.injective h))⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨z,hz,hp,hm⟩ := (RG).least f
    ⟨E.encode a.val,(live_iff T E H K _).mpr ⟨a,rfl⟩,(hbad a).mpr ⟨b,h,hn⟩⟩
  obtain ⟨a,rfl⟩ := (live_iff T E H K z).mp hz
  obtain ⟨b,he,hn⟩ := (hbad a).mp hp
  obtain ⟨p,hp,hpc⟩ := value_eqn T E H K a
  obtain ⟨q,hq,hqc⟩ := value_eqn T E H K b
  obtain ⟨hg,ep⟩ := T.orderedPair_coordinates hp (he.symm ▸ hq)
  have same (c c' : Label H) (hc : N.mem (E.encode c.val) a.val.2)
      (e : value T E H K c = value T E H K c') : c = c' :=
    Classical.byContradiction fun h => hm (E.encode c.val)
      ((child_iff T E H K _ _).mpr ⟨a,rfl,hc⟩) ((hbad c).mpr ⟨c',e,h⟩)
  apply hn
  apply Subtype.ext
  refine Prod.ext (Subtype.ext hg) ?_
  apply T.extensionality
  intro x
  obtain ⟨s,rfl⟩ := E.surjective x
  constructor
  · intro hc
    let c : Label H := ⟨s,(H.member_earlier a.property hc).2⟩
    have h := (hpc (value T E H K c)).mpr ⟨c,hc,rfl⟩
    obtain ⟨c',hc',e⟩ := (hqc _).mp (ep ▸ h)
    change N.mem (E.encode c.val) b.val.2
    rwa [(same c c' hc e)]
  · intro hc
    let c : Label H := ⟨s,(H.member_earlier b.property hc).2⟩
    have h := (hqc (value T E H K c)).mpr ⟨c,hc,rfl⟩
    obtain ⟨c',hc',e⟩ := (hpc _).mp (ep.symm ▸ h)
    change N.mem (E.encode c.val) a.val.2
    rwa [← (same c' c hc' e.symm)]

end
end GradedValues
end Mereology
