import Mereology.MarkerGraphValues
import Mereology.AmbientBisimulation
import Mereology.SetFormulas

namespace Mereology

open LanguageStructure OrdinalStages ClassTemplate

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
local notation "v5" => Variable.succ v4
local notation "v6" => Variable.succ v5

namespace RepresentedProfiles

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3000000

local notation "A" => (aggregates T E H K)
local notation "D" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker

structure MarkerPresentation (d : Aggregate T E H) where
  carrier : D
  arrows : D
  root : D
  correct : (Met).MarkerGraph d carrier arrows root

variable {d : Aggregate T E H}

namespace MarkerPresentation

variable (P : MarkerPresentation T E H K d)

def recursor (core : Core (Met)) (hd : (Met).Empty d) :=
  graphRecursion T E H K core hd P.correct


theorem child_iff (core : Core (Met)) (hd : (Met).Empty d) (i j : N.Ordinal) :
    (P.recursor T E H K core hd).Child i.val j.val ↔ (Met).Edge P.arrows (mk j) (mk i) :=
  (graphChild_correct T E H K P.arrows ..).trans
    ⟨fun ⟨i',j',hi,hj,h⟩ => (Subtype.ext hi : i = i').symm ▸
      (Subtype.ext hj : j = j').symm ▸ h,fun h => ⟨i,j,rfl,rfl,h⟩⟩

theorem node_iff (core : Core (Met)) (hd : (Met).Empty d) (i : N.Ordinal) :
    (P.recursor T E H K core hd).Node i.val ↔ (Met).AtomicPart (mk i) P.carrier :=
  (markerIn_correct T E H K _ _).trans
    ⟨fun ⟨j,e,h⟩ => (Subtype.ext e : i = j).symm ▸ h,fun h => ⟨i,rfl,h⟩⟩

theorem pure_result (core : Core (Met)) (hd : (Met).Empty d) {x b y : U} (h : (P.recursor T E H K core hd).Result x b y) : y = b := h

theorem value_mem (core : Core (Met)) (hd : (Met).Empty d) {i : N.Ordinal} {x : U} (h : (P.recursor T E H K core hd).Value i.val x) (y : U) :
    N.mem y x ↔ ∃ j : N.Ordinal, (Met).Edge P.arrows (mk i) (mk j) ∧
      (P.recursor T E H K core hd).Value j.val y := by
  obtain ⟨b,hb,hr⟩ := (P.recursor T E H K core hd).value_equation T h
  have e := P.pure_result T E H K core hd hr
  subst b
  refine (hb y).trans ⟨?_,?_⟩
  · rintro ⟨v,hv,hval⟩
    obtain ⟨j,k,rfl,eq,he⟩ := (graphChild_correct T E H K P.arrows v i.val).mp hv
    have eq' : i = k := Subtype.ext eq
    subst k
    exact ⟨j,he,hval⟩
  · rintro ⟨j,he,hv⟩
    exact ⟨j.val,(P.child_iff T E H K core hd j i).mpr he,hv⟩

theorem every_node (core : Core (Met)) (hd : (Met).Empty d) (i : N.Ordinal) (hi : (Met).AtomicPart (mk i) P.carrier) :
    ∃ y, (P.recursor T E H K core hd).Value i.val y := by
  obtain ⟨x,hx,_⟩ := graph_value T E H K core hd P.correct i hi
  exact ⟨x,hx⟩

def reroot (r : D) (h : (Met).AtomicPart r P.carrier) : MarkerPresentation T E H K d :=
  ⟨P.carrier,P.arrows,r,⟨⟨h,P.correct.1.2⟩,P.correct.2⟩⟩

theorem recursor_reroot (core : Core (Met)) (hd : (Met).Empty d) (r : D) (h : (Met).AtomicPart r P.carrier) :
    (P.reroot T E H K r h).recursor T E H K core hd = P.recursor T E H K core hd := rfl

end MarkerPresentation

variable (P Q : MarkerPresentation T E H K d)


theorem marker_bisim_value (core : Core (Met)) (hd : (Met).Empty d) {i j : N.Ordinal} {x y : U}
    (h : (Met).Related d P.carrier P.arrows (mk i) Q.carrier Q.arrows (mk j))
    (hx : (P.recursor T E H K core hd).Value i.val x) (hy : (Q.recursor T E H K core hd).Value j.val y) : x = y := by
  obtain ⟨r,hr,hedge⟩ := h
  let f : ClassTemplate N [.set,.set] :=
    ((graphChild T E H K r).at2 v1 v0)
  have ff (a b : U) :
      f.holds (val2 N (s := .set) (t := .set) a b) ↔
        (graphChild T E H K r).holds (val2 N (s := .set) (t := .set) b a) := by
    simp only [f,holds_at2,val2,TwoSortedModel.Valuation.push]
  have fwd (a b c : U) (hab : f.holds (val2 N (s := .set) (t := .set) a b))
      (hc : (P.recursor T E H K core hd).Child c a) :
      ∃ e, (Q.recursor T E H K core hd).Child e b ∧ f.holds (val2 N (s := .set) (t := .set) c e) := by
    obtain ⟨i,j,rfl,rfl,he⟩ := (graphChild_correct T E H K r b a).mp ((ff ..).mp hab)
    obtain ⟨k,i',rfl,eq,hc'⟩ := (graphChild_correct T E H K P.arrows c j.val).mp hc
    have e' : j = i' := Subtype.ext eq
    subst i'
    obtain ⟨w,hw,hrw⟩ := hr.2.1 _ _ _ he hc'
    have hp := (core.relation_carrier Q.correct.1.2.2.1 hd hw).2
    obtain ⟨l,rfl⟩ := (A).empty_iff.mp (Q.correct.2 _ hp)
    exact ⟨l.val,(Q.child_iff T E H K core hd l i).mpr hw,
      (ff ..).mpr ((graphChild_correct T E H K r l.val k.val).mpr ⟨l,k,rfl,rfl,hrw⟩)⟩
  have bck (a b e : U) (hab : f.holds (val2 N (s := .set) (t := .set) a b))
      (he : (Q.recursor T E H K core hd).Child e b) :
      ∃ c, (P.recursor T E H K core hd).Child c a ∧ f.holds (val2 N (s := .set) (t := .set) c e) := by
    obtain ⟨i,j,rfl,rfl,he'⟩ := (graphChild_correct T E H K r b a).mp ((ff ..).mp hab)
    obtain ⟨l,j',rfl,eq,hl⟩ := (graphChild_correct T E H K Q.arrows e i.val).mp he
    have e' : i = j' := Subtype.ext eq
    subst j'
    obtain ⟨w,hw,hrw⟩ := hr.2.2 _ _ _ he' hl
    have hp := (core.relation_carrier P.correct.1.2.2.1 hd hw).2
    obtain ⟨k,rfl⟩ := (A).empty_iff.mp (P.correct.2 _ hp)
    exact ⟨k.val,(P.child_iff T E H K core hd k j).mpr hw,
      (ff ..).mpr ((graphChild_correct T E H K r l.val k.val).mpr ⟨l,k,rfl,rfl,hrw⟩)⟩
  exact AmbientRecursion.bisim_value T (P.recursor T E H K core hd) (Q.recursor T E H K core hd) f
    (fun _ _ _ h => h) (fun _ _ _ h => h) fwd bck
    ((ff ..).mpr ((graphChild_correct T E H K r j.val i.val).mpr ⟨j,i,rfl,rfl,hedge⟩)) hx hy

theorem marker_equal_bisim (core : Core (Met)) (hd : (Met).Empty d) {i j : N.Ordinal} {z : U}
    (hx : (P.recursor T E H K core hd).Value i.val z) (hy : (Q.recursor T E H K core hd).Value j.val z) :
    (Met).Related d P.carrier P.arrows (mk i) Q.carrier Q.arrows (mk j) := by
  obtain ⟨f,hf,_,fval⟩ := (P.recursor T E H K core hd).solution T
  obtain ⟨g,hg,_,gval⟩ := (Q.recursor T E H K core hd).solution T
  let body : ClassTemplate N [.set,.set,.set,.class,.class,.class,.class] :=
    (((markerClass T E).at2 v2 v5).conj ((markerClass T E).at2 v1 v6)).conj
      ((mapSpec v3 v2 v0).conj (mapSpec v4 v1 v0))
  let p := (((((body.ex .set).ex .set).ex .set).fix (s := .class) f).fix (s := .class) g)
  have ps (x y : Cl) :
      p.holds (val2 N (s := .class) (t := .class) x y) ↔
        ∃ i j : N.Ordinal, x = (mk i).val ∧ y = (mk j).val ∧
          ∃ u, (P.recursor T E H K core hd).Value i.val u ∧ (Q.recursor T E H K core hd).Value j.val u := by
    simp only [p,body,holds_fix,holds_ex,holds_conj,holds_at2,holds_mapSpec,val2,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain,fval,gval]
    constructor
    · rintro ⟨a,b,u,⟨ha,hb⟩,hu,hv⟩
      obtain ⟨i,rfl,ex⟩ := (markerClass_correct T E H K a x).mp ha
      obtain ⟨j,rfl,ey⟩ := (markerClass_correct T E H K b y).mp hb
      exact ⟨i,j,ex,ey,u,hu,hv⟩
    · rintro ⟨i,j,rfl,rfl,u,hu,hv⟩
      exact ⟨i.val,j.val,u,⟨(markerClass_correct T E H K ..).mpr ⟨i,rfl,rfl⟩,
        (markerClass_correct T E H K ..).mpr ⟨j,rfl,rfl⟩⟩,hu,hv⟩
  obtain ⟨r,hr,hpart,hrel⟩ := represented_relation T E H K core hd p
  have decode (x y : D) (h : (Met).Edge r x y) :
      ∃ i j : N.Ordinal, x = mk i ∧ y = mk j ∧
        ∃ u, (P.recursor T E H K core hd).Value i.val u ∧ (Q.recursor T E H K core hd).Value j.val u := by
    obtain ⟨i,j,ex,ey,u,hx,hy⟩ := (ps x.val y.val).mp ((hrel x y).mp h).2.2
    exact ⟨i,j,Subtype.ext ex,Subtype.ext ey,u,hx,hy⟩
  have encode (i j : N.Ordinal) (u : U) (hx : (P.recursor T E H K core hd).Value i.val u) (hy : (Q.recursor T E H K core hd).Value j.val u) :
      (Met).Edge r (mk i) (mk j) :=
    (hrel _ _).mpr ⟨(A).atom_single _,(A).atom_single _,(ps ..).mpr ⟨i,j,rfl,rfl,u,hx,hy⟩⟩
  have it (i : N.Ordinal) (u : U) (h : (P.recursor T E H K core hd).Value i.val u) :
      (Met).AtomicPart (mk i) P.carrier := by
    obtain ⟨f,hf,h⟩ := h
    exact (P.node_iff T E H K core hd i).mp ((hf _ _ h).1)
  have jt (j : N.Ordinal) (u : U) (h : (Q.recursor T E H K core hd).Value j.val u) :
      (Met).AtomicPart (mk j) Q.carrier := by
    obtain ⟨f,hf,h⟩ := h
    exact (Q.node_iff T E H K core hd j).mp ((hf _ _ h).1)
  have rel_on : (Met).RelationOn d P.carrier Q.carrier r := by
    refine ⟨hr,?_⟩
    intro q hq
    rcases hpart q hq with h | ⟨x,y,_,_,hxy,h⟩
    · exact Or.inl h
    · obtain ⟨i,j,ex,ey,u,hx,hy⟩ := (ps x.val y.val).mp h
      have ex' : x = mk i := Subtype.ext ex
      have ey' : y = mk j := Subtype.ext ey
      exact Or.inr ⟨x,y,ex'.symm ▸ it i u hx,ey'.symm ▸ jt j u hy,hxy⟩
  refine ⟨r,⟨rel_on,?_,?_⟩,encode i j z hx hy⟩
  · intro x y x' hxy hx'
    obtain ⟨i,j,rfl,rfl,u,hi,hj⟩ := decode x y hxy
    have hp := (core.relation_carrier P.correct.1.2.2.1 hd hx').2
    obtain ⟨k,rfl⟩ := (A).empty_iff.mp (P.correct.2 _ hp)
    obtain ⟨v,hv⟩ := P.every_node T E H K core hd k hp
    have h := (P.value_mem T E H K core hd hi v).mpr ⟨k,hx',hv⟩
    obtain ⟨l,hl,hw⟩ := (Q.value_mem T E H K core hd hj v).mp h
    exact ⟨mk l,hl,encode k l v hv hw⟩
  · intro x y y' hxy hy'
    obtain ⟨i,j,rfl,rfl,u,hi,hj⟩ := decode x y hxy
    have hp := (core.relation_carrier Q.correct.1.2.2.1 hd hy').2
    obtain ⟨l,rfl⟩ := (A).empty_iff.mp (Q.correct.2 _ hp)
    obtain ⟨v,hv⟩ := Q.every_node T E H K core hd l hp
    have h := (Q.value_mem T E H K core hd hj v).mpr ⟨l,hy',hv⟩
    obtain ⟨k,hk,hw⟩ := (P.value_mem T E H K core hd hi v).mp h
    exact ⟨mk k,hk,encode k l v hw hv⟩

def CodeValue (core : Core (Met)) {d : Aggregate T E H} (hd : (Met).Empty d) (q : D) (x : U) : Prop :=
  ∃ P : MarkerPresentation T E H K d,
    (Met).GraphName d P.carrier P.arrows P.root q ∧
    rootValue T E H K core hd P.correct x

theorem code_value_exists (core : Core (Met)) (hd : (Met).Empty d) {q : D} (hq : (Met).IsMarkerCode d q) :
    ExistsUnique (fun x : U => CodeValue T E H K core (d := d) hd q x) := by
  obtain ⟨a,e,r,hn,hg⟩ := hq
  let P : MarkerPresentation T E H K d := ⟨a,e,r,hg⟩
  obtain ⟨x,hx,hu⟩ := rootValue_defined T E H K core hd hg
  refine ⟨x,⟨P,hn,hx⟩,?_⟩
  rintro y ⟨⟨a',e',r',hg'⟩,hn',hy⟩
  obtain ⟨rfl,rfl,rfl⟩ := core.graph_name_injective hn' hn
  exact hu y hy

theorem value_code (core : Core (Met)) (hd : (Met).Empty d) {q : D} {x : U} (h : CodeValue T E H K core (d := d) hd q x) :
    (Met).IsMarkerCode d q := by
  obtain ⟨P,hp,_⟩ := h
  exact ⟨P.carrier,P.arrows,P.root,hp,P.correct⟩

theorem equivalent_value (core : Core (Met)) (hd : (Met).Empty d) {q s : D} {x y : U}
    (hq : CodeValue T E H K core (d := d) hd q x) (hs : CodeValue T E H K core (d := d) hd s y) :
    (Met).EquivalentCodes d q s ↔ x = y := by
  obtain ⟨P,hP,i,ei,hi⟩ := hq
  obtain ⟨Q,hQ,j,ej,hj⟩ := hs
  rw [core.equivalent_named_iff hP hQ,ei,ej]
  exact ⟨fun h => marker_bisim_value T E H K P Q core hd h hi hj,
    fun e => marker_equal_bisim T E H K P Q core hd hi (e.symm ▸ hj)⟩

theorem member_value (core : Core (Met)) (hd : (Met).Empty d) {q s : D} {x y : U}
    (hq : CodeValue T E H K core (d := d) hd q x) (hs : CodeValue T E H K core (d := d) hd s y) :
    (Met).CodeMember d q s ↔ N.mem x y := by
  obtain ⟨P,hP,i,ei,hi⟩ := hq
  obtain ⟨Q,hQ,j,ej,hj⟩ := hs
  rw [core.member_named_iff hP hQ,ej]
  refine Iff.trans ?_ (Q.value_mem T E H K core hd hj x).symm
  constructor
  · rintro ⟨w,hw,hr⟩
    have hq' := (core.relation_carrier Q.correct.1.2.2.1 hd hw).2
    obtain ⟨l,rfl⟩ := (A).empty_iff.mp (Q.correct.2 _ hq')
    obtain ⟨v,hv⟩ := Q.every_node T E H K core hd l hq'
    rw [ei] at hr
    exact ⟨l,hw,(marker_bisim_value T E H K P Q core hd hr hi hv).symm ▸ hv⟩
  · rintro ⟨l,hl,hv⟩
    exact ⟨mk l,hl,ei.symm ▸ marker_equal_bisim T E H K P Q core hd hi hv⟩

end
end RepresentedProfiles
end Mereology
