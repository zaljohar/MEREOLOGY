import Mereology.GraphAxioms
import Mereology.OperationalCoreRestriction

namespace Mereology.Core

universe u
variable {D : Type u} {M : LanguageStructure D} (T : Core M)
include T

theorem pair_name_inputs_below {a b q l : D} (hq : M.PairName a b q)
    (hql : M.AtomBelow q l) : M.AtomBelow a l ∧ M.AtomBelow b l := by
  obtain ⟨j,t,u,h,k,x,hj,hw,hx,hlabel⟩ := hq
  obtain ⟨g,hg,hgl⟩ := hql
  obtain ⟨_,_,hu⟩ := T.atom_grade (T.labelAtomic hlabel)
  have ek : g = k := (hu g hg).trans (hu k (.inr ⟨x,hlabel,hx.1⟩)).symm
  have hjk := T.below_trans (T.window_valid hw).1.1 (T.below_trans
    (T.window_valid hw).1.2.1 (T.below_trans (T.window_valid hw).1.2.2.1 (T.window_valid hw).2.1))
  have hjl := T.below_trans hjk (ek ▸ hgl)
  exact ⟨T.atom_below_mono hj.2.1 hjl,T.atom_below_mono hj.2.2.1 hjl⟩

theorem aggregate_name_carrier_below {a q l : D} (hq : M.AggregateName a q)
    (hql : M.AtomBelow q l) : M.Bounded a l := by
  obtain ⟨j,t,u,h,k,x,hj,hw,hx,hlabel⟩ := hq
  obtain ⟨g,hg,hgl⟩ := hql
  obtain ⟨_,_,hu⟩ := T.atom_grade (T.labelAtomic hlabel)
  have ek : g = k := (hu g hg).trans (hu k (.inr ⟨x,hlabel,hx.1⟩)).symm
  have hjk := T.below_trans (T.window_valid hw).1.1 (T.below_trans
    (T.window_valid hw).1.2.1 (T.below_trans (T.window_valid hw).1.2.2.1 (T.window_valid hw).2.1))
  exact fun z hz => T.atom_below_mono (hj.2.1 z hz) (T.below_trans hjk (ek ▸ hgl))

theorem graph_name_carrier_below {d a e r q l : D} (h : M.GraphName d a e r q)
    (hql : M.AtomBelow q l) : M.Bounded a l := by
  obtain ⟨_,ac,ec,p,ha,_,hp,hq⟩ := h
  exact T.aggregate_name_carrier_below ha
    (T.pair_name_inputs_below hp (T.pair_name_inputs_below hq hql).1).1

/-- An aggregate of bounded graph names presents a set in the quotient.
This lemma takes an existing aggregate of selected codes. -/
theorem set_of_bounded_codes {d s l : D} (hd : M.Empty d) (hl : M.Limit l)
    (hs : M.Bounded s l) (hn : ∀ i, M.AtomicPart i s → M.IsGraphCode d i) :
    ∃ Y : T.Sets hd, ∀ X : T.Sets hd, (T.quotientModel hd).mem X Y ↔
      ∃ q, ∃ hq : M.IsGraphCode d q, M.AtomicPart q s ∧ T.mkSet hd q hq = X := by
  obtain ⟨a,e,r,hg,he⟩ := T.collect_bounded_graph_family hd hl hs hn
    (fun _ _ _ _ hi h => T.graph_name_carrier_below h (hs _ hi))
  obtain ⟨y,hy⟩ := T.graph_name_exists hd hg
  refine ⟨T.mkSet hd y ⟨a,e,r,hy⟩,?_⟩
  intro X
  obtain ⟨q,hq,rfl⟩ := Quotient.exists_rep X
  obtain ⟨b,f,z,hname⟩ := q.property
  change M.CodeMember d q.val y ↔ _
  rw [T.member_named_iff hname hy, he]
  constructor
  · rintro ⟨i,c,g,k,hi,hn',hr⟩
    have hcode : M.IsGraphCode d i := ⟨c,g,k,hn'⟩
    exact ⟨i,hcode,hi,(T.mkSet_eq_iff hd hcode q.property).mpr
      (T.code_symm hd ((T.equivalent_named_iff hname hn').mpr hr))⟩
  · rintro ⟨i,hi,his,heq⟩
    obtain ⟨c,g,k,hn'⟩ := hi
    exact ⟨i,c,g,k,his,hn',(T.equivalent_named_iff hname hn').mp
      (T.code_symm hd ((T.mkSet_eq_iff hd ⟨c,g,k,hn'⟩ q.property).mp heq))⟩

end Mereology.Core

namespace Mereology.Paired.CoreRestriction

universe u
variable {D : Type u} {M : Structure D} (T : BaseTheory M)
variable {d : Domain M} (hd : (model M).Empty d)
include T

omit T in
theorem graph_code_label {q : Domain M} (hq : (model M).IsGraphCode d q) :
    ∃ X : Domain M, (model M).labels q X := by
  obtain ⟨a,e,r,hname⟩ := hq
  obtain ⟨_,ac,ec,p,_,_,_,hp⟩ := hname
  obtain ⟨j,t,u,w,k,X,_,_,_,h⟩ := hp
  exact ⟨X,h⟩

omit hd in
theorem graph_code_atom {q : Domain M} (hq : (model M).IsGraphCode d q) :
    (model M).Atom q := by
  obtain ⟨_,h⟩ := graph_code_label hq
  exact (core T).labelAtomic h

omit hd in
/-- A stage cutoff bounds the grade of the graph name whenever the set
labeled by that name is in the stage. -/
theorem graph_code_below_stage {q t : Domain M}
    (hs : ∃ X : Domain M, (model M).labels q X ∧ M.Stage t.val X.val) :
    (model M).AtomBelow q t := by
  obtain ⟨X,hlabel,hstage⟩ := hs
  have hpair : M.labels q.val X.val := hlabel
  obtain ⟨e,he,_⟩ := T.uniqueEmpty hpair
  have htype : M.toLanguageStructure.HasType X.val e := ⟨⟨q.val,hpair⟩,he⟩
  have ht : M.IsType e := ⟨he.1,X.val,htype.1,he.2⟩
  let E : Domain M := ⟨e,atom_valid he.1.1 ht.2⟩
  exact ⟨E,.inr ⟨X,hlabel,(type_iff T X E).mpr htype⟩,
    (below_iff T E t).mpr ((T.stage_set_iff htype).mp hstage)⟩

/-- Bounded graph-code selections definable in the full paired language
give represented sets in the graph quotient of its two-relation core. -/
theorem set_of_paired_selection (f : Formula) (v : Nat → D)
    (t : Domain M) (ht : (model M).Empty t)
    (selected : ∀ x, M.toLanguageStructure.Atom x → f.realize M (assign v 0 x) →
      ∃ hx : Valid M x, (model M).IsGraphCode d ⟨x,hx⟩ ∧ (model M).AtomBelow ⟨x,hx⟩ t) :
    ∃ Y : (core T).Sets hd, ∀ X : (core T).Sets hd,
      ((core T).quotientModel hd).mem X Y ↔
        ∃ q : Domain M, ∃ hq : (model M).IsGraphCode d q,
          f.realize M (assign v 0 q.val) ∧ (core T).mkSet hd q hq = X := by
  classical
  by_cases h : ∃ x, M.toLanguageStructure.Atom x ∧ f.realize M (assign v 0 x)
  · obtain ⟨s,hs⟩ := T.atomicComprehension f v h
    let S : Domain M := ⟨s,fun x hx => by
      obtain ⟨hv,_,_⟩ := selected x hx.1 ((hs x).mp hx).2
      exact hv x ⟨hx.1,T.partRefl x⟩⟩
    obtain ⟨l,hl,htl⟩ := (core T).cofinal_limits t ht
    have info (q : Domain M) (hq : (model M).AtomicPart q S) :
        (model M).IsGraphCode d q ∧ (model M).AtomBelow q t := by
      have raw := (atomicPart_iff T q S).mp hq
      obtain ⟨_,hg,hb⟩ := selected q.val raw.1 ((hs q.val).mp raw).2
      exact ⟨hg,hb⟩
    obtain ⟨Y,hY⟩ := (core T).set_of_bounded_codes hd hl
      (fun q hq => (core T).atom_below_mono (info q hq).2 htl)
      (fun q hq => (info q hq).1)
    refine ⟨Y,fun X => (hY X).trans ⟨?_,?_⟩⟩
    · rintro ⟨q,hq,hqs,he⟩
      exact ⟨q,hq,((hs q.val).mp ((atomicPart_iff T q S).mp hqs)).2,he⟩
    · rintro ⟨q,hq,hf,he⟩
      have hAtom := graph_code_atom T hq
      exact ⟨q,hq,(atomicPart_iff T q S).mpr
        ((hs q.val).mpr ⟨(atom_iff T q).mp hAtom,hf⟩),he⟩
  · obtain ⟨Y,hY⟩ := (core T).quotient_empty hd
    refine ⟨Y,fun X => ⟨fun hmem => (hY X hmem).elim,?_⟩⟩
    rintro ⟨q,hq,hf,_⟩
    exact (h ⟨q.val,(atom_iff T q).mp (graph_code_atom T hq),hf⟩).elim

end Mereology.Paired.CoreRestriction
