import Mereology.LabelDecodeSpec
import Mereology.MarkerSyntax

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

namespace RepresentedProfiles

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000

local notation "A" => (aggregates T E H K)
local notation "J" => (interpretation T E H K)
local notation "D" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker
local notation "lab" => (fun a => (A).single (Sum.inr a))
local notation "ct" => (A).contents
local notation "gv" => GradedValues.value T E H K

private def disagreements (d f g : D) (i : N.Ordinal) : ClassTemplate N [.set] :=
  let v : Fin 3 → Argument N [.class,.class,.class,.set,.set,.set] .class :=
    extend (.inr d.val) (extend (.inl v1) (extend (.inl v0) Fin.elim0))
  let body : ClassTemplate N [.class,.class,.class,.set,.set,.set] :=
    (((labelClass T E H K).at2 v5 v2).conj
      (((GradedValues.grade E).at2 v5 v3).conj (.atom (.setMem v3 v4)))).conj
        (((J).domain.at1 v1).conj (((J).domain.at1 v0).conj
          ((edgeTemplate T E H K f v2 v1).conj ((edgeTemplate T E H K g v2 v0).conj
            ((J).openFormula v (MarkerSyntax.equalSyntax (Met)).formula).neg))))
  ((((body.ex .class).ex .class).ex .class).ex .set).fix (s := .set) (T.ordinalSucc i).val

private theorem disagreements_correct (d f g : D) (i : N.Ordinal) (a : Label H) :
    (disagreements T E H K d f g i).holds (val1 N (s := .set) (E.encode a.val)) ↔
      N.mem a.val.1.val (T.ordinalSucc i).val ∧
      ∃ q r, (Met).Edge f (lab a) q ∧ (Met).Edge g (lab a) r ∧ ¬ (Met).EquivalentCodes d q r := by
  let v : Fin 3 → Argument N [.class,.class,.class,.set,.set,.set] .class :=
    extend (.inr d.val) (extend (.inl v1) (extend (.inl v0) Fin.elim0))
  have cmp {z : N.Valuation [.class,.class,.class,.set,.set,.set]}
      (q r : D) (hq : z .class v1 = q.val) (hr : z .class v0 = r.val) :
      ((J).openFormula v (MarkerSyntax.equalSyntax (Met)).formula).holds z ↔
        (Met).EquivalentCodes d q r := by
    refine ((J).openFormula_correct _ _ _ (extend d (extend q (extend r Fin.elim0))) ?_).trans
      ((MarkerSyntax.equalSyntax (Met)).correct _)
    intro i
    exact Fin.cases rfl (fun j => Fin.cases hq (fun k => Fin.cases hr (fun l => Fin.elim0 l) k) j) i
  simp only [disagreements,holds_fix,holds_ex,holds_conj,holds_at2,holds_at1,holds_atom,
    ClassFormula.holds,holds_neg,val1,TwoSortedModel.Valuation.push,(J).domain_correct]
  constructor
  · rintro ⟨grade,l,q,r,⟨hl,hg,hm⟩,⟨q',rfl⟩,⟨r',rfl⟩,hq,hr,he⟩
    obtain ⟨a',ea,el⟩ := (labelClass_correct T E H K _ _).mp hl
    have ea' : a = a' := Subtype.ext (E.injective ea)
    subst a'
    subst l
    have eg := (GradedValues.grade_iff E a.val grade).mp hg
    subst grade
    exact ⟨hm,q',r',(edgeTemplate_correct T E H K f v2 v1 _ _ _ rfl rfl).mp hq,
      (edgeTemplate_correct T E H K g v2 v0 _ _ _ rfl rfl).mp hr,
      fun e => he ((cmp q' r' rfl rfl).mpr e)⟩
  · rintro ⟨h,q,r,hq,hr,he⟩
    exact ⟨a.val.1.val,(lab a).val,q.val,r.val,
      ⟨(labelClass_correct T E H K ..).mpr ⟨a,rfl,rfl⟩,(GradedValues.grade_iff E a.val _).mpr rfl,h⟩,
      ⟨q,rfl⟩,⟨r,rfl⟩,
      (edgeTemplate_correct T E H K f v2 v1 _ _ _ rfl rfl).mpr hq,
      (edgeTemplate_correct T E H K g v2 v0 _ _ _ rfl rfl).mpr hr,
      fun H => he ((cmp q r rfl rfl).mp H)⟩

theorem decoder_unique (B : CodedStages H) (core : Core (Met)) {d : D} (hd : (Met).Empty d)
    (G : DefinableOrdinalEnumeration N) (pair : D → D → D → Prop)
    (pairCorrect : ∀ {q g p : D} {z i b : U},
      CodeValue T E H K core hd q z → CodeValue T E H K core hd g i →
      CodeValue T E H K core hd p b → (pair q g p ↔ N.OrderedPair z i b))
    (i : N.Ordinal) (f : D) (hf : (Met).DecodesThrough pair d (mk i) f) :
    ∀ (a : Label H) (q : D), N.mem a.val.1.val (T.ordinalSucc i).val →
      (Met).Edge f (lab a) q → CodeValue T E H K core hd q (gv a) := by
  obtain ⟨g,gt,gv'⟩ := canonical_label_graph T E H K B core hd G i
  let bad := disagreements T E H K d f g i
  have bad_iff (a : Label H) := disagreements_correct T E H K d f g i a
  have has (a : Label H) (ha : N.mem a.val.1.val (T.ordinalSucc i).val) :=
    hf (ct a) ((grade_at_most T E H K i (ct a)).mpr ⟨a,rfl,ha⟩)
  have value (a : Label H) (q : D) (ha : N.mem a.val.1.val (T.ordinalSucc i).val)
      (hq : (Met).Edge f (lab a) q) : ∃ z, CodeValue T E H K core hd q z := by
    obtain ⟨z,hz,_⟩ := code_value_exists T E H K core hd
      ((has a ha).2 q ((contents_encoded T E H K f a q).mpr hq)).1
    exact ⟨z,hz⟩
  have good_value (a : Label H) (q : D) (ha : N.mem a.val.1.val (T.ordinalSucc i).val)
      (hq : (Met).Edge f (lab a) q) (no : ¬ bad.holds (val1 N (s := .set) (E.encode a.val))) :
      CodeValue T E H K core hd q (gv a) := by
    obtain ⟨r,hr⟩ := gt a ha
    obtain ⟨z,hz⟩ := value a q ha hq
    have eq : (Met).EquivalentCodes d q r := by
      exact Classical.byContradiction fun h => no ((bad_iff a).mpr ⟨ha,q,r,hq,hr,h⟩)
    simpa only [(equivalent_value T E H K core hd hz (gv' a r hr)).mp eq] using hz
  suffices no : ∀ a : Label H, ¬ bad.holds (val1 N (s := .set) (E.encode a.val)) by
    exact fun a q ha hq => good_value a q ha hq (no a)
  intro a ha
  obtain ⟨j,hj,jmin⟩ := ordinalPredicate_least T (GradedValues.gradeProjection T E H K bad)
    ⟨a.val.1,(GradedValues.gradeProjection_iff T E H K bad a.val.1).mpr ⟨a,rfl,ha⟩⟩
  obtain ⟨b,rfl,hb⟩ := (GradedValues.gradeProjection_iff T E H K bad j).mp hj
  obtain ⟨ib,q,r,hq,hr,hneq⟩ := (bad_iff b).mp hb
  have child (c : Label H) (hc : N.mem (E.encode c.val) b.val.2) :
      N.mem c.val.1.val (T.ordinalSucc i).val ∧ ¬ bad.holds (val1 N (s := .set) (E.encode c.val)) := by
    have lt := (H.member_earlier b.property hc).1
    refine ⟨(T.ordinalSucc i).property.1 _ _ lt ib,?_⟩
    intro hc'
    have neq : c.val.1 ≠ b.val.1 := fun e => T.mem_irrefl _ (e ▸ lt)
    exact T.mem_asymm lt (jmin c.val.1
      ((GradedValues.gradeProjection_iff T E H K bad _).mpr ⟨c,rfl,hc'⟩) neq)
  obtain ⟨z,hz⟩ := value b q ib hq
  obtain ⟨_,h,o,p,hgrade,ho,hp,hpair,hm⟩ :=
    (has b ib).2 q ((contents_encoded T E H K f b q).mpr hq)
  obtain ⟨k,rfl⟩ := (A).empty_iff.mp hgrade.2.1
  obtain ⟨c,eq,ec⟩ := (A).typed_iff.mp hgrade
  have eb := (A).contents_injective eq
  subst c
  change b.val.1 = k at ec
  subst k
  have vo := ordinal_code_value T E H K core hd b.val.1 ho
  obtain ⟨p',vp,_⟩ := code_value_exists T E H K core hd hp
  have prof (w : U) : N.mem w p' ↔
      ∃ c : Label H, N.mem (E.encode c.val) b.val.2 ∧ w = gv c := by
    obtain ⟨s,vs⟩ := code_value_surjective T E H K core hd G w
    rw [← member_value T E H K core hd vs vp,hm s (value_code T E H K core hd vs)]
    constructor
    · rintro ⟨x,t,hx,ht,he⟩
      obtain ⟨c,rfl,hc⟩ := (contents_member_labels T E H K x b).mp hx
      have h := child c hc
      exact ⟨c,hc,(equivalent_value T E H K core hd vs
        (good_value c t h.1 ((contents_encoded T E H K f c t).mp ht) h.2)).mp he⟩
    · rintro ⟨c,hc,eq⟩
      have h := child c hc
      obtain ⟨t,ht⟩ := (has c h.1).1
      exact ⟨ct c,t,(A).member_iff.mpr hc,ht,(equivalent_value T E H K core hd vs
        (good_value c t h.1 ((contents_encoded T E H K f c t).mp ht) h.2)).mpr eq⟩
  obtain ⟨p'',hp'',hf''⟩ := GradedValues.value_eqn T E H K b
  have eq : p' = p'' := T.extensionality _ _ fun w => (prof w).trans (hf'' w).symm
  have value_eq : z = gv b := T.orderedPair_unique (eq ▸ (pairCorrect hz vo vp).mp hpair) hp''
  exact hneq ((equivalent_value T E H K core hd hz (gv' b r hr)).mpr value_eq)

end
end RepresentedProfiles
end Mereology
