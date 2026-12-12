import Mereology.PrivateLimitQuotientOrder
import Mereology.OperationalGraphCompile

namespace Mereology.Paired.PrivateLimit.QuotientOrder

open CoreRestriction

universe u
variable {D : Type u} {M : Structure D}

private def disjoin (a b : Formula) : Formula := .neg (.conj (.neg a) (.neg b))
private def imply (a b : Formula) : Formula := .neg (.conj a (.neg b))
private def all (i : Nat) (a : Formula) : Formula := .neg (.ex i (.neg a))

private theorem disjoin_correct (a b : Formula) (v : Nat → D) :
    (disjoin a b).realize M v ↔ a.realize M v ∨ b.realize M v := by
  classical
  by_cases h : a.realize M v <;> simp [disjoin, Formula.realize,h]

private theorem imply_correct (a b : Formula) (v : Nat → D) :
    (imply a b).realize M v ↔ (a.realize M v → b.realize M v) := by
  classical
  simp [imply, Formula.realize]

private theorem all_correct (i : Nat) (a : Formula) (v : Nat → D) :
    (all i a).realize M v ↔ ∀ x, a.realize M (assign v i x) := by
  classical
  simp [all, Formula.realize]

private def anyOp (p : NameOperation → Formula) :=
  disjoin (p .root) (disjoin (p .empty) (disjoin (p .occupied) (p .tag)))

private def everyOp (p : NameOperation → Formula) :=
  Formula.conj (p .root) (.conj (p .empty) (.conj (p .occupied) (p .tag)))

private theorem anyOp_correct (p : NameOperation → Formula) (v : Nat → D) :
    (anyOp p).realize M v ↔ ∃ o, (p o).realize M v := by
  simp only [anyOp,disjoin_correct]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨.root,h⟩
    · exact ⟨.empty,h⟩
    · exact ⟨.occupied,h⟩
    · exact ⟨.tag,h⟩
  · rintro ⟨o,h⟩
    cases o
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

private theorem everyOp_correct (p : NameOperation → Formula) (v : Nat → D) :
    (everyOp p).realize M v ↔ ∀ o, (p o).realize M v := by
  simp only [everyOp,Formula.realize]
  exact ⟨fun ⟨a,b,c,d⟩ o => by cases o <;> assumption,fun h => ⟨h _,h _,h _,h _⟩⟩

private def quotedBelow :
    {f : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      f.realize M v ↔ M.toLanguageStructure.Below (v 0) (v 2)} := by
  quote_paired_open 2

private def pairSpec : ClassFormula [.set,.set,.set] :=
  TwoSortedSetAxioms.orderedPairSpec .zero (.succ .zero) (.succ (.succ .zero))

private noncomputable abbrev EqOpen (d : Domain M) := (Interpretation.setEquality (model M) d).formula
private noncomputable abbrev PairOpen (d : Domain M) := Interpretation.translate (model M) d pairSpec

private structure Inputs (d : Domain M) where
  eq : GraphSource (EqOpen d)
  pair : GraphSource (PairOpen d)

private noncomputable def Inputs.make (d : Domain M) : Inputs d :=
  ⟨GraphSource.make (EqOpen d) d,GraphSource.make (PairOpen d) d⟩

private def Inputs.Params {d : Domain M} (F : Inputs d) (v : Nat → D) : Prop :=
  (∀ i, v (64+4*i+0) = (F.eq.params i).val) ∧
  ∀ i, v (64+4*i+1) = (F.pair.params i).val

private theorem Inputs.params_assign {d : Domain M} (F : Inputs d)
    (v : Nat → D) (i : Nat) (hi : i < 64) (x : D) :
    F.Params (assign v i x) ↔ F.Params v := by
  have h0 (j : Nat) : 64+4*j+0 ≠ i := by omega
  have h1 (j : Nat) : 64+4*j+1 ≠ i := by omega
  simp only [Inputs.Params,assign_other _ _ _ _ (h0 _),assign_other _ _ _ _ (h1 _)]

private def twoSlots (a b : Nat) : Fin 2 → Nat := Interpretation.two a b

private theorem eqFinOne (i : Fin 1) : i = 0 := Fin.ext (by omega)

private theorem twoSlots_inj (a b : Nat) (h : a ≠ b) : Function.Injective (twoSlots a b) := by
  have cases (i : Fin 2) : i = 0 ∨ i = 1 := by
    by_cases e : i.val = 0
    · exact .inl (Fin.ext e)
    · exact .inr (Fin.ext (by change i.val = 1; omega))
  intro i j he
  rcases cases i with e | e <;> rcases cases j with f | f
  · exact e.trans f.symm
  · subst i; subst j; exact (h he).elim
  · subst i; subst j; exact (h he.symm).elim
  · exact e.trans f.symm

private theorem twoSlots_bound {a b : Nat} (ha : a < 64) (hb : b < 64) (i : Fin 2) :
    twoSlots a b i < 64 := by
  refine Fin.cases ha (fun j => ?_) i
  rw [eqFinOne j]
  exact hb

private noncomputable def graphEqAt {d : Domain M} (F : Inputs d) (a b : Nat) : Formula :=
  F.eq.place (twoSlots a b) 0

private theorem graphEqAt_correct {d : Domain M} (F : Inputs d) (v : Nat → D)
    (hv : F.Params v) {a b : Nat} (ha : a < 64) (hb : b < 64) (he : a ≠ b) :
    (graphEqAt F a b).realize M v ↔ RawGraphEq M d.val (v a) (v b) := by
  rw [graphEqAt, F.eq.place_correct _ (twoSlots_inj a b he) (twoSlots_bound ha hb) _ _ hv.1]
  constructor
  · rintro ⟨w,hw,h⟩
    have hrel := ((Interpretation.setEquality (model M) d).correct w).mp h
    have hA := hw 0
    have hB := hw 1
    change (w 0).val = v a at hA
    change (w 1).val = v b at hB
    rw [← hA,← hB]
    exact (rawGraphEq_iff d (w 0) (w 1)).mpr hrel
  · rintro ⟨_,hA,hB,h⟩
    let A : Domain M := ⟨v a,hA⟩
    let B : Domain M := ⟨v b,hB⟩
    let w := Interpretation.two A B
    refine ⟨w,?_,((Interpretation.setEquality (model M) d).correct w).mpr h⟩
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    rw [eqFinOne j]
    rfl

def RawPairFormula (M : Structure D) (d p a b : D) : Prop :=
  ∃ (hp : Valid M p) (ha : Valid M a) (hb : Valid M b) (hd : Valid M d),
    pairSpec.eval (model M) ⟨d,hd⟩ (SchemaTemplates.three ⟨p,hp⟩ ⟨a,ha⟩ ⟨b,hb⟩)

private def pairSlots : Fin 3 → Nat := SchemaTemplates.three 0 2 4

private noncomputable def pairAt {d : Domain M} (F : Inputs d) : Formula := F.pair.place pairSlots 1

private theorem pairAt_correct {d : Domain M} (F : Inputs d) (v : Nat → D)
    (hv : F.Params v) : (pairAt F).realize M v ↔ RawPairFormula M d.val (v 0) (v 2) (v 4) := by
  rw [pairAt,F.pair.place_correct _ (by change ∀ a b : Fin 3, pairSlots a = pairSlots b → a = b; decide) (by decide) _ _ hv.2]
  constructor
  · rintro ⟨w,hw,h⟩
    have hp := hw (0 : Fin 3)
    have ha := hw (1 : Fin 3)
    have hb := hw (2 : Fin 3)
    change (w (0 : Fin 3)).val = v 0 at hp
    change (w (1 : Fin 3)).val = v 2 at ha
    change (w (2 : Fin 3)).val = v 4 at hb
    rw [← hp,← ha,← hb]
    refine ⟨(w (0 : Fin 3)).property,(w (1 : Fin 3)).property,(w (2 : Fin 3)).property,d.property,?_⟩
    have eq : SchemaTemplates.three (w (0 : Fin 3)) (w (1 : Fin 3)) (w (2 : Fin 3)) = w := by
      funext i
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) i
      rw [eqFinOne k]
      rfl
    rw [eq]
    exact (Interpretation.translate_correct (model M) d pairSpec w).mp h
  · rintro ⟨hp,ha,hb,_,h⟩
    let w : Fin 3 → Domain M := SchemaTemplates.three ⟨v 0,hp⟩ ⟨v 2,ha⟩ ⟨v 4,hb⟩
    refine ⟨w,?_,(Interpretation.translate_correct (model M) d pairSpec w).mpr h⟩
    intro i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) i
    rw [eqFinOne k]
    rfl

private def belowCutoffSlot (i : Nat) : Nat :=
  if i = 0 then 6 else if i = 2 then 16 else i + 32

private theorem belowCutoffSlot_injective : Function.Injective belowCutoffSlot := by
  intro a b h
  unfold belowCutoffSlot at h
  repeat' split at h
  all_goals omega

private def belowCutoff : Formula :=
  (quotedBelow.{u}).val.reindex belowCutoffSlot

private theorem belowCutoff_correct (v : Nat → D) :
    (belowCutoff.{u}).realize M v ↔ M.toLanguageStructure.Below (v 6) (v 16) := by
  rw [belowCutoff, Formula.reindex_correct M _ belowCutoffSlot_injective]
  exact (quotedBelow.{u}).property D M (v ∘ belowCutoffSlot)

private def belowFibreSlot (i : Nat) : Nat :=
  if i = 0 then 8 else if i = 2 then 18 else i + 32

private theorem belowFibreSlot_injective : Function.Injective belowFibreSlot := by
  intro a b h
  unfold belowFibreSlot at h
  repeat' split at h
  all_goals omega

private def belowFibre : Formula :=
  (quotedBelow.{u}).val.reindex belowFibreSlot

private theorem belowFibre_correct (v : Nat → D) :
    (belowFibre.{u}).realize M v ↔ M.toLanguageStructure.Below (v 8) (v 18) := by
  rw [belowFibre, Formula.reindex_correct M _ belowFibreSlot_injective]
  exact (quotedBelow.{u}).property D M (v ∘ belowFibreSlot)

private def belowRootSlot (i : Nat) : Nat :=
  if i = 0 then 10 else if i = 2 then 20 else i + 32

private theorem belowRootSlot_injective : Function.Injective belowRootSlot := by
  intro a b h
  unfold belowRootSlot at h
  repeat' split at h
  all_goals omega

private def belowRoot : Formula :=
  (quotedBelow.{u}).val.reindex belowRootSlot

private theorem belowRoot_correct (v : Nat → D) :
    (belowRoot.{u}).realize M v ↔ M.toLanguageStructure.Below (v 10) (v 20) := by
  rw [belowRoot, Formula.reindex_correct M _ belowRootSlot_injective]
  exact (quotedBelow.{u}).property D M (v ∘ belowRootSlot)

private def leftOutputSlot (i : Nat) : Nat :=
  if i = 0 then 6 else if i = 2 then 8 else if i = 4 then 10 else if i = 6 then 14 else i + 32

private theorem leftOutputSlot_injective : Function.Injective leftOutputSlot := by
  intro a b h
  unfold leftOutputSlot at h
  repeat' split at h
  all_goals omega

private def leftOutput (o : NameOperation) : Formula :=
  ((quotedOutput.{u} o)).val.reindex leftOutputSlot

private theorem leftOutput_correct (o : NameOperation) (v : Nat → D) :
    (leftOutput.{u} o).realize M v ↔ Output M (NameKey.mk (v 6) (v 8) (v 10) o) (v 14) := by
  rw [leftOutput, Formula.reindex_correct M _ leftOutputSlot_injective]
  exact ((quotedOutput.{u} o)).property D M (v ∘ leftOutputSlot)

private def rightOutputSlot (i : Nat) : Nat :=
  if i = 0 then 16 else if i = 2 then 18 else if i = 4 then 20 else if i = 6 then 24 else i + 32

private theorem rightOutputSlot_injective : Function.Injective rightOutputSlot := by
  intro a b h
  unfold rightOutputSlot at h
  repeat' split at h
  all_goals omega

private def rightOutput (o : NameOperation) : Formula :=
  ((quotedOutput.{u} o)).val.reindex rightOutputSlot

private theorem rightOutput_correct (o : NameOperation) (v : Nat → D) :
    (rightOutput.{u} o).realize M v ↔ Output M (NameKey.mk (v 16) (v 18) (v 20) o) (v 24) := by
  rw [rightOutput, Formula.reindex_correct M _ rightOutputSlot_injective]
  exact ((quotedOutput.{u} o)).property D M (v ∘ rightOutputSlot)

private def lastComparison (o p : NameOperation) : Formula :=
  if o.index < p.index then .equal 10 20 else .neg (.equal 0 0)

private def compareKeys (o p : NameOperation) : Formula :=
  disjoin belowCutoff.{u} (.conj (.equal 6 16)
    (disjoin belowFibre.{u} (.conj (.equal 8 18) (disjoin belowRoot.{u} (lastComparison o p)))))

private theorem compareKeys_correct (o p : NameOperation) (v : Nat → D) :
    (compareKeys.{u} o p).realize M v ↔
      (NameKey.mk (v 6) (v 8) (v 10) o).Lt M ⟨v 16,v 18,v 20,p⟩ := by
  simp only [compareKeys,disjoin_correct,Formula.realize,belowCutoff_correct,
    belowFibre_correct,belowRoot_correct,NameKey.Lt]
  by_cases h : o.index < p.index <;> simp [lastComparison, h, Formula.realize]

private noncomputable def compareCandidates {d : Domain M} (F : Inputs d) : Formula :=
  anyOp fun o =>
    let left := (leftOutput.{u} o).conj (.conj (.labels 12 14) (graphEqAt F 12 2))
    let right := everyOp fun p =>
      imply ((rightOutput.{u} p).conj (.conj (.labels 22 24) (graphEqAt F 22 4)))
        (compareKeys.{u} o p)
    .conj left (all 16 (all 18 (all 20 (all 22 (all 24 right)))))

def RawCandidate (M : Structure D) (d q : D) (k : NameKey D) : Prop :=
  ∃ a x, M.labels a x ∧ RawGraphEq M d a q ∧ Output M k x

def RawKeyLess (M : Structure D) (d q r : D) : Prop :=
  ∃ k, RawCandidate M d q k ∧ ∀ j, RawCandidate M d r j → k.Lt M j

private noncomputable def comparison {d : Domain M} (F : Inputs d) : Formula :=
  .ex 2 (.ex 4 (.conj (pairAt F)
    (.conj (.ex 30 (.conj (.equal 30 4) (graphEqAt F 4 30)))
      (.ex 6 (.ex 8 (.ex 10 (.ex 12 (.ex 14 (compareCandidates F)))))))))

private noncomputable def classFormula {d : Domain M} (F : Inputs d) : Formula :=
  .conj (.ex 28 (.conj (.equal 28 0) (graphEqAt F 0 28))) (comparison F)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem comparison_correct {d : Domain M} (F : Inputs d) (v : Nat → D)
    (hv : F.Params v) :
    (comparison F).realize M v ↔
      ∃ q r, RawPairFormula M d.val (v 0) q r ∧ RawGraphEq M d.val r r ∧ RawKeyLess M d.val q r := by
  simp (disch := first | decide | simpa only [Inputs.params_assign, Nat.reduceLT] using hv)
    only [comparison,compareCandidates,Formula.realize,pairAt_correct,anyOp_correct,
      everyOp_correct,all_correct,imply_correct,leftOutput_correct,rightOutput_correct,
      graphEqAt_correct,compareKeys_correct]
  simp only [assign, if_true, if_false, Nat.reduceEqDiff, eq_self, exists_eq_left]
  constructor
  · rintro ⟨q,r,hPair,hr,t,e,z,a,x,o,h⟩
    refine ⟨q,r,hPair,hr,⟨t,e,z,o⟩,⟨a,x,h.1.2.1,h.1.2.2,h.1.1⟩,?_⟩
    rintro ⟨t',e',z',p⟩ ⟨b,y,hb,hr,hy⟩
    exact h.2 t' e' z' b y p ⟨hy,hb,hr⟩
  · rintro ⟨q,r,hPair,hr,⟨t,e,z,o⟩,⟨a,x,hax,hqa,hx⟩,h⟩
    refine ⟨q,r,hPair,hr,t,e,z,a,x,o,⟨hx,hax,hqa⟩,?_⟩
    rintro t' e' z' b y p ⟨hy,hby,hbr⟩
    exact h ⟨t',e',z',p⟩ ⟨b,y,hby,hbr,hy⟩

private theorem classFormula_correct {d : Domain M} (F : Inputs d) (v : Nat → D) (hv : F.Params v) :
    (classFormula F).realize M v ↔ RawGraphEq M d.val (v 0) (v 0) ∧
      ∃ q r, RawPairFormula M d.val (v 0) q r ∧ RawGraphEq M d.val r r ∧ RawKeyLess M d.val q r := by
  simp (disch := first | decide | simpa only [Inputs.params_assign, Nat.reduceLT] using hv)
    only [classFormula,Formula.realize,graphEqAt_correct,comparison_correct]
  simp [assign]

variable (T : PrivateLimitTheory M) {d : Domain M} (hd : (model M).Empty d)

private abbrev C := core T.toBaseTheory
private abbrev N := (C T).quotientModel hd

private theorem candidate_iff (q : Domain M) (hq : (model M).IsGraphCode d q) (k : NameKey D) :
    RawCandidate M d.val q.val k ↔ NamedSet T hd ((C T).mkSet hd q hq) k := by
  constructor
  · rintro ⟨a,x,ha,⟨_,hv,_,he⟩,hx⟩
    let A : Domain M := ⟨a,hv⟩
    let X : Domain M := ⟨x,labeled_valid ⟨a,ha⟩⟩
    have hc : (model M).IsGraphCode d A := by
      obtain ⟨b,e,r,_,_,_,hn,_,_⟩ := he
      exact ⟨b,e,r,hn⟩
    exact ⟨A,hc,((C T).mkSet_eq_iff hd hc hq).mpr he,X,ha,hx⟩
  · rintro ⟨a,ha,he,x,hax,hx⟩
    exact ⟨a.val,x.val,hax,(rawGraphEq_iff d a q).mpr
      (((C T).mkSet_eq_iff hd ha hq).mp he),hx⟩

private theorem rawKeyLess_iff (q r : Domain M)
    (hq : (model M).IsGraphCode d q) (hr : (model M).IsGraphCode d r) :
    RawKeyLess M d.val q.val r.val ↔ KeyLess T hd ((C T).mkSet hd q hq) ((C T).mkSet hd r hr) := by
  let X := (C T).mkSet hd q hq
  let Y := (C T).mkSet hd r hr
  constructor
  · rintro ⟨k,hk,h⟩
    have hl := h (leastKey T hd Y) ((candidate_iff T hd r hr _).mpr (leastKey_named T hd Y))
    rcases leastKey_min T hd X k ((candidate_iff T hd q hq k).mp hk) with eq | hn
    · change (leastKey T hd X).Lt M (leastKey T hd Y)
      rwa [← eq]
    · exact T.toBaseTheory.key_lt_trans
        (by obtain ⟨_,_,_,_,_,hout⟩ := leastKey_named T hd X; exact output_types hout)
        (by obtain ⟨_,_,_,_,_,hout⟩ := (candidate_iff T hd q hq k).mp hk; exact output_types hout)
        hn hl
  · intro h
    refine ⟨leastKey T hd X,(candidate_iff T hd q hq _).mpr (leastKey_named T hd X),?_⟩
    intro j hj
    rcases leastKey_min T hd Y j ((candidate_iff T hd r hr j).mp hj) with eq | hn
    · exact eq.symm ▸ h
    · exact T.toBaseTheory.key_lt_trans
        (by obtain ⟨_,_,_,_,_,hout⟩ := leastKey_named T hd X; exact output_types hout)
        (by obtain ⟨_,_,_,_,_,hout⟩ := leastKey_named T hd Y; exact output_types hout)
        h hn

private theorem pairFormula_iff (p a b : Domain M)
    (hp : (model M).IsGraphCode d p) (ha : (model M).IsGraphCode d a)
    (hb : (model M).IsGraphCode d b) :
    RawPairFormula M d.val p.val a.val b.val ↔
      (N T hd).OrderedPair ((C T).mkSet hd p hp) ((C T).mkSet hd a ha) ((C T).mkSet hd b hb) := by
  let v := SchemaTemplates.three p a b
  have hv : Admissible (model M) d [.set,.set,.set] v := by
    intro s i
    cases i with
    | zero => exact hp
    | succ i =>
      cases i with
      | zero => exact ha
      | succ i =>
        cases i with
        | zero => exact hb
        | succ i => cases i
  have he := ((C T).holds_iff_eval hd pairSpec v hv).symm
  exact (show RawPairFormula M d.val p.val a.val b.val ↔
    pairSpec.eval (model M) d v from
      ⟨fun ⟨_,_,_,_,h⟩ => h,fun h => ⟨p.property,a.property,b.property,d.property,h⟩⟩).trans he

/-- The concrete paired formula for the ordered-pair codes of the canonical
comparison. Its realization is certified in the quotient. -/
theorem key_order_formula :
    ∃ (f : Formula) (v : Nat → D),
      (∀ q, M.toLanguageStructure.Atom q → f.realize M (assign v 0 q) →
        ∃ hv : Valid M q, (model M).IsGraphCode d ⟨q,hv⟩) ∧
      ∀ (q : Domain M) (hq : (model M).IsGraphCode d q),
        f.realize M (assign v 0 q.val) ↔
          ∃ X Y, (N T hd).OrderedPair ((C T).mkSet hd q hq) X Y ∧ KeyLess T hd X Y := by
  let F := Inputs.make d
  let v (i : Nat) : D :=
    if i % 4 = 0 then (F.eq.params ((i-64)/4)).val else (F.pair.params ((i-64)/4)).val
  have hv : F.Params v := by
    constructor
    · intro j
      simp [v]
    · intro j
      have h1 : ¬ (64+4*j+1) % 4 = 0 := by omega
      simp only [v,h1,if_false]
      congr 2
      omega
  have read (p : D) :
      (classFormula F).realize M (assign v 0 p) ↔
        RawGraphEq M d.val p p ∧
        ∃ q r, RawPairFormula M d.val p q r ∧ RawGraphEq M d.val r r ∧ RawKeyLess M d.val q r := by
    simpa [assign] using classFormula_correct F (assign v 0 p) ((F.params_assign v 0 (by decide) p).mpr hv)
  refine ⟨classFormula F,v,?_,?_⟩
  · intro a _ h
    obtain ⟨⟨_,ha,_,b,e,r,_,_,_,hname,_,_⟩,_⟩ := (read a).mp h
    exact ⟨ha,b,e,r,hname⟩
  · intro p hp
    constructor
    · rintro h
      obtain ⟨_,q,r,hpair,hrr,k,hNameQ,hLt⟩ := (read p.val).mp h
      have hCode : ∃ hQ : Valid M q, (model M).IsGraphCode d ⟨q,hQ⟩ := by
        obtain ⟨a,x,_,⟨_,_,hQ,_,_,_,c,g,t,_,hq,_⟩,_⟩ := hNameQ
        exact ⟨hQ,c,g,t,hq⟩
      obtain ⟨hQ,hgQ⟩ := hCode
      let Q : Domain M := ⟨q,hQ⟩
      obtain ⟨_,hR,_,u,v,w,_,_,_,hgR,_,_⟩ := hrr
      let R : Domain M := ⟨r,hR⟩
      have hgR : (model M).IsGraphCode d R := ⟨u,v,w,hgR⟩
      exact ⟨(C T).mkSet hd Q hgQ,(C T).mkSet hd R hgR,
        (pairFormula_iff T hd p Q R hp hgQ hgR).mp hpair,
        (rawKeyLess_iff T hd Q R hgQ hgR).mp ⟨k,hNameQ,hLt⟩⟩
    · rintro ⟨X,Y,hPair,hLt⟩
      obtain ⟨q,hq,rfl⟩ := (C T).readCode_surj hd .set X
      obtain ⟨r,hr,rfl⟩ := (C T).readCode_surj hd .set Y
      exact (read p.val).mpr ⟨(rawGraphEq_iff d p p).mpr ((C T).code_refl hd hp),
        q.val,r.val,(pairFormula_iff T hd p q r hp hq hr).mpr hPair,
        (rawGraphEq_iff d r r).mpr ((C T).code_refl hd hr),
        (rawKeyLess_iff T hd q r hq hr).mpr hLt⟩

end Mereology.Paired.PrivateLimit.QuotientOrder

namespace Mereology.Paired.PrivateLimit.QuotientOrder

open CoreRestriction

universe u
variable {D : Type u} {M : Structure D} (T : PrivateLimitTheory M)
variable {d : Domain M} (hd : (model M).Empty d)

/-- The globally defined order of least private-limit names is represented
by a class of the graph quotient and has set-sized predecessor segments. -/
theorem represented_key_order :
    ∃ R : SetLikeClassOrder ((core T.toBaseTheory).quotientModel hd),
      (∀ x, R.domain x) ∧ ∀ x y, R.lt x y ↔ KeyLess T hd x y := by
  obtain ⟨f,v,hCode,hSpec⟩ := key_order_formula T hd
  obtain ⟨G,hG⟩ := keyLess_represented T hd f v hCode hSpec
  exact ⟨keyOrderOfRepresentation T hd G hG, fun _ => trivial, fun _ _ => Iff.rfl⟩

theorem quotient_globalChoice : ((core T.toBaseTheory).quotientModel hd).GlobalChoice := by
  obtain ⟨R,hR,_⟩ := represented_key_order T hd
  exact quotient_globalChoice_of_order T.toBaseTheory hd R hR

end Mereology.Paired.PrivateLimit.QuotientOrder
