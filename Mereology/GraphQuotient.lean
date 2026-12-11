import Mereology.InterpretedReplacement

namespace Mereology

universe u
variable {D S C : Type u} {M : LanguageStructure D}

structure TwoSortedModel (S C : Type u) where
  mem : S → S → Prop
  inClass : S → C → Prop

def TwoSortedModel.domain (_ : TwoSortedModel S C) : Kind → Type u
  | .set => S
  | .class => C

def TwoSortedModel.Valuation (N : TwoSortedModel S C) (Γ : List Kind) :=
  (s : Kind) → Variable s Γ → N.domain s

def TwoSortedModel.Valuation.push {N : TwoSortedModel S C} (v : N.Valuation Γ)
    (x : N.domain s) : N.Valuation (s :: Γ) := fun _ i =>
  match i with
  | .zero => x
  | .succ j => v _ j

/-- Ordinary two-sorted satisfaction, with Lean equality in each domain. -/
def ClassFormula.holds (N : TwoSortedModel S C) : ClassFormula Γ → N.Valuation Γ → Prop
  | .falsum, _ => False
  | .setEq i j, v => v .set i = v .set j
  | .classEq i j, v => v .class i = v .class j
  | .setMem i j, v => N.mem (v .set i) (v .set j)
  | .classMem i j, v => N.inClass (v .set i) (v .class j)
  | .conj p q, v => p.holds N v ∧ q.holds N v
  | .disj p q, v => p.holds N v ∨ q.holds N v
  | .imp p q, v => p.holds N v → q.holds N v
  | .iff p q, v => p.holds N v ↔ q.holds N v
  | .neg p, v => ¬ p.holds N v
  | .all s p, v => ∀ x : N.domain s, p.holds N (v.push x)
  | .ex s p, v => ∃ x : N.domain s, p.holds N (v.push x)

def Variable.fromIndex : (Γ : List Kind) → Fin Γ.length → (s : Kind) × Variable s Γ
  | [], i => Fin.elim0 i
  | s :: Γ, i => Fin.cases ⟨s,.zero⟩ (fun j =>
    let ⟨t,k⟩ := fromIndex Γ j
    ⟨t,.succ k⟩) i

theorem Variable.fromIndex_index (i : Variable s Γ) : Variable.fromIndex Γ i.index = ⟨s,i⟩ := by
  induction i with
  | zero => rfl
  | succ j hj =>
    simp only [Variable.index, Variable.fromIndex, Fin.cases_succ]
    rw [hj]

namespace Core
variable (T : Core M) {d : D}

abbrev GraphCode (M : LanguageStructure D) (d : D) := {q : D // M.IsGraphCode d q}
abbrev Classes (M : LanguageStructure D) (d : D) := {c : D // M.GraphClass d c}

def graphSetoid (hd : M.Empty d) : Setoid (GraphCode M d) where
  r q t := M.EquivalentCodes d q.val t.val
  iseqv := ⟨fun q => T.code_refl hd q.property, T.code_symm hd, T.code_trans hd⟩

abbrev Sets (hd : M.Empty d) := Quotient (T.graphSetoid hd)

def mkSet (hd : M.Empty d) (q : D) (hq : M.IsGraphCode d q) : T.Sets hd :=
  Quotient.mk _ ⟨q,hq⟩

theorem mkSet_eq_iff (hd : M.Empty d) {q t : D}
    (hq : M.IsGraphCode d q) (ht : M.IsGraphCode d t) :
    T.mkSet hd q hq = T.mkSet hd t ht ↔ M.EquivalentCodes d q t :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (T.graphSetoid hd) ⟨q,hq⟩ ⟨t,ht⟩ h⟩

def quotientModel (hd : M.Empty d) : TwoSortedModel (T.Sets hd) (Classes M d) where
  mem := Quotient.lift₂ (fun q t : GraphCode M d => M.CodeMember d q.val t.val)
    (fun _ _ _ _ hq ht => propext (T.code_member_respects hd hq ht))
  inClass q c := Quotient.lift (fun q : GraphCode M d => M.AtomicPart q.val c.val)
    (fun q t h => propext (c.property.2.2 q.val t.val h)) q

def readCode (hd : M.Empty d) (s : Kind) (x : D) (hx : s.domain M d x) :
    (T.quotientModel hd).domain s :=
  match s with
  | .set => T.mkSet hd x hx
  | .class => ⟨x,hx⟩

theorem readCode_surj (hd : M.Empty d) (s : Kind) (X : (T.quotientModel hd).domain s) :
    ∃ x, ∃ hx : s.domain M d x, T.readCode hd s x hx = X := by
  cases s with
  | set =>
    obtain ⟨q,hq⟩ := Quotient.exists_rep X
    exact ⟨q.val,q.property,hq⟩
  | «class» => exact ⟨X.val,X.property,rfl⟩

def readValuation (hd : M.Empty d) (v : Fin Γ.length → D)
    (hv : Admissible M d Γ v) : (T.quotientModel hd).Valuation Γ :=
  fun s i => T.readCode hd s (v i.index) (hv s i)

theorem admissible_push {v : Fin Γ.length → D} (hv : Admissible M d Γ v)
    {x : D} (hx : s.domain M d x) : Admissible M d (s :: Γ) (extend x v) := by
  intro t i
  cases i with
  | zero => exact hx
  | succ i => exact hv t i

theorem readValuation_push (hd : M.Empty d) {v : Fin Γ.length → D} (hv : Admissible M d Γ v)
    {x : D} (hx : s.domain M d x) :
    T.readValuation hd (extend x v) (admissible_push hv hx) =
      (T.readValuation hd v hv).push (T.readCode hd s x hx) := by
  funext t i
  cases i <;> rfl

theorem holds_iff_eval (hd : M.Empty d) (p : ClassFormula Γ)
    (v : Fin Γ.length → D) (hv : Admissible M d Γ v) :
    p.holds (T.quotientModel hd) (T.readValuation hd v hv) ↔ p.eval M d v := by
  induction p with
  | falsum | setMem | classMem => rfl
  | setEq i j => exact T.mkSet_eq_iff hd (hv .set i) (hv .set j)
  | classEq =>
    refine ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    simp only [ClassFormula.holds, ClassFormula.eval, hp, hq]
  | neg p hp => simp only [ClassFormula.holds, ClassFormula.eval, hp]
  | all s p hp | ex s p hp =>
    have h (x : D) (hx : s.domain M d x) :
        p.holds (T.quotientModel hd) ((T.readValuation hd v hv).push (T.readCode hd s x hx)) ↔
          p.eval M d (extend x v) := by
      rw [← T.readValuation_push hd hv hx]
      exact hp _ _
    first
    | constructor
      · intro k x hx
        exact (h x hx).mp (k (T.readCode hd s x hx))
      · intro k X
        obtain ⟨x,hx,rfl⟩ := T.readCode_surj hd s X
        exact (h x hx).mpr (k x hx)
    | constructor
      · rintro ⟨X,k⟩
        obtain ⟨x,hx,rfl⟩ := T.readCode_surj hd s X
        exact ⟨x,hx,(h x hx).mp k⟩
      · rintro ⟨x,hx,k⟩
        exact ⟨T.readCode hd s x hx,(h x hx).mpr k⟩

theorem readValuation_surj (hd : M.Empty d) (V : (T.quotientModel hd).Valuation Γ) :
    ∃ v, ∃ hv : Admissible M d Γ v, T.readValuation hd v hv = V := by
  have h (i : Fin Γ.length) :
      ∃ q, ∃ hq : (Variable.fromIndex Γ i).fst.domain M d q,
        T.readCode hd (Variable.fromIndex Γ i).fst q hq = V _ (Variable.fromIndex Γ i).snd :=
    T.readCode_surj hd _ _
  let v (i : Fin Γ.length) := Classical.choose (h i)
  have spec (i : Fin Γ.length) :
      ∃ hq : (Variable.fromIndex Γ i).fst.domain M d (v i),
        T.readCode hd (Variable.fromIndex Γ i).fst (v i) hq =
          V _ (Variable.fromIndex Γ i).snd :=
    Classical.choose_spec (h i)
  have hv : Admissible M d Γ v := by
    intro s i
    have hi := spec i.index
    rw [Variable.fromIndex_index] at hi
    exact hi.choose
  refine ⟨v,hv,?_⟩
  funext s i
  have hi := spec i.index
  rw [Variable.fromIndex_index] at hi
  obtain ⟨_,he⟩ := hi
  exact he

theorem quotient_comprehension (hd : M.Empty d) (p : ClassFormula (.set :: Γ))
    (V : (T.quotientModel hd).Valuation Γ) :
    ∃ c : Classes M d, ∀ x : T.Sets hd,
      ((T.quotientModel hd).inClass x c ↔ p.holds (T.quotientModel hd) (V.push x)) := by
  obtain ⟨v,hv,rfl⟩ := T.readValuation_surj hd V
  obtain ⟨c,hc,h⟩ := T.interpreted_class_comprehension hd p v hv
  refine ⟨⟨c,hc⟩,?_⟩
  intro x
  induction x using Quotient.inductionOn with
  | h q =>
    have he := T.holds_iff_eval hd p (extend q.val v) (admissible_push hv (s := .set) q.property)
    rw [T.readValuation_push hd hv (s := .set) q.property] at he
    exact (h q.val q.property).trans he.symm

theorem quotient_separation (hd : M.Empty d) (p : ClassFormula (.set :: Γ))
    (V : (T.quotientModel hd).Valuation Γ) (X : T.Sets hd) :
    ∃ Y : T.Sets hd, ∀ x : T.Sets hd, (T.quotientModel hd).mem x Y ↔
      (T.quotientModel hd).mem x X ∧ p.holds (T.quotientModel hd) (V.push x) := by
  obtain ⟨v,hv,rfl⟩ := T.readValuation_surj hd V
  induction X using Quotient.inductionOn with
  | h q =>
    obtain ⟨Y,hY,he⟩ := T.interpreted_separation hd p v hv q.property
    refine ⟨T.mkSet hd Y hY,?_⟩
    intro x
    induction x using Quotient.inductionOn with
    | h s =>
      have h := T.holds_iff_eval hd p (extend s.val v) (admissible_push hv (s := .set) s.property)
      rw [T.readValuation_push hd hv (s := .set) s.property] at h
      exact (he s.val s.property).trans (and_congr Iff.rfl h.symm)

theorem quotient_replacement (hd : M.Empty d) (p : ClassFormula (.set :: .set :: Γ))
    (V : (T.quotientModel hd).Valuation Γ) (X : T.Sets hd)
    (total : ∀ x, (T.quotientModel hd).mem x X →
      ∃ y, p.holds (T.quotientModel hd) ((V.push (s := .set) y).push (s := .set) x))
    (unique : ∀ x y z, (T.quotientModel hd).mem x X →
      p.holds (T.quotientModel hd) ((V.push (s := .set) y).push (s := .set) x) →
      p.holds (T.quotientModel hd) ((V.push (s := .set) z).push (s := .set) x) → y = z) :
    ∃ Y : T.Sets hd, ∀ y, (T.quotientModel hd).mem y Y ↔
      ∃ x, (T.quotientModel hd).mem x X ∧
        p.holds (T.quotientModel hd) ((V.push (s := .set) y).push (s := .set) x) := by
  obtain ⟨v,hv,rfl⟩ := T.readValuation_surj hd V
  have hEval (q s : GraphCode M d) :
      p.holds (T.quotientModel hd) (((T.readValuation hd v hv).push (s := .set)
        (T.mkSet hd s.val s.property)).push (s := .set) (T.mkSet hd q.val q.property)) ↔
        p.eval M d (extend q.val (extend s.val v)) := by
    have hs := admissible_push hv (s := .set) s.property
    have h := T.holds_iff_eval hd p _ (admissible_push hs (s := .set) q.property)
    rw [T.readValuation_push hd hs (s := .set) q.property,
      T.readValuation_push hd hv (s := .set) s.property] at h
    exact h
  induction X using Quotient.inductionOn with
  | h X =>
    have ht (q : D) (hq : M.CodeMember d q X.val) :
        ∃ s, M.IsGraphCode d s ∧ p.eval M d (extend q (extend s v)) := by
      have hqc : M.IsGraphCode d q := by
        obtain ⟨a,e,x,b,f,y,h,_,_⟩ := hq
        exact ⟨a,e,x,h⟩
      obtain ⟨y,hy⟩ := total (T.mkSet hd q hqc) hq
      obtain ⟨s,rfl⟩ := Quotient.exists_rep y
      exact ⟨s.val,s.property,(hEval ⟨q,hqc⟩ s).mp hy⟩
    have hu (q s t : D) (hq : M.CodeMember d q X.val)
        (hs : M.IsGraphCode d s) (ht' : M.IsGraphCode d t)
        (h : p.eval M d (extend q (extend s v))) (h' : p.eval M d (extend q (extend t v))) :
        M.EquivalentCodes d s t := by
      have hqc : M.IsGraphCode d q := by
        obtain ⟨a,e,x,b,f,y,h,_,_⟩ := hq
        exact ⟨a,e,x,h⟩
      exact (T.mkSet_eq_iff hd hs ht').mp (unique (T.mkSet hd q hqc)
        (T.mkSet hd s hs) (T.mkSet hd t ht') hq
        ((hEval ⟨q,hqc⟩ ⟨s,hs⟩).mpr h) ((hEval ⟨q,hqc⟩ ⟨t,ht'⟩).mpr h'))
    obtain ⟨Y,hY,h⟩ := T.interpreted_replacement hd p v hv X.property ht hu
    refine ⟨T.mkSet hd Y hY,?_⟩
    intro y
    induction y using Quotient.inductionOn with
    | h s =>
      constructor
      · intro hs
        obtain ⟨q,hq,hp⟩ := (h s.val s.property).mp hs
        have hqc : M.IsGraphCode d q := by
          obtain ⟨a,e,x,b,f,y,h,_,_⟩ := hq
          exact ⟨a,e,x,h⟩
        exact ⟨T.mkSet hd q hqc,hq,(hEval ⟨q,hqc⟩ s).mpr hp⟩
      · rintro ⟨x,hx,hp⟩
        obtain ⟨q,rfl⟩ := Quotient.exists_rep x
        exact (h s.val s.property).mpr ⟨q.val,hx,(hEval q s).mp hp⟩

end Core
end Mereology
