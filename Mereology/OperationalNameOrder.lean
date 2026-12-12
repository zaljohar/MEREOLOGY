import Mereology.OperationalChoice
import Mereology.BoundedGraphSets
import Mereology.PairedAxioms
import Mereology.OperationalFormulaTools

namespace Mereology.Paired

universe u
variable {D : Type u} {M : Structure D}

inductive NameOperation where
  | root | empty | occupied | tag
  deriving DecidableEq

def NameOperation.index : NameOperation → Nat
  | .root => 0 | .empty => 1 | .occupied => 2 | .tag => 3

theorem NameOperation.index_injective : Function.Injective NameOperation.index := by
  intro a b h
  cases a <;> cases b <;> simp_all [NameOperation.index]

structure NameKey (D : Type u) where
  cutoff : D
  fibre : D
  root : D
  operation : NameOperation

def NameKey.Types (M : Structure D) (k : NameKey D) : Prop :=
  M.IsType k.cutoff ∧ M.IsType k.fibre ∧ M.IsType k.root

def NameKey.Lt (M : Structure D) (a b : NameKey D) : Prop :=
  M.toLanguageStructure.Below a.cutoff b.cutoff ∨ a.cutoff = b.cutoff ∧
    (M.toLanguageStructure.Below a.fibre b.fibre ∨ a.fibre = b.fibre ∧
      (M.toLanguageStructure.Below a.root b.root ∨ a.root = b.root ∧
        a.operation.index < b.operation.index))

def NameKey.Output (M : Structure D) (k : NameKey D) (x : D) : Prop :=
  M.IsType k.cutoff ∧ M.IsType k.fibre ∧ M.Zero k.root ∧
  M.toLanguageStructure.Below k.fibre k.cutoff ∧ M.toLanguageStructure.Below k.root k.cutoff ∧
  M.Stage k.cutoff x ∧
  match k.operation with
  | .root => k.fibre = k.root ∧ ∀ y, M.TypeFibre k.cutoff k.fibre y ↔ y = x
  | .empty => M.Next k.root k.fibre ∧ ∀ y, M.EmptyFibre k.cutoff k.fibre y ↔ y = x
  | .occupied => M.Next k.root k.fibre ∧ ∀ y, M.NonemptyFibre k.cutoff k.fibre y ↔ y = x
  | .tag => ∀ y, M.TagRead k.cutoff k.fibre k.root y ↔ y = x

/-- The four finite branches of a name are first-order predicates on the
cutoff, fibre, root, and output, in valuation slots 0, 2, 4, and 6. -/
def NameOperation.quotedOutput (op : NameOperation) :
    {f : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      f.realize M v ↔ (NameKey.mk (v 0) (v 2) (v 4) op).Output M (v 6)} := by
  cases op
  all_goals
    simp only [NameKey.Output]
    quote_paired_open 4

theorem NameKey.output_types {k : NameKey D} {x : D} (h : k.Output M x) : k.Types M :=
  ⟨h.1,h.2.1,h.2.2.1.1⟩

theorem NameKey.output_stage {k : NameKey D} {x : D} (h : k.Output M x) : M.Stage k.cutoff x :=
  h.2.2.2.2.2.1

theorem NameKey.output_unique {k : NameKey D} {x y : D}
    (hx : k.Output M x) (hy : k.Output M y) : x = y := by
  obtain ⟨t,e,z,k⟩ := k
  obtain ⟨_,_,_,_,_,_,hx⟩ := hx
  obtain ⟨_,_,_,_,_,_,hy⟩ := hy
  cases k
  · exact (hy.2 x).mp ((hx.2 x).mpr rfl)
  · exact (hy.2 x).mp ((hx.2 x).mpr rfl)
  · exact (hy.2 x).mp ((hx.2 x).mpr rfl)
  · exact (hy x).mp ((hx x).mpr rfl)

theorem operationalName_iff_output {x : D} : M.OperationalName x ↔ ∃ k : NameKey D, k.Output M x := by
  constructor
  · rintro ⟨t,e,z,ht,he,hz,het,hzt,hs,h⟩
    rcases h with h | h | h | h
    · exact ⟨⟨t,e,z,.root⟩,ht,he,hz,het,hzt,hs,h⟩
    · exact ⟨⟨t,e,z,.empty⟩,ht,he,hz,het,hzt,hs,h⟩
    · exact ⟨⟨t,e,z,.occupied⟩,ht,he,hz,het,hzt,hs,h⟩
    · exact ⟨⟨t,e,z,.tag⟩,ht,he,hz,het,hzt,hs,h⟩
  · rintro ⟨⟨t,e,z,k⟩,ht,he,hz,het,hzt,hs,h⟩
    refine ⟨t,e,z,ht,he,hz,het,hzt,hs,?_⟩
    cases k
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

namespace BaseTheory

variable (T : BaseTheory M)
include T

theorem below_trans_on_types {a b c : D} (ha : M.IsType a) (hb : M.IsType b)
    (hab : M.toLanguageStructure.Below a b) (hbc : M.toLanguageStructure.Below b c) :
    M.toLanguageStructure.Below a c :=
  ⟨⟨hab.1.1,hbc.1.2.1,fun z hz hc => hab.1.2.2 z hz (hbc.1.2.2 z hz hc)⟩,
    fun h => T.below_asymm ha hb hab (h.symm ▸ hbc)⟩

theorem key_lt_trans {a b c : NameKey D} (ha : a.Types M) (hb : b.Types M)
    (hab : a.Lt M b) (hbc : b.Lt M c) : a.Lt M c := by
  unfold NameKey.Lt at *
  let tr := @below_trans_on_types D M T
  rcases hab with h | ⟨h,ha'⟩ <;> rcases hbc with k | ⟨k,hb'⟩
  · exact .inl (tr ha.1 hb.1 h k)
  · exact .inl (k ▸ h)
  · exact .inl (h.symm ▸ k)
  · refine .inr ⟨h.trans k,?_⟩
    rcases ha' with h | ⟨h,ha'⟩ <;> rcases hb' with k | ⟨k,hb'⟩
    · exact .inl (tr ha.2.1 hb.2.1 h k)
    · exact .inl (k ▸ h)
    · exact .inl (h.symm ▸ k)
    · refine .inr ⟨h.trans k,?_⟩
      rcases ha' with h | ⟨h,ha'⟩ <;> rcases hb' with k | ⟨k,hb'⟩
      · exact .inl (tr ha.2.2 hb.2.2 h k)
      · exact .inl (k ▸ h)
      · exact .inl (h.symm ▸ k)
      · exact .inr ⟨h.trans k,Nat.lt_trans ha' hb'⟩

theorem key_trichotomy {a b : NameKey D} (ha : a.Types M) (hb : b.Types M) :
    a = b ∨ a.Lt M b ∨ b.Lt M a := by
  rcases T.type_trichotomy ha.1 hb.1 with h | h | h
  · rcases T.type_trichotomy ha.2.1 hb.2.1 with k | k | k
    · rcases T.type_trichotomy ha.2.2 hb.2.2 with j | j | j
      · rcases Nat.lt_trichotomy a.operation.index b.operation.index with n | n | n
        · exact .inr (.inl (.inr ⟨h,.inr ⟨k,.inr ⟨j,n⟩⟩⟩))
        · have ek := NameOperation.index_injective n
          cases a
          cases b
          simp_all
        · exact .inr (.inr (.inr ⟨h.symm,.inr ⟨k.symm,.inr ⟨j.symm,n⟩⟩⟩))
      · exact .inr (.inl (.inr ⟨h,.inr ⟨k,.inl j⟩⟩))
      · exact .inr (.inr (.inr ⟨h.symm,.inr ⟨k.symm,.inl j⟩⟩))
    · exact .inr (.inl (.inr ⟨h,.inl k⟩))
    · exact .inr (.inr (.inr ⟨h.symm,.inl k⟩))
  · exact .inr (.inl (.inl h))
  · exact .inr (.inr (.inl h))

end BaseTheory

theorem NameKey.lt_cutoff {a b : NameKey D} (h : a.Lt M b) :
    M.toLanguageStructure.Below a.cutoff b.cutoff ∨ a.cutoff = b.cutoff :=
  h.elim Or.inl (fun h => Or.inr h.1)

theorem NameKey.lt_irrefl (a : NameKey D) : ¬ a.Lt M a := by
  simp [NameKey.Lt, LanguageStructure.Below]

private def anyOperation (f : NameOperation → Formula) : Formula :=
  .neg (.conj (.neg (f .root)) (.conj (.neg (f .empty))
    (.conj (.neg (f .occupied)) (.neg (f .tag)))))

private theorem anyOperation_correct (f : NameOperation → Formula) (v : Nat → D) :
    (anyOperation f).realize M v ↔ ∃ o, (f o).realize M v := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h ⟨fun h => hn ⟨.root,h⟩,fun h => hn ⟨.empty,h⟩,
      fun h => hn ⟨.occupied,h⟩,fun h => hn ⟨.tag,h⟩⟩
  · rintro ⟨o,ho⟩ hn
    cases o
    · exact hn.1 ho
    · exact hn.2.1 ho
    · exact hn.2.2.1 ho
    · exact hn.2.2.2 ho

/-- A fixed set of parameters and one formula for each operation branch.
Valuation coordinates zero, two and four hold the three type components. -/
structure KeyFormula (D : Type u) where
  code : NameOperation → Formula
  params : Nat → D

def KeyFormula.accepts (F : KeyFormula D) (M : Structure D) (k : NameKey D) : Prop :=
  (F.code k.operation).realize M
    (assign (assign (assign F.params 0 k.cutoff) 2 k.fibre) 4 k.root)

namespace BaseTheory

variable (T : BaseTheory M)
include T

private theorem least_at (i : Nat) (f : Formula) (v : Nat → D)
    (hTypes : ∀ x, M.toLanguageStructure.Atom x → f.realize M (assign v i x) → M.IsType x)
    (hne : ∃ x, M.IsType x ∧ f.realize M (assign v i x)) :
    ∃ x, M.IsType x ∧ f.realize M (assign v i x) ∧
      ∀ y, M.IsType y → f.realize M (assign v i y) → y ≠ x →
        M.toLanguageStructure.Below x y := by
  have h (x : D) :
      (f.reindex (Formula.swap i)).realize M (assign (v ∘ Formula.swap i) 0 x) ↔
        f.realize M (assign v i x) := by
    rw [Formula.reindex_correct M _ (Formula.swap_injective i),Formula.swap_assign]
  obtain ⟨x,⟨⟨ht,hf⟩,hmin⟩,_⟩ := T.least_definable_types (f.reindex (Formula.swap i))
    (v ∘ Formula.swap i) (fun x ha hf => hTypes x ha ((h x).mp hf))
    (by obtain ⟨x,ht,hf⟩ := hne; exact ⟨x,ht,(h x).mpr hf⟩)
  exact ⟨x,ht,(h x).mp hf,fun y ht hf => hmin y ht ((h y).mpr hf)⟩

omit T in
private theorem least_operation (P : NameOperation → Prop) (h : ∃ o, P o) :
    ∃ o, P o ∧ ∀ p, P p → o.index ≤ p.index := by
  classical
  by_cases h0 : P .root
  · exact ⟨.root,h0,fun _ _ => Nat.zero_le _⟩
  by_cases h1 : P .empty
  · refine ⟨.empty,h1,fun p hp => ?_⟩
    cases p
    · exact (h0 hp).elim
    all_goals decide
  by_cases h2 : P .occupied
  · refine ⟨.occupied,h2,fun p hp => ?_⟩
    cases p
    · exact (h0 hp).elim
    · exact (h1 hp).elim
    all_goals decide
  obtain ⟨p,hp⟩ := h
  have h3 : P .tag := by
    cases p
    · exact (h0 hp).elim
    · exact (h1 hp).elim
    · exact (h2 hp).elim
    · exact hp
  refine ⟨.tag,h3,fun p hp => ?_⟩
  cases p
  · exact (h0 hp).elim
  · exact (h1 hp).elim
  · exact (h2 hp).elim
  · decide

/-- Lexicographic minimization of represented collections of ON keys.
Each of the three successive projections is minimized by restricted
Foundation. The final projection is the four-element operation order. -/
theorem least_key (F : KeyFormula D)
    (hTypes : ∀ k, F.accepts M k → k.Types M) (hne : ∃ k, F.accepts M k) :
    ∃ k, F.accepts M k ∧ ∀ j, F.accepts M j → j = k ∨ k.Lt M j := by
  let P (t e z : D) (o : NameOperation) := F.accepts M ⟨t,e,z,o⟩
  let A := anyOperation F.code
  have hA (t e z : D) :
      A.realize M (assign (assign (assign F.params 0 t) 2 e) 4 z) ↔ ∃ o, P t e z o :=
    anyOperation_correct _ _
  have hT (t : D) :
      (Formula.ex 2 (.ex 4 A)).realize M (assign F.params 0 t) ↔ ∃ e z o, P t e z o := by
    simp only [Formula.realize,hA]
  obtain ⟨t,_,ht,htMin⟩ := T.least_at 0 (.ex 2 (.ex 4 A)) F.params
    (fun t _ h => by obtain ⟨e,z,o,ho⟩ := (hT t).mp h; exact (hTypes ⟨t,e,z,o⟩ ho).1)
    (by obtain ⟨k,hk⟩ := hne
        exact ⟨k.cutoff,(hTypes k hk).1,(hT k.cutoff).mpr ⟨k.fibre,k.root,k.operation,hk⟩⟩)
  have hE (e : D) :
      (Formula.ex 4 A).realize M (assign (assign F.params 0 t) 2 e) ↔ ∃ z o, P t e z o := by
    simp only [Formula.realize,hA]
  obtain ⟨e,_,he,heMin⟩ := T.least_at 2 (.ex 4 A) (assign F.params 0 t)
    (fun e _ h => by obtain ⟨z,o,ho⟩ := (hE e).mp h; exact (hTypes ⟨t,e,z,o⟩ ho).2.1)
    (by obtain ⟨e,z,o,ho⟩ := (hT t).mp ht
        exact ⟨e,(hTypes ⟨t,e,z,o⟩ ho).2.1,(hE e).mpr ⟨z,o,ho⟩⟩)
  obtain ⟨z,_,hz,hzMin⟩ := T.least_at 4 A (assign (assign F.params 0 t) 2 e)
    (fun z _ h => by obtain ⟨o,ho⟩ := (hA t e z).mp h; exact (hTypes ⟨t,e,z,o⟩ ho).2.2)
    (by obtain ⟨z,o,ho⟩ := (hE e).mp he
        exact ⟨z,(hTypes ⟨t,e,z,o⟩ ho).2.2,(hA t e z).mpr ⟨o,ho⟩⟩)
  obtain ⟨o,ho,hoMin⟩ := least_operation (P t e z) ((hA t e z).mp hz)
  refine ⟨⟨t,e,z,o⟩,ho,?_⟩
  rintro ⟨t',e',z',o'⟩ hj
  have hjTypes := hTypes ⟨t',e',z',o'⟩ hj
  classical
  by_cases ht' : t' = t
  · subst t'
    by_cases he' : e' = e
    · subst e'
      by_cases hz' : z' = z
      · subst z'
        by_cases ho' : o' = o
        · exact .inl (by subst o'; rfl)
        · exact .inr (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,
            Nat.lt_of_le_of_ne (hoMin o' hj) (fun eq => ho' (NameOperation.index_injective eq.symm))⟩⟩⟩)
      · exact .inr (.inr ⟨rfl,.inr ⟨rfl,.inl
          (hzMin z' hjTypes.2.2 ((hA t e z').mpr ⟨o',hj⟩) hz')⟩⟩)
    · exact .inr (.inr ⟨rfl,.inl (heMin e' hjTypes.2.1 ((hE e').mpr ⟨z',o',hj⟩) he')⟩)
  · exact .inr (.inl (htMin t' hjTypes.1 ((hT t').mpr ⟨e',z',o',hj⟩) ht'))

end BaseTheory

private def selectedSlot (i : Nat) : Nat := if i = 0 then 8 else 2*i+1

private theorem selectedSlot_injective : Function.Injective selectedSlot := by
  intro a b h
  unfold selectedSlot at h
  split at h <;> split at h <;> omega

private def selectedKeys (f : Formula) (v : Nat → D) : KeyFormula D where
  code op := .ex 6 (.ex 8 (.conj ((NameOperation.quotedOutput.{u} op).val)
    (.conj (.labels 8 6) (f.reindex selectedSlot))))
  params j := v (j / 2)

private theorem selectedKeys_correct (f : Formula) (v : Nat → D) (k : NameKey D) :
    (selectedKeys f v).accepts M k ↔
      ∃ x a, k.Output M x ∧ M.labels a x ∧ f.realize M (assign v 0 a) := by
  let p := assign (assign (assign (selectedKeys f v).params 0 k.cutoff) 2 k.fibre) 4 k.root
  change (∃ x a, (k.operation.quotedOutput.val).realize M (assign (assign p 6 x) 8 a) ∧
    M.labels a x ∧ (f.reindex selectedSlot).realize M (assign (assign p 6 x) 8 a)) ↔ _
  have hOut (x a : D) :
      k.operation.quotedOutput.val.realize M (assign (assign p 6 x) 8 a) ↔ k.Output M x := by
    rw [k.operation.quotedOutput.property]
    simp [p, assign]
  have hEval (x a : D) :
      (f.reindex selectedSlot).realize M (assign (assign p 6 x) 8 a) ↔ f.realize M (assign v 0 a) := by
    rw [Formula.reindex_correct M _ selectedSlot_injective]
    have he : assign (assign p 6 x) 8 a ∘ selectedSlot = assign v 0 a := by
      funext i
      by_cases hi : i = 0
      · simp [selectedSlot,hi]
      · simp only [Function.comp_apply,selectedSlot,hi,if_false]
        rw [assign_other _ _ _ _ (by omega),assign_other _ _ _ _ (by omega)]
        unfold p
        rw [assign_other _ _ _ _ (by omega),assign_other _ _ _ _ (by omega),
          assign_other _ _ _ _ (by omega),assign_other _ _ _ _ hi]
        change v ((2*i+1)/2) = v i
        congr 1
        omega
    rw [he]
  exact exists_congr (fun x => exists_congr fun a =>
    and_congr (hOut x a) (and_congr Iff.rfl (hEval x a)))

/-- Among any nonempty definable collection of labels, the operational
names have a least key. The key determines a unique label. -/
theorem OperationalTheory.least_selected_label (T : OperationalTheory M) (f : Formula) (v : Nat → D)
    (h : ∃ a x, M.labels a x ∧ f.realize M (assign v 0 a)) :
    ∃ (k : NameKey D) (a x : D), k.Output M x ∧ M.labels a x ∧ f.realize M (assign v 0 a) ∧
      ∀ (j : NameKey D) b y, j.Output M y → M.labels b y → f.realize M (assign v 0 b) →
        (j = k ∧ b = a) ∨ k.Lt M j := by
  obtain ⟨k,hk,hmin⟩ := T.toBaseTheory.least_key (selectedKeys f v)
    (fun k hk => by
      obtain ⟨x,a,hx,_,_⟩ := (selectedKeys_correct f v k).mp hk
      exact NameKey.output_types hx)
    (by obtain ⟨a,x,hax,hf⟩ := h
        obtain ⟨k,hk⟩ := operationalName_iff_output.mp (T.naming x ⟨a,hax⟩)
        exact ⟨k,(selectedKeys_correct f v k).mpr ⟨x,a,hk,hax,hf⟩⟩)
  obtain ⟨x,a,hx,ha,hf⟩ := (selectedKeys_correct f v k).mp hk
  refine ⟨k,a,x,hx,ha,hf,?_⟩
  intro j b y hy hb hfb
  rcases hmin j ((selectedKeys_correct f v j).mpr ⟨y,b,hy,hb,hfb⟩) with rfl | h
  · exact .inl ⟨rfl,(T.labelIdentity hb ha).mpr (NameKey.output_unique hy hx)⟩
  · exact .inr h

namespace CoreRestriction

variable (T : BaseTheory M) {d : Domain M} (hd : (model M).Empty d)

/-- A fixed finite cutoff bounds every selected name with an earlier
lexicographic key. This collects predecessor graph codes directly,
without passing through a rank hierarchy in the quotient. -/
theorem set_of_earlier_names (upper : NameKey D) (hu : upper.Types M)
    (f : Formula) (v : Nat → D)
    (selected : ∀ a, M.toLanguageStructure.Atom a → f.realize M (assign v 0 a) →
      ∃ ha : Valid M a, (model M).IsGraphCode d ⟨a,ha⟩ ∧
        ∃ k : NameKey D, k.Lt M upper ∧ ∃ X : Domain M,
          (model M).labels ⟨a,ha⟩ X ∧ k.Output M X.val) :
    ∃ Y : (core T).Sets hd, ∀ X : (core T).Sets hd,
      ((core T).quotientModel hd).mem X Y ↔
        ∃ q : Domain M, ∃ hq : (model M).IsGraphCode d q,
          f.realize M (assign v 0 q.val) ∧ (core T).mkSet hd q hq = X := by
  let t : Domain M := ⟨upper.cutoff,atom_valid hu.1.1.1 hu.1.2⟩
  obtain ⟨l,hl,htl⟩ := (core T).cofinal_limits t ((empty_iff T t).mpr hu.1)
  refine set_of_paired_selection T hd f v l hl.1 ?_
  intro a ha hf
  obtain ⟨hv,hg,k,hk,X,hX,hout⟩ := selected a ha hf
  have ht := NameKey.output_types hout
  let q : Domain M := ⟨k.cutoff,atom_valid ht.1.1.1 ht.1.2⟩
  have hBound := graph_code_below_stage T (q := ⟨a,hv⟩) (t := q)
    ⟨X,hX,NameKey.output_stage hout⟩
  have hql : (model M).Below q l := by
    rcases NameKey.lt_cutoff hk with h | h
    · exact (core T).below_trans ((below_iff T q t).mpr h) htl
    · have e : q = t := Subtype.ext h
      exact e.symm ▸ htl
  exact ⟨hv,hg,(core T).atom_below_mono hBound hql⟩

end CoreRestriction

end Mereology.Paired
