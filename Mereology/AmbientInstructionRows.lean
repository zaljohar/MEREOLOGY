import Mereology.AmbientStageDecode
import Mereology.AmbientTreeTruthTable

namespace Mereology.AmbientProfileTrees

open OrdinalStages
open ClassTemplate (val1 val2 val3)
open AmbientTreeAggregates (singleton tuple)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "P" => leaves T E H A
local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2

private def representedOperand (I : Aggregate T E H A) : ClassTemplate N [.set] :=
  (ClassTemplate.atom (.classMem v1 v0)).fix (s := .class) I.val

private theorem representedOperand_correct (I : Aggregate T E H A) (a : U) :
    (representedOperand T E H A I).holds (val1 N a) ↔ AmbientTreeAggregates.covers T P I a := by
  simp only [representedOperand,ClassTemplate.holds_fix,ClassTemplate.holds_atom,
    ClassFormula.holds,val1,TwoSortedModel.Valuation.push]
  exact Iff.rfl

private noncomputable def binaryTest (F : ClassTemplate N [.class,.class])
    (bound : U) (I B : Aggregate T E H A) (i j : Nat) : ClassTemplate N [.set] :=
  let body : ClassTemplate N [.class,.class,.set] :=
    (((slot T E H A bound I B i).at2 v2 v1).conj ((slot T E H A bound I B j).at2 v2 v0)).conj
      (F.at2 v1 v0)
  (body.ex .class).ex .class

private theorem binaryTest_correct {F : ClassTemplate N [.class,.class]} {bound : U}
    (I B : Aggregate T E H A) (i j : Nat) (s : U) :
    (binaryTest T E H A F bound I B i j).holds (val1 N s) ↔
      ∃ X Y : Cl, (slot T E H A bound I B i).holds (val2 N s X) ∧
        (slot T E H A bound I B j).holds (val2 N s Y) ∧ F.holds (val2 N X Y) := by
  simp only [binaryTest,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at2,
    val1,val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain,and_assoc]

private noncomputable def ternaryTest (F : ClassTemplate N [.class,.class,.class])
    (bound : U) (I B : Aggregate T E H A) (i j k : Nat) : ClassTemplate N [.set] :=
  let body : ClassTemplate N [.class,.class,.class,.set] :=
    (((slot T E H A bound I B i).at2 v3 v2).conj ((slot T E H A bound I B j).at2 v3 v1)).conj
      (((slot T E H A bound I B k).at2 v3 v0).conj (F.at3 v2 v1 v0))
  ((body.ex .class).ex .class).ex .class

private theorem ternaryTest_correct {F : ClassTemplate N [.class,.class,.class]} {bound : U}
    (I B : Aggregate T E H A) (i j k : Nat) (s : U) :
    (ternaryTest T E H A F bound I B i j k).holds (val1 N s) ↔
      ∃ X Y Z : Cl, (slot T E H A bound I B i).holds (val2 N s X) ∧
        (slot T E H A bound I B j).holds (val2 N s Y) ∧
        (slot T E H A bound I B k).holds (val2 N s Z) ∧ F.holds (val3 N X Y Z) := by
  simp only [ternaryTest,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at2,
    ClassTemplate.holds_at3,val1,val2,val3,TwoSortedModel.Valuation.push,TwoSortedModel.domain,and_assoc]

private noncomputable def quantTest (z : U) (I : Aggregate T E H A) (width pos : Nat)
    (body : ClassTemplate N [.set]) : ClassTemplate N [.set] :=
  ((((AmbientTreeAggregates.tupleSpec T z (representedOperand T E H A I) width).at1 v0).conj
    ((AmbientTreeAggregates.agreeSpec T pos width).at2 v1 v0)).conj (body.at1 v0)).ex .set

private theorem quantTest_correct (z : U) (I : Aggregate T E H A) (width pos : Nat)
    (body : ClassTemplate N [.set]) (s : U) :
    (quantTest T E H A z I width pos body).holds (val1 N s) ↔
      ∃ xs : List U, xs.length = width ∧ (∀ x ∈ xs, AmbientTreeAggregates.covers T P I x) ∧
        (AmbientTreeAggregates.agreeSpec T pos width).holds (val2 N s (tuple (T := T) z xs)) ∧
        body.holds (val1 N (tuple (T := T) z xs)) := by
  simp only [quantTest,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at1,
    ClassTemplate.holds_at2,val1,val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨u,⟨hu,he⟩,hb⟩
    obtain ⟨xs,hlen,ha,rfl⟩ := (AmbientTreeAggregates.tupleSpec_correct T z _ width u).mp hu
    exact ⟨xs,hlen,fun x hx => (representedOperand_correct T E H A I x).mp (ha x hx),he,hb⟩
  · rintro ⟨xs,hlen,ha,he,hb⟩
    exact ⟨tuple (T := T) z xs,
      ⟨(AmbientTreeAggregates.tupleSpec_correct T z _ width _).mpr
        ⟨xs,hlen,fun x hx => (representedOperand_correct T E H A I x).mpr (ha x hx),rfl⟩,he⟩,hb⟩

/-- Compile one of the seven instructions to an ambient assignment test,
given tests for earlier lines. -/
noncomputable def stepRow (bound z : U) (I B : Aggregate T E H A) (width : Nat)
    (prior : Nat → ClassTemplate N [.set]) : Paired.Instruction Nat → ClassTemplate N [.set]
  | .equal i j => binaryTest T E H A (.atom (.classEq v0 v1)) bound I B i j
  | .part i j => binaryTest T E H A (interpretation T E H A).part bound I B i j
  | .labels i j => binaryTest T E H A (interpretation T E H A).labels bound I B i j
  | .pair i j k => ternaryTest T E H A (interpretation T E H A).pair bound I B i j k
  | .neg j => (prior j).neg
  | .conj j k => (prior j).conj (prior k)
  | .ex i j => quantTest T E H A z I width i (prior j)

def instructionAt {D : Type u} (index : Nat → D) : Paired.Instruction Nat → Paired.Instruction D
  | .equal i j => .equal (index i) (index j)
  | .part i j => .part (index i) (index j)
  | .labels i j => .labels (index i) (index j)
  | .pair i j k => .pair (index i) (index j) (index k)
  | .neg j => .neg (index j)
  | .conj j k => .conj (index j) (index k)
  | .ex i j => .ex (index i) (index j)

/-- Local correctness of the compiled instruction on every internal
assignment of the program's finite width. -/
theorem stepRow_correct (C : Paired.BaseTheory K)
    {t w : Aggregate T E H A} {bound : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (J : AmbientTreeAggregates.FiniteIndices (labels T E H A) w)
    {z : U} (hz : AmbientFiniteTrees.Tree T P z) (hZero : J.token 0 = z)
    (I B : Aggregate T E H A) (width : Nat)
    (prior : Nat → ClassTemplate N [.set]) (truth : Aggregate T E H A → Aggregate T E H A → Prop)
    (ins : Paired.Instruction Nat) (hWidth : ∀ i ∈ ins.positions, i < width)
    (hPrior : ∀ j ∈ ins.references, ∀ a (ha : AmbientFiniteTrees.Tree T P a) R,
      (K).Assignment (singleton T P hz) w I (singleton T P (J.valid width)) (singleton T P ha) R →
      ((prior j).holds (val1 N a) ↔ truth (singleton T P (J.valid j)) (singleton T P ha)))
    {s R : Aggregate T E H A}
    (ha : (K).Assignment (singleton T P hz) w I (singleton T P (J.valid width)) s R) :
    ∃ a, ∃ ht : AmbientFiniteTrees.Tree T P a, s = singleton T P ht ∧
      ((stepRow T E H A bound z I B width prior ins).holds (val1 N a) ↔
        (K).EvalStep t (singleton T P hz) w I B (singleton T P (J.valid width)) R truth s
          (instructionAt (fun i => singleton T P (J.valid i)) ins)) := by
  obtain ⟨xs,hxs,hCover,rfl,hEntry⟩ := AmbientTreeAggregates.assignment_list
    (labels T E H A) J C hz hZero ha
  let raw := tuple (T := T) z xs
  let hxTree (a : U) (hm : a ∈ xs) := I.property.2 a (hCover a hm)
  let hTree := AmbientTreeAggregates.tuple_tree hz xs hxTree
  let index := fun i => singleton T P (J.valid i)
  refine ⟨raw,hTree,rfl,?_⟩
  have operand (i : Nat) (hi : i < width) (X : Cl) :
      (slot T E H A bound I B i).holds (val2 N raw X) ↔
        ∃ Y : Aggregate T E H A, Y.val = X ∧ (K).Value t w I B R (index i) Y := by
    have hi' : i < xs.length := by omega
    have hx := hxTree xs[i] (List.getElem_mem hi')
    exact (slot_correct T E H A hs I B xs i hi' hx X).trans (exists_congr fun Y =>
      and_congr Iff.rfl (value_iff_decoded_slot T E H A J xs i hi' hx (hEntry i hi') Y).symm)
  have semantic₂ (F : ClassTemplate N [.class,.class]) (p : Aggregate T E H A → Aggregate T E H A → Prop)
      (hF : ∀ X Y, F.holds (val2 N X.val Y.val) ↔ p X Y) (i j : Nat)
      (hi : i < width) (hj : j < width) :
      (binaryTest T E H A F bound I B i j).holds (val1 N raw) ↔
        ∃ X Y, (K).Value t w I B R (index i) X ∧ (K).Value t w I B R (index j) Y ∧ p X Y := by
    rw [binaryTest_correct]
    constructor
    · rintro ⟨X,Y,hx,hy,h⟩
      obtain ⟨X,rfl,hvx⟩ := (operand i hi X).mp hx
      obtain ⟨Y,rfl,hvy⟩ := (operand j hj Y).mp hy
      exact ⟨X,Y,hvx,hvy,(hF X Y).mp h⟩
    · rintro ⟨X,Y,hx,hy,h⟩
      exact ⟨X.val,Y.val,(operand i hi X.val).mpr ⟨X,rfl,hx⟩,
        (operand j hj Y.val).mpr ⟨Y,rfl,hy⟩,(hF X Y).mpr h⟩
  cases ins with
  | equal i j =>
    exact semantic₂ (.atom (.classEq v0 v1)) (fun X Y => X = Y) (fun X Y => ⟨Subtype.ext,congrArg Subtype.val⟩)
      i j (hWidth i (by simp [Paired.Instruction.positions])) (hWidth j (by simp [Paired.Instruction.positions]))
  | part i j =>
    exact semantic₂ _ (K).part ((interpretation T E H A).part_correct) i j
      (hWidth i (by simp [Paired.Instruction.positions])) (hWidth j (by simp [Paired.Instruction.positions]))
  | labels i j =>
    exact semantic₂ _ (K).labels ((interpretation T E H A).labels_correct) i j
      (hWidth i (by simp [Paired.Instruction.positions])) (hWidth j (by simp [Paired.Instruction.positions]))
  | pair i j k =>
    have hi := hWidth i (by simp [Paired.Instruction.positions])
    have hj := hWidth j (by simp [Paired.Instruction.positions])
    have hk := hWidth k (by simp [Paired.Instruction.positions])
    change (ternaryTest T E H A (interpretation T E H A).pair bound I B i j k).holds _ ↔ _
    rw [ternaryTest_correct]
    constructor
    · rintro ⟨X,Y,Z,hx,hy,hz,hp⟩
      obtain ⟨X,rfl,hvx⟩ := (operand i hi X).mp hx
      obtain ⟨Y,rfl,hvy⟩ := (operand j hj Y).mp hy
      obtain ⟨Z,rfl,hvz⟩ := (operand k hk Z).mp hz
      exact ⟨X,Y,Z,hvx,hvy,hvz,((interpretation T E H A).pair_correct X Y Z).mp hp⟩
    · rintro ⟨X,Y,Z,hx,hy,hz,hp⟩
      exact ⟨X.val,Y.val,Z.val,(operand i hi X.val).mpr ⟨X,rfl,hx⟩,
        (operand j hj Y.val).mpr ⟨Y,rfl,hy⟩,(operand k hk Z.val).mpr ⟨Z,rfl,hz⟩,
        ((interpretation T E H A).pair_correct X Y Z).mpr hp⟩
  | neg j =>
    exact (ClassTemplate.holds_neg ..).trans (not_congr
      (hPrior j (by simp [Paired.Instruction.references]) raw hTree R ha))
  | conj j k =>
    exact (ClassTemplate.holds_conj ..).trans (and_congr
      (hPrior j (by simp [Paired.Instruction.references]) raw hTree R ha)
      (hPrior k (by simp [Paired.Instruction.references]) raw hTree R ha))
  | ex i j =>
    change (quantTest T E H A z I width i (prior j)).holds _ ↔ _
    rw [quantTest_correct]
    let same := fun ys => (AmbientTreeAggregates.agreeSpec T i width).holds
      (val2 N raw (tuple (T := T) z ys))
    have compare (ys : List U) (hy : ys.length = width) {R' : Aggregate T E H A}
        (hY : ∀ (n : Nat) (hn : n < ys.length) a,
          (K).Entry R' (index n) (index (n+1)) a ↔
            ∃ ht : AmbientFiniteTrees.Tree T P ys[n], a = singleton T P ht) :
        same ys ↔ (K).AgreesExcept w (index width) (index i) R R' :=
      (AmbientTreeAggregates.agreeSpec_correct T z i width xs ys (by omega) (by omega)).trans
        (AmbientTreeAggregates.agrees_except_iff_lists (labels T E H A) J xs ys hxs hy hEntry hY hxTree).symm
    constructor
    · rintro ⟨ys,hy,hCoverY,hSame,hVal⟩
      obtain ⟨R',hR',hY⟩ := AmbientTreeAggregates.tuple_assignment
        (labels T E H A) J hz hZero I ys hCoverY
      have hRwidth : (K).Assignment (singleton T P hz) w I (index width)
          (singleton T P (AmbientTreeAggregates.tuple_tree hz ys
            (fun y hy => I.property.2 y (hCoverY y hy)))) R' := by
        rw [← hy]
        exact hR' 
      exact ⟨_,R',hRwidth,(compare ys hy hY).mp hSame,
        (hPrior j (by simp [Paired.Instruction.references]) _ _ R' hRwidth).mp hVal⟩
    · rintro ⟨s',R',hR',hSame,hVal⟩
      obtain ⟨ys,hy,hCoverY,rfl,hY⟩ := AmbientTreeAggregates.assignment_list
        (labels T E H A) J C hz hZero hR'
      exact ⟨ys,hy,hCoverY,(compare ys hy hY).mpr hSame,
        (hPrior j (by simp [Paired.Instruction.references]) _ _ R' hR').mpr hVal⟩

private theorem singleton_index_injective {w : Aggregate T E H A}
    (J : AmbientTreeAggregates.FiniteIndices (labels T E H A) w) :
    Function.Injective (fun n => singleton T P (J.valid n)) := by
  intro i j h
  apply J.injective
  apply (AmbientTreeAggregates.singleton_covers T P (J.valid j) _).mp
  change AmbientTreeAggregates.covers T P ((fun n => singleton T P (J.valid n)) j) (J.token i)
  rw [← h]
  exact (AmbientTreeAggregates.singleton_covers T P (J.valid i) _).mpr rfl

private theorem below_index {w : Aggregate T E H A}
    (J : AmbientTreeAggregates.FiniteIndices (labels T E H A) w) {i j : Nat} (h : i < j) :
    (K).toLanguageStructure.Below (singleton T P (J.valid i)) (singleton T P (J.valid j)) :=
  (J.below j _ (J.index i)).mpr ⟨i,h,rfl⟩

noncomputable def programRow (bound z : U) (I B : Aggregate T E H A) (width : Nat)
    {n : Nat} (program : Fin (n+1) → Paired.Instruction Nat) (i : Nat) :
    ClassTemplate N [.set] :=
  if hi : i < n+1 then
    stepRow T E H A bound z I B width
      (fun j => if _h : j < i then programRow bound z I B width program j else .atom .falsum)
      (program ⟨i,hi⟩)
  else .atom .falsum
termination_by i

/-- Every finite numbered program whose references point to earlier
lines has its internal formula code and truth table. The row formulas
are computed, rather than assumed as independent witnesses. -/
theorem numeric_program_table (C : Paired.BaseTheory K)
    {t w : Aggregate T E H A} {bound : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (J : AmbientTreeAggregates.FiniteIndices (labels T E H A) w)
    {z : U} (hz : AmbientFiniteTrees.Tree T P z) (hZero : J.token 0 = z)
    (hLeaf : ∃ x, z = AmbientFiniteTrees.leaf T x)
    (hType : (K).IsType (singleton T P hz))
    (I B : Aggregate T E H A) (width : Nat)
    {n : Nat} (program : Fin (n+1) → Paired.Instruction Nat)
    (hWidth : ∀ i, ∀ j ∈ (program i).positions, j < width)
    (hReference : ∀ i, ∀ j ∈ (program i).references, j < i.val) :
    ∃ F Q, (K).FormulaCode (singleton T P hz) w
      (fun j : Fin 7 => singleton T P (J.valid j.val)) F (singleton T P (J.valid n))
      (singleton T P (J.valid width)) ∧
      (K).TruthTable t (singleton T P hz) w (fun j : Fin 7 => singleton T P (J.valid j.val))
        I B F (singleton T P (J.valid n)) (singleton T P (J.valid width)) Q ∧
      ∀ (i : Fin (n+1)) (a : U) (ha : AmbientFiniteTrees.Tree T P a),
        (K).Edge Q (singleton T P (J.valid i.val)) (singleton T P ha) ↔
          (programRow T E H A bound z I B width program i.val).holds (val1 N a) := by
  let index := fun i => singleton T P (J.valid i)
  let tags : Fin 7 → Aggregate T E H A := fun j => index j.val
  let operands := fun i : Fin (n+1) => (program i).tag.val :: (program i).arguments
  let raw := fun i => (operands i).map J.token
  let validRaw (i : Fin (n+1)) (a : U) (h : a ∈ raw i) : AmbientFiniteTrees.Tree T P a :=
    match List.mem_map.mp h with
    | ⟨j,_,e⟩ => e ▸ J.valid j
  let line := fun i => tuple (T := T) z (raw i)
  let valid := fun i => AmbientTreeAggregates.tuple_tree hz (raw i) (validRaw i)
  let instruction := fun i => instructionAt index (program i)
  have hMapped (xs : List Nat) (h : ∀ a ∈ xs.map J.token, AmbientFiniteTrees.Tree T P a) :
      AmbientTreeAggregates.singletonList (xs.map J.token) h = xs.map index := by
    induction xs with
    | nil => rfl
    | cons j js ih =>
      change index j :: AmbientTreeAggregates.singletonList (js.map J.token) _ = _
      rw [ih]
      rfl
  have hArgs (i : Fin (n+1)) : (operands i).map index = tags (instruction i).tag :: (instruction i).arguments := by
    cases e : program i <;> simp [operands,instruction,instructionAt,tags,e,Paired.Instruction.tag,
      Paired.Instruction.arguments]
  have hPos (i : Fin (n+1)) :
      (instruction i).positions = (program i).positions.map index := by
    cases e : program i <;> simp [instruction,instructionAt,e,Paired.Instruction.positions]
  have hRef (i : Fin (n+1)) :
      (instruction i).references = (program i).references.map index := by
    cases e : program i <;> simp [instruction,instructionAt,e,Paired.Instruction.references]
  have hCode (i : Fin (n+1)) : (K).InstructionCode (singleton T P hz) w tags
      (index width) (index i.val) (singleton T P (valid i)) (instruction i) := by
    refine ⟨?_,?_,?_⟩
    · have h := AmbientTreeAggregates.fixedTuple_of_list (labels T E H A) hz (raw i) (validRaw i)
      rw [← hArgs i, ← hMapped (operands i) (validRaw i)]
      exact h
    · intro j hj
      rw [hPos] at hj
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
      exact ⟨J.index l,below_index T E H A J (hWidth i l hl)⟩
    · intro j hj
      rw [hRef] at hj
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
      exact ⟨J.index l,below_index T E H A J (hReference i l hl)⟩
  let row (i : Fin (n+1)) := programRow T E H A bound z I B width program i.val
  let truth := AmbientTreeAggregates.lineTruth (labels T E H A) J row
  have hStep (i : Fin (n+1)) (s R : Aggregate T E H A)
      (hAssignment : (K).Assignment (singleton T P hz) w I (index width) s R) :
      truth (index i.val) s ↔ (K).EvalStep t (singleton T P hz) w I B
        (index width) R truth s (instruction i) := by
    let prior := fun j => if j < i.val then programRow T E H A bound z I B width program j else .atom .falsum
    have hPrior (j : Nat) (hj : j ∈ (program i).references)
        (a : U) (ha : AmbientFiniteTrees.Tree T P a) (_ : Aggregate T E H A) :
        (prior j).holds (val1 N a) ↔ truth (index j) (singleton T P ha) := by
      have hj' := hReference i j hj
      have e := (AmbientTreeAggregates.lineTruth_at (labels T E H A) J row
        (⟨j,by omega⟩ : Fin (n+1)) ha).symm
      simpa only [prior,if_pos hj'] using e
    obtain ⟨a,ha,rfl,h⟩ := stepRow_correct T E H A C hs J hz hZero I B width
      prior truth (program i) (hWidth i) (fun j hj a ha R _ => hPrior j hj a ha R) hAssignment
    refine (AmbientTreeAggregates.lineTruth_at (labels T E H A) J row i ha).trans ?_
    change (programRow T E H A bound z I B width program i.val).holds _ ↔ _
    rw [programRow, dif_pos i.isLt]
    exact h
  obtain ⟨F,Q,hF,hQ,he⟩ := AmbientTreeAggregates.truth_table_of_lines
    (labels T E H A) J C hz hLeaf t I B hType tags
    (fun {_ _} e => Fin.ext (singleton_index_injective T E H A J e))
    n width line valid instruction hCode row hStep
  exact ⟨F,Q,hF,hQ,fun i a ha => (he _ _).trans
    (AmbientTreeAggregates.lineTruth_at (labels T E H A) J row i ha)⟩

/-- The raw assignment list decodes to the supplied valuation on each
of its finite positions. -/
def DecodedAssignment (t I B : Aggregate T E H A) (xs : List U)
    (v : Nat → {X // (K).Stage t X}) : Prop :=
  ∀ i (hi : i < xs.length), ∃ h : AmbientFiniteTrees.Tree T P xs[i],
    (K).Decode t I B (singleton T P h) (v i).val

private theorem decodedAssignment_allowed {t I B : Aggregate T E H A} {xs : List U}
    {v : Nat → {X // (K).Stage t X}} (h : DecodedAssignment T E H A t I B xs v) :
    ∀ a ∈ xs, AmbientTreeAggregates.covers T P I a := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨hx,hd⟩ := h i hi
  exact (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) hx).mp hd.1

private theorem slot_on_decoded {t I B : Aggregate T E H A} {bound z : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (hCodes : (K).StageCodes t I B) {xs : List U} {v : Nat → {X // (K).Stage t X}}
    (h : DecodedAssignment T E H A t I B xs v) (i : Nat) (hi : i < xs.length) (X : Cl) :
    (slot T E H A bound I B i).holds (val2 N (tuple (T := T) z xs) X) ↔ X = (v i).val.val := by
  obtain ⟨ht,hv⟩ := h i hi
  refine (slot_correct T E H A hs I B xs i hi ht X).trans ⟨?_,?_⟩
  · rintro ⟨Y,rfl,hY⟩
    have hu := (hCodes.2 _ hv.1).choose_spec.2
    exact congrArg Subtype.val ((hu Y hY).trans (hu (v i).val hv).symm)
  · rintro rfl
    exact ⟨(v i).val,rfl,hv⟩

private theorem decoded_agree_update {t I B : Aggregate T E H A} {xs ys : List U}
    {v : Nat → {X // (K).Stage t X}} (h : DecodedAssignment T E H A t I B xs v)
    (hCodes : (K).StageCodes t I B) (hle : xs.length = ys.length)
    (i : Nat) (hi : i < ys.length) (hY : ∀ a ∈ ys, AmbientTreeAggregates.covers T P I a)
    (heq : ∀ j (hj : j < ys.length), j ≠ i → xs[j]'(by omega) = ys[j]) :
    ∃ X : {X // (K).Stage t X}, DecodedAssignment T E H A t I B ys (assign v i X) := by
  have hTree := I.property.2 ys[i] (hY _ (List.getElem_mem hi))
  have hPart := (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) hTree).mpr
    (hY _ (List.getElem_mem hi))
  obtain ⟨X,hX,_⟩ := hCodes.2 _ hPart
  refine ⟨⟨X,hX.2.1⟩,?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    exact ⟨hTree,by simpa using hX⟩
  · obtain ⟨ht,hjDecode⟩ := h j (by omega)
    have eq := heq j hj e
    let ht' : AmbientFiniteTrees.Tree T P ys[j] := eq ▸ ht
    have singletonEq : singleton T P ht = singleton T P ht' :=
      AmbientTreeAggregates.ext T P (fun a => (AmbientTreeAggregates.singleton_covers T P ht a).trans
        ((show a = xs[j]'(by omega) ↔ a = ys[j] from by rw [eq]).trans
          (AmbientTreeAggregates.singleton_covers T P ht' a).symm))
    exact ⟨ht', by simpa [assign_other _ _ _ _ e] using singletonEq ▸ hjDecode⟩

private theorem encode_update {t I B : Aggregate T E H A} {xs : List U}
    {v : Nat → {X // (K).Stage t X}} (h : DecodedAssignment T E H A t I B xs v)
    (hCodes : (K).StageCodes t I B) (i : Nat) (_hi : i < xs.length)
    (X : {X // (K).Stage t X}) :
    ∃ ys : List U, ∃ hlen : ys.length = xs.length,
      DecodedAssignment T E H A t I B ys (assign v i X) ∧
        ∀ j (hj : j < xs.length), j ≠ i → xs[j] = ys[j]'(by omega) := by
  obtain ⟨a,ha,_⟩ := hCodes.1 X.val X.property
  obtain ⟨raw,ht,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha.1.1
  let ys := xs.set i raw
  have hlen : ys.length = xs.length := List.length_set
  refine ⟨ys,hlen,?_,?_⟩
  · intro j hj
    by_cases e : j = i
    · subst j
      have er : ys[i] = raw := List.getElem_set_self hj
      let ht' : AmbientFiniteTrees.Tree T P ys[i] := er.symm ▸ ht
      have singletonEq : singleton T P ht = singleton T P ht' :=
        AmbientTreeAggregates.ext T P (fun a => (AmbientTreeAggregates.singleton_covers T P ht a).trans
          ((show a = raw ↔ a = ys[i] from by rw [er]).trans
            (AmbientTreeAggregates.singleton_covers T P ht' a).symm))
      exact ⟨ht',by simpa using singletonEq ▸ ha⟩
    · have er : ys[j] = xs[j]'(by omega) := List.getElem_set_ne (Ne.symm e) hj
      obtain ⟨hx,hDec⟩ := h j (by omega)
      let ht' : AmbientFiniteTrees.Tree T P ys[j] := er.symm ▸ hx
      have singletonEq : singleton T P hx = singleton T P ht' :=
        AmbientTreeAggregates.ext T P (fun a => (AmbientTreeAggregates.singleton_covers T P hx a).trans
          ((show a = xs[j]'(by omega) ↔ a = ys[j] from by rw [er]).trans
            (AmbientTreeAggregates.singleton_covers T P ht' a).symm))
      exact ⟨ht',by simpa [assign_other _ _ _ _ e] using singletonEq ▸ hDec⟩
  · intro j hj hn
    exact (List.getElem_set_ne (Ne.symm hn) (by simpa using hj)).symm

/-- Read an instruction as an external formula with its line references
replaced by the corresponding subformulas. -/
def instructionMeaning (prior : Nat → Paired.Formula) : Paired.Instruction Nat → Paired.Formula
  | .equal i j => .equal i j
  | .part i j => .part i j
  | .labels i j => .labels i j
  | .pair i j k => .pair i j k
  | .neg j => .neg (prior j)
  | .conj j k => .conj (prior j) (prior k)
  | .ex i j => .ex i (prior j)

theorem stepRow_realizes {t : Aggregate T E H A} {bound z : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (I B : Aggregate T E H A) (hCodes : (K).StageCodes t I B) (width : Nat)
    (prior : Nat → ClassTemplate N [.set]) (meaning : Nat → Paired.Formula)
    (ins : Paired.Instruction Nat) (hWidth : ∀ i ∈ ins.positions, i < width)
    (hPrior : ∀ j ∈ ins.references, ∀ (xs : List U), xs.length = width →
      ∀ (v : Nat → {X // (K).Stage t X}), DecodedAssignment T E H A t I B xs v →
        ((prior j).holds (val1 N (tuple (T := T) z xs)) ↔ (meaning j).realize ((K).atStage t) v))
    (xs : List U) (hlen : xs.length = width) (v : Nat → {X // (K).Stage t X})
    (hv : DecodedAssignment T E H A t I B xs v) :
    (stepRow T E H A bound z I B width prior ins).holds (val1 N (tuple (T := T) z xs)) ↔
      (instructionMeaning meaning ins).realize ((K).atStage t) v := by
  have atomic₂ (F : ClassTemplate N [.class,.class]) (i j : Nat)
      (hi : i < width) (hj : j < width) :
      (binaryTest T E H A F bound I B i j).holds (val1 N (tuple (T := T) z xs)) ↔
        F.holds (val2 N (v i).val.val (v j).val.val) := by
    rw [binaryTest_correct]
    constructor
    · rintro ⟨X,Y,hX,hY,h⟩
      obtain rfl := (slot_on_decoded T E H A hs hCodes hv i (by omega) X).mp hX
      obtain rfl := (slot_on_decoded T E H A hs hCodes hv j (by omega) Y).mp hY
      exact h
    · intro h
      exact ⟨_,_,(slot_on_decoded T E H A hs hCodes hv i (by omega) _).mpr rfl,
        (slot_on_decoded T E H A hs hCodes hv j (by omega) _).mpr rfl,h⟩
  cases ins with
  | equal i j =>
    exact (atomic₂ (.atom (.classEq v0 v1)) i j (hWidth i (by simp [Paired.Instruction.positions]))
      (hWidth j (by simp [Paired.Instruction.positions]))).trans
        ⟨fun e => Subtype.ext (Subtype.ext e),fun e => congrArg (fun X : {X // (K).Stage t X} => X.val.val) e⟩
  | part i j =>
    exact (atomic₂ (interpretation T E H A).part i j (hWidth i (by simp [Paired.Instruction.positions]))
      (hWidth j (by simp [Paired.Instruction.positions]))).trans
        ((interpretation T E H A).part_correct _ _)
  | labels i j =>
    exact (atomic₂ (interpretation T E H A).labels i j (hWidth i (by simp [Paired.Instruction.positions]))
      (hWidth j (by simp [Paired.Instruction.positions]))).trans
        ((interpretation T E H A).labels_correct _ _)
  | pair i j k =>
    have hi := hWidth i (by simp [Paired.Instruction.positions])
    have hj := hWidth j (by simp [Paired.Instruction.positions])
    have hk := hWidth k (by simp [Paired.Instruction.positions])
    change (ternaryTest T E H A (interpretation T E H A).pair bound I B i j k).holds _ ↔ _
    rw [ternaryTest_correct]
    constructor
    · rintro ⟨X,Y,Z,hx,hy,hz,hp⟩
      obtain rfl := (slot_on_decoded T E H A hs hCodes hv i (by omega) X).mp hx
      obtain rfl := (slot_on_decoded T E H A hs hCodes hv j (by omega) Y).mp hy
      obtain rfl := (slot_on_decoded T E H A hs hCodes hv k (by omega) Z).mp hz
      exact ((interpretation T E H A).pair_correct _ _ _).mp hp
    · intro hp
      exact ⟨_,_,_,(slot_on_decoded T E H A hs hCodes hv i (by omega) _).mpr rfl,
        (slot_on_decoded T E H A hs hCodes hv j (by omega) _).mpr rfl,
        (slot_on_decoded T E H A hs hCodes hv k (by omega) _).mpr rfl,
        ((interpretation T E H A).pair_correct _ _ _).mpr hp⟩
  | neg j => exact (ClassTemplate.holds_neg ..).trans (not_congr
      (hPrior j (by simp [Paired.Instruction.references]) xs hlen v hv))
  | conj j k => exact (ClassTemplate.holds_conj ..).trans (and_congr
      (hPrior j (by simp [Paired.Instruction.references]) xs hlen v hv)
      (hPrior k (by simp [Paired.Instruction.references]) xs hlen v hv))
  | ex i j =>
    have hi := hWidth i (by simp [Paired.Instruction.positions])
    change (quantTest T E H A z I width i (prior j)).holds _ ↔ ∃ X,
      (meaning j).realize ((K).atStage t) (assign v i X)
    rw [quantTest_correct]
    constructor
    · rintro ⟨ys,hlenY,hY,hAgree,h⟩
      have he := (AmbientTreeAggregates.agreeSpec_correct T z i width xs ys
        (by omega) (by omega)).mp hAgree
      obtain ⟨X,hv'⟩ := decoded_agree_update T E H A hv hCodes (hlen.trans hlenY.symm)
        i (by omega) hY (fun j hj hn => he j (by omega) hn)
      exact ⟨X,(hPrior j (by simp [Paired.Instruction.references]) ys hlenY _ hv').mp h⟩
    · rintro ⟨X,h⟩
      obtain ⟨ys,hLen,hv',hAgree⟩ := encode_update T E H A hv hCodes i (by omega) X
      have hw := hLen.trans hlen
      exact ⟨ys,hw,decodedAssignment_allowed T E H A hv',
        (AmbientTreeAggregates.agreeSpec_correct T z i width xs ys (by omega) (by omega)).mpr
          (fun j hj hn => hAgree j (by omega) hn),
        (hPrior j (by simp [Paired.Instruction.references]) ys hw _ hv').mpr h⟩

noncomputable def programMeaning {n : Nat} (program : Fin (n+1) → Paired.Instruction Nat)
    (i : Nat) : Paired.Formula :=
  if hi : i < n+1 then
    instructionMeaning (fun j => if _h : j < i then programMeaning program j else .neg (.equal 0 0))
      (program ⟨i,hi⟩)
  else .neg (.equal 0 0)
termination_by i

theorem programRow_realizes {t : Aggregate T E H A} {bound z : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (I B : Aggregate T E H A) (hCodes : (K).StageCodes t I B) (width : Nat)
    {n : Nat} (program : Fin (n+1) → Paired.Instruction Nat)
    (hWidth : ∀ i, ∀ j ∈ (program i).positions, j < width)
    (hRefs : ∀ i, ∀ j ∈ (program i).references, j < i.val)
    (i : Nat) (hi : i < n+1) (xs : List U) (hlen : xs.length = width)
    (v : Nat → {X // (K).Stage t X}) (hv : DecodedAssignment T E H A t I B xs v) :
    (programRow T E H A bound z I B width program i).holds (val1 N (tuple (T := T) z xs)) ↔
      (programMeaning program i).realize ((K).atStage t) v := by
  induction i using Nat.strongRecOn generalizing xs v with
  | ind i ih =>
    rw [programRow,programMeaning,dif_pos hi,dif_pos hi]
    refine stepRow_realizes T E H A hs I B hCodes width _ _ _ (hWidth ⟨i,hi⟩) ?_ xs hlen v hv
    intro j hj ys hy u hu
    have hji := hRefs ⟨i,hi⟩ j hj
    simp only [dif_pos hji]
    exact ih j hji (by omega) ys hy u hu

end Mereology.AmbientProfileTrees
