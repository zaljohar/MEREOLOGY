import Mereology.Names
import Mereology.Foundation

namespace Mereology.Paired

universe u

/-- The pairing primitive is a ternary graph in the aggregate language. -/
structure Structure (D : Type u) extends LanguageStructure D where
  pair : D → D → D → Prop

/-- Numbered variable positions, including the position rebound by an existential. -/
inductive Formula where
  | equal (i j : Nat)
  | part (i j : Nat)
  | labels (i j : Nat)
  | pair (i j k : Nat)
  | neg (p : Formula)
  | conj (p q : Formula)
  | ex (i : Nat) (p : Formula)

def Formula.realize {D : Type u} (M : Structure D) (v : Nat → D) : Formula → Prop
  | .equal i j => v i = v j
  | .part i j => M.part (v i) (v j)
  | .labels i j => M.labels (v i) (v j)
  | .pair i j k => M.pair (v i) (v j) (v k)
  | .neg p => ¬ p.realize M v
  | .conj p q => p.realize M v ∧ q.realize M v
  | .ex i p => ∃ x, p.realize M (assign v i x)

variable {D : Type u} (M : Structure D)

abbrev Structure.IsType (a : D) : Prop :=
  M.toLanguageStructure.Empty a ∧ ∃ X, M.toLanguageStructure.Labeled X ∧ M.part a X

abbrev Structure.InSet (a : D) : Prop :=
  ∃ X, M.toLanguageStructure.Labeled X ∧ M.part a X


def Structure.StageBase (t a : D) : Prop :=
  (M.IsType a ∧ M.toLanguageStructure.Below a t) ∨ ∃ X e, M.labels a X ∧ M.toLanguageStructure.HasType X e ∧ M.toLanguageStructure.Below e t

def Structure.StageClosed (t Z : D) : Prop :=
  (∀ a, M.StageBase t a → M.toLanguageStructure.AtomicPart a Z) ∧
  ∀ a b c, M.toLanguageStructure.AtomicPart a Z → M.toLanguageStructure.AtomicPart b Z → M.pair a b c → M.toLanguageStructure.AtomicPart c Z

def Structure.StageAtom (t a : D) : Prop :=
  M.toLanguageStructure.Atom a ∧ ∀ Z, M.StageClosed t Z → M.toLanguageStructure.AtomicPart a Z

def Structure.Stage (t Y : D) : Prop :=
  ∀ a, M.toLanguageStructure.AtomicPart a Y → M.StageAtom t a

def Structure.Edge (R a b : D) : Prop :=
  ∃ p, M.pair a b p ∧ M.toLanguageStructure.AtomicPart p R

def Structure.Decode (t I B u Y : D) : Prop :=
  M.toLanguageStructure.AtomicPart u I ∧ M.Stage t Y ∧ ∀ a, M.toLanguageStructure.AtomicPart a Y ↔ M.Edge B u a

def Structure.StageCodes (t I B : D) : Prop :=
  (∀ Y, M.Stage t Y → ∃! u, M.Decode t I B u Y) ∧
  ∀ u, M.toLanguageStructure.AtomicPart u I → ∃! Y, M.Decode t I B u Y

def Structure.Zero (z : D) : Prop :=
  M.IsType z ∧ ∀ a, M.IsType a → a = z ∨ M.toLanguageStructure.Below z a

def Structure.Omega (w : D) : Prop :=
  M.IsType w ∧ M.toLanguageStructure.Limit w ∧ ∀ a, M.IsType a → M.toLanguageStructure.Limit a → a = w ∨ M.toLanguageStructure.Below w a

def Structure.Next (i j : D) : Prop :=
  M.IsType i ∧ M.IsType j ∧ M.toLanguageStructure.Below i j ∧
  ¬ ∃ h, M.IsType h ∧ M.toLanguageStructure.Below i h ∧ M.toLanguageStructure.Below h j

def Structure.Index (w i : D) : Prop := M.IsType i ∧ M.toLanguageStructure.Below i w

/-- Explicitly hold on to the tails aggregate used by the object-language definition. -/
def Structure.Tails (z w k s R : D) : Prop :=
  M.Index w k ∧ M.Edge R z s ∧ M.Edge R k z ∧
  (∀ i, M.Index w i → (i = k ∨ M.toLanguageStructure.Below i k) → ∃! v, M.Edge R i v) ∧
  ∀ i j u v, M.Index w i → M.toLanguageStructure.Below i k → M.Next i j →
    M.Edge R i u → M.Edge R j v → ∃ a, M.pair a v u

def Structure.Entry (R i j a : D) : Prop :=
  ∃ u v, M.Edge R i u ∧ M.Edge R j v ∧ M.pair a v u

/-- Short instruction tuples use the same primitive pairs and terminator. -/
def Structure.FixedTuple (z : D) : List D → D → Prop
  | [], s => s = z
  | a :: as, s => ∃ v, M.pair a v s ∧ FixedTuple z as v

/-- Restriction of the entire primitive language to objects in one stage. -/
def Structure.atStage (t : D) : Structure {Y : D // M.Stage t Y} where
  part X Y := M.part X.val Y.val
  labels a Y := M.labels a.val Y.val
  pair a b p := M.pair a.val b.val p.val

inductive Instruction (D : Type u) where
  | equal (a b : D)
  | part (a b : D)
  | labels (a b : D)
  | pair (a b c : D)
  | neg (j : D)
  | conj (j h : D)
  | ex (v j : D)

def Instruction.tag : Instruction D → Fin 7
  | .equal .. => 0
  | .part .. => 1
  | .labels .. => 2
  | .pair .. => 3
  | .neg .. => 4
  | .conj .. => 5
  | .ex .. => 6

def Instruction.arguments : Instruction D → List D
  | .equal a b | .part a b | .labels a b | .conj a b | .ex a b => [a, b]
  | .pair a b c => [a, b, c]
  | .neg j => [j]

def Instruction.positions : Instruction D → List D
  | .equal a b | .part a b | .labels a b => [a, b]
  | .pair a b c => [a, b, c]
  | .ex v _ => [v]
  | _ => []

def Instruction.references : Instruction D → List D
  | .neg j | .ex _ j => [j]
  | .conj j h => [j, h]
  | _ => []

def Structure.Line (w r i : D) : Prop := M.Index w i ∧ (i = r ∨ M.toLanguageStructure.Below i r)

def Structure.InstructionCode (z w : D) (tags : Fin 7 → D) (m i s : D)
    (ins : Instruction D) : Prop :=
  M.FixedTuple z (tags ins.tag :: ins.arguments) s ∧
  (∀ v ∈ ins.positions, M.Index w v ∧ M.toLanguageStructure.Below v m) ∧
  ∀ j ∈ ins.references, M.Index w j ∧ M.toLanguageStructure.Below j i

def Structure.FormulaCode (z w : D) (tags : Fin 7 → D) (F r m : D) : Prop :=
  M.Index w r ∧ M.Index w m ∧
  ∀ i, M.Line w r i →
    (∃! s, M.Edge F i s) ∧
      ∀ s, M.Edge F i s → ∃ ins, M.InstructionCode z w tags m i s ins

def Structure.Assignment (z w I m s R : D) : Prop :=
  M.Tails z w m s R ∧ ∀ i j, M.Index w i → M.toLanguageStructure.Below i m → M.Next i j →
    ∃ a, M.Entry R i j a ∧ M.toLanguageStructure.AtomicPart a I

def Structure.Value (t w I B R i Y : D) : Prop :=
  ∃ j a, M.Index w i ∧ M.Next i j ∧ M.Entry R i j a ∧ M.Decode t I B a Y

def Structure.AgreesExcept (w m v R R' : D) : Prop :=
  ∀ i j a, M.Index w i → M.toLanguageStructure.Below i m → M.Next i j → i ≠ v →
    (M.Entry R i j a ↔ M.Entry R' i j a)

def Structure.EvalStep (t z w I B m R : D) (truth : D → D → Prop) (s : D) : Instruction D → Prop
  | .equal a b => ∃ X Y, M.Value t w I B R a X ∧ M.Value t w I B R b Y ∧ X = Y
  | .part a b => ∃ X Y, M.Value t w I B R a X ∧ M.Value t w I B R b Y ∧ M.part X Y
  | .labels a b => ∃ X Y, M.Value t w I B R a X ∧ M.Value t w I B R b Y ∧ M.labels X Y
  | .pair a b c => ∃ X Y Z, M.Value t w I B R a X ∧ M.Value t w I B R b Y ∧
      M.Value t w I B R c Z ∧ M.pair X Y Z
  | .neg j => ¬ truth j s
  | .conj j h => truth j s ∧ truth h s
  | .ex v j => ∃ s' R', M.Assignment z w I m s' R' ∧
      M.AgreesExcept w m v R R' ∧ truth j s'

def Structure.EvalInstruction (t z w I B Q m s R : D) (ins : Instruction D) : Prop :=
  M.EvalStep t z w I B m R (M.Edge Q) s ins

def Structure.TruthTable (t z w : D) (tags : Fin 7 → D) (I B F r m Q : D) : Prop :=
  M.toLanguageStructure.AtomicPart z Q ∧
  ∀ i, M.Line w r i → ∀ q ins, M.Edge F i q → M.InstructionCode z w tags m i q ins →
    ∀ s R, M.Assignment z w I m s R →
      (M.Edge Q i s ↔ M.EvalInstruction t z w I B Q m s R ins)

def Structure.TypeTuple (t z w I B k s : D) : Prop :=
  ∃ R, M.Assignment z w I k s R ∧
    ∀ i, M.Index w i → M.toLanguageStructure.Below i k → ∃ e, M.Value t w I B R i e ∧ M.IsType e ∧ M.toLanguageStructure.Below e t

def Structure.EmptyLabelDefinable (X : D) : Prop :=
  M.toLanguageStructure.Labeled X ∧ ∃ t z w, ∃ tags : Fin 7 → D, ∃ I B k s F r Q m,
    M.IsType t ∧ M.Stage t X ∧ M.StageCodes t I B ∧
    M.Zero z ∧ M.Omega w ∧ tags 0 = z ∧
    (∀ i : Fin 6, M.Next (tags i.castSucc) (tags i.succ)) ∧
    M.TypeTuple t z w I B k s ∧ M.Next k m ∧ M.FormulaCode z w tags F r m ∧
    M.TruthTable t z w tags I B F r m Q ∧
    ∀ Y, M.Stage t Y → ∀ a, M.Decode t I B a Y →
      ((∃ v, M.pair a s v ∧ M.Edge Q r v) ↔ Y = X)

structure BaseTheory : Prop where
  inhabited : Nonempty D
  partRefl : ∀ x, M.part x x
  partAntisymm : ∀ {x y}, M.part x y → M.part y x → x = y
  partTrans : ∀ {x y z}, M.part x y → M.part y z → M.part x z
  supplementation : ∀ {x y}, ¬ M.part x y →
    ∃ z, M.part z x ∧ ¬ ∃ w, M.part w z ∧ M.part w y
  atomicity : ∀ x, ∃ a, M.toLanguageStructure.AtomicPart a x
  atomicComprehension : ∀ (f : Formula) (v : Nat → D),
    (∃ a, M.toLanguageStructure.Atom a ∧ f.realize M (assign v 0 a)) →
    ∃ Z, M.toLanguageStructure.Fusion (fun a => f.realize M (assign v 0 a)) Z
  labelIdentity : ∀ {a b X Y}, M.labels a X → M.labels b Y → (a = b ↔ X = Y)
  atomicLabels : ∀ {a X}, M.labels a X → M.toLanguageStructure.Atom a
  uniqueEmpty : ∀ {a X}, M.labels a X → ∃! e, M.toLanguageStructure.Empty e ∧ M.part e X
  rawIrreflexive : ∀ a, ¬ M.toLanguageStructure.Step a a
  foundation : ∀ Z, (∀ a, M.toLanguageStructure.AtomicPart a Z → M.IsType a) →
    ∃! r, M.toLanguageStructure.AtomicPart r Z ∧ ∀ a, M.toLanguageStructure.AtomicPart a Z → a ≠ r → M.toLanguageStructure.Below r a
  successor : ∀ (f : Formula) (v : Nat → D),
    (∃ e, M.toLanguageStructure.Empty e ∧ ∀ x, f.realize M (assign v 0 x) → M.toLanguageStructure.HasType x e) →
    ∃ Y, M.toLanguageStructure.Labeled Y ∧ M.toLanguageStructure.Extension (fun x => f.realize M (assign v 0 x)) Y
  limit : ∀ (f : Formula) (v : Nat → D) e, M.toLanguageStructure.Empty e →
    (∃ x, f.realize M (assign v 0 x)) →
    (∀ x, f.realize M (assign v 0 x) → ∃ b, M.toLanguageStructure.HasType x b ∧ M.toLanguageStructure.Below b e) →
    (∀ a, M.toLanguageStructure.Below a e → ∃ x b, f.realize M (assign v 0 x) ∧ M.toLanguageStructure.HasType x b ∧
      M.toLanguageStructure.Below a b ∧ M.toLanguageStructure.Below b e) →
    ∃ Y, M.toLanguageStructure.HasType Y e ∧ M.toLanguageStructure.Extension (fun x => f.realize M (assign v 0 x)) Y
  infinity : ∃ e, M.toLanguageStructure.Limit e
  restriction : ∀ c, M.toLanguageStructure.Empty c → M.InSet c ∨ ∃ a b, M.pair a b c
  pairFunctional : ∀ {a b c d}, M.pair a b c → M.pair a b d → c = d
  pairIdentity : ∀ {a b c d p q}, M.pair a b p → M.pair c d q → (p = q ↔ a = c ∧ b = d)
  pairAtomicity : ∀ {a b c}, M.pair a b c → M.toLanguageStructure.Atom a ∧ M.toLanguageStructure.Atom b ∧ M.toLanguageStructure.Atom c
  pairExclusion : ∀ {a b c}, M.pair a b c → ¬ M.InSet c
  pairTotality : ∀ {a b}, M.toLanguageStructure.Atom a → M.toLanguageStructure.Atom b → ∃ c, M.pair a b c
  size : ∀ (f : Formula) (v : Nat → D) X, M.toLanguageStructure.Labeled X →
    (∀ x, M.toLanguageStructure.Member x X → ∃! e, M.IsType e ∧ f.realize M (assign (assign v 0 x) 1 e)) →
    ∃ b, M.IsType b ∧ ∀ x e, M.toLanguageStructure.Member x X → M.IsType e →
      f.realize M (assign (assign v 0 x) 1 e) → M.toLanguageStructure.Below e b

structure Theory : Prop extends BaseTheory M where
  emptyLabelDefinability : ∀ X, M.toLanguageStructure.Labeled X → M.EmptyLabelDefinable X

namespace BaseTheory

variable {M} (T : BaseTheory M)
include T

theorem atomicExtensionality {X Y : D}
    (h : ∀ a, M.toLanguageStructure.AtomicPart a X ↔ M.toLanguageStructure.AtomicPart a Y) :
    X = Y := by
  have partOf {A B : D}
      (inc : ∀ a, M.toLanguageStructure.AtomicPart a A → M.toLanguageStructure.AtomicPart a B) :
      M.part A B := by
    classical
    apply Classical.byContradiction
    intro hn
    obtain ⟨Z, hZA, hdisjoint⟩ := T.supplementation hn
    obtain ⟨a, hat, haZ⟩ := T.atomicity Z
    have haB := (inc a ⟨hat, T.partTrans haZ hZA⟩).2
    exact hdisjoint ⟨a, haZ, haB⟩
  exact T.partAntisymm (partOf fun a => (h a).mp) (partOf fun a => (h a).mpr)

theorem label_inSet {a X : D} (h : M.labels a X) : M.InSet a := by
  let v : Nat → D := fun _ => X
  have hFormula (x : D) : (Formula.equal 0 1).realize M (assign v 0 x) ↔ x = X := by
    simp [Formula.realize, v]
  obtain ⟨e, he, -⟩ := T.uniqueEmpty h
  obtain ⟨Y, hY, hExt⟩ := T.successor (.equal 0 1) v
    ⟨e, he.1, fun x hx => ((hFormula x).mp hx).symm ▸ ⟨⟨a, h⟩, he⟩⟩
  obtain ⟨b, hb, hp⟩ := (hExt X).mpr ((hFormula X).mpr rfl)
  exact ⟨Y, hY, ((T.labelIdentity hb h).mpr rfl) ▸ hp⟩

theorem pair_empty {a b c : D} (h : M.pair a b c) :
    M.toLanguageStructure.Empty c :=
  ⟨(T.pairAtomicity h).2.2, fun ⟨_, hX⟩ => T.pairExclusion h (T.label_inSet hX)⟩

theorem empty_partition {a : D} (ha : M.toLanguageStructure.Empty a) :
    M.IsType a ∨ (∃ x y, M.pair x y a) ∧ ¬ M.IsType a := by
  rcases T.restriction a ha with ht | ⟨x, y, hp⟩
  · exact Or.inl ⟨ha, ht⟩
  · exact Or.inr ⟨⟨x, y, hp⟩, fun ht => T.pairExclusion hp ht.2⟩

theorem decode_extensional {t I B a X Y : D}
    (hx : M.Decode t I B a X) (hy : M.Decode t I B a Y) : X = Y :=
  T.atomicExtensionality fun d => (hx.2.2 d).trans (hy.2.2 d).symm

theorem stage_contains_base {t a : D} (h : M.StageBase t a) : M.StageAtom t a := by
  refine ⟨?_, fun Z hZ => hZ.1 a h⟩
  rcases h with ⟨⟨ha, _⟩, _⟩ | ⟨X, e, hlabel, _, _⟩
  · exact ha.1
  · exact T.atomicLabels hlabel

theorem stage_closed_under_pair {t a b c : D}
    (ha : M.StageAtom t a) (hb : M.StageAtom t b) (hc : M.pair a b c) :
    M.StageAtom t c :=
  ⟨(T.pairAtomicity hc).2.2, fun Z hZ => hZ.2 a b c (ha.2 Z hZ) (hb.2 Z hZ) hc⟩

theorem pair_edge_iff {R a b p : D} (hp : M.pair a b p) :
    M.Edge R a b ↔ M.toLanguageStructure.AtomicPart p R := by
  constructor
  · rintro ⟨q, hq, hr⟩
    exact T.pairFunctional hq hp ▸ hr
  · exact fun h => ⟨p, hp, h⟩

/-- A non-pair atom can enter a stage only through its prescribed base. -/
theorem stageAtom_nonpair {t a : D} (hNoPair : ¬ ∃ x y, M.pair x y a) :
    M.StageAtom t a ↔ M.StageBase t a := by
  refine ⟨?_, T.stage_contains_base⟩
  intro ha
  classical
  apply Classical.byContradiction
  intro hBase
  obtain ⟨e, he, ⟨d, hd⟩, _⟩ := T.infinity
  have hex : ∃ b, M.toLanguageStructure.Atom b ∧ b ≠ a := by
    by_cases hn : e = a
    · exact ⟨d, hd.1.1.1, fun h => hd.2 (h.trans hn.symm)⟩
    · exact ⟨e, he.1, hn⟩
  let f := Formula.neg (.equal 0 1)
  let v : Nat → D := fun _ => a
  have hEval (x : D) : f.realize M (assign v 0 x) ↔ x ≠ a := by
    simp [f, v, Formula.realize]
  obtain ⟨b, hb, hn⟩ := hex
  obtain ⟨Z, hZ⟩ := T.atomicComprehension f v ⟨b, hb, (hEval b).mpr hn⟩
  have hClosed : M.StageClosed t Z := by
    constructor
    · intro x hx
      refine (hZ x).mpr ⟨(T.stage_contains_base hx).1, (hEval x).mpr ?_⟩
      rintro rfl
      exact hBase hx
    · intro x y q _ _ hp
      refine (hZ q).mpr ⟨(T.pairAtomicity hp).2.2, (hEval q).mpr ?_⟩
      rintro rfl
      exact hNoPair ⟨x, y, hp⟩
  exact ((hEval a).mp ((hZ a).mp (ha.2 Z hClosed)).2) rfl

theorem stageAtom_type {t e : D} (he : M.IsType e) :
    M.StageAtom t e ↔ M.toLanguageStructure.Below e t := by
  rw [T.stageAtom_nonpair (fun ⟨x, y, hp⟩ => T.pairExclusion hp he.2)]
  exact ⟨fun h => h.elim And.right (fun ⟨X, _, hl, _⟩ => (he.1.2 ⟨X, hl⟩).elim),
    fun h => Or.inl ⟨he, h⟩⟩

theorem stageAtom_label {t a X : D} (ha : M.labels a X) :
    M.StageAtom t a ↔ ∃ e, M.toLanguageStructure.HasType X e ∧ M.toLanguageStructure.Below e t := by
  rw [T.stageAtom_nonpair (fun ⟨x, y, hp⟩ => T.pairExclusion hp (T.label_inSet ha))]
  constructor
  · rintro (h | ⟨Y, e, hl, he, ht⟩)
    · exact (h.1.1.2 ⟨X, ha⟩).elim
    · exact ⟨e, ((T.labelIdentity hl ha).mp rfl) ▸ he, ht⟩
  · rintro ⟨e, he, ht⟩
    exact Or.inr ⟨X, e, ha, he, ht⟩

theorem below_asymm {a b : D} (ha : M.IsType a) (hb : M.IsType b)
    (hab : M.toLanguageStructure.Below a b) : ¬ M.toLanguageStructure.Below b a := by
  intro hba
  let f := Formula.neg (.conj (.neg (.equal 0 1)) (.neg (.equal 0 2)))
  let v : Nat → D := fun i => if i = 1 then a else b
  have h (x : D) : f.realize M (assign v 0 x) ↔ x = a ∨ x = b := by
    classical
    by_cases hx : x = a <;> simp [f, v, Formula.realize, hx]
  obtain ⟨Z, hZ⟩ := T.atomicComprehension f v ⟨a, ha.1.1, (h a).mpr (Or.inl rfl)⟩
  have hPart (x : D) :
      M.toLanguageStructure.AtomicPart x Z ↔ x = a ∨ x = b := by
    constructor
    · intro hx
      exact (h x).mp ((hZ x).mp hx).2
    · intro hx
      refine (hZ x).mpr ⟨?_, (h x).mpr hx⟩
      rcases hx with rfl | rfl
      · exact ha.1.1
      · exact hb.1.1
  have hTypes (x : D) (hx : M.toLanguageStructure.AtomicPart x Z) : M.IsType x := by
    rcases (hPart x).mp hx with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨r, _, hUnique⟩ := T.foundation Z hTypes
  have hLeast (x y : D) (hcases : ∀ p, M.toLanguageStructure.AtomicPart p Z → p = x ∨ p = y)
      (hx : M.toLanguageStructure.AtomicPart x Z) (hxy : M.toLanguageStructure.Below x y) :
      x = r :=
    hUnique _ ⟨hx, fun p hp hn => ((hcases p hp).resolve_left hn).symm ▸ hxy⟩
  have ea := hLeast a b (fun p => (hPart p).mp) ((hPart a).mpr (Or.inl rfl)) hab
  have eb := hLeast b a (fun p hp => ((hPart p).mp hp).symm) ((hPart b).mpr (Or.inr rfl)) hba
  exact hab.2 (ea.trans eb.symm)

theorem stage_set_iff {X e t : D} (he : M.toLanguageStructure.HasType X e) :
    M.Stage t X ↔ M.toLanguageStructure.Below e t := by
  have het : M.IsType e := ⟨he.2.1, X, he.1, he.2.2⟩
  constructor
  · intro h
    exact (T.stageAtom_type het).mp (h e ⟨he.2.1.1, he.2.2⟩)
  · intro h a ha
    classical
    by_cases hLabel : ∃ Y, M.labels a Y
    · obtain ⟨Y, hY⟩ := hLabel
      obtain ⟨b, hb, _⟩ := T.uniqueEmpty hY
      have hYType : M.toLanguageStructure.HasType Y b := ⟨⟨a, hY⟩, hb⟩
      have hStep : M.toLanguageStructure.Step b e := ⟨Y, X, hYType, he, a, hY, ha.2⟩
      have hBefore : M.toLanguageStructure.Below b e :=
        ⟨Core.step_reach hStep, fun q => T.rawIrreflexive b (q.symm ▸ hStep)⟩
      have hStrict : M.toLanguageStructure.Below b t := by
        refine ⟨Core.reach_trans hBefore.1 h.1, ?_⟩
        intro q
        exact T.below_asymm ⟨hb.1, Y, ⟨a, hY⟩, hb.2⟩ het hBefore (q.symm ▸ h)
      exact (T.stageAtom_label hY).mpr ⟨b, hYType, hStrict⟩
    · obtain ⟨l, hl⟩ := he.1
      obtain ⟨g, _, hu⟩ := T.uniqueEmpty hl
      have hEq : a = e := (hu a ⟨⟨ha.1, hLabel⟩, ha.2⟩).trans (hu e he.2).symm
      exact hEq.symm ▸ (T.stageAtom_type het).mpr h

theorem stage_part {t X Y : D} (hY : M.Stage t Y) (h : M.part X Y) : M.Stage t X :=
  fun a ha => hY a ⟨ha.1, T.partTrans ha.2 h⟩

omit T in
theorem stage_of_atom {t a : D} (h : M.StageAtom t a) : M.Stage t a :=
  fun b hb => (h.1 b hb.2).symm ▸ h

theorem stage_atom_iff {t : D} {a : {Y : D // M.Stage t Y}} :
    (M.atStage t).toLanguageStructure.Atom a ↔ M.toLanguageStructure.Atom a.val := by
  constructor
  · intro h x hx
    exact congrArg Subtype.val (h ⟨x, T.stage_part a.property hx⟩ hx)
  · intro h x hx
    exact Subtype.ext (h x.val hx)

theorem stage_label_of_set {t a X : D} (ha : M.labels a X) (hX : M.Stage t X) :
    M.Stage t a := by
  obtain ⟨e, he, _⟩ := T.uniqueEmpty ha
  have hType : M.toLanguageStructure.HasType X e := ⟨⟨a, ha⟩, he⟩
  exact stage_of_atom ((T.stageAtom_label ha).mpr ⟨e, hType, (T.stage_set_iff hType).mp hX⟩)

theorem stage_set_of_label {t a X : D} (ha : M.labels a X) (hA : M.Stage t a) :
    M.Stage t X := by
  obtain ⟨e, he, ht⟩ := (T.stageAtom_label ha).mp
    (hA a ⟨T.atomicLabels ha, T.partRefl a⟩)
  exact (T.stage_set_iff he).mpr ht

theorem stage_labeled_iff {t : D} {X : {Y : D // M.Stage t Y}} :
    (M.atStage t).toLanguageStructure.Labeled X ↔ M.toLanguageStructure.Labeled X.val :=
  ⟨fun ⟨a, ha⟩ => ⟨a.val, ha⟩,
    fun ⟨a, ha⟩ => ⟨⟨a, T.stage_label_of_set ha X.property⟩, ha⟩⟩

theorem stage_empty_iff {t : D} {a : {Y : D // M.Stage t Y}} :
    (M.atStage t).toLanguageStructure.Empty a ↔ M.toLanguageStructure.Empty a.val := by
  refine and_congr T.stage_atom_iff ⟨?_, ?_⟩
  · intro h ⟨X, hX⟩
    exact h ⟨⟨X, T.stage_set_of_label hX a.property⟩, hX⟩
  · intro h ⟨X, hX⟩
    exact h ⟨X.val, hX⟩

theorem stage_type_iff {t : D} {X e : {Y : D // M.Stage t Y}} :
    (M.atStage t).toLanguageStructure.HasType X e ↔ M.toLanguageStructure.HasType X.val e.val :=
  and_congr T.stage_labeled_iff (and_congr T.stage_empty_iff Iff.rfl)

theorem stage_member_iff {t : D} {X Y : {Z : D // M.Stage t Z}} :
    (M.atStage t).toLanguageStructure.Member X Y ↔ M.toLanguageStructure.Member X.val Y.val :=
  ⟨fun ⟨a, ha, hp⟩ => ⟨a.val, ha, hp⟩,
    fun ⟨a, ha, hp⟩ => ⟨⟨a, T.stage_label_of_set ha X.property⟩, ha, hp⟩⟩

theorem fixedTuple_unique {z s : D} (hz : M.IsType z) {xs ys : List D}
    (hx : M.FixedTuple z xs s) (hy : M.FixedTuple z ys s) : xs = ys := by
  induction xs generalizing ys s with
  | nil =>
    change s = z at hx
    subst s
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨v, hp, _⟩ := hy
      exact (T.pairExclusion hp hz.2).elim
  | cons x xs ih =>
    cases ys with
    | nil =>
      change s = z at hy
      subst s
      obtain ⟨v, hp, _⟩ := hx
      exact (T.pairExclusion hp hz.2).elim
    | cons y ys =>
      obtain ⟨u, hu, hx'⟩ := hx
      obtain ⟨v, hv, hy'⟩ := hy
      obtain ⟨rfl, rfl⟩ := (T.pairIdentity hu hv).mp rfl
      exact congrArg (List.cons x) (ih hx' hy')

end BaseTheory

/-- The original restriction prevents expanding a model on its existing domain
while retaining its parthood and labeling predicates. -/
theorem no_same_domain_pairing (T : Core M.toLanguageStructure)
    (atomic : ∀ {a b c}, M.pair a b c → M.toLanguageStructure.Atom c)
    (excluded : ∀ {a b c}, M.pair a b c → ¬ M.InSet c)
    (total : ∀ {a b}, M.toLanguageStructure.Atom a → M.toLanguageStructure.Atom b → ∃ c, M.pair a b c) : False := by
  obtain ⟨e, he⟩ := T.infinity
  obtain ⟨c, hc⟩ := total he.1.1 he.1.1
  have hout := excluded hc
  have hempty : M.toLanguageStructure.Empty c := by
    refine ⟨atomic hc, ?_⟩
    rintro ⟨X, hX⟩
    obtain ⟨e', he', -⟩ := T.uniqueEmpty hX
    obtain ⟨Y, hY, hExt⟩ := T.successorComprehension (fun x => x = X)
      ⟨.equal 0 1, fun _ => X, by intro x; simp [Mereology.Formula.realize]⟩
      ⟨e', he'.1, by rintro _ rfl; exact ⟨⟨c, hX⟩, he'⟩⟩
    obtain ⟨b, hb, hp⟩ := (hExt X).mpr rfl
    exact hout ⟨Y, hY, ((T.labelBijective hb hX).mpr rfl) ▸ hp⟩
  obtain ⟨Y, hY, _, hp⟩ := T.restriction c hempty
  exact hout ⟨Y, hY, hp⟩

end Mereology.Paired
