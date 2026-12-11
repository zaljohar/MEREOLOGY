import Mereology.PairedTheory
import Mereology.TagNames

namespace Mereology.Paired

universe u
variable {D : Type u} {M : Structure D}

/-- Translate old-language syntax to the seven instruction forms. -/
def Formula.ofOriginal : Mereology.Formula → Formula
  | .falsum => .neg (.equal 0 0)
  | .equal i j => .equal i j
  | .part i j => .part i j
  | .labels i j => .labels i j
  | .conj p q => .conj (ofOriginal p) (ofOriginal q)
  | .disj p q => .neg (.conj (.neg (ofOriginal p)) (.neg (ofOriginal q)))
  | .imp p q => .neg (.conj (ofOriginal p) (.neg (ofOriginal q)))
  | .iff p q => .conj (.neg (.conj (ofOriginal p) (.neg (ofOriginal q))))
      (.neg (.conj (ofOriginal q) (.neg (ofOriginal p))))
  | .neg p => .neg (ofOriginal p)
  | .all i p => .neg (.ex i (.neg (ofOriginal p)))
  | .ex i p => .ex i (ofOriginal p)

theorem Formula.ofOriginal_correct (f : Mereology.Formula) (v : Nat → D) :
    (ofOriginal f).realize M v ↔ f.realize M.toLanguageStructure v := by
  classical
  induction f generalizing v with
  | falsum => simp [ofOriginal, realize, Mereology.Formula.realize]
  | equal | part | labels => rfl
  | conj p q hp hq | imp p q hp hq =>
    simp [ofOriginal, realize, Mereology.Formula.realize, hp, hq]
  | disj p q hp hq =>
    simp only [ofOriginal, realize, Mereology.Formula.realize, hp, hq]
    by_cases h : p.realize M.toLanguageStructure v <;> simp [h]
  | iff p q hp hq =>
    simp only [ofOriginal, realize, Mereology.Formula.realize, hp, hq]
    by_cases h : p.realize M.toLanguageStructure v <;> simp [h]
  | neg p hp | all _ p hp | ex _ p hp =>
    simp [ofOriginal, realize, Mereology.Formula.realize, hp]

namespace BaseTheory

variable (T : BaseTheory M)
include T

theorem instructionCode_unique {z w m i s : D} {tags : Fin 7 → D}
    (hz : M.IsType z) (hTags : Function.Injective tags)
    {a b : Instruction D} (ha : M.InstructionCode z w tags m i s a)
    (hb : M.InstructionCode z w tags m i s b) : a = b := by
  have h := T.fixedTuple_unique hz ha.1 hb.1
  have hTag := hTags (List.cons.inj h).1
  have hArgs := (List.cons.inj h).2
  cases a <;> cases b <;> simp_all [Instruction.tag, Instruction.arguments]

/-- Assemble the two coding aggregates from a definably represented injection.
The formulas must define the code atoms and the incidence pair atoms in the
full paired language. -/
theorem stageCodes_of_injection {t : D} (code : {Y : D // M.Stage t Y} → D)
    (hInj : Function.Injective code)
    (hAtom : ∀ Y, M.toLanguageStructure.Atom (code Y))
    (hNonempty : ∃ Y, M.Stage t Y)
    (iFormula bFormula : Formula) (iv bv : Nat → D)
    (hI : ∀ a, iFormula.realize M (assign iv 0 a) ↔ ∃ Y, a = code Y)
    (hB : ∀ p, bFormula.realize M (assign bv 0 p) ↔
      ∃ Y : {Y : D // M.Stage t Y}, ∃ a, M.toLanguageStructure.AtomicPart a Y.val ∧ M.pair (code Y) a p) :
    ∃ I B, M.StageCodes t I B := by
  obtain ⟨X, hX⟩ := hNonempty
  let X' : {Y : D // M.Stage t Y} := ⟨X, hX⟩
  obtain ⟨I, hIFusion⟩ := T.atomicComprehension iFormula iv
    ⟨code X', hAtom X', (hI _).mpr ⟨X', rfl⟩⟩
  obtain ⟨a, ha⟩ := T.atomicity X
  obtain ⟨p, hp⟩ := T.pairTotality (hAtom X') ha.1
  obtain ⟨B, hBFusion⟩ := T.atomicComprehension bFormula bv
    ⟨p, (T.pairAtomicity hp).2.2, (hB _).mpr ⟨X', a, ha, hp⟩⟩
  have decode (Y : {Y : D // M.Stage t Y}) : M.Decode t I B (code Y) Y.val := by
    refine ⟨(hIFusion _).mpr ⟨hAtom Y, (hI _).mpr ⟨Y, rfl⟩⟩, Y.property, ?_⟩
    intro b
    constructor
    · intro hb
      obtain ⟨q, hq⟩ := T.pairTotality (hAtom Y) hb.1
      exact ⟨q, hq, (hBFusion q).mpr ⟨(T.pairAtomicity hq).2.2, (hB q).mpr ⟨Y, b, hb, hq⟩⟩⟩
    · rintro ⟨q, hq, hqB⟩
      obtain ⟨U, c, hc, hu⟩ := (hB q).mp ((hBFusion q).mp hqB).2
      obtain ⟨hCode, rfl⟩ := (T.pairIdentity hu hq).mp rfl
      exact (hInj hCode) ▸ hc
  refine ⟨I, B, ?_, ?_⟩
  · intro Y hY
    refine ⟨code ⟨Y, hY⟩, decode ⟨Y, hY⟩, ?_⟩
    intro u hu
    obtain ⟨W, rfl⟩ := (hI u).mp ((hIFusion u).mp hu.1).2
    exact congrArg code (Subtype.ext (T.decode_extensional (decode W) hu))
  · intro u hu
    obtain ⟨Y, rfl⟩ := (hI u).mp ((hIFusion u).mp hu).2
    exact ⟨Y.val, decode Y, fun W hW => T.decode_extensional hW (decode Y)⟩

/-- Atomic Comprehension turns a definably represented instruction
evaluation into an object-language truth table. The zero marker
ensures the fusion exists even if every assignment is false. -/
theorem truthTable_of_definable_evaluation {t z w I B F r m : D} {tags : Fin 7 → D}
    (hz : M.IsType z) (truth : D → D → Prop)
    (hOperands : ∀ i s, truth i s → M.toLanguageStructure.Atom i ∧ M.toLanguageStructure.Atom s)
    (hEval : ∀ i, M.Line w r i →
      ∀ q ins, M.Edge F i q → M.InstructionCode z w tags m i q ins →
      ∀ s R, M.Assignment z w I m s R →
        (truth i s ↔ M.EvalStep t z w I B m R truth s ins))
    (f : Formula) (v : Nat → D)
    (hf : ∀ p, f.realize M (assign v 0 p) ↔
      p = z ∨ ∃ i s, truth i s ∧ M.pair i s p) :
    ∃ Q, M.TruthTable t z w tags I B F r m Q := by
  obtain ⟨Q, hQ⟩ := T.atomicComprehension f v ⟨z, hz.1.1, (hf _).mpr (Or.inl rfl)⟩
  have hEdge (i s : D) : M.Edge Q i s ↔ truth i s := by
    constructor
    · rintro ⟨p, hp, hpQ⟩
      rcases (hf p).mp ((hQ p).mp hpQ).2 with rfl | ⟨j, u, hju, hPair⟩
      · exact (T.pairExclusion hp hz.2).elim
      · obtain ⟨rfl, rfl⟩ := (T.pairIdentity hPair hp).mp rfl
        exact hju
    · intro h
      obtain ⟨p, hp⟩ := T.pairTotality (hOperands i s h).1 (hOperands i s h).2
      exact ⟨p, hp, (hQ p).mpr ⟨(T.pairAtomicity hp).2.2, (hf p).mpr (Or.inr ⟨i, s, h, hp⟩)⟩⟩
  refine ⟨Q, (hQ z).mpr ⟨hz.1.1, (hf z).mpr (Or.inl rfl)⟩, ?_⟩
  intro i hi q ins hq hIns s R hAssignment
  refine (hEdge i s).trans ((hEval i hi q ins hq hIns s R hAssignment).trans ?_)
  cases ins <;> simp [Structure.EvalInstruction, Structure.EvalStep, hEdge]

/-- The private-tag naming test is local to any stage that contains the
tagged profile, its two members, and the three type markers. -/
theorem privateTag_name_in_stage {t tag root e X C A : D}
    (hC : M.toLanguageStructure.HasType C tag)
    (hA : M.toLanguageStructure.HasType A root)
    (hX : M.toLanguageStructure.HasType X e)
    (hTag : M.toLanguageStructure.Below tag t)
    (hRoot : M.toLanguageStructure.Below root t)
    (hBound : M.toLanguageStructure.Below e t)
    (hGrades : root ≠ e)
    (hCU : ∀ Y, M.toLanguageStructure.HasType Y tag →
      M.toLanguageStructure.Mixed Y → Y = C)
    (hAU : ∀ Y, M.toLanguageStructure.HasType Y root → Y = A)
    (hAX : X ≠ A)
    (hMemberA : M.toLanguageStructure.Member A C)
    (hMemberX : M.toLanguageStructure.Member X C)
    (hMembers : ∀ Y, M.toLanguageStructure.Member Y C → Y = A ∨ Y = X) :
    ∃ tag' root' : {Y : D // M.Stage t Y}, tag'.val = tag ∧ root'.val = root ∧
      ∀ Y : {Y : D // M.Stage t Y},
        (M.atStage t).toLanguageStructure.NamedAtTag tag' root' Y ↔ Y.val = X := by
  let C' : {Y : D // M.Stage t Y} := ⟨C, (T.stage_set_iff hC).mpr hTag⟩
  let A' : {Y : D // M.Stage t Y} := ⟨A, (T.stage_set_iff hA).mpr hRoot⟩
  let X' : {Y : D // M.Stage t Y} := ⟨X, (T.stage_set_iff hX).mpr hBound⟩
  let tag' : {Y : D // M.Stage t Y} := ⟨tag, T.stage_part C'.property hC.2.2⟩
  let root' : {Y : D // M.Stage t Y} := ⟨root, T.stage_part A'.property hA.2.2⟩
  let e' : {Y : D // M.Stage t Y} := ⟨e, T.stage_part X'.property hX.2.2⟩
  refine ⟨tag', root', rfl, rfl, ?_⟩
  intro Y
  constructor
  · rintro ⟨K, L, hK, hMix, hL, hNe, hMem⟩
    obtain ⟨P, Q, i, j, hP, hQ, hI, hJ, hDiff⟩ := hMix
    have hm : M.toLanguageStructure.Mixed K.val :=
      ⟨P.val, Q.val, i.val, j.val, T.stage_member_iff.mp hP, T.stage_member_iff.mp hQ,
        T.stage_type_iff.mp hI, T.stage_type_iff.mp hJ, fun eq => hDiff (Subtype.ext eq)⟩
    have ec := hCU K.val (T.stage_type_iff.mp hK) hm
    have ea := hAU L.val (T.stage_type_iff.mp hL)
    exact (hMembers Y.val (ec ▸ T.stage_member_iff.mp hMem)).resolve_left
      (fun eq => hNe (Subtype.ext (eq.trans ea.symm)))
  · intro hY
    have hEq : Y = X' := Subtype.ext hY
    subst Y
    refine ⟨C', A', T.stage_type_iff.mpr hC, ?_, T.stage_type_iff.mpr hA,
      fun eq => hAX (congrArg Subtype.val eq), T.stage_member_iff.mpr hMemberX⟩
    exact ⟨A', X', root', e', T.stage_member_iff.mpr hMemberA, T.stage_member_iff.mpr hMemberX,
      T.stage_type_iff.mpr hA, T.stage_type_iff.mpr hX, fun eq => hGrades (congrArg Subtype.val eq)⟩

end BaseTheory

/-- Two internal truth tables give the same answer on every valid assignment
at an accessible line. Accessibility is needed only on the actual lines
of this program. In particular this does not assume external well-foundedness
of the complete model's type order. -/
theorem truthTable_agree {t z w I B F r m Q Q' : D} {tags : Fin 7 → D}
    (hCode : M.FormulaCode z w tags F r m)
    (hQ : M.TruthTable t z w tags I B F r m Q)
    (hQ' : M.TruthTable t z w tags I B F r m Q')
    (hReferences : ∀ i, M.Line w r i → ∀ j,
      M.Index w j → M.toLanguageStructure.Below j i → M.Line w r j)
    {i : D} (hi : Acc M.toLanguageStructure.Below i) (hLine : M.Line w r i)
    {s R : D} (hAssign : M.Assignment z w I m s R) :
    M.Edge Q i s ↔ M.Edge Q' i s := by
  induction hi generalizing s R with
  | intro i _ ih =>
    obtain ⟨code, hc, _⟩ := (hCode.2.2 i hLine).1
    obtain ⟨ins, hIns⟩ := (hCode.2.2 i hLine).2 code hc
    have hQ₁ := hQ.2 i hLine code ins hc hIns s R hAssign
    have hQ₂ := hQ'.2 i hLine code ins hc hIns s R hAssign
    apply hQ₁.trans (Iff.trans ?_ hQ₂.symm)
    have hEarlier (j : D) (hj : j ∈ ins.references) (u A : D)
        (hu : M.Assignment z w I m u A) : M.Edge Q j u ↔ M.Edge Q' j u := by
      obtain ⟨hIndex, hBelow⟩ := hIns.2.2 j hj
      exact ih j hBelow (hReferences i hLine j hIndex hBelow) hu
    cases ins with
    | equal | part | labels | pair => rfl
    | neg j =>
      exact not_congr (hEarlier j (by simp [Instruction.references]) s R hAssign)
    | conj j h =>
      exact and_congr (hEarlier j (by simp [Instruction.references]) s R hAssign)
        (hEarlier h (by simp [Instruction.references]) s R hAssign)
    | ex v j =>
      exact exists_congr fun u => exists_congr fun A =>
        ⟨fun ⟨hA, hEq, hSat⟩ =>
          ⟨hA, hEq, (hEarlier j (by simp [Instruction.references]) u A hA).mp hSat⟩,
         fun ⟨hA, hEq, hSat⟩ =>
          ⟨hA, hEq, (hEarlier j (by simp [Instruction.references]) u A hA).mpr hSat⟩⟩

end Mereology.Paired
