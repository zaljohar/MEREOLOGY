import Mereology.ClassStructure
import Mereology.OpenFormula

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure

def CodeMember (M : LanguageStructure D) (d q s : D) : Prop :=
  ∃ a e x b f y, M.GraphName d a e x q ∧ M.GraphName d b f y s ∧
    M.GraphMember d a e x b f y

end LanguageStructure

namespace Core
variable (T : Core M)
include T

theorem equivalent_named_iff {d q s a e x b f y : D}
    (hq : M.GraphName d a e x q) (hs : M.GraphName d b f y s) :
    M.EquivalentCodes d q s ↔ M.Related d a e x b f y := by
  constructor
  · rintro ⟨a', e', x', b', f', y', hq', hs', hr⟩
    obtain ⟨rfl, rfl, rfl⟩ := T.graph_name_injective hq' hq
    obtain ⟨rfl, rfl, rfl⟩ := T.graph_name_injective hs' hs
    exact hr
  · intro h
    exact ⟨a, e, x, b, f, y, hq, hs, h⟩

theorem member_named_iff {d q s a e x b f y : D}
    (hq : M.GraphName d a e x q) (hs : M.GraphName d b f y s) :
    M.CodeMember d q s ↔ M.GraphMember d a e x b f y := by
  constructor
  · rintro ⟨a', e', x', b', f', y', hq', hs', hm⟩
    obtain ⟨rfl, rfl, rfl⟩ := T.graph_name_injective hq' hq
    obtain ⟨rfl, rfl, rfl⟩ := T.graph_name_injective hs' hs
    exact hm
  · intro h
    exact ⟨a, e, x, b, f, y, hq, hs, h⟩

theorem code_refl {d q : D} (hd : M.Empty d) (hq : M.IsGraphCode d q) :
    M.EquivalentCodes d q q := by
  obtain ⟨a, e, x, h⟩ := hq
  exact (T.equivalent_named_iff h h).mpr (T.bisim_refl hd h.1.2.2.1 h.1.1)

theorem code_symm {d q s : D} (hd : M.Empty d) (h : M.EquivalentCodes d q s) :
    M.EquivalentCodes d s q := by
  obtain ⟨a, e, x, b, f, y, hq, hs, hr⟩ := h
  exact (T.equivalent_named_iff hs hq).mpr (T.bisim_symm hd hr)

theorem code_trans {d q s t : D} (hd : M.Empty d)
    (h : M.EquivalentCodes d q s) (h' : M.EquivalentCodes d s t) :
    M.EquivalentCodes d q t := by
  obtain ⟨a, e, x, b, f, y, hq, hs, h⟩ := h
  obtain ⟨b', f', y', c, g, z, hs', ht, h'⟩ := h'
  obtain ⟨rfl, rfl, rfl⟩ := T.graph_name_injective hs' hs
  exact (T.equivalent_named_iff hq ht).mpr (T.bisim_trans hd h h')

theorem code_member_respects {d q s q' s' : D} (hd : M.Empty d)
    (h : M.EquivalentCodes d q q') (h' : M.EquivalentCodes d s s') :
    M.CodeMember d q s ↔ M.CodeMember d q' s' := by
  obtain ⟨a, e, x, b, f, y, hq, hq', hr⟩ := h
  obtain ⟨c, g, z, j, k, l, hs, hs', hr'⟩ := h'
  exact (T.member_named_iff hq hs).trans
    ((T.graph_member_respects hd hr hr').trans (T.member_named_iff hq' hs').symm)

end Core

inductive Kind where
  | set
  | class

inductive Variable (s : Kind) : List Kind → Type where
  | zero : Variable s (s :: Γ)
  | succ : Variable s Γ → Variable s (t :: Γ)

def Variable.index : Variable s Γ → Fin Γ.length
  | .zero => ⟨0, Nat.zero_lt_succ _⟩
  | .succ i => i.index.succ

/-- The set and class variables are intrinsically sorted. Set equality
is interpreted as bisimilarity of the represented pointed graphs. -/
inductive ClassFormula : List Kind → Type where
  | falsum : ClassFormula Γ
  | setEq : Variable .set Γ → Variable .set Γ → ClassFormula Γ
  | classEq : Variable .class Γ → Variable .class Γ → ClassFormula Γ
  | setMem : Variable .set Γ → Variable .set Γ → ClassFormula Γ
  | classMem : Variable .set Γ → Variable .class Γ → ClassFormula Γ
  | conj : ClassFormula Γ → ClassFormula Γ → ClassFormula Γ
  | disj : ClassFormula Γ → ClassFormula Γ → ClassFormula Γ
  | imp : ClassFormula Γ → ClassFormula Γ → ClassFormula Γ
  | iff : ClassFormula Γ → ClassFormula Γ → ClassFormula Γ
  | neg : ClassFormula Γ → ClassFormula Γ
  | all (s : Kind) : ClassFormula (s :: Γ) → ClassFormula Γ
  | ex (s : Kind) : ClassFormula (s :: Γ) → ClassFormula Γ

def Kind.domain (M : LanguageStructure D) (d : D) : Kind → D → Prop
  | .set => M.IsGraphCode d
  | .class => M.GraphClass d

def Kind.equivalent (M : LanguageStructure D) (d : D) : Kind → D → D → Prop
  | .set => M.EquivalentCodes d
  | .class => Eq

def ClassFormula.eval (M : LanguageStructure D) (d : D) :
    ClassFormula Γ → (Fin Γ.length → D) → Prop
  | .falsum, _ => False
  | .setEq i j, v => M.EquivalentCodes d (v i.index) (v j.index)
  | .classEq i j, v => v i.index = v j.index
  | .setMem i j, v => M.CodeMember d (v i.index) (v j.index)
  | .classMem i j, v => M.AtomicPart (v i.index) (v j.index)
  | .conj p q, v => p.eval M d v ∧ q.eval M d v
  | .disj p q, v => p.eval M d v ∨ q.eval M d v
  | .imp p q, v => p.eval M d v → q.eval M d v
  | .iff p q, v => p.eval M d v ↔ q.eval M d v
  | .neg p, v => ¬ p.eval M d v
  | .all s p, v => ∀ x, s.domain M d x → p.eval M d (extend x v)
  | .ex s p, v => ∃ x, s.domain M d x ∧ p.eval M d (extend x v)

/-- Assignment equivalence includes class-domain validity because the
class membership axiom is stated for represented, saturated classes. -/
def EquivalentAssignment (M : LanguageStructure D) (d : D) (Γ : List Kind)
    (v w : Fin Γ.length → D) : Prop :=
  ∀ s (i : Variable s Γ), s.domain M d (v i.index) ∧
    s.domain M d (w i.index) ∧ s.equivalent M d (v i.index) (w i.index)

theorem EquivalentAssignment.extend {d : D} {Γ : List Kind} {v w : Fin Γ.length → D}
    (h : EquivalentAssignment M d Γ v w) {s : Kind} {x y : D}
    (hx : s.domain M d x) (hy : s.domain M d y) (he : s.equivalent M d x y) :
    EquivalentAssignment M d (s :: Γ) (extend x v) (extend y w) := by
  intro t i
  cases i with
  | zero => exact ⟨hx, hy, he⟩
  | succ i => exact h t i

theorem ClassFormula.eval_respects (T : Core M) {d : D} (hd : M.Empty d) (p : ClassFormula Γ)
    {v w : Fin Γ.length → D} (h : EquivalentAssignment M d Γ v w) :
    p.eval M d v ↔ p.eval M d w := by
  induction p with
  | falsum => rfl
  | setEq i j =>
    have hi := (h .set i).2.2
    have hj := (h .set j).2.2
    exact ⟨fun e => T.code_trans hd (T.code_trans hd (T.code_symm hd hi) e) hj,
      fun e => T.code_trans hd (T.code_trans hd hi e) (T.code_symm hd hj)⟩
  | classEq i j =>
    have hi := (h .class i).2.2
    have hj := (h .class j).2.2
    change v i.index = w i.index at hi
    change v j.index = w j.index at hj
    simp only [eval, hi, hj]
  | setMem i j => exact T.code_member_respects hd (h .set i).2.2 (h .set j).2.2
  | classMem i j =>
    have hi := (h .set i).2.2
    have hj := (h .class j).2.2
    change v j.index = w j.index at hj
    simpa only [eval, hj] using (h .class j).1.2.2 _ _ hi
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    simp only [eval, hp h, hq h]
  | neg p hp => simp only [eval, hp h]
  | all s p hp =>
    simp only [eval]
    constructor <;> intro H x hx
    · apply (hp _).mp (H x hx)
      apply h.extend hx hx
      cases s
      · exact T.code_refl hd hx
      · rfl
    · apply (hp _).mpr (H x hx)
      apply h.extend hx hx
      cases s
      · exact T.code_refl hd hx
      · rfl
  | ex s p hp =>
    simp only [eval]
    constructor <;> rintro ⟨x,hx,H⟩ <;> refine ⟨x,hx,?_⟩
    · apply (hp _).mp H
      apply h.extend hx hx
      cases s
      · exact T.code_refl hd hx
      · rfl
    · apply (hp _).mpr H
      apply h.extend hx hx
      cases s
      · exact T.code_refl hd hx
      · rfl

namespace Interpretation

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable def setDomain (M : LanguageStructure D) (d : D) :
    Defined M 1 (fun v => M.IsGraphCode d (v 0)) :=
  Defined.ofDefinable₁ (by first_order : Definable₁ M (M.IsGraphCode d))

noncomputable def classDomain (M : LanguageStructure D) (d : D) :
    Defined M 1 (fun v => M.GraphClass d (v 0)) :=
  Defined.ofDefinable₁ (by first_order : Definable₁ M (M.GraphClass d))

noncomputable def setEquality (M : LanguageStructure D) (d : D) :
    Defined M 2 (fun v => M.EquivalentCodes d (v 0) (v 1)) :=
  Defined.ofDefinable₂ (by first_order : Definable₂ M (M.EquivalentCodes d))

noncomputable def setMembership (M : LanguageStructure D) (d : D) :
    Defined M 2 (fun v => M.CodeMember d (v 0) (v 1)) :=
  Defined.ofDefinable₂ (by first_order : Definable₂ M (M.CodeMember d))

noncomputable def classMembership (M : LanguageStructure D) (d : D) :
    Defined M 2 (fun v => M.AtomicPart (v 0) (v 1)) := by
  haveI : Nonempty D := ⟨d⟩
  have h : Definable₂ M (fun x y => M.AtomicPart x y) := by first_order
  exact Defined.ofDefinable₂ h

private noncomputable def guard (M : LanguageStructure D) (d : D) (n : Nat) : Kind → OpenFormula D (n + 1)
  | .set => (setDomain M d).formula.subst (fun _ => .var 0)
  | .class => (classDomain M d).formula.subst (fun _ => .var 0)

private theorem guard_correct (M : LanguageStructure D) (d : D) (s : Kind) (n : Nat)
    (v : Fin (n + 1) → D) : (guard M d n s).eval M v ↔ s.domain M d (v 0) := by
  cases s <;> simp only [guard, Kind.domain, OpenFormula.eval_subst, OpenTerm.eval,
    (setDomain M d).correct, (classDomain M d).correct]

def two (x y : A) : Fin 2 → A := extend x (extend y Fin.elim0)

@[simp] theorem two_zero (x y : A) : two x y 0 = x := rfl
@[simp] theorem two_one (x y : A) : two x y 1 = y := rfl

noncomputable def translate (M : LanguageStructure D) (d : D) : ClassFormula Γ → OpenFormula D Γ.length
  | .falsum => .falsum
  | .setEq i j => (setEquality M d).formula.subst (two (.var i.index) (.var j.index))
  | .classEq i j => .equal (.var i.index) (.var j.index)
  | .setMem i j => (setMembership M d).formula.subst (two (.var i.index) (.var j.index))
  | .classMem i j => (classMembership M d).formula.subst (two (.var i.index) (.var j.index))
  | .conj p q => .conj (translate M d p) (translate M d q)
  | .disj p q => .disj (translate M d p) (translate M d q)
  | .imp p q => .imp (translate M d p) (translate M d q)
  | .iff p q => .iff (translate M d p) (translate M d q)
  | .neg p => .neg (translate M d p)
  | @ClassFormula.all Γ s p => .all (.imp (guard M d Γ.length s) (translate M d p))
  | @ClassFormula.ex Γ s p => .ex (.conj (guard M d Γ.length s) (translate M d p))

/-- The translation applies to every formula, including formulas with
class parameters and quantification over represented classes. -/
theorem translate_correct (M : LanguageStructure D) (d : D) (p : ClassFormula Γ)
    (v : Fin Γ.length → D) : (translate M d p).eval M v ↔ p.eval M d v := by
  induction p with
  | falsum | classEq => rfl
  | setEq | setMem | classMem =>
    simp only [translate, ClassFormula.eval, OpenFormula.eval_subst,
      OpenTerm.eval, (setEquality M d).correct, (setMembership M d).correct,
      (classMembership M d).correct, two_zero, two_one]
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    simp only [translate, ClassFormula.eval, OpenFormula.eval, hp, hq]
  | neg p hp => simp only [translate, ClassFormula.eval, OpenFormula.eval, hp]
  | all s p hp | ex s p hp =>
    simp only [translate, ClassFormula.eval, OpenFormula.eval, hp, guard_correct, extend_zero]

end Interpretation
end Mereology
