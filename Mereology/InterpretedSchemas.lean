import Mereology.InterpretedLanguage
import Mereology.SchemaTemplates

namespace Mereology

universe u
variable {D : Type u} {M : LanguageStructure D}

def Admissible (M : LanguageStructure D) (d : D) (Γ : List Kind)
    (v : Fin Γ.length → D) : Prop :=
  ∀ s (i : Variable s Γ), s.domain M d (v i.index)

theorem Admissible.refl (T : Core M) {d : D} (hd : M.Empty d) {Γ : List Kind}
    {v : Fin Γ.length → D} (hv : Admissible M d Γ v) :
    EquivalentAssignment M d Γ v v := by
  intro s i
  have h := hv s i
  refine ⟨h, h, ?_⟩
  cases s
  · exact T.code_refl hd h
  · rfl

namespace Interpretation

def one (x : A) : Fin 1 → A := extend x Fin.elim0

@[simp] theorem one_zero (x : A) : one x 0 = x := rfl

theorem one_eq_constant (x : A) : one x = fun _ => x := by
  funext i
  refine Fin.cases rfl (fun j => Fin.elim0 j) i

noncomputable def unary (M : LanguageStructure D) (d : D) (p : ClassFormula (.set :: Γ))
    (v : Fin Γ.length → D) : OpenFormula D 1 :=
  (translate M d p).subst (extend (.var 0) (fun i => .param (v i)))

noncomputable def binary (M : LanguageStructure D) (d : D) (p : ClassFormula (.set :: .set :: Γ))
    (v : Fin Γ.length → D) : OpenFormula D 2 :=
  (translate M d p).subst (extend (.var 0) (extend (.var 1) (fun i => .param (v i))))

theorem unary_correct (p : ClassFormula (.set :: Γ)) (v : Fin Γ.length → D) (d x : D) :
    (unary M d p v).eval M (one x) ↔ p.eval M d (extend x v) := by
  simp only [unary, OpenFormula.eval_subst, OpenTerm.eval_extend]
  simp only [OpenTerm.eval, one_zero]
  exact translate_correct M d p (extend x v)

theorem binary_correct (p : ClassFormula (.set :: .set :: Γ))
    (v : Fin Γ.length → D) (d x y : D) :
    (binary M d p v).eval M (two x y) ↔ p.eval M d (extend x (extend y v)) := by
  simp only [binary, OpenFormula.eval_subst, OpenTerm.eval_extend]
  simp only [OpenTerm.eval, two_zero, two_one]
  exact translate_correct M d p (extend x (extend y v))

theorem unary_instance (d : D) (p : (Fin 1 → D) → Prop) (f : Defined M 1 p) :
    Definable₁ M (fun x => p (one x)) := by
  obtain ⟨g, v, h⟩ := f.formula.definable₁ M d
  refine ⟨g, v, fun x => ?_⟩
  exact (f.correct (one x)).symm.trans (by simpa only [one_eq_constant] using h x)

theorem binary_instance (d : D) (p : (Fin 2 → D) → Prop) (f : Defined M 2 p) :
    Definable₂ M (fun x y => p (two x y)) := by
  let f' := f.formula.subst (two (.var (1 : Fin 2)) (.var 0))
  obtain ⟨g, v, h⟩ := f'.definable₂ M d
  refine ⟨g, v, fun x y => ?_⟩
  have he : f'.eval M (extend y (fun _ => x)) ↔ f.formula.eval M (two x y) := by
    simp only [f', two, OpenFormula.eval_subst, OpenTerm.eval_extend, OpenTerm.eval_empty]
    rfl
  exact (f.correct _).symm.trans (he.symm.trans (h x y))


theorem definable₁_congr {p q : D → Prop} (h : Definable₁ M p)
    (he : ∀ x, p x ↔ q x) : Definable₁ M q := by
  obtain ⟨f,v,h⟩ := h
  exact ⟨f,v,fun x => (he x).symm.trans (h x)⟩

theorem definable₂_congr {p q : D → D → Prop} (h : Definable₂ M p)
    (he : ∀ x y, p x y ↔ q x y) : Definable₂ M q := by
  obtain ⟨f,v,h⟩ := h
  exact ⟨f,v,fun x y => (he x y).symm.trans (h x y)⟩

end Interpretation

open Interpretation

namespace Core
variable (T : Core M)
include T

theorem formula_unary_respects {d q s : D} (hd : M.Empty d)
    {Γ : List Kind} (p : ClassFormula (.set :: Γ))
    {v : Fin Γ.length → D} (hv : Admissible M d Γ v)
    (h : M.EquivalentCodes d q s) :
    p.eval M d (extend q v) ↔ p.eval M d (extend s v) := by
  have hq : M.IsGraphCode d q := by
    obtain ⟨a,e,x,b,f,y,hq,hs,h⟩ := h
    exact ⟨a,e,x,hq⟩
  have hs : M.IsGraphCode d s := by
    obtain ⟨a,e,x,b,f,y,hq,hs,h⟩ := h
    exact ⟨b,f,y,hs⟩
  exact p.eval_respects T hd ((hv.refl T hd).extend (s := .set) hq hs h)

theorem formula_binary_respects {d q q' s s' : D} (hd : M.Empty d)
    {Γ : List Kind} (p : ClassFormula (.set :: .set :: Γ))
    {v : Fin Γ.length → D} (hv : Admissible M d Γ v)
    (hq : M.EquivalentCodes d q q') (hs : M.EquivalentCodes d s s') :
    p.eval M d (extend q (extend s v)) ↔ p.eval M d (extend q' (extend s' v)) := by
  obtain ⟨a,e,x,b,f,y,ha,hb,hq'⟩ := hq
  obtain ⟨c,g,z,j,k,l,hc,hj,hs'⟩ := hs
  apply p.eval_respects T hd
  exact ((hv.refl T hd).extend (s := .set) ⟨c,g,z,hc⟩ ⟨j,k,l,hj⟩
    ⟨c,g,z,j,k,l,hc,hj,hs'⟩).extend (s := .set) ⟨a,e,x,ha⟩ ⟨b,f,y,hb⟩
    ⟨a,e,x,b,f,y,ha,hb,hq'⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

/-- Full two-sorted comprehension follows from one original-language
instance for each formula, with no definability hypothesis at the endpoint. -/
theorem interpreted_class_comprehension {d : D} (hd : M.Empty d) {Γ : List Kind}
    (p : ClassFormula (.set :: Γ)) (v : Fin Γ.length → D) (hv : Admissible M d Γ v) :
    ∃ c, M.GraphClass d c ∧ ∀ q, M.IsGraphCode d q →
      (M.AtomicPart q c ↔ p.eval M d (extend q v)) := by
  let f := unary M d p v
  let domain := setDomain M d
  let quoted : Defined M 1
      (fun args => args 0 = d ∨ (domain.formula.eval M (one (args 0)) ∧ f.eval M (one (args 0)))) :=
    by open_formula
  have hDef : Definable₁ M (fun q => q = d ∨ (M.IsGraphCode d q ∧ f.eval M (one q))) := by
    apply definable₁_congr (unary_instance d _ quoted)
    intro q
    rw [domain.correct]
    rfl
  obtain ⟨c, hc, h⟩ := T.graph_class_comprehension hd _ hDef (by
    intro q s he
    exact (unary_correct p v d q).trans ((T.formula_unary_respects hd p hv he).trans
      (unary_correct p v d s).symm))
  exact ⟨c, hc, fun q hq => (h q hq).trans (unary_correct p v d q)⟩

/-- Separation for every formula of the interpreted language,
including formulas that have class parameters or quantifiers. -/
theorem interpreted_separation {d X : D} (hd : M.Empty d) {Γ : List Kind}
    (p : ClassFormula (.set :: Γ)) (v : Fin Γ.length → D) (hv : Admissible M d Γ v)
    (hX : M.IsGraphCode d X) :
    ∃ Y, M.IsGraphCode d Y ∧ ∀ q, M.IsGraphCode d q →
      (M.CodeMember d q Y ↔ M.CodeMember d q X ∧ p.eval M d (extend q v)) := by
  obtain ⟨a,e,x,hX⟩ := hX
  let f := unary M d p v
  let P (b g r : D) : Prop := ∃ q, M.GraphName d b g r q ∧ f.eval M (one q)
  have hread (b g r q : D) (hq : M.GraphName d b g r q) :
      P b g r ↔ p.eval M d (extend q v) := by
    constructor
    · rintro ⟨s, hs, hp⟩
      have he := (T.equivalent_named_iff hs hq).mpr (T.bisim_refl hd hq.1.2.2.1 hq.1.1)
      exact (T.formula_unary_respects hd p hv he).mp ((unary_correct p v d s).mp hp)
    · intro h
      exact ⟨q,hq,(unary_correct p v d q).mpr h⟩
  have hDef (m : D) : Definable₁ M (fun y => y = m ∨ (M.Edge e x y ∧ P a e y)) := by
    let name := SchemaTemplates.graphName M d
    let edge := SchemaTemplates.edge M
    let select (y : D) :=
      y = m ∨ (edge.formula.eval M (SchemaTemplates.three e x y) ∧
        ∃ q, name.formula.eval M (SchemaTemplates.four a e y q) ∧ f.eval M (one q))
    let quoted : Defined M 1 (fun args => select (args 0)) := by open_formula
    apply definable₁_congr (unary_instance d _ quoted)
    intro y
    simp only [select, P, name.correct, edge.correct]
    rfl
  obtain ⟨b,g,r,hY,hM⟩ := T.graph_separation_schema hd hX.1 P hDef (by
    intro b f z c g w hb hc he
    obtain ⟨q,hq⟩ := T.graph_name_exists hd hb
    obtain ⟨s,hs⟩ := T.graph_name_exists hd hc
    exact (hread b f z q hq).trans ((T.formula_unary_respects hd p hv
      ((T.equivalent_named_iff hq hs).mpr he)).trans (hread c g w s hs).symm))
  obtain ⟨Y,hY⟩ := T.graph_name_exists hd hY
  refine ⟨Y, ⟨b,g,r,hY⟩, ?_⟩
  rintro q ⟨c,f,z,hq⟩
  rw [T.member_named_iff hq hY, T.member_named_iff hq hX, hM c f z hq.1, hread c f z q hq]

end Core
end Mereology
