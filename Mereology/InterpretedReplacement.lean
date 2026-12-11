import Mereology.InterpretedSchemas

namespace Mereology
open Interpretation

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace Core
variable (T : Core M)
include T

set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

/-- Replacement in the interpreted set sort for every two-sorted formula
defining a function modulo graph equivalence. -/
theorem interpreted_replacement {d X : D} (hd : M.Empty d) {Γ : List Kind}
    (p : ClassFormula (.set :: .set :: Γ)) (v : Fin Γ.length → D)
    (hv : Admissible M d Γ v) (hX : M.IsGraphCode d X)
    (total : ∀ q, M.CodeMember d q X → ∃ s, M.IsGraphCode d s ∧
      p.eval M d (extend q (extend s v)))
    (unique : ∀ q s t, M.CodeMember d q X → M.IsGraphCode d s → M.IsGraphCode d t →
      p.eval M d (extend q (extend s v)) → p.eval M d (extend q (extend t v)) →
      M.EquivalentCodes d s t) :
    ∃ Y, M.IsGraphCode d Y ∧ ∀ s, M.IsGraphCode d s →
      (M.CodeMember d s Y ↔ ∃ q, M.CodeMember d q X ∧ p.eval M d (extend q (extend s v))) := by
  obtain ⟨a,e,x,hX⟩ := hX
  let f := binary M d p v
  let F (y b g r : D) : Prop :=
    ∃ q s, M.GraphName d a e y q ∧ M.GraphName d b g r s ∧ f.eval M (two q s)
  let name := SchemaTemplates.graphName M d
  let graph := SchemaTemplates.graph M d
  let edge := SchemaTemplates.edge M
  let atomCode := SchemaTemplates.atomCode M
  let readName (a g r q : D) := name.formula.eval M (SchemaTemplates.four a g r q)
  let readGraph (a g r : D) := graph.formula.eval M (SchemaTemplates.three a g r)
  let readEdge (y : D) := edge.formula.eval M (SchemaTemplates.three e x y)
  let f' (y b g r : D) :=
    ∃ q s, readName a e y q ∧ readName b g r s ∧ f.eval M (two q s)
  let bound (y l : D) :=
    M.Empty l ∧ ∃ a e r, readGraph a e r ∧ f' y a e r ∧ M.Bounded a l
  have hDefBound (y : D) : Definable₁ M (OutputAt M d F y) := by
    let quoted : Defined M 1 (fun args => bound y (args 0)) := by open_formula
    apply definable₁_congr (unary_instance d _ quoted)
    intro l
    simp only [bound, OutputAt, F, f', readName, readGraph, graph.correct, name.correct]
    rfl
  have hDefMap (h t u : D) : Definable₂ M (ReplacementMap M d e x h t u F) := by
    let select (w l : D) :=
      ∃ y, readEdge y ∧ atomCode.formula.eval M (SchemaTemplates.six h t u t y w) ∧
        bound y l ∧ ∀ k, bound y k → k ≠ l → M.Below l k
    let quoted : Defined M 2 (fun args => select (args 0) (args 1)) := by open_formula
    apply definable₂_congr (binary_instance d _ quoted)
    intro w l
    simp only [select, ReplacementMap, LeastOutputAt, bound, OutputAt, F, f',
      readName, readGraph, readEdge, name.correct, graph.correct, edge.correct, atomCode.correct]
    rfl
  have hDefRange (l : D) : Definable₁ M (OutputCode M d e x l F) := by
    let select (q : D) := ∃ y b g r,
      readEdge y ∧ readName b g r q ∧ f' y b g r ∧ M.Bounded b l
    let quoted : Defined M 1 (fun args => select (args 0)) := by open_formula
    apply definable₁_congr (unary_instance d _ quoted)
    intro q
    simp only [select, OutputCode, F, f', readName, readEdge, name.correct, edge.correct]
    rfl
  have hChild (y : D) (hy : M.Edge e x y) : M.Graph d a e y :=
    ⟨(T.relation_carrier hX.1.2.2.1 hd hy).2,hX.1.2⟩
  have hMember (y q : D) (hy : M.Edge e x y) (hq : M.GraphName d a e y q) :
      M.CodeMember d q X := by
    apply (T.member_named_iff hq hX).mpr
    exact ⟨y,hy,T.bisim_refl hd hq.1.2.2.1 hq.1.1⟩
  have hTotal (y : D) (hy : M.Edge e x y) :
      ∃ b g r, M.Graph d b g r ∧ F y b g r := by
    obtain ⟨q,hq⟩ := T.graph_name_exists hd (hChild y hy)
    obtain ⟨s,⟨b,g,r,hs⟩,hp⟩ := total q (hMember y q hy hq)
    exact ⟨b,g,r,hs.1,q,s,hq,hs,(binary_correct p v d q s).mpr hp⟩
  have hFun (y b g r b' g' r' : D) (hy : M.Edge e x y)
      (_hb : M.Graph d b g r) (_hb' : M.Graph d b' g' r')
      (hF : F y b g r) (hF' : F y b' g' r') : M.Related d b g r b' g' r' := by
    obtain ⟨q,s,hq,hs,hp⟩ := hF
    obtain ⟨q',t,hq',ht,hp'⟩ := hF'
    have he := (T.equivalent_named_iff hq' hq).mpr (T.bisim_refl hd hq.1.2.2.1 hq.1.1)
    have eqt := (T.equivalent_named_iff ht ht).mpr (T.bisim_refl hd ht.1.2.2.1 ht.1.1)
    apply (T.equivalent_named_iff hs ht).mp
    exact unique q s t (hMember y q hy hq) ⟨b,g,r,hs⟩ ⟨b',g',r',ht⟩
      ((binary_correct p v d q s).mp hp)
      ((T.formula_binary_respects hd p hv he eqt).mp ((binary_correct p v d q' t).mp hp'))
  obtain ⟨b,g,r,hY,hY'⟩ := T.graph_replacement hd hX.1 F hDefBound hDefMap hDefRange hTotal hFun
  obtain ⟨Y,hY⟩ := T.graph_name_exists hd hY
  refine ⟨Y,⟨b,g,r,hY⟩,?_⟩
  rintro s ⟨c,k,z,hs⟩
  rw [T.member_named_iff hs hY, hY']
  constructor
  · rintro ⟨y,B,G,R,hxy,hG,⟨q,t,hq,ht,hp⟩,hrel⟩
    have eqs := (T.equivalent_named_iff ht hs).mpr (T.bisim_symm hd hrel)
    have eqq := (T.equivalent_named_iff hq hq).mpr (T.bisim_refl hd hq.1.2.2.1 hq.1.1)
    exact ⟨q,hMember y q hxy hq,(T.formula_binary_respects hd p hv eqq eqs).mp
      ((binary_correct p v d q t).mp hp)⟩
  · rintro ⟨q,hq,hp⟩
    obtain ⟨A,E,X',a',e',x',nq,nX,hq⟩ := hq
    have hq' := (T.member_named_iff nq hX).mp ((T.member_named_iff nq nX).mpr hq)
    obtain ⟨y,hy,hrel⟩ := hq'
    obtain ⟨q',nq'⟩ := T.graph_name_exists hd (hChild y hy)
    have eqq := (T.equivalent_named_iff nq nq').mpr hrel
    have eqs := (T.equivalent_named_iff hs hs).mpr (T.bisim_refl hd hs.1.2.2.1 hs.1.1)
    have hp' := (T.formula_binary_respects hd p hv eqq eqs).mp hp
    exact ⟨y,c,k,z,hy,hs.1,⟨q',s,nq',hs,(binary_correct p v d q' s).mpr hp'⟩,
      T.bisim_refl hd hs.1.2.2.1 hs.1.1⟩

end Core
end Mereology
