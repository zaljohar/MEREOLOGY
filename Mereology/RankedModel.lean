import Mereology.ProfileModel

namespace Mereology

universe u v

/-- Data for the full-aggregate construction. Closure and boundedness are
hypotheses on the indexed family of label profiles. -/
structure RankedProfiles (I : Type u) (L : Type v) where
  lt : I → I → Prop
  irrefl : ∀ i, ¬ lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ i j, lt i j ∨ i = j ∨ lt j i
  wf : WellFounded lt
  higher : ∀ i, ∃ j, lt i j
  limit : ∃ i, (∃ j, lt j i) ∧ ∀ j, lt j i → ∃ k, lt j k ∧ lt k i
  grade : L → I
  elements : L → L → Prop
  descent : ∀ {a b}, elements a b → lt (grade a) (grade b)
  extensional : ∀ {a b}, grade a = grade b → (∀ x, elements x a ↔ elements x b) → a = b
  closure : ∀ i (p : L → Prop), (∀ a, p a → lt (grade a) i) →
    ∃ b, grade b = i ∧ ∀ a, elements a b ↔ p a
  bounded : ∀ b (p : L → I → Prop),
    (∀ a, elements a b → ∃! i, p a i) →
    ∃ j, ∀ a i, elements a b → p a i → lt i j

namespace RankedProfiles

variable {I : Type u} {L : Type v} (R : RankedProfiles I L)

abbrev Token := I ⊕ L
abbrev Aggregate := {p : Token (I := I) (L := L) → Prop // ∃ a, p a}

def singleton (a : Token (I := I) (L := L)) : Aggregate (I := I) (L := L) :=
  ⟨fun b => b = a, a, rfl⟩

def contents (a : L) : Aggregate (I := I) (L := L) :=
  ⟨fun b => match b with
    | .inl i => i = R.grade a
    | .inr b => R.elements b a, .inl (R.grade a), rfl⟩

def structureOf : LanguageStructure (Aggregate (I := I) (L := L)) where
  part x y := ∀ a, x.val a → y.val a
  labels a x := ∃ i, a = singleton (.inr i) ∧ x = R.contents i

local notation "A" => Aggregate (I := I) (L := L)
local notation "Tok" => Token (I := I) (L := L)
local notation "M" => R.structureOf

/-- The former full-profile model is a special case of the common
represented-aggregate construction. -/
def frame : ProfileFrame I L where
  lt := R.lt
  irrefl := R.irrefl
  trans := R.trans
  total := R.total
  higher := R.higher
  limit := R.limit
  grade := R.grade
  elements := R.elements
  descent := R.descent
  extensional := R.extensional
  cover := by
    intro i j hij
    obtain ⟨a,ha,_⟩ := R.closure i (fun _ => False) (fun _ h => h.elim)
    obtain ⟨b,hb,hm⟩ := R.closure j (fun x => x = a) (by
      rintro _ rfl
      exact ha.symm ▸ hij)
    exact ⟨a,b,hb,(hm a).mpr rfl,Or.inl ha.symm⟩

private def initial (j : I) : A :=
  ⟨fun a => match a with
    | .inl i => i = j ∨ R.lt i j
    | .inr _ => False, .inl j, Or.inl rfl⟩

private theorem least (p : I → Prop) (h : ∃ a, p a) :
    ∃ i, p i ∧ ∀ j, p j → j ≠ i → R.lt i j := by
  classical
  obtain ⟨a,ha⟩ := h
  have hmin : ∃ i, p i ∧ ∀ j, R.lt j i → ¬ p j := by
    induction a using R.wf.induction with
    | h a ih =>
      by_cases hn : ∃ j, R.lt j a ∧ p j
      · obtain ⟨j,hja,hj⟩ := hn
        exact ih j hja hj
      · exact ⟨a,ha,fun j hja hj => hn ⟨j,hja,hj⟩⟩
  obtain ⟨i,hi,hno⟩ := hmin
  exact ⟨i,hi,fun j hj hne =>
    (R.total i j).resolve_right (fun e => e.elim (fun e => hne e.symm) (fun h => hno j h hj))⟩

def represented : ProfileAggregates R.frame A where
  atoms := Subtype.val
  ext := fun h => Subtype.ext (funext fun i => propext (h i))
  nonempty := Subtype.property
  single := singleton
  single_atoms := fun _ _ => Iff.rfl
  contents := R.contents
  marker_contents := fun _ _ => Iff.rfl
  label_contents := fun _ _ => Iff.rfl
  initial := R.initial
  initial_markers := fun _ _ => Iff.rfl
  initial_no_labels := fun _ _ h => h
  leastMarkers x h := R.least (fun i => x.val (.inl i)) h
  leastMarkersAfter x lo h := by
    obtain ⟨i,⟨hi,hx⟩,hleast⟩ := R.least
      (fun i => (lo = i ∨ R.lt lo i) ∧ x.val (.inl i)) h
    exact ⟨i,hi,hx,fun j hj hx => hleast j ⟨hj,hx⟩⟩

private theorem supplies : R.represented.Supplies where
  fusion := by
    intro p _ h
    exact ⟨⟨fun t => p (singleton t),h⟩,fun _ => Iff.rfl⟩
  emptyAt := by
    intro i
    obtain ⟨b,h,_⟩ := R.closure i (fun _ => False) (fun _ h => h.elim)
    exact ⟨b,h⟩
  homogeneous := by
    intro p i _ h
    obtain ⟨j,hij⟩ := R.higher i
    obtain ⟨b,_,hb⟩ := R.closure j (fun a => p (R.contents a))
      (fun a ha => by
        have e : R.grade a = i := h a ha
        rwa [e])
    exact ⟨b,hb⟩
  cofinal := by
    intro p i _ _ h _
    exact R.closure i (fun a => p (R.contents a)) h
  bounded := by
    intro b p _ h
    exact R.bounded b (fun a i => p (R.contents a) (singleton (.inl i))) h

theorem model : Core M := R.represented.model R.supplies

end RankedProfiles
end Mereology
