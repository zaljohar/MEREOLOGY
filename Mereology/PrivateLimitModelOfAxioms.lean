import Mereology.PrivateLimitNaming

namespace Mereology.Paired

universe u

/-- Models of the closed private-limit axiom sentences satisfy the
corresponding paired theory. -/
theorem privateLimitTheory_of_realize_axioms {D : Type u} {M : Structure D}
    (hne : Nonempty D)
    (h : ∀ p, PrivateLimitAxiom p → ∀ v, p.realize M v) : PrivateLimitTheory M := by
  let v : Nat → D := fun _ => Classical.choice hne
  exact {
    toBaseTheory := baseTheory_of_realize_axioms hne (fun p hp => h p (.base hp))
    homogeneity := (realize_homogeneitySentence M v).mp (h _ .homogeneity v)
    naming := (realize_privateLimitNamingSentence M v).mp (h _ .naming v)
  }

end Mereology.Paired
