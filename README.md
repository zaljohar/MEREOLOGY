# Mereology Type set theory

Lean 4.24.0, with no external Lean package dependencies.

```sh
lake build
lake env lean --trust=0 Verification.lean
```

The audit rechecks imported modules at trust level zero and prints the
axiom dependencies of the main endpoints. The model axioms occur as explicit hypotheses in theorem signatures.

## Formalized theory

The object language has equality, parthood, and the labeling relation. The
theory treats an object as a set when an atom labels it. In the membership
formula, the label belongs to the member and is part of the container.
Every labeled aggregate has precisely one empty atom as a part. Empty atoms
label no aggregate. The Lean code uses a set's empty atom to describe its
type, as a defined relation in the two-relation language.

The Foundation fields assert that raw membership descent is irreflexive and
that every aggregate of empty atoms has a unique least atom under strict
downward reachability. Reachability quantifies over downward-closed
aggregates. The Infinity field asks for a nonzero limit in that strict order.
The Size schema bounds the empty-atom values of each first-order definable
function on a set. Parameters are permitted. A relation aggregate can serve
as the parameter coding a function, with no bound required of the relation
aggregate itself.

The three comprehension schemes apply to first-order formulas in the
original language. `first_order` constructs a formula and proves that it
has the asserted semantics before it can be used to instantiate a scheme.

## Verified results

| Module | Result |
| --- | --- |
| `Foundation`, `Order` | Atomic extensionality, labeled extensionality at a fixed empty atom, strict total order on empty atoms, the first limit and induction below it. |
| `Orbits`, `CofinalLimits` | Least-type singleton formation, disjoint singleton iterations for distinct seeds of the same type, and cofinally many limit empty atoms. The final proof applies Size to a definable map whose inputs are the tails collected at the hypothesized last limit. |
| `Packing`, `CanonicalCodes`, `Relations` | Bounded aggregates and atom pairs have unique uniform codes. Every graph code denotes at most one presentation. Encoded functions on a set have bounded range when their values are empty atoms. |
| `Graphs`, `Collections` | Graph bisimilarity is an equivalence, membership respects it, and the graph interpretation validates Empty Set, Extensionality, and Foundation. The class-comprehension lemma represents an invariant first-order selector as an aggregate of graph codes. |
| `RootExtension`, `GraphInfinity`, `GraphPower` | The graph interpretation validates Union, Infinity, and Power Set. The Separation proof takes an invariant predicate with an explicit original-language definability witness. |
| `GraphFamilies`, `Replacement` | Pairing, collection of a bounded coded family, and Replacement for predicates with the displayed first-order definability and functionality hypotheses. The proof bounds the least marker of an output presentation, then collects all qualifying output codes below a uniform bound. |
| `RankedModel` | A ranked family satisfying the stated profile closure and boundedness hypotheses yields a full-aggregate model of the original-language axioms. |
| `Names` | External satisfaction is invariant under changes to unused variables. The expansion by the last axiom exists exactly when every labeled aggregate already has a defining original-language formula with empty-atom parameters. |
| `OpenFormula`, `OpenQuotation`, `InterpretedLanguage` | Capture-avoiding substitution, conversion to the original numbered formula syntax, and a uniform truth-preserving translation for intrinsically sorted formulas. The proof covers set and class variables, parameters, equality, and quantification. |
| `InterpretedSchemas`, `InterpretedReplacement` | Class Comprehension, Separation, and Replacement for every interpreted formula. The formula compiler supplies the earlier definability witnesses. |
| `GraphQuotient`, `GraphAxioms` | The bisimulation quotient is a two-sorted model with actual equality of sets. It satisfies ZF in the set sort, class extensionality, ordinary class replacement, and impredicative class comprehension. The axioms also give Separation and Replacement for arbitrary two-sorted formulas. |
| `TagNames` | A private mixed-grade profile names its intended labeled aggregate from two empty markers. The two initial payload cases also have checked empty-marker definitions. |
| `OrdinalStages`, `StageSets` | The zero, successor, limit and private-tag clauses define a unique hierarchy under external well-foundedness. The two direct recursions, one on predicates and one on set codes, admit exactly the same labels. |
| `OrdinalHistories`, `HistoryClassBridge` | Every ordinal has a unique set-coded initial history using the displayed least-class and replacement instances. The histories agree on overlaps. The proof obtains these instances from Foundation, Separation, Class Replacement and Union given their ambient class representations. |
| `HistorySetOperations`, `ProfileModel`, `OrdinalReverse`, `ReverseClassModel` | The ambient set axioms supply the stage operations from the encoding formulas. The resulting profile system gives the full reverse model, including Size and empty-marker definability, in a represented class domain. |
| `AmbientOrdinals`, `ClassOrderTypes`, `OrdinalPairing` | The ambient von Neumann ordinals give the recursion order. The maximum-first order on pairs of ordinals has a represented enumeration by the ordinals. |
| `ClassTemplates`, `ReverseFormula` | Template composition preserves satisfaction. The reverse compiler translates every original formula, with its parameters, into the ambient class language. |
| `RepresentedHistories`, `RepresentedProfiles` | The history classes, admitted labels, aggregate domain, and comprehension and Size translation instances are constructed from the coding graphs. |
| `ReverseGlobalChoice` | Ordinary Global Choice supplies both coding graphs and yields a model of the full mereological theory, including the final empty-atom definability axiom. |
| `KelleyMorse` | The usual Kelley–Morse axioms give the stronger-looking Separation and Replacement interfaces, so the reverse theorem needs only Kelley–Morse and Global Choice. |

## Kelley–Morse comparison

The verified forward endpoint `Mereology.Core.exists_KelleyMorse`
takes a mereological core model to a model of ZF-based Kelley–Morse,
with impredicative class comprehension and class replacement. The verified
reverse endpoint `Mereology.KelleyMorse.reverse_model`
takes any such model with a represented Global Choice bijection to a full
mereological model. The source ordinals and all the coding and formula
witnesses are constructed in the proof. It works for externally
ill-founded source models as well.

The two directions give **equiconsistency with Kelley–Morse with Global
Choice**. For the forward consistency implication, apply Marek and
Mostowski’s inner-model theorem to the constructible universe of the
graph quotient. It supplies an appropriate class realization of that
inner universe with Global Choice. This last step uses the published
theorem and sits outside the Lean build. Global Choice in the original
graph quotient remains unresolved by this comparison. [Williams,
*Minimum models of second-order set theories*, Definition 7 and
Theorem 18](https://juliakw.net/research/pubs/least-models/kwilliams-least-models.pdf).

This places the theory above ZFC in consistency strength, since
Kelley–Morse with Global Choice proves the consistency of ZFC.
[Gitman, *Choice schemes for Kelley–Morse set theory*](https://victoriagitman.github.io/files/kelleymorse2.pdf#page=10).

The equivalence is about model existence, using the external-syntax
presentation of the last mereological axiom in `Names.lean`.
[Reverse_Construction.md](Reverse_Construction.md) gives the construction
and explains the distinction between the naming axiom and a global
selection rule.

## Reverse model without private stages

`Mereology.KelleyMorse.reverse_model_untagged` takes a Kelley–Morse
model whose ambient sets have an ordinal enumeration defined by a
single parameter-free set formula. It builds the full mereological
model with the private successor stages disabled. Every labeled set
has a name in the original two-relation language with one empty-atom
parameter. The companion theorem `reverse_model_untagged_uniform` exhibits
a single formula that works for all labeled sets. Its base marker is
defined internally as the least empty atom.

The proof builds a represented graph of membership on empty markers.
Bisimilar roots have the same collapse value, every ambient set has a
graph presentation, and graph membership agrees with ambient membership.
A decoding aggregate reads each label as the ordered pair of its grade
and the set of the decoded values of its member labels. The ordering of
grades gives uniqueness by a least-disagreement argument.

The formal source hypothesis is `DefinableOrdinalEnumeration`.
The standard set-theoretic result deriving this hypothesis from
`V = HOD` and the Marek–Mostowski inner-model theorem are used outside
the Lean development.

## Finite-tree relative consistency

`Mereology.KelleyMorse.finite_tree_relative_consistency` proves syntactic relative consistency of the paired theory with internal ED from Kelley–Morse with represented Global Choice. The construction uses finite ordered binary trees to make pairing total on atoms.

[SourceProof/README.md](SourceProof/README.md) gives the build and kernel verification commands. [FiniteTreeAudit.md](FiniteTreeAudit.md) records the five locks and seven semantic audits.
