# Operational naming for paired Mereotypeset Theory

The variant retains the paired base axioms and takes **ON** as its naming axiom. The Lean record for the variant is **Paired.OperationalTheory**. The original record **Paired.Theory** remains the reference for the ED comparison.

## The sentence

Write **Stage(t, Y)** for the condition that every atomic part of Y is in the least pair closure of the type atoms and label atoms below t. The original definitions of type, zero, immediate successor and strict type order are used. The following are fixed first-order operations on relations.

| Operation | Defining condition |
| --- | --- |
| Type fibre F(t, e, Y) | e and Y lie in stage t, and Y has type e. |
| Occupancy O(t, Y) | Some Y-member belongs to stage t. |
| Empty fibre | F(t, e, Y) and not O(t, Y). |
| Nonempty fibre | F(t, e, Y) and O(t, Y). |
| Stage mixedness Mix(t, C) | Two stage members of C lie in stage type fibres for distinct types. |
| Tag read R(t, e, z, Y) | Y lies in stage t, and there are C and A with F(t, e, C), Mix(t, C), F(t, z, A), Y different from A, and Y a member of C. |

For each labeled X there exist a cutoff type t, a type e below t, and a zero type z below t, with X in stage t, such that one of the following holds.

1. e equals z, and the zero fibre has exactly X as its output.
2. e immediately succeeds z, and the empty fibre at e has exactly X as its output.
3. e immediately succeeds z, and the nonempty fibre at e has exactly X as its output.
4. The tag read at (t, e, z) has exactly X as its output.

“Exactly X” abbreviates the universal biconditional between the indicated relation at Y and Y = X. Every quantifier in the sentence ranges over objects of the paired language. The construction of the particular model assigns private successor grades to profiles. The sentence needs only the resulting tag read and its unique output.

## Mereological versions of rudimentary operations

Represent unary relations by atomic supports and binary relations by pair-atom supports. The checked operations are union, intersection, difference, union of member supports, ordered product, edge-domain projection, edge converse, and relational composition. Each theorem gives a unique aggregate with the stated result support. An operation that can return an empty relation is represented by an aggregate when the result support is nonempty. Naming relations themselves can have empty fibres because they are first-order predicates.

The stage-closure theorem identifies the least aggregate containing the stage base and closed under pairing, with the aggregate whose atomic parts are precisely the stage atoms. This is a mereological counterpart of a rudimentary closure construction. The operations above act on atomic and pair-atom supports, and the finite-tree model implements stage closure on its supporting tokens.
In the finite-tree model, every positive cutoff has such an aggregate.

## Verification and comparison with ED

- **Paired.operationalNamingSentence_closed** proves that the quotation has no free variable.
- **Paired.realize_operationalNamingSentence** proves the quotation has exactly the semantics of ON.
- **KelleyMorse.finite_tree_operational** constructs a model of the paired base and ON from Kelley–Morse with represented Global Choice.
- **AmbientProfileTrees.operational_name_to_ED** converts any operational name in the finite-tree profile construction into an old ED witness, using the stage decoder and finite truth-table results available in that construction. The compiler is used in this comparison proof. ON itself has no syntax codes or truth-table clauses.

The equivalence of ON and ED over the paired base remains open in this development. The comparison proves the conversion on the finite-tree profile model. It does not prove that arbitrary paired models have the same decoding infrastructure, or that an arbitrary ED name can be replaced by one of the four fixed operations. A separation would require a countermodel or a proof of nonimplication.

## Reproduction

    lake build
    lake env lean --trust=0 OperationalVerification.lean

Use the repository's Lean 4.24.0 toolchain. The verification fixture checks the operational sentence and its finite-tree model and reports their transitive axiom dependencies.

## Rudimentary operations and the exact ON axiom presentation

The source here is Kelley–Morse with represented Global Choice. The ordinary
rudimentary functions are available in its set language. This comparison uses the usual set operations and the represented Global Choice
already assumed on the KM side.

At a fixed cutoff in the finite-tree construction, the base tokens lie in a
set. Their finite binary trees form a set by recursion on finite height,
replacement, and union. Every represented support confined to this tree set
has a unique set extension by class separation. Thus the stage objects can
be treated as a set of supports, and their type and membership relations are
set-sized relations on these supports. Take the stage set and those relations
as inputs. The four ON output relations over those inputs are rudimentary:

- The type fibre is a bounded selection by type and stage membership.
- Occupancy is the domain projection of the stage membership relation.
  Subtracting occupancy from the type fibre gives the empty fibre.
  Intersecting the two gives the nonempty fibre.
- Mixedness is the projection of two membership edges joined with their
  type fibres and filtered by inequality of the types.
- Tag read joins the mixed carrier at the specified type with a root object
  at the specified root type and a membership edge to a stage object.
  It filters out equality with the root and projects onto the stage object.

In each case the selected subset of the stage is given by a bounded
membership-language formula with the stage relations as set parameters.
Rudimentary functions are closed under bounded separation in this sense.
These computations use the already constructed stage relations. They make
no claim that a Jensen hierarchy generates all of the source model's sets.

`Mereology/RudimentaryGraphs.lean` checks transport of any total functional
set-operation formula to graph codes, with uniqueness up to graph
equivalence. Pairing and difference are instantiated and independently
proved total. `Mereology/OperationalRudimentary.lean` now gives all four set-bounded
selectors. Lean checks that each selector has a unique output set, that its
membership agrees with the corresponding original ON relation on a
set-coded stage, and that a unique ON name yields a singleton output.
The stage support, type table, and membership table are inputs to that
theorem. Their construction for the finite-tree model remains separate.

`Paired.OperationalAxiom` is the exact sentence-indexed presentation with
the original ON in place of ED. Its `base` constructor takes every paired
base axiom, including each universally closed schema instance. Its `naming`
constructor takes the original ON quotation. The closure and realization
theorems apply to this entire presentation.
`KelleyMorse.finite_tree_operational_relative_consistency` connects
nonderivability in the KM source calculus to nonderivability from
`Paired.OperationalAxiom` in the target calculus.

The reverse core restriction checks all core axioms, including the formula
schemes. In its graph quotient, each element has a least key among the
original ON names of its graph representatives. The key compares cutoff,
fibre type, root type, and operation in that order. The comparison has a paired first-order formula. It asks whether some
name of the left element precedes every name of the right element.
Existence of least keys makes that condition equivalent to comparing the
two least keys. Paired atomic comprehension represents the formula's
extension on graph codes for Kuratowski pairs. That extension is saturated
under graph equivalence, so it gives a class of the quotient.

Every represented nonempty class has a least element. Predecessor segments
are proved set-sized directly from cutoffs. If a quotient element precedes
another, its least name has cutoff at most that of the upper element.
Its graph code is the label of an object in the corresponding stage.
A bound on the grade of that label bounds the carrier of the underlying
pointed graph. Bounded graph-family collection then realizes the
predecessor class as a quotient set. This argument uses neither ranks
nor a constructible-coverage hypothesis.

Taking the ordinal order types of predecessor segments yields a
represented bijection between the ordinals and all quotient sets.
`CoreRestriction.represented_key_order` and
`CoreRestriction.quotient_globalChoice` check this construction.
`Paired.operational_equi_interpretability` verifies both interpretations,
including realization of the translations of every source axiom in
the paired primitive language. The full theorem and the forward
syntactic relative-consistency result are the targets of the full audit.
