# Reverse model with ordinal names

The Lean endpoint
`Mereology.KelleyMorse.reverse_model`
starts from a two-sorted model of Kelley–Morse with Global Choice.
It derives all the coding, ordinal recursion, and interpretation data
used below, including satisfaction for the original formulas in the
resulting mereological model.

## Ordinal coding

Let \(g:\mathrm{Ord}\to V\) be the represented Global Choice bijection.
Order pairs of ordinals by their maximum, then by their first and second
coordinates within each block. Every represented nonempty subclass of
pairs has a least element. Take the least occupied block, then minimize
the first coordinate in that block, and finally minimize the second.
The predecessors of a pair with maximum \(\mu\) are separated from
\(\mathcal P(\mathcal P(\mu+1))\), using Kuratowski pairs.

The represented graph of ordinal order types is built from the class
isomorphisms between these predecessor sets and ordinals. Two such
isomorphisms agree on the common part of their domains by least
disagreement. If a least pair lacked an order type, Class Replacement
would collect the order types of its predecessors. This is a transitive
set of ordinals, and the order-type graph on the predecessor set is an
isomorphism onto it. That gives the missing order type.

Write \(\pi(\alpha,\beta)\) for the resulting order type. The map
\(\alpha\mapsto\pi(\alpha,0)\) is strictly increasing, so
\(\alpha\leq\pi(\alpha,0)\) by a least-counterexample argument. Since
\((\alpha,0)\) precedes \((\alpha,\beta)\) whenever \(\beta>0\), one has
\(\alpha\leq\pi(\alpha,\beta)\). The range of \(\pi\) is downward closed
and cofinal in the ordinals, so \(\pi\) is a bijection.

A raw pair \(q=(\alpha,p)\) has set code and reserved successor
\[
  e(q)=g\bigl(\pi(\alpha,g^{-1}(p))\bigr),\qquad
  \tau(q)=\pi(\alpha,g^{-1}(p))+1.
\]
The raw codes range bijectively over the ambient sets. The private
successors are distinct and satisfy \(\alpha<\tau(q)\). Both graphs
are represented. The same coding also separates marker tokens
\(e(0,\alpha)\) from label tokens \(e(1,e(q))\).

## Profiles and aggregates

Construct sets \(L_\alpha\) of label codes by ordinal recursion. The grade
and payload of a code \(\langle\alpha,p\rangle\) are \(\alpha\) and \(p\).
Put \(a_0=\langle0,\varnothing\rangle\).

- At \(0\), use just \(a_0\).
- At \(\beta+1\), include \(\langle\beta+1,p\rangle\) for every
  \(p\subseteq L_\beta\). If \(\beta+1=\tau(q)\) for an earlier label
  \(q\) of grade at least \(2\), also include
  \(\langle\beta+1,\{a_0,q\}\rangle\).
- At a nonzero limit \(\lambda\), include the empty payload and every
  subset of \(\bigcup_{\beta<\lambda}L_\beta\) whose grades are strictly
  cofinal in \(\lambda\). Every \(\gamma<\lambda\) then has a selected
  grade strictly between \(\gamma\) and \(\lambda\).

At each step the candidate profiles are drawn from a set-sized
power set. A history through grade \(i\) is an ambient set containing
one pair \(\langle k,L_k\rangle\) for each \(k\le i\), where \(L_k\)
is the prescribed output from the part of the history below \(k\).
Two histories agree on their overlap because a first disagreement
would have the same input data in both histories. If a least missing
history were at grade \(i\), Class Replacement on \(i\) would collect the
unique histories at smaller grades. Their union would be compatible.
Appending the output at \(i\) would give the missing history.
Uniqueness then gives the class of label codes.

Take disjoint tokens \(m_\alpha\) for ordinals and \(\ell_q\) for label
codes. Objects are nonempty represented classes of tokens and parthood
is inclusion. The singleton \(\{\ell_q\}\) labels the represented class
\(A_q=\{m_\alpha\}\cup\{\ell_b:b\in p\}\), for
\(q=\langle\alpha,p\rangle\). Then \(A_b\in A_q\) exactly when \(b\in p\).

## Verification of the core axioms

Singletons are exactly the atoms. A singleton from a difference supplies
strong supplementation, and distinct marker singletons rule out a
bottom object. The associated grade and payload recover the label of each
labeled object. The only empty atoms are the marker singletons, and each
labeled object contains exactly one of them. The empty payload at every
grade gives Restriction.

Each original formula translates into a two-sorted formula quantifying
over represented classes. The selected tokens of an Atomic
Comprehension instance form a represented class by impredicative
comprehension. A Successor Comprehension selection is contained in a
single \(L_\beta\). Class separation gives its payload, which appears at
\(\beta+1\). A Limit Comprehension selection is a subset of the bounded
union of prior ranks and satisfies the cofinality requirement of the
limit stage. The axiom's hypotheses at a successor would require a
selected grade strictly above its predecessor and strictly below the
successor, which is impossible.

Every raw membership step increases grade. At a successor there is a raw
step from its predecessor by taking the singleton payload of the
predecessor's empty profile. At a nonzero limit the payload of empty
profiles from all earlier grades gives a step from each earlier grade.
If a downward-closed aggregate of markers contains \(m_\beta\),
consider its least included marker at or above any \(\alpha<\beta\).
A raw step from below that least marker and at or above \(\alpha\)
would contradict leastness. Hence the least included marker there is
\(m_\alpha\) itself. The aggregate of markers of grade at most \(\beta\) is
itself downward-closed and excludes all greater grades. Thus strict
reachability agrees with the ordinal order. Every nonempty aggregate of
markers has a unique least one, and \(m_\omega\) supplies Infinity.

For Size, the payload labels of an input object \(A_q\) form a set.
Impredicative comprehension gives the class of pairs of input label
codes and output ordinals. Class replacement gives a set of ordinal
values. The successor of its supremum is a strict bound.

## Names

The grade \(0\) object is the unique labeled object at the least marker.
At grade \(1\) the two labeled objects are distinguished by whether the
grade \(0\) object is a member.

For any constructed code \(q\) of grade at least \(2\), the successor
grade \(\tau(q)\) contains exactly one labeled object with members of
different grades. Its members are \(A_{a_0}\) and \(A_q\). In the
original language having different grades means having distinct
associated empty atoms. Therefore the same formula names each \(A_q\)
from its single empty marker \(m_{\tau(q)}\). It selects the member
other than \(A_{a_0}\) of the unique mixed-grade object at that marker.

These definitions supply the final axiom under the external-syntax
satisfaction convention in `Names.lean`. The reverse model has uniform
naming formulas because its private stages were constructed for that
purpose. The axiom itself allows the defining formula to vary with the
set. A least-formula-code selection in an arbitrary model would require
a represented relation of definitions across formula codes.

## Equiconsistency

The graph interpretation gives ZF-based Kelley–Morse from the
mereological core. Marek and Mostowski’s theorem, in the form stated by
Williams, gives a realization of any inner set universe of a Kelley–Morse
model with Class Collection, and with Global Choice when that inner
universe has a global well-order in the original class part. Apply it
to the constructible universe, whose canonical global well-order is
first-order definable there. Thus a mereological model gives a
Kelley–Morse model with Global Choice through this extra inner-model
step. Conversely, the construction above gives a full mereological model
from any Kelley–Morse model with Global Choice. [Williams, *Minimum
models of second-order set theories*, Definition 7 and
Theorem 18](https://juliakw.net/research/pubs/least-models/kwilliams-least-models.pdf).

Lean verifies the graph interpretation and the entire reverse
construction. The equiconsistency argument uses the published
Marek–Mostowski theorem for the inner-model step.
