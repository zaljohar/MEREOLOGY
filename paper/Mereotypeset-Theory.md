# Mereotypeset Theory

Total atom pairing, bounded-stage definability, and relative consistency

An aggregate is an object of the theory. An atom can label an aggregate, and a labeled aggregate is a set. A set contains an object as a member when the object's label is a part of the set. The pairing axiom gives an ordered pair for every two atoms, including atoms that are themselves pairs.

Following the format of the supplied summary [3], the exposition gives the language, definitions, axioms, and results before the proofs.

The finite-tree construction validates the full first-order axiom presentation, including internal Empty-Label Definability (ED), over Kelley--Morse class theory with a represented ordinal enumeration of the sets. The syntactic consistency implication in this direction is kernel verified in Lean. The reverse comparison uses a definable restriction to the mereological core and a quotient of pointed graphs. A published inner-model theorem then gives a model with Global Choice.

## Language and definitions

**Language.** Write $\boxed{\mathsf{MT}_{\mathrm{pair}}}$ for the paired theory. It uses classical first-order logic with equality on one nonempty carrier. The nonlogical primitives are binary parthood $x\sqsubseteq y$, binary labeling $L(a,X)$, and the ternary ordered-pair graph $P(a,b,c)$. Upper-case variables range over the same carrier. Membership and type are defined.

**Conventions.** Open axiom instances are universally closed. Every scheme uses formulas of the full paired language with arbitrary finite tuples of object parameters and fresh witnesses. The assertion $\operatorname{Con}(T)$ means external syntactic consistency. A represented class is an element of the ambient class sort. Finiteness of tree codes is internal to the ambient set sort.

**Atoms, sets, and types.** Write $\mathsf{AP}(a,X)$ for $\mathsf{Atom}(a)\land a\sqsubseteq X$. Define

$$\begin{aligned}
\mathsf{Atom}(a)&\iff \forall x\,(x\sqsubseteq a\to x=a),&
\mathsf{Set}(X)&\iff\exists a\,L(a,X),\\
\mathsf{Empty}(a)&\iff \mathsf{Atom}(a)\land\neg\exists X\,L(a,X),\\
X\in Y&\iff\exists a\,(L(a,X)\land a\sqsubseteq Y),\\
\mathsf{HasType}(X,e)&\iff \mathsf{Set}(X)\land\mathsf{Empty}(e)\land e\sqsubseteq X,\\
\mathsf{InSet}(a)&\iff\exists X\,(\mathsf{Set}(X)\land a\sqsubseteq X),&
\mathsf{Type}(e)&\iff \mathsf{Empty}(e)\land\mathsf{InSet}(e).
\end{aligned}$$ An empty atom labels no aggregate. A set with no members still has a label and a type atom. A set's type is its unique empty atomic part.

**Descent and the type order.**

$$\begin{aligned}
\mathsf{Step}(a,b)&\iff \exists X,Y\,(\mathsf{HasType}(X,a)\land\mathsf{HasType}(Y,b)\land X\in Y),\\
\mathsf{Down}(Z)&\iff
  \forall a\,(\mathsf{AP}(a,Z)\to\mathsf{Empty}(a))\ \land\\[-3pt]
 &\hspace{16mm}\forall a,b\,((\mathsf{AP}(a,Z)\land\mathsf{Step}(b,a))\to\mathsf{AP}(b,Z)),\\
a\prec b&\iff \mathsf{Empty}(a)\land\mathsf{Empty}(b)\land a\ne b\land
       \forall Z\,((\mathsf{Down}(Z)\land\mathsf{AP}(b,Z))\to\mathsf{AP}(a,Z)),\\
\mathsf{Lim}(e)&\iff \mathsf{Empty}(e)\land (\exists d\ d\prec e)\land
       \forall d\,(d\prec e\to\exists b\,(d\prec b\land b\prec e)).
\end{aligned}$$ The order test uses represented downward-closed aggregates and is first-order.

## Axioms in detail

$$\boxed{\begin{gathered}
\mathsf{MT}_{\mathrm{pair}}=\mathsf{Refl}+\mathsf{Anti}+\mathsf{Trans}+\mathsf{SS}+\mathsf{At}
+\mathsf{LI}+\mathsf{LA}+\mathsf{UE}\\
{}+\mathsf{RI}+\mathsf{RF}+\mathsf{Inf}+\mathsf{RR}
+\mathsf{PT}+\mathsf{PF}+\mathsf{PI}+\mathsf{PA}+\mathsf{PE}\\
{}+\mathsf{AC}+\mathsf{SC}+\mathsf{LC}+\mathsf{Size}+\mathsf{ED}.
\end{gathered}}$$ These abbreviations identify the sentences and schemes of `Paired.Axiom`. In each scheme, the parameters $\bar p$ are universally quantified.

### Parthood and atomic structure {#parthood-and-atomic-structure .unnumbered}

**Reflexivity ($\mathsf{Refl}$).** Every aggregate is part of itself.

$$\forall X\;(X\sqsubseteq X).$$

**Antisymmetry ($\mathsf{Anti}$).** Mutual parthood implies equality.

$$\forall X,Y\;((X\sqsubseteq Y\land Y\sqsubseteq X)\to X=Y).$$

**Transitivity ($\mathsf{Trans}$).** A part of a part of an aggregate is part of that aggregate.

$$\forall X,Y,Z\;((X\sqsubseteq Y\land Y\sqsubseteq Z)\to X\sqsubseteq Z).$$

**Strong Supplementation ($\mathsf{SS}$).** If $X$ is not part of $Y$, some part of $X$ shares no part with $Y$.

$$\forall X,Y\;\bigl(X\not\sqsubseteq Y\to
\exists Z\,(Z\sqsubseteq X\land\neg\exists W\,(W\sqsubseteq Z\land W\sqsubseteq Y))\bigr).$$

**Atomicity ($\mathsf{At}$).** Every aggregate has an atomic part.

$$\forall X\;\exists a\;\mathsf{AP}(a,X).$$

### Labels and set types {#labels-and-set-types .unnumbered}

**Label Identity ($\mathsf{LI}$).** Two labels are equal exactly when the objects they label are equal.

$$\forall a,b,X,Y\;((L(a,X)\land L(b,Y))\to(a=b\leftrightarrow X=Y)).$$

**Label Atomicity ($\mathsf{LA}$).** Every label is an atom.

$$\forall a,X\;(L(a,X)\to\mathsf{Atom}(a)).$$

**Unique Empty Part ($\mathsf{UE}$).** Every labeled aggregate has exactly one empty atomic part.

$$\forall a,X\;\bigl(L(a,X)\to \exists!e\,(\mathsf{Empty}(e)\land e\sqsubseteq X)\bigr).$$

### Descent and restriction {#descent-and-restriction .unnumbered}

**Raw Irreflexivity ($\mathsf{RI}$).** Raw descent has no loop of length one.

$$\forall a\;\neg\mathsf{Step}(a,a).$$

**Restricted Foundation ($\mathsf{RF}$).** An aggregate made up of types has a unique least atomic part.

$$\begin{aligned}
\forall Z\;\bigl(&[\forall a\,(\mathsf{AP}(a,Z)\to\mathsf{Type}(a))]\to\\[-2pt]
 &\exists!r\,[\mathsf{AP}(r,Z)\land\forall a\,((\mathsf{AP}(a,Z)\land a\ne r)\to r\prec a)]\bigr).
\end{aligned}$$

**Infinity ($\mathsf{Inf}$).** There is an empty atom with a nonempty strict initial segment and no immediate predecessor.

$$\exists e\;\mathsf{Lim}(e).$$

**Revised Restriction ($\mathsf{RR}$).** Each empty atom occurs in a set or is the value of an ordered pair.

$$\forall c\;\bigl(\mathsf{Empty}(c)\to(\mathsf{InSet}(c)\lor \exists a,b\,P(a,b,c))\bigr).$$

### Ordered pairing {#ordered-pairing .unnumbered}

**Pairing Totality ($\mathsf{PT}$).** Any two atoms have a pair, including when either input is already a pair.

$$\forall a,b\;((\mathsf{Atom}(a)\land\mathsf{Atom}(b))\to\exists c\,P(a,b,c)).$$

**Pair Functionality ($\mathsf{PF}$).** Fixed inputs have at most one output.

$$\forall a,b,c,d\;((P(a,b,c)\land P(a,b,d))\to c=d).$$

**Ordered-Pair Identity ($\mathsf{PI}$).** Two pair values are equal exactly when their ordered inputs agree.

$$\begin{aligned}
\forall a,b,a',b',c,c'\;\bigl(&[P(a,b,c)\land P(a',b',c')]\to\\
 & [c=c'\leftrightarrow(a=a'\land b=b')]\bigr).
\end{aligned}$$

**Pair Atomicity ($\mathsf{PA}$).** Both inputs and the value of a pair are atoms.

$$\forall a,b,c\;(P(a,b,c)\to(\mathsf{Atom}(a)\land\mathsf{Atom}(b)\land\mathsf{Atom}(c))).$$

**Pair Exclusion ($\mathsf{PE}$).** No pair value is part of a set.

$$\forall a,b,c\;(P(a,b,c)\to\neg\mathsf{InSet}(c)).$$

### Comprehension and Size {#comprehension-and-size .unnumbered}

Write $\operatorname{Ext}_{\varphi}(Y,\bar p)
\iff\forall x\,(x\in Y\leftrightarrow\varphi(x,\bar p))$.

**Atomic Comprehension ($\mathsf{AC}$).** A formula with an atomic realization has a fusion of exactly the atoms satisfying it.

$$\begin{aligned}
\forall\bar p\;\bigl(&[\exists a\,(\mathsf{Atom}(a)\land\varphi(a,\bar p))]\to\\
 &\exists Z\,\forall a\,(\mathsf{AP}(a,Z)\leftrightarrow(\mathsf{Atom}(a)\land\varphi(a,\bar p)))\bigr).
\end{aligned}$$

**Successor Comprehension ($\mathsf{SC}$).** A selection of sets of a common type has a set representative. The selection may be empty.

$$\begin{aligned}
\forall\bar p\;\bigl(&[\exists e\,(\mathsf{Empty}(e)\land
      \forall x\,(\varphi(x,\bar p)\to\mathsf{HasType}(x,e)))]\\
 &\to\exists Y\,(\mathsf{Set}(Y)\land\operatorname{Ext}_{\varphi}(Y,\bar p))\bigr).
\end{aligned}$$

**Limit Comprehension ($\mathsf{LC}$).** A nonempty selection with types strictly cofinal below an empty atom $e$ has a representative of type $e$.

$$\begin{aligned}
\forall\bar p,e\;\bigl[&
  \mathsf{Empty}(e)\land (\exists x\,\varphi(x,\bar p))\\
 &{}\land\forall x\,\bigl(\varphi(x,\bar p)\to
                \exists b\,(\mathsf{HasType}(x,b)\land b\prec e)\bigr)\\
 &{}\land\forall a\,\bigl(a\prec e\to\exists x,b\,
       (\varphi(x,\bar p)\land\mathsf{HasType}(x,b)\land a\prec b\land b\prec e)\bigr)\\
 &\to\exists Y\,(\mathsf{HasType}(Y,e)\land\operatorname{Ext}_{\varphi}(Y,\bar p))\bigr].
\end{aligned}$$

**Size ($\mathsf{Size}$).** For a definable function on the members of a set whose values are types, there is a strict type bound.

$$\begin{aligned}
\forall\bar p,X\;\bigl[&
 \mathsf{Set}(X)\land\forall x\,(x\in X\to\exists!e\,(\mathsf{Type}(e)\land\theta(x,e,\bar p)))\\
 &\to\exists b\,\bigl(\mathsf{Type}(b)\land\forall x,e\,(
   (x\in X\land\mathsf{Type}(e)\land\theta(x,e,\bar p))\to e\prec b)\bigr)\bigr].
\end{aligned}$$

## Empty-Label Definability

**Empty-Label Definability ($\mathsf{ED}$).** Each set is uniquely defined in some stage by a coded formula with type parameters below the stage cutoff. The candidate occupies slot zero of the root assignment.

$$\begin{aligned}
\forall X\,\bigl[\mathsf{Set}(X)\to
\exists t,z,w,\bar d,I,B,k,s,F,r,Q,m\;\bigl(&\mathsf{Type}(t)\land\mathsf{Stage}_t(X)\land C_t(I,B)\\
 &{}\land Z_0(z)\land W_0(w)\land G(z,\bar d)\\
 &{}\land U(k,s)\land N(k,m)\land H(F,r,m)\\
 &{}\land J(F,r,m,Q)\\
 &{}\land\forall Y,u\,(\mathsf{Decode}_t(I,B,u,Y)\to\\
 &\quad ((\exists v\,(P(u,s,v)\land\mathsf{Edge}(Q,r,v)))\leftrightarrow Y=X))\bigr)\bigr].
\end{aligned}$$ The tuple $\bar d=(d_0,\ldots,d_6)$ abbreviates seven object variables. The definitions below expand the displayed sentence. In the coding predicates $U,H,J$ and their auxiliaries, the fixed witnesses $t,z,w,I,B,\bar d$ are suppressed as arguments.

### Stage and decoder {#stage-and-decoder .unnumbered}

A closed aggregate contains the base atoms and closes its atomic parts under pairing.

$$\begin{aligned}
\operatorname{Base}_t(a)
 &\iff (\mathsf{Type}(a)\land a\prec t)\lor
   \exists X,e\,(L(a,X)\land\mathsf{HasType}(X,e)\land e\prec t),\\
\operatorname{Closed}_t(Z)
 &\iff \forall a\,(\operatorname{Base}_t(a)\to\mathsf{AP}(a,Z))\\
 &\quad{}\land\forall a,b,c\,((\mathsf{AP}(a,Z)\land\mathsf{AP}(b,Z)\land P(a,b,c))\to\mathsf{AP}(c,Z)),\\
\mathsf{Stage}_t(Y)&\iff\forall a\,\bigl(\mathsf{AP}(a,Y)\to
        (\mathsf{Atom}(a)\land\forall Z\,(\operatorname{Closed}_t(Z)\to\mathsf{AP}(a,Z)))\bigr).
\end{aligned}$$ The edge relation reads a pair atom as a directed edge. The decoder gives a bijective correspondence between the codes in $I$ and stage aggregates.

$$\begin{aligned}
\mathsf{Edge}(R,a,b)&\iff\exists p\,(P(a,b,p)\land\mathsf{AP}(p,R)),\\
\mathsf{Decode}_t(I,B,u,Y)&\iff\mathsf{AP}(u,I)\land\mathsf{Stage}_t(Y)
       \land\forall a\,(\mathsf{AP}(a,Y)\leftrightarrow\mathsf{Edge}(B,u,a)),\\
C_t(I,B)&\iff\forall Y\,(\mathsf{Stage}_t(Y)\to\exists!u\,\mathsf{Decode}_t(I,B,u,Y))\\
 &\quad{}\land\forall u\,(\mathsf{AP}(u,I)\to\exists!Y\,\mathsf{Decode}_t(I,B,u,Y)).
\end{aligned}$$

### Indices, tails, and assignments {#indices-tails-and-assignments .unnumbered}

Use the least type $z$, the least limit type $w$, and immediate succession $N$ in the type order. The indices are the types below $w$.

$$\begin{aligned}
Z_0(z)&\iff \mathsf{Type}(z)\land\forall i\,(\mathsf{Type}(i)\to(i=z\lor z\prec i)),\\
W_0(w)&\iff \mathsf{Type}(w)\land\mathsf{Lim}(w)\land
    \forall i\,((\mathsf{Type}(i)\land\mathsf{Lim}(i))\to(i=w\lor w\prec i)),\\
N(i,j)&\iff\mathsf{Type}(i)\land\mathsf{Type}(j)\land i\prec j
                 \land\neg\exists h\,(\mathsf{Type}(h)\land i\prec h\land h\prec j),\\
K(i)&\iff\mathsf{Type}(i)\land i\prec w,\qquad
G(z,\bar d)\iff d_0=z\land\bigwedge_{\ell=0}^{5}N(d_\ell,d_{\ell+1}).
\end{aligned}$$ For a tuple $s$ of length $k$, $R$ records the successive tails. A tail at slot $i\prec k$ pairs its entry with the next tail. An assignment requires an entry from $I$ at each slot.

$$\begin{aligned}
T(k,s,R)&\iff K(k)\land\mathsf{Edge}(R,z,s)\land\mathsf{Edge}(R,k,z)\\
 &\quad{}\land\forall i\,((K(i)\land(i=k\lor i\prec k))\to\exists!u\,\mathsf{Edge}(R,i,u))\\
 &\quad{}\land\forall i,j,u,v\,\bigl[(K(i)\land i\prec k\land N(i,j)
           \land\mathsf{Edge}(R,i,u)\land\mathsf{Edge}(R,j,v))\to\exists a\,P(a,v,u)\bigr],\\
E_R(i,j,a)&\iff\exists u,v\,(\mathsf{Edge}(R,i,u)\land\mathsf{Edge}(R,j,v)\land P(a,v,u)),\\
A(k,s,R)&\iff T(k,s,R)\land
   \forall i,j\,((K(i)\land i\prec k\land N(i,j))\to
                \exists a\,(E_R(i,j,a)\land\mathsf{AP}(a,I))),\\
V_R(i,Y)&\iff\exists j,a\,(K(i)\land N(i,j)\land E_R(i,j,a)\land\mathsf{Decode}_t(I,B,a,Y)),\\
U(k,s)&\iff\exists R\,\bigl[A(k,s,R)\land
   \forall i\,((K(i)\land i\prec k)\to
      \exists e\,(V_R(i,e)\land\mathsf{Type}(e)\land e\prec t))\bigr].
\end{aligned}$$ Agreement except at slot $v$ compares entries across tails.

$$D_m(v,R,R')\iff\forall i,j,a\,[(K(i)\land i\prec m\land N(i,j)\land i\ne v)
                                  \to(E_R(i,j,a)\leftrightarrow E_{R'}(i,j,a))].$$

### Formula code and truth table {#formula-code-and-truth-table .unnumbered}

For an external list $\bar a$ of fixed length let $F_z(\bar a,q)$ abbreviate the nested-pair formula. Its expansion is $F_z((),q)\iff q=z$ and $F_z((a,\bar b),q)\iff\exists v\,(P(a,v,q)\land F_z(\bar b,v))$.

Each row $\ell$ in the table has a tag $d_\ell$, arguments $\bar a$, variable slots $S_\ell$, and subformula references $B_\ell$. Write $C_\ell(m,i,q,\bar a)$ for the code test at line $i$.

$$C_\ell(m,i,q,\bar a)\iff
 F_z((d_\ell,\bar a),q)\land
 \bigwedge_{a\in S_\ell}(K(a)\land a\prec m)\land
 \bigwedge_{j\in B_\ell}(K(j)\land j\prec i).$$ These conjunctions use the listed positions in the row, with the empty conjunction interpreted as true. Let $L_r(i)\iff K(i)\land(i=r\lor i\prec r)$. The program has a unique code on each line through $r$.

$$\begin{aligned}
H(F,r,m)\iff K(r)\land K(m)\land\forall i\bigl[L_r(i)\to
  \bigl(&(\exists!q\,\mathsf{Edge}(F,i,q))\land\\
       &\forall q\,(\mathsf{Edge}(F,i,q)\to
                   \bigvee_{\ell=0}^{6}\exists\bar a\,C_\ell(m,i,q,\bar a))\bigr)\bigr].
\end{aligned}$$

Use $Q(j,s)$ as shorthand for $\mathsf{Edge}(Q,j,s)$. For $B(X,Y)$ one of equality, parthood, or labeling, let

$$B_R(a,b)\iff\exists X,Y\,(V_R(a,X)\land V_R(b,Y)\land B(X,Y)).$$ Likewise $P_R(a,b,c)\iff\exists X,Y,Z\,(V_R(a,X)\land V_R(b,Y)\land V_R(c,Z)\land P(X,Y,Z))$.

::: center
   Tag  Instruction   Arguments   Slots     Lines   Evaluation $e_\ell(s,R,\bar a)$
  ----- ------------- ----------- --------- ------- -------------------------------------------------------------
    0   Equality      $a,b$       $a,b$     --      $=_R(a,b)$
    1   Parthood      $a,b$       $a,b$     --      $\sqsubseteq_R(a,b)$
    2   Labeling      $a,b$       $a,b$     --      $L_R(a,b)$
    3   Pairing       $a,b,c$     $a,b,c$   --      $P_R(a,b,c)$
    4   Negation      $j$         --        $j$     $\neg Q(j,s)$
    5   Conjunction   $j,h$       --        $j,h$   $Q(j,s)\land Q(h,s)$
    6   Existential   $v,j$       $v$       $j$     $\exists s',R'\,(A(m,s',R')\land D_m(v,R,R')\land Q(j,s'))$
:::

A truth aggregate contains $z$ and agrees with the evaluation clause at each line on every valid assignment.

$$\begin{aligned}
J(F,r,m,Q)\iff\mathsf{AP}(z,Q)\land\bigwedge_{\ell=0}^{6}\forall i,q,s,R,\bar a\;\bigl[
 &L_r(i)\land\mathsf{Edge}(F,i,q)\land C_\ell(m,i,q,\bar a)\land A(m,s,R)\\
 &\to(Q(i,s)\leftrightarrow e_\ell(s,R,\bar a))\bigr].
\end{aligned}$$

## Results

1.  Every label atom occurs in a set. Pair values are empty atoms outside all sets. The empty atoms occurring in sets are the type atoms.

2.  Kelley--Morse with a represented ordinal enumeration interprets the finite-tree construction using the enumeration as an admissible parameter. The checked syntactic implication is $\operatorname{Con}(\mathsf{KM}_{\mathrm{GC}})\Rightarrow\operatorname{Con}(\mathsf{MT}_{\mathrm{pair}})$.

3.  A definable restriction of $\mathsf{MT}_{\mathrm{pair}}$ interprets the original two-relation core. Its graph quotient interprets $\mathsf{KM}$. A published inner-model theorem yields the reverse consistency implication. The scope of the interpretation comparison is given in Section [6](#sec:compare){reference-type="ref" reference="sec:compare"}.

## Proof of relative consistency

Write $\mathsf{KM}$ for the two-sorted theory with ZF in the set sort, class extensionality, impredicative class comprehension, and class replacement for represented functions on a set. In $\mathsf{KM}_{\mathrm{GC}}$ add a represented class bijection $g:\operatorname{Ord}\to V$. This is the form of Global Choice in the Lean source. Write $G(\alpha,x)$ for the incidence of the ordered pair $\langle\alpha,x\rangle$ in the represented class $G$. The source extension is

$$\boxed{\mathsf{KM}_{\mathrm{GC}}=\mathsf{KM}+\mathsf{GC}}
\qquad
(\mathsf{GC})\quad
\exists G\,\bigl[(\forall\alpha\in\operatorname{Ord}\;\exists!x\;G(\alpha,x))
 \land(\forall x\;\exists!\alpha\in\operatorname{Ord}\;G(\alpha,x))\bigr].$$

::: theorem
**Theorem 1** (Finite-tree construction). *Every model of $\mathsf{KM}_{\mathrm{GC}}$ gives a model of $\mathsf{MT}_{\mathrm{pair}}$, including ED. In the metatheory,

$$\forall N\,\bigl(N\models\mathsf{KM}_{\mathrm{GC}}\to
              \exists M\,(M\models\mathsf{MT}_{\mathrm{pair}})\bigr).$$*
:::

::: proof
*Proof.* Work inside a source model in its two-sorted language. All class constructions below use represented classes, and all bounded collections described as sets are sets of this model.

**Profiles.** A potential profile $q=(\alpha,p)$ consists of a grade $\alpha$ and a set code $p$ for the payload of member profiles. Let $q_0=(0,\varnothing)$. The represented profile hierarchy admits precisely the following cases.

1.  At grade zero, admit $q_0$.

2.  At grade $\beta+1$, admit all payloads consisting of admitted profiles of grade $\beta$.

3.  For each admitted $q$ of grade greater than one, admit the payload $\{q_0,q\}$ at a private successor grade $\tau(q)$ strictly above its grade. The map $\tau$ is injective on potential profiles.

4.  At a nonzero limit $\lambda$, admit the empty payload and every payload of earlier admitted profiles whose grades are strictly cofinal in $\lambda$. Strict cofinality means that above each $\gamma<\lambda$ some payload grade lies strictly between $\gamma$ and $\lambda$.

The coding uses $g$ to index payload sets and a maximum-first ordering of pairs of ordinals to index potential profiles. Spacing these indices and taking successors gives the private grades. At each successor ordinary payloads are bounded by the powerset of the preceding level, and a private grade adds at most one more profile. At a limit the union of previous levels, as given by a set-coded history, bounds the payloads by its powerset. The represented-history construction gives a unique history through each ordinal. Restricting a history to a smaller ordinal preserves its recursion rule, so uniqueness makes the histories agree on overlaps. Impredicative comprehension applied to the history predicate gives the represented class of admitted profiles. Thus each exact level and each bounded union of levels is a set in the source model. This is the coded recursion of `OrdinalStages`, `RepresentedHistories`, and `ReverseGlobalChoice` [1].

**Trees and aggregates.** Take separate tagged leaf codes $m_\alpha$ for the ordinal markers and $\ell_q$ for admitted profiles, and a disjoint, injective ordered branch constructor $\operatorname{node}(s,t)$. A tree code has a source-finite construction list, each branch using two earlier entries. This defines a represented class $T$ using the admission predicate. Concatenate the lists for $s,t$ and append their branch to obtain closure under $\operatorname{node}$. By the last line of a construction list, every tree is a permitted leaf or a branch of two trees.

Take the carrier to be the nonempty represented subclasses of $T$, with inclusion as parthood. Its atoms are exactly the singleton classes. The set aggregate and its label are

$$X_q=\{m_\alpha\}\cup\{\ell_b:b\in p\},
\qquad L(\{\ell_q\},X_q)\qquad(q=(\alpha,p)).$$ These supports are represented. The marker determines $\alpha$ and the label leaves determine $p$, so the labeling correspondence is injective in both directions. Set membership reads precisely $X_b\in X_q\iff b\in p$. Put

$$P(\{s\},\{t\},\{\operatorname{node}(s,t)\}).$$ These inputs may already be branches. Disjoint coding gives totality on atoms, functionality, ordered identity, and atomicity. No branch belongs to a set support or labels a set. Every marker occurs in a set because the empty payload is admitted at every grade. Each $X_q$ has exactly one empty atom, namely $\{m_\alpha\}$. This proves revised restriction and the label axioms. A tree in the difference of two supports supplies a supplement by its singleton class, and nonemptiness supplies atomicity.

**Descent.** Raw descent between markers strictly decreases the grade when followed from container to member, since every admitted payload uses earlier profiles. Its endpoints are markers. The tree order lemma identifies the strict order on marker atoms.

$$\{m_\alpha\}\prec\{m_\beta\}\quad\Longleftrightarrow\quad\alpha<\beta.$$ For the forward implication use the represented initial marker segment through $\beta$, which is downward closed by the grade decrease. For the converse, a downward-closed aggregate containing $m_\beta$ contains every earlier marker. This can be shown by internal ordinal induction using the admitted payloads of empty profiles. At a successor $\gamma+1$ the singleton payload at grade $\gamma$ forces $m_\gamma$. At a nonzero limit $\lambda$ the payload of all earlier empty profiles is a set and is strictly cofinal, giving a descent step to every earlier marker. The branch singleton and the class of all markers rule out strict comparisons involving branches. A nonempty represented class of markers has a least grade, obtained by separating an initial ordinal segment through a chosen member and taking its least member. This proves restricted Foundation. The least nonzero limit ordinal witnesses Infinity. These transfer and order lemmas occur in `AmbientTreeBase` and `AmbientTreeIndices` [1].

**Schemes.** The domain, inclusion, label relation and branch graph have two-sorted definitions. For a paired formula $\varphi$, write $\varphi^\ast$ for the two-sorted translation. The truth-preservation claim with parameters is

$$M_T\models\varphi(\bar X)\quad\Longleftrightarrow\quad
N\models\varphi^\ast(\bar X),$$ where $M_T$ is the aggregate structure constructed in $N$. The translation restricts aggregate quantifiers to the domain and handles pairing by the branch graph.

-   For atomic comprehension take the class of tree codes whose singleton satisfies the translated predicate. The guard ensures that it is nonempty.

-   For successor comprehension separate the selected profiles from the exact set at the common grade. Admit the resulting payload at the next grade. An empty selection can use the empty payload at grade zero.

-   For limit comprehension separate the selected profiles from the bounded set of all earlier profiles. The strict cofinality guard makes the cutoff a nonzero limit and makes the payload admissible there.

-   For Size each set has an ambient set of member profiles. The translated relation gives a represented function on that set into the ordinals. Class Replacement collects the values in a set, which has a strict ordinal upper bound.

These arguments allow pairing inside all four schemes.

**Stage coding for ED.** Fix a nonzero cutoff $t$. The base leaves form an ambient set. Starting with that set, iterate adjunction of branches of pairs of available trees through the internal natural numbers. Set recursion and Replacement give a set of iterates, whose union $C_t$ is closed under branches. Every represented closed aggregate contains its base and each iterate by internal induction. Conversely the represented class of $C_t$ is itself closed. Hence $C_t$ is exactly the stage atom support. Each nonempty stage aggregate corresponds to a nonempty ambient subset of $C_t$, by class separation in one direction and class comprehension in the other.

Assign a nonempty subset $Y$ of $C_t$ the marker $m_{g^{-1}(Y)}$. Form $I$ from these markers and $B$ from the pairs between a code and the singleton atoms in its support. Both classes are represented and nonempty. Injectivity of the marker assignment and parthood by inclusion give both uniqueness directions of the decoder. Codes may lie above the stage. A labeled stage object has grade below $t$ by its marker part. Conversely every set of grade below $t$ occurs in the stage, since its member labels have lower grades. Its label is in the stage. Any part of a stage object remains in the stage, and any stage label labels an object in the stage. Consequently the tests for atom, emptiness, type, and membership on these objects have the meanings needed by the bounded formulas.

**Names and truth.** For a profile of grade greater than one, take $t$ above its private grade and its own grade. Its private grade contains a unique mixed-grade set with members $X_{q_0}$ and $X_q$. Ordinary successor payloads are homogeneous in grade, and the private-grade map is injective. The formula selecting the member other than the grade-zero set of that mixed set names $X_q$ in the stage, using the private grade and zero as type parameters. In grades zero and one, the grade-zero type alone singles out $X_{q_0}$, and the two grade-one possibilities are distinguished by the presence of a member, with the grade-one type as parameter. Choose $t$ above these grades for the initial cases.

Compile each of these fixed formulas into a finite list of the seven instructions with children before parents. The fixed standard index segments consist of the indicated successive indices, including in a nonstandard source model. For every assignment of the finite slots, pair injectivity and the finite tails construction give the right entries. At atomic instructions use the decoded stage values. Boolean clauses use the compiled predicates for earlier lines. At an existential, assignments may take any valid value at the bound slot while all other entries agree. By induction on the finite instruction list these two-sorted predicates express exactly the bounded formula's semantics. Class comprehension collects all true line/assignment pair atoms. Adjoin the zero marker to obtain a nonempty $Q$, without contributing any pair entry. At the root line, prepend the candidate code to the fixed parameter tuple. The naming formula then gives the naming biconditional. In particular, with the constructed decoder and truth aggregate, the final equivalence is

$$\mathsf{Decode}_t(I,B,u,Y)\ \Longrightarrow\
   \bigl[(\exists v\,(P(u,s,v)\land\mathsf{Edge}(Q,r,v)))\leftrightarrow Y=X\bigr].$$ This supplies all witnesses of ED in the same aggregate model as the base axioms. ◻
:::

::: theorem
**Theorem 2** (Syntactic implication). *$$\operatorname{Con}(\mathsf{KM}_{\mathrm{GC}})\ \Longrightarrow\ \operatorname{Con}(\mathsf{MT}_{\mathrm{pair}}).$$*
:::

::: proof
*Proof.* The proof factors through model existence and target soundness.

$$\operatorname{Con}(\mathsf{KM}_{\mathrm{GC}})\ \Longrightarrow\
\exists N\,(N\models\mathsf{KM}_{\mathrm{GC}})\ \Longrightarrow\
\exists M\,(M\models\mathsf{MT}_{\mathrm{pair}})\ \Longrightarrow\ \operatorname{Con}(\mathsf{MT}_{\mathrm{pair}}).$$ The source axiom set uses a guarded single-sort translation of the set and class sorts into classical LK with equality. The translation preserves formula truth and recovers the two-sorted axioms, including full class comprehension. From source nonderivability, Foundation's first-order completeness theorem supplies an LK model, which decodes to a $\mathsf{KM}_{\mathrm{GC}}$ model. Apply the finite-tree construction. The target axiom set consists of the closed first-order sentences in Section 2 and the internal ED sentence in Section 3. The checked axiom compilation validates those sentences, including capture-free schema instances. Soundness of paired natural deduction with equality then rules out a derivation of falsum from those axioms. ◻
:::

## The reverse interpretation and the scope of equivalence {#sec:compare}

::: lemma
**Lemma 3** (Definable core). *Every $\mathsf{MT}_{\mathrm{pair}}$-model interprets the two-relation theory $\mathsf{Core}$ on the domain

$$D_0=\{X:\forall a\,(\mathsf{AP}(a,X)\to \mathsf{InSet}(a))\},$$ with inherited parthood and labeling. For every model $M$,

$$M\models\mathsf{MT}_{\mathrm{pair}}\quad\Longrightarrow\quad
   (D_0^M,\sqsubseteq^M|_{D_0^M},L^M|_{D_0^M})\models\mathsf{Core}.$$*
:::

::: proof
*Proof.* First let $L(a,X)$. The unique empty part of $X$ gives its type. Apply successor comprehension to $x=X$ to get a set containing $X$ as a member. Label identity makes $a$ a part of that set. Thus every label belongs to a set, and pair exclusion implies that pair values label nothing. Revised restriction partitions the empty atoms into types and pair values.

Each set belongs to $D_0$ by definition. Each of its labels belongs to $D_0$ by the preceding argument. The domain is downward closed under parthood, so atoms and atomic parts are inherited there. Label witnesses of objects in the domain stay in the domain. It follows that sethood, the empty-atom test on the domain, membership in sets, and their type witnesses agree with the original relations. The empty atoms of $D_0$ are precisely the types. All endpoints and witnesses of raw descent are therefore available in the domain, and its raw descent agrees with the full relation on types.

For types $a,b$, strict descent computed in $D_0$ agrees with the full $\prec$. Each downward-closed aggregate of the restricted structure is downward closed in the full structure because its atomic parts and all raw predecessors remain in the domain. Conversely, for a full downward-closed $Z$ containing $b$, use atomic comprehension to take just its type atoms. This fusion is nonempty because it contains $b$, belongs to $D_0$, and is downward closed since every raw predecessor is a type. Applying the restricted test to the fusion gives the full test on $Z$. Also, a pair value as an aggregate is downward closed, since it is an empty atom with no raw predecessor. It cannot have a strict predecessor. The fusion of all types is downward closed and excludes pair values, so no pair value lies strictly below a type. Thus the Infinity witness and each strict comparison in its limit condition survive restriction.

Parthood, supplementation, and atomicity restrict by downward closure. Infinity gives two distinct atoms, ruling out a common bottom. Label axioms and raw irreflexivity transfer by the inherited tests. The core Foundation premise of all atomic parts being empty reduces on $D_0$ to the paired Foundation premise of all atomic parts being types. Core restriction holds because every empty atom of $D_0$ occurs in a set. For the core schemes, relativize each bound variable to $D_0$. For atomic comprehension also require $D_0$ of the selected atom, so its fusion lies in the domain. Successor and limit comprehension produce labeled outputs, which already belong to $D_0$; type order and memberships are preserved. In Size the tests for empty outputs in $D_0$ are exactly the type tests in the full language, and the resulting type bound lies in $D_0$. These verifications give the core axioms. ◻
:::

::: lemma
**Lemma 4** (Graph interpretation). *For a model $D\models\mathsf{Core}$ and an empty marker $d$ of $D$, let $S_d$ be the domain of graph codes and $C_d$ the domain of represented saturated graph classes. The graph interpretation satisfies

$$\bigl(S_d/{\sim_d},C_d,\in_d,\mathrel{\eta_d}\bigr)\models\mathsf{KM},$$ where $\sim_d$ is root bisimilarity and $\eta_d$ is set-to-class incidence.*
:::

::: proof
*Proof using the graph quotient lemmas.* In the core choose an empty marker $d$ as the coding parameter. A set is represented by a name of a bounded pointed graph. The carrier is an aggregate of nodes, its edge relation is a represented relation on those nodes, and every nonempty represented subaggregate has a node with no outgoing edge to another node of that subaggregate. The interpretation uses this internal well-foundedness condition. Set equality is root bisimilarity, tested by an aggregate coding a relation matching outgoing edges in both directions. A graph code represents a member of another if its root is bisimilar to a child of the other's root. A class is an aggregate whose atomic parts are graph codes together with the marker $d$, saturated under root bisimilarity. Set-to-class incidence is atomic parthood of a representative code. The marker permits a class with no graph codes. Both memberships are invariant under changing set representatives.

The repository proves that these definitions validate the two-sorted Kelley--Morse axioms. In particular, the formula translation handles both sorts, and comprehension takes the fusion of codes satisfying the translated selector together with the marker. Power and collection use bounded graph presentations. Class replacement uses the boundedness result for selectors functional up to bisimilarity. See `InterpretedLanguage`, `InterpretedSchemas`, `GraphQuotient`, and `KelleyMorse` [1]. The preceding restriction composes with this translation. ◻
:::

::: theorem
**Theorem 5** (Reverse consistency implication). *Assuming the Marek--Mostowski inner-model theorem,

$$\operatorname{Con}(\mathsf{MT}_{\mathrm{pair}})\ \Longrightarrow\ \operatorname{Con}(\mathsf{KM}_{\mathrm{GC}}).$$*
:::

::: proof
*Proof.* Start with $\operatorname{Con}(\mathsf{MT}_{\mathrm{pair}})$ and use ordinary first-order completeness for the displayed target sentences to obtain a model. The core interpretation and graph quotient give a $\mathsf{KM}$ model. The source's constructible universe $L$ is an inner model with a represented canonical set-like global well-order. The Marek--Mostowski inner-model theorem, in the form stated by Williams [2, Theorem 18], gives a class realization over $L$ satisfying $\mathsf{KM}$ and Global Choice. In that realization the set-like well-order gives a represented enumeration of the sets by the ordinals, by assigning to each set the order type of its initial segment. Soundness then gives $\operatorname{Con}(\mathsf{KM}_{\mathrm{GC}})$. Together the two consistency implications yield

$$\operatorname{Con}(\mathsf{MT}_{\mathrm{pair}})\ \longleftrightarrow\ \operatorname{Con}(\mathsf{KM}_{\mathrm{GC}}).$$ This reverse argument uses the paper proof of the core restriction and the published inner-model theorem. ◻
:::

The audited Lean endpoint is the implication from $\mathsf{KM}_{\mathrm{GC}}$ to $\mathsf{MT}_{\mathrm{pair}}$.

**Interpretability.** Here an interpretation consists of fixed formulas specifying domains, equality and the relations, with a translation of quantifiers and a proof of every translated axiom. Admissible parameters are allowed when their existence and the translated axioms are provable under their defining condition. The paired source-model construction has such a translation over $\mathsf{KM}_{\mathrm{GC}}$, with the represented enumeration as a parameter. In the other direction the core restriction and graph quotient give an interpretation of $\mathsf{KM}$ in $\mathsf{MT}_{\mathrm{pair}}$. To conclude equi-interpretability with $\mathsf{KM}_{\mathrm{GC}}$ one needs a uniform definable reverse construction of a $\mathsf{KM}$ realization carrying a represented ordinal enumeration. The inner-model theorem used here supplies existence of the class realization. The argument above gives no defining formula for the selected class domain in the graph quotient. Thus the established comparison gives equiconsistency and the two stated interpretations, while leaving full mutual interpretability with $\mathsf{KM}_{\mathrm{GC}}$ open in this draft.

## Formal verification and sources

The exact syntactic endpoint is

::: center
`Mereology.KelleyMorse.finite_tree_relative_consistency`.
:::

The main project uses Lean 4.24.0. The separate `SourceProof` package uses Lean 4.36.0 and pins Foundation for LK completeness. The kernel check uses `–trust=0`.

Its axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The proof archive's audit records five locks and seven semantic audits, including S7 on the exact syntactic theorem. Comparator rejected the altered-statement control. The detailed audit is in `FiniteTreeAudit.md`. Checker receipts are in `SourceProof/audit`.

::: thebibliography
## References

1. *MEREOLOGY-pairs*. Supplied Lean source, construction notes, build instructions, and verification archive.
2. Kameryn J. Williams. *Minimum models of second-order set theories*. Theorem 18 attributes the inner-model result to Marek and Mostowski. [Author's copy](https://juliakw.net/research/pubs/least-models/kwilliams-least-models.pdf).
3. *Set Theory with Multiple Memberships: Axioms and Results*. Supplied summary used as the presentation model.
:::
