# Private-limit operational naming and homogeneity

The theory consists of the paired base, the nonempty-witness homogeneity sentence, and the four-operation naming sentence with private-limit tag read. In the fourth operation the carrier has limit type and its entire membership consists of the zero-type root and the selected object.

## Lean endpoints

- `Mereology.Paired.realize_homogeneitySentence` and `Mereology.Paired.realize_privateLimitNamingSentence` identify the exact meanings of the two closed sentences.
- `Mereology.KelleyMorse.finite_tree_privateLimit_translates` builds the represented hierarchy, the paired finite-tree model, and the guarded interpretations of every target axiom in the same ambient MK model.
- `Mereology.Paired.PrivateLimit.reverse_interpretation` constructs the graph quotient with represented Global Choice and realizes every translated closed MK axiom.
- `Mereology.Paired.PrivateLimit.equi_interpretability` combines those interpretations.
- `Mereology.KelleyMorse.finite_tree_privateLimit_relative_consistency` is the forward syntactic implication for the Foundation LK presentation of MK and represented Global Choice and the repository's paired natural deduction.

The allocation uses the ordinal ranks of ordered pairs in a represented set-like order. The represented stage history admits the tag whenever its target is already present. Successor levels use ordinary homogeneous payloads, and the ordinary nonempty limit payloads are strictly cofinal. A separate bounded tag at a limit has two distinct member types.

Paired completeness uses the existing natural-deduction rules. It derives
and validates an alpha-normalization with fresh odd binder slots, then
constructs a consistent saturated diagram over even parameter slots. The
quotient of names under diagram equality gives a model of the normalized
closed axioms, and the normalization truth lemma transfers that model back
to the original closed sentences.

The theorem `Mereology.KelleyMorse.privateLimit_equiconsistent` combines
forward syntactic relative consistency with paired completeness, the
reverse interpretation, and LK soundness. Both sides refer to the exact
closed axiom presentations.

## Local verification

With the pinned Lean 4.24 toolchain:

    lake build
    lake env lean --trust=0 PrivateLimitVerification.lean
    lake env lean --trust=0 FiniteTreeInduction.lean

The separate `SourceProof` package uses Lean 4.36 and pins Foundation for LK completeness.

From that package directory:

    bash prepare.sh
    lake build
    lake env lean --trust=0 PrivateLimitSourceVerification.lean

See `SourceProof/audit-private-limit` for the fixed challenge, the altered
statement control, and the independent kernel replay.
