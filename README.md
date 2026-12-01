# Katz–Tao constructions in Lean 4

This repository formalizes a 27/16 lower bound for `[2,2,K]` prefix constructions in the Katz–Tao sums–differences problem. It also contains a lower bound for forests and the double-path formalization from Appendix E. [Appendix E](https://zenodo.org/records/23385419/files/structural-obstructions.pdf#page=31) · [Build status](https://github.com/AWF-Z/katz-tao-lean/actions/workflows/proofs.yml)

## Main theorem

Every complete `[2,2,K]` prefix construction with legal labels satisfies

$$
16(m+r) \ge 27(4K-t),
$$

where $m$ is the number of edges, $r$ is the number of initial disclosures, and $t$ is the number of initially known vertices. For $t < 4K$, the score $(m+r)/(4K-t)$ is at least $27/16$ for every length $K$. This excludes the target $67/40$ throughout the family. [Main theorem](formalizations/prefix/RequestProject/Main22K.lean#L459) · [Score bound](formalizations/prefix/RequestProject/Main22K.lean#L487)

When all three body labels are present, the proof proceeds by induction on $K$. A cut with at least three contacts permits contraction of adjacent layers while preserving a complete forcing sequence. A counting argument handles the case in which every cut has at most two contacts. [Contraction lemma](formalizations/prefix/RequestProject/Contract22K.lean#L190) · [Sparse case](formalizations/prefix/RequestProject/Main22K.lean#L194) · [Induction](formalizations/prefix/RequestProject/Main22K.lean#L231)

## Other formalized results

| Result | Statement | Lean proof |
| --- | --- | --- |
| Forest bound | For a height-certified forest on $n$ vertices with proper directions, complete forcing implies $m+r \ge 2(n-t)$. A one-vertex example attains equality. | [Theorem](formalizations/forests/ForestCost.lean#L395) · [Equality case](formalizations/forests/ForestCost.lean#L545) |
| Rank-two exposure | If every input row has proper exposure on an initially unknown block, reaching any vertex in the block requires two linearly independent exposures. A single difference row gives a counterexample when the hypothesis is dropped. | [Theorem](formalizations/forests/LegalExposure.lean#L18) · [Counterexample](formalizations/forests/ArithSoundness.lean#L352) |
| Double paths | For either copy of a finite double path, if its two coordinates agree on every admissible integer state at the centre, both vanish there. Allowing the direction spanned by $(2,1)$ yields a counterexample. | [Theorem](B2Chain.lean#L339-L368) · [Counterexample](B2Heart.lean#L82-L87) |

The double-path decision procedure searches $\{-1,0,1\}^4$ for a counterexample. Its completeness theorem relates this finite search to coordinate equality over all admissible integer states. [Correctness proof](DoublePath.lean#L102) · [Examples](tests/Examples.lean)

## Build

With [elan](https://github.com/leanprover/elan) installed, run both checks from the repository root.

```sh
sh check.sh                         # Double paths, Lean 4.35.0 (core)
(cd formalizations && sh check.sh)  # Prefix and forest bounds, Lean/Mathlib 4.28.0
```

Each script builds the proofs and checks the axiom dependencies of the main declarations. The Mathlib build fetches its pinned dependencies and build cache. [Core audit](tests/Axioms.lean) · [Mathlib audit](formalizations/Audit.lean)

## Source and acknowledgments

The five standalone double-path files reproduce the Appendix E supplement to *Sharp colour bounds and structural obstructions for three-direction sums–differences constructions* verbatim under CC BY-NC-ND 4.0. [Archived supplement and license](https://doi.org/10.5281/zenodo.23385419) · [Base lemma](B2Min.lean) · [Subspaces](B2Heart.lean) · [Projections](B2Proj.lean) · [Rail step](B2Step.lean) · [Chains](B2Chain.lean)

Aristotle assisted with the Mathlib formalizations during the original investigation. The executable double-path decision procedure is a later addition.
