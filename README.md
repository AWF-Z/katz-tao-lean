# Katz–Tao constructions in Lean 4

Lean 4 proofs from my work on the Katz–Tao sums–differences problem. The main theorem gives a 27/16 lower bound for the `[2,2,K]` prefix family at every length.

## The 27/16 prefix bound

Every complete `[2,2,K]` prefix construction with legal labels satisfies $16(m+r) \geq 27(4K-t)$, where $m$ is the number of edges, $r$ the number of initial disclosures, and $t$ the number of initially known vertices. For $t<4K$, this puts the score $(m+r)/(4K-t)$ at least $1/80$ above the target of $67/40$. [Theorem statement and proof](formalizations/prefix/RequestProject/Main22K.lean#L459-L512)

In the full-body case, a cut with at least three contacts allows two adjacent layers to be contracted. The forcing sequence descends to the shorter construction, giving the induction step. A separate counting argument handles the case where every cut has at most two contacts. [Contraction lemma](formalizations/prefix/RequestProject/Contract22K.lean#L190) · [Sparse case](formalizations/prefix/RequestProject/Main22K.lean#L194) · [Induction on length](formalizations/prefix/RequestProject/Main22K.lean#L231)

## Forest bound

For complete forcing on a finite height-certified forest with proper directions, the total number of edges and disclosures is at least twice the number of initially unknown vertices. The proof eliminates leaves and derives the bound from an injective linear map. A single vertex with two independent disclosures attains equality. [Leaf elimination](formalizations/forests/ForestCost.lean#L144) · [Forest theorem](formalizations/forests/ForestCost.lean#L395) · [Equality example](formalizations/forests/ForestCost.lean#L545)

The rank-two lemma requires proper exposure of each input row on the block. Under this hypothesis, forcing a vertex in an initially unknown block requires two linearly independent exposures. Without it, the single row `x − y` forces equality at one vertex. [Counterexample](formalizations/forests/ArithSoundness.lean#L352) · [Corrected rank-two theorem](formalizations/forests/LegalExposure.lean#L18)

## Double paths

For either copy of a finite double path, equality of the two coordinates at every admissible integer state in the centre implies that both vanish throughout the centre. The extra direction spanned by (2, 1) gives a counterexample at (−1, 0, −1, −1), where both first-copy coordinates equal −1. [Main implications](B2Chain.lean#L339-L368) · [Direction counterexample](B2Heart.lean#L76-L87)

These are the original five standalone files from Appendix E of *Sharp colour bounds and structural obstructions for three-direction sums–differences constructions*. The appendix derives the chain model from the geometry. The files are reproduced verbatim under the supplement’s CC BY-NC-ND 4.0 license. [Read Appendix E](https://zenodo.org/records/23385419/files/structural-obstructions.pdf#page=31) · [Archived source and license](https://doi.org/10.5281/zenodo.23385419)

| File | Result |
| --- | --- |
| [B2Min.lean](B2Min.lean) | The base implication for all 125 triples of admissible subspaces, in both copies. |
| [B2Heart.lean](B2Heart.lean) | Subspace intersection and addition, and the extra-direction counterexample. |
| [B2Proj.lean](B2Proj.lean) | The projection formulas for the readings x, y and x + y. |
| [B2Step.lean](B2Step.lean) | The change in endpoint constraints across one labelled pair of rails. |
| [B2Chain.lean](B2Chain.lean) | Composition along a chain and the final implications for both copies. |

A later companion turns the centre theorem into a decision procedure. Either it returns an admissible integer point where the coordinates differ, or it certifies that they vanish on every admissible integer point. A proof establishes why searching just 81 small points suffices. [Decision procedure](DoublePath.lean) · [Worked examples](tests/Examples.lean)

## Reproduce the proofs

Install [elan](https://github.com/leanprover/elan), then run these commands from the repository root.

```sh
sh check.sh                         # Double paths and examples · core Lean 4.35.0
(cd formalizations && sh check.sh)  # Prefix and forest theorems · Lean/Mathlib 4.28.0
```

The second command downloads the pinned Mathlib dependencies and their build cache on first use. Both suites compile the proof sources and check the axioms of their main results. The Mathlib formalizations were developed with assistance from Aristotle during the original investigation. The executable double-path companion was added later. [Mathlib axiom audit](formalizations/Audit.lean) · [Core Lean axiom audit](tests/Axioms.lean) · [GitHub Actions](https://github.com/AWF-Z/katz-tao-lean/actions/workflows/proofs.yml)
