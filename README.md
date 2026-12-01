# Katz–Tao constructions in Lean 4

How many constraints does it take to force every vertex of a construction? In Atrin Farnamfar’s work on the Katz–Tao sums–differences problem, a candidate construction specifies linear relations between pairs of coordinates. A legal move uses those relations and the vertices already known to establish that the two coordinates at another vertex agree. The aim is to reach every vertex as economically as possible.

## A lower bound at every length

The `[2,2,K]` construction has four vertices in each of `K` layers. Count its edges and initial disclosures, then divide by the number of vertices still to be forced. **Every legal construction in this family that reaches all its vertices has a score of at least 27/16**, whenever the denominator is positive. That rules out the target 67/40 for this entire family, by exactly 1/80. The theorem allows any length, any allowed choice of labels, and any initial set of known vertices. [Theorem statement and proof](formalizations/prefix/RequestProject/Main22K.lean#L459-L512)

The central step explains why adding layers cannot evade the bound. If two neighboring layers have enough connections, the proof contracts them into one and transports the forcing sequence to the shorter construction. Sparse connections require a separate counting argument. [Contraction lemma](formalizations/prefix/RequestProject/Contract22K.lean#L190) · [Sparse case](formalizations/prefix/RequestProject/Main22K.lean#L194) · [Induction on length](formalizations/prefix/RequestProject/Main22K.lean#L231)

## Why forests cost two constraints per unknown vertex

Take a construction with no cycles. If ten vertices are initially unknown, completely forcing them requires at least twenty edges and disclosures combined. The Lean theorem gives the bound for every finite height-certified forest with proper directions. Its proof removes leaves to describe which coordinate pairs are still possible at a vertex, then uses an injective linear map to obtain the count. The one-vertex example attains equality. [Leaf elimination](formalizations/forests/ForestCost.lean#L144) · [Forest theorem](formalizations/forests/ForestCost.lean#L395) · [Equality example](formalizations/forests/ForestCost.lean#L545)

One hypothesis matters even at a single vertex. If an input row can directly disclose the difference `x − y`, a single row can force equality. That gives a counterexample to an unrestricted claim that reaching a new block always requires two independent row exposures. The corrected theorem states exactly which directions suffice and proves it under that hypothesis. [Counterexample](formalizations/forests/ArithSoundness.lean#L352) · [Corrected rank-two theorem](formalizations/forests/LegalExposure.lean#L18)

## Double paths and the published supplement

At the centre of a double path, suppose the two coordinates in one copy agree at every admissible integer state. Then both vanish throughout the centre, for chains of any finite length. Allowing the extra direction spanned by (2, 1) breaks the implication. At the admissible point (−1, 0, −1, −1), both first-copy coordinates equal −1. [Main implications](B2Chain.lean#L339-L368) · [Direction counterexample](B2Heart.lean#L76-L87)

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
