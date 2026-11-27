# Double paths in Lean 4

These five files formalize the algebra behind the double-path theorem in Atrin Farnamfar’s *Sharp colour bounds and structural obstructions for three-direction sums–differences constructions*. The paper derives the chain model from the geometry of the path. The Lean proofs start with that model and work over the integers. [Paper, Appendix E (p. 31)](https://zenodo.org/records/23385419/files/structural-obstructions.pdf#page=31)

The main result is at the end of [B2Chain.lean](B2Chain.lean#L339-L368). Fix either copy of the chain. If its two coordinates agree at every point of the centre, both coordinates vanish throughout the centre. The proof applies to chains of any finite length.

[B2Heart.lean](B2Heart.lean#L76-L87) shows why the choice of directions matters. Allow the additional line spanned by (2, 1). The first coordinates of x and y then agree at every admissible point, but at the witness (−1, 0, −1, −1) they are both −1.

## Check the proofs

With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The toolchain file selects Lean 4.35.0. All five files use only core Lean.

```sh
sh check.sh
```

To check just the main result, run `lean B2Chain.lean`. The `#print axioms` commands at the end list the axioms used by the main declarations. The same five-file check runs on [GitHub Actions](https://github.com/AWF-Z/katz-tao-lean/actions/workflows/proofs.yml).

| File | What it proves |
| --- | --- |
| [B2Min.lean](B2Min.lean) | The base implication for each of the 125 triples of admissible subspaces, in both copies. |
| [B2Heart.lean](B2Heart.lean) | The formulas for intersecting and adding subspaces, and the counterexample above. |
| [B2Proj.lean](B2Proj.lean) | The three projection formulas for the readings x, y and x + y. |
| [B2Step.lean](B2Step.lean) | How the endpoint constraints change across one labelled pair of rails. |
| [B2Chain.lean](B2Chain.lean) | Composition along a chain and the final implications `b2_finite_c0` and `b2_finite_c1`. |

The proof files are copied verbatim from the October 15, 2026 supplement, distributed under CC BY-NC-ND 4.0. [Archived source and license](https://doi.org/10.5281/zenodo.23385419)
