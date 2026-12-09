# Invariant projections in hyperfinite factors

This repository contains a partial Lean 4 formalization accompanying Tsz-Kin Chan’s *Quasinilpotent generators without nontrivial invariant projections in hyperfinite factors of types II∞ and III*. The first public version corresponds to [arXiv:2612.12238v1](https://arxiv.org/abs/2612.12238v1).

Lean checks the common CAR generator, its invariant projections in the measured models, the concrete tracial amplification, and transfer through a supplied normal isomorphism. The paper gives the remaining identifications for prescribed factors. [Proof inventory](PROOF_STATUS.md)

For a concrete von Neumann algebra M, the target is a nonzero contraction T in M such that the norm roots of its powers tend to zero, T generates M as a von Neumann algebra, and every projection p in M satisfying (1 − p)Tp = 0 is zero or one. The definition quantifies over the ambient algebra. A proof for a specified type also needs to construct that algebra and identify its type. [Operator statement](InvariantProjections.lean)

## Proof status

| Part of the construction | Lean coverage |
| --- | --- |
| Dyadic coupled blocks | Each enlarged block has a power-of-two slot count, is cyclic nilpotent, and satisfies both quantitative Reach and Split. The enlarged shift connects the padded slots. [Dyadic finite step](InvariantProjections/DyadicStep.lean) |
| Invariant projection equation | Equivalent to invariance of the range of the orthogonal projection. [Operator statement](InvariantProjections.lean) |
| Quasinilpotence | A contraction approximated by nilpotent contractions of orders dₙ has spectral radius zero if dₙ ‖a − tₙ‖ ≤ rₙᵈⁿ for nonnegative rₙ tending to zero. [Fast approximation](InvariantProjections/FastTower.lean) |
| Signed towers | One sequence of finite matrices satisfies all tower hypotheses for every sequence of endpoint signs. The sign on the last slot cancels in the Split pairing. The construction admits an arbitrary positive extra tolerance. [Signed slots](InvariantProjections/SignedSlots.lean) · [Tower construction](InvariantProjections/SignedTower.lean) |
| Finite matrix generation | Every cyclic nilpotent block generates its full local matrix algebra. Its penultimate power gives the rank-one operator used to recover matrix units. [Finite generator](InvariantProjections/FiniteGenerator.lean) |
| Norm convergence | In every compatible matrix representation the common stage matrices converge in norm. The distance to stage n is at most twice its chosen next-step radius. Under the fast schedule the limit has spectral radius zero. Exact agreement of the local action on signed vectors identifies the tower limit. [Represented limit](InvariantProjections/RepresentedLimit.lean) |
| Generation of the represented matrix limit | One adaptive schedule works in every compatible representation. The contraction generates exactly the norm closure of its local matrix algebras. In a realization with dense local union it generates the entire C*-algebra. [Generation theorem](InvariantProjections/GenerationBudget.lean) |
| Matrix inclusions and polynomial estimates | The diagonal matrix inclusion preserves adjoints and operator norm. Each finite expression in a contraction and its adjoint has a Lipschitz bound independent of the ambient C*-algebra. [Amplification](InvariantProjections/Amplification.lean) · [Star expressions](InvariantProjections/StarExpressions.lean) |
| Direct-integral representation | Bounded norm-continuous operator fields act by pointwise multiplication on Hilbert-valued L². This unital star representation is faithful for finite measures of full support. [Field multiplication](InvariantProjections/FieldMultiplication.lean) |
| All probability mixtures | The same dyadic generator gives a nonzero quasinilpotent contraction generating each measured bicommutant. For every Borel probability on the sign space, the invariant projections there are exactly the central projections. [Measured family](InvariantProjections/MeasuredFamily.lean) · [Localization proof](InvariantProjections/Localization.lean) |
| Ergodic nonsingular sign measures | One field gives a nonzero quasinilpotent generator with only trivial invariant projections for every ergodic, quasi-invariant sign law. This includes every independent binary product whose individual site weights lie strictly between zero and one. No uniform bound on site weights is needed. [Common witness](InvariantProjections.lean) · [Nonsingular finite flips](InvariantProjections/NonsingularCommutant.lean) |
| Fair-sign invariant projections | One nonzero quasinilpotent contraction generates the fair measured algebra. Every invariant projection in that algebra is zero or one. The proof uses compensated finite flips in its commutant. The fair model is unitarily equivalent to the countable amplification of the tracial dyadic GNS algebra. [Invariant projection theorem](InvariantProjections.lean) · [Finite flips in the commutant](InvariantProjections/FairCommutant.lean) |
| Signed matrix coefficients | The full matrix action in a fiber keeps the tail fixed and acts by the original matrix on the prefix. The binary and complementary word labels split, and a finite set of binary flips labels the basis continuously over sign space. These coordinates induce a unitary for every measured direct integral. [Matrix action](InvariantProjections/TailMatrixAction.lean) · [Direct-integral coordinates](InvariantProjections/SignedIntegral.lean) |
| Reference section and GNS | For each sign probability, the constant reference vector is cyclic for the finite matrix algebras. Its vector state determines the actual representation up to unitary equivalence. [Cyclicity](InvariantProjections/ReferenceOrbit.lean) · [GNS identification](InvariantProjections/MeasuredGNS.lean) |
| Binary product measures | Every Borel event invariant modulo null sets under each finite flip has probability zero or one for independent binary coordinates with arbitrary site probabilities. If both signs at every site have positive weight, every finite flip preserves the measure class. The measured reference state has the corresponding product weights on each finite matrix diagonal. [Product weights](InvariantProjections/ReferenceState.lean) · [Finite flips](InvariantProjections/BinaryResampling.lean) · [Product zero-one law](InvariantProjections/BinaryErgodicity.lean) |
| Measure class for the prescribed III₀ case | A weighted sum of translates is a quasi-invariant probability. Restricted back to the original measurable set it recovers the original null sets under the restricted quasi-invariance hypothesis. The zero-one law extends to sets invariant almost everywhere. [Saturation](InvariantProjections/SaturatedMeasure.lean) |

In the prescribed type III₀ argument Lean constructs the regular Hilbert space for the right-counting measure, proves that restricting both coordinates gives a faithful action of the left corner when the regular algebra is a factor, and checks how weighted flips and the measure restrict. The proof inventory records which identifications and classifications use external theorems. [Regular representation](InvariantProjections/RegularRelation.lean) · [Graph and measure calculations](InvariantProjections/RelationCorner.lean) · [Proof inventory](PROOF_STATUS.md)

The signed realizations are assembled in one norm-continuous field on binary sequences. Its common generator is the norm limit of isometrically represented finite matrices. Evaluation at each sign sequence gives a transitive operator. Multiplication on Hilbert-valued L² then gives the measured theorem above. [Common field](InvariantProjections/ContinuousFamily.lean) · [Measured theorem](InvariantProjections/MeasuredFamily.lean)

For the fair binary measure, the construction places the common CAR generator in the countable matrix amplification of the tracial hyperfinite factor. Passage to a prescribed type II∞ factor with separable predual uses Connes’ classification. For prescribed type III₀ factors, the paper identifies the measured algebra using the tail equivalence relation. [Proof obligations](PROOF_STATUS.md)

The finite word bases split unitarily into binary and complementary tensor factors. At every level the products of their matrix units generate the full local matrix algebra. Every measured von Neumann closure has an increasing finite-dimensional exhaustion. The infinite tensor-factor identifications required for the type statements are recorded in the proof inventory. [Finite tensor model](InvariantProjections/FiniteTensorModel.lean) · [Matrix exhaustion](InvariantProjections/Hyperfinite.lean)

The theorem `exists_common_car_generator_for_normal_targets` chooses one CAR element before quantifying over all ergodic quasi-invariant sign laws and all normal isomorphic target algebras. Every resulting composite embedding sends that element to a generating quasinilpotent contraction whose only invariant projections in the target are 0 and 1. For the fair sign law the theorem also identifies the measured algebra with the countable amplification of the tracial dyadic GNS algebra. Connes’ classification supplies this isomorphism for each prescribed hyperfinite type II∞ factor with separable predual. [Generator and embedding](InvariantProjections.lean) · [Ultraweak transfer](InvariantProjections/UltraweakTransport.lean) · [Fair GNS amplification](InvariantProjections/FairSpatialGNS.lean) · [Connes, §V.9.β, Corollary 6](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf#page=514)

The common source has a concrete CAR presentation. At cofinal depths its finite matrices act isometrically, each inclusion sends a matrix to its tensor product with the identity on the new sites, and the matrix images generate the source in norm. [Binary matrix inclusions](InvariantProjections/CARMatrices.lean)

## Build

Install [Elan](https://lean-lang.org/install/) and run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/CheckAxioms.lean
```

The compiler and mathlib revisions are pinned in the toolchain file and manifest. The last command checks transitive axiom dependencies of declarations in the project namespace against Lean’s standard propositional extensionality, classical choice and quotient soundness axioms.

## Key proof references

- Claude (Anthropic), *A counterexample to the invariant subspace problem on ℓ²*. The coupled-block step and the limit proof motivate the tower used here. [Paper](https://hexagonmath.org/pdf/2612.00240v1) · [Lean sources at the reference revision](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal)
- Cătălin Badea, *A Hilbert space operator without non-trivial closed invariant subspaces*. Definition 6.1 and Theorem 7.3 isolate the tower hypotheses. Section 8 treats fast approximation. [Preliminary version](https://hexagonmath.org/pdf/2612.00458v1)
- OpenAI’s weighted-rotation construction in the finite factor provides a comparison for the relative invariant-projection problem. [Finite-factor Lean sources](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/FiniteFactor)

## License

The original Lean code is available under Apache-2.0. The dependency manifest is adapted from Anthropic’s project. [License](LICENSE) · [Attribution](NOTICE)
