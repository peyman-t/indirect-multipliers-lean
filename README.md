# Lean proofs for distributed optimization under aggregated resource feedback

This repository accompanies *Distributed Optimization under Aggregated Resource Feedback: Identifiability, Compositional Encoding, and Convergence* by Peyman Teymoori. It gives Lean 4 counterparts for the paper’s 18 numbered results. The [library entry point](IndirectMultipliers.lean) imports the formal developments.

The [v3 research release](https://github.com/peyman-t/indirect-multipliers-lean/releases/tag/tcns-artifacts-v3) pairs with the [paper-v3 proof sources](https://github.com/peyman-t/indirect-multipliers-lean/tree/paper-v3). It contains the [18-page companion](https://github.com/peyman-t/indirect-multipliers-lean/releases/download/tcns-artifacts-v3/figure_supplement.pdf), [E1–E6 experiment code and measurements](https://github.com/peyman-t/indirect-multipliers-lean/releases/download/tcns-artifacts-v3/experiments.zip) and [SHA-256 checksums](https://github.com/peyman-t/indirect-multipliers-lean/releases/download/tcns-artifacts-v3/SHA256SUMS).

Theorem 16 gives the attained worst-case bias of the capped harmonic decoder under conditional marking drift. Corollary 14b bounds the expected restricted saddle gap when the feedback budget determines how many updates finish. The experiments include a check of the drift bound, E5 utility and capacity comparisons with fixed settings, and both matched-score GPU follow-ups.

## Check the proofs

Install [Elan](https://github.com/leanprover/elan) and Git. From a checkout of this repository run:

```sh
lake exe cache get
lake build
```

Elan reads [lean-toolchain](lean-toolchain) to select Lean 4.19.0. Lake fetches Mathlib at commit [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and the dependencies pinned in [lake-manifest.json](lake-manifest.json). The first command downloads prebuilt Mathlib objects to speed up the build. The second checks the proof library. A fresh checkout needs network access for dependencies. Build products are written to `.lake/`.

## Manuscript results and proof sources

The links give entry points into the formal arguments. Closely related claims sometimes span several modules.

| Result | What Lean checks | Entry points |
| --- | --- | --- |
| Theorems 1–2 | Exact recovery on observation fibers and the scalar minimax radius, including open fiber endpoints. | [Exact decoding](IndirectMultipliers/Deterministic.lean), [minimax radius](IndirectMultipliers/Quantization.lean) |
| Corollary 3 and Theorem 4 | Global and local finite-alphabet lower bounds, with midpoint attainment under the stated output-capacity condition. | [Lower bounds](IndirectMultipliers/Quantization.lean), [attainment](IndirectMultipliers/QuantizationAttainment.lean) |
| Proposition 5 | The expected regret lower bound for a randomized decision at two indistinguishable prices. | [Randomized regret](IndirectMultipliers/RandomizedRegret.lean) |
| Proposition 6 | Uniqueness of the continuous additive decoder for OR probabilities and the idempotence obstruction. | [OR uniqueness](IndirectMultipliers/Semigroup.lean), [idempotent operators](IndirectMultipliers/Algebra.lean) |
| Theorem 7 | The compound-Poisson representation on a finite commutative monoid and its converse. | [Representation](IndirectMultipliers/PoissonCoefficients.lean), [converse](IndirectMultipliers/PoissonConverse.lean) |
| Proposition 8 | Saturated-Poisson count composition, clipping bias, variance bound and Fisher information. | [Composition](IndirectMultipliers/CountChannel.lean), [bias](IndirectMultipliers/CountTail.lean), [variance](IndirectMultipliers/CountVariance.lean), [information](IndirectMultipliers/CountInformation.lean) |
| Section V-D and Table C.1 | Independent stochastic rounding, code capacity, the clipping loss identity, its uniform bias bound and variance contraction. | [Unclipped moments](IndirectMultipliers/StochasticRounding.lean), [capacity](IndirectMultipliers/RoundingCapacity.lean), [saturation](IndirectMultipliers/SaturatedRounding.lean) |
| Theorem 9 | Fixed-length exponential binary marks cannot give an unbiased price estimate throughout a nontrivial interval. | [Polynomial expectation argument](IndirectMultipliers/NoUnbiased.lean) |
| Propositions 10–11 | The inverse-binomial harmonic decoder and the capped decoder’s bias, variance and probe budget. | [Uncapped decoder](IndirectMultipliers/InverseBinomial.lean), [capped decoder](IndirectMultipliers/DeadlineLimited.lean) |
| Theorem 12 and Corollary 13 | The adaptive test needs at least log(3)(q/δ)² probes for δ > 0. For absolute error ε ≤ Q/6, the estimator lower bound is log(3)Q²/(36ε²). The clipped log estimator matches the order at fixed confidence. | [KL comparison](IndirectMultipliers/SharpMarkKL.lean), [randomized tests and estimators](IndirectMultipliers/SharpAdaptive.lean), [upper bound](IndirectMultipliers/SampleHoeffding.lean) |
| Theorem 14 | Finite-time expected restricted saddle gap from an adapted projected recursion with explicit conditional moment bounds. | [Expected gap](IndirectMultipliers/ConvergenceContinuousOn.lean), [adaptedness](IndirectMultipliers/ProjectionFiltration.lean), [coordinate representation](IndirectMultipliers/FlattenedOperator.lean) |
| Corollary 14a | Scalar-to-vector moment substitution, target-gap horizon and aggregation of expected scalar payloads. | [Generic budget implication](IndirectMultipliers/ChannelGapBudget.lean), [payload sums](IndirectMultipliers/FeedbackVolume.lean) |
| Corollary 14b | Expected gap for a measurable prefix between deterministic update limits, including the floor bounds on completed vectors under a hard probe allowance. | [Pathwise projections](IndirectMultipliers/HardBudget.lean), [expectations](IndirectMultipliers/HardBudgetExpectation.lean), [restricted gap and probe limits](IndirectMultipliers/HardBudgetRestricted.lean) |
| Corollary 15 | Objective deficit, constraint violation and the strong-concavity distance bound for the product allocation model. | [Product-domain corollary](IndirectMultipliers/ProductCorollary.lean), [quadratic growth](IndirectMultipliers/StrongGrowth.lean) |
| Theorem 16 | Exact worst-case absolute bias under the conditional marking envelope, an attaining process, the initial drift derivative, and the moment and probe-count bounds. | [Maximum, attainment and derivative](IndirectMultipliers/ExactDrift.lean), [finite coefficient](IndirectMultipliers/ProbeDrift.lean), [process moments and probes](IndirectMultipliers/ProbeProcessBounds.lean) |

## Scope of the check

Lean’s kernel checks the formal statements against their explicit hypotheses. For Theorem 14 the hypotheses include the conditional oracle bounds and relevant measurability assumptions. The projection and filtration lemmas connect the projected update to an adapted process. Applying these results to a particular controller requires establishing those hypotheses for that implementation.

Corollary 14a takes the convergence inequality and the scalar decoder bounds as premises. The [binary specialization](IndirectMultipliers/BinaryClosedAccuracy.lean) also connects an explicit sequential probe process to the closed-loop bound, using one additional guard probe and one guard iteration.

Corollary 14b requires the projected recursion and conditional moment bounds through the largest allowed prefix. Theorem 16 takes its maximum over conditional mark probabilities. The attaining process need not satisfy a stronger physical price-path constraint.

The project also checks model identities, decoder calculations, and selected rational data for the [small allocation example](IndirectMultipliers/SmallInstance.lean) and the [compute-and-network allocation example](IndirectMultipliers/AIInstance.lean). Numerical optimization certificates, experimental results, GPU measurements, and decimal approximations such as the optimal Fisher-information scale were evaluated outside Lean.
