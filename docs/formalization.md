# Formalization of finite quantum monotone metrics

`PetzClassification.normalizedMetricEquivResponse` identifies `PetzClassification.NormalizedMetric` with `PetzClassification.NormalizedResponse`. The metric family assigns a real, symmetric, positive-definite bilinear form on the traceless Hermitian tangents of each faithful density matrix in every finite dimension. Its squared lengths contract along rectangular completely positive trace-preserving maps with faithful outputs. Binary Fisher normalization gives `diag(1, −1)` squared length four at `I₂/2`. The response is a function on the positive reals satisfying positivity, `f(1) = 1`, `f(t) = t f(1/t)`, and Löwner monotonicity on positive-definite matrices of every finite size. [State and tangent types](../QuantumMonotoneMetrics/StateMetric.lean) · [Equivalence](../QuantumMonotoneMetrics/Classification.lean)

## From metrics to responses

The Kraus lift of a classical Markov kernel yields one common Fisher scale by Čencov's theorem. On off-diagonal tangents, covariance under unitary channels gives orthogonal pair spaces. Reversible insertion of a faithful flag yields the homogeneity law for the pair coefficients. The binary Fisher normalization fixes the common scale. `PetzFullMetricFormula.metric_eq_sum_pairResponse` gives the eigenbasis formula on all tangents, including at repeated eigenvalues. [Fisher restriction](../QuantumMonotoneMetrics/FisherRestriction.lean) · [Pair scaling](../QuantumMonotoneMetrics/PairCoefficientScaling.lean) · [Eigenbasis formula](../QuantumMonotoneMetrics/FullMetricFormula.lean)

`PetzClassification.fisherScale` extracts the common scale and `PetzClassification.normalizeMetric` divides the metric by it. `PetzClassification.g_eq_fisherScale_mul_normalizeMetric` recovers the original metric by multiplying the normalized metric by that scale.

`PetzClassification.responseOfMetric` extracts the response from the binary off-diagonal lengths. `PetzResponseOrder.response_operatorMonotone` proves its operator monotonicity.

For positive-definite matrices with `A ≤ B` and `A ≠ B`, a rectangular channel transfers the positive-semidefinite gap `B − A` from a scalar reservoir into the system while preserving a tangent between the system and an anchor. Contraction bounds the inverse-response quadratic form on every vector. Inversion gives `f(A) ≤ f(B)` and permits a singular gap and matrices that do not commute. The case `A = B` follows separately by reflexivity. [Reservoir channel](../QuantumMonotoneMetrics/ReservoirChannel.lean) · [Operator monotonicity](../QuantumMonotoneMetrics/OperatorNecessity.lean)

## From responses to metrics

`PetzClassification.metricOfResponse` constructs a normalized metric using `PetzMetricConverse.metricFamily`. The operator perspective of the response acts on left and right multiplication by the state. Lean's functional calculus takes a real function, so the implementation extends the response by zero and evaluates on positive spectra. An inequality for rectangular compressions and the Schwarz inequalities for the channel adjoint give an order bound on this perspective. A Schur complement transfers the bound to the inverse quadratic form that defines the metric. The binary pair coefficients recover the supplied response on the positive reals. [Perspective compression](../QuantumMonotoneMetrics/PerspectiveCompression.lean) · [Channel inequalities](../QuantumMonotoneMetrics/ChannelMultiplicationOrder.lean) · [Metric construction](../QuantumMonotoneMetrics/CPTPMetricConverse.lean) · [Response recovery](../QuantumMonotoneMetrics/ConverseClassification.lean)

## Standard examples

| Metric | Response for `t > 0` | Lean declaration |
| --- | --- | --- |
| Symmetric logarithmic derivative (SLD) | `(1 + t) / 2` | `PetzStandardMetrics.buresMetric` |
| Harmonic | `2 * t / (1 + t)` | `PetzStandardMetrics.harmonicMetric` |
| Wigner–Yanase | `(1 + √t)² / 4` | `PetzStandardMetrics.wignerYanaseMetric` |
| Kubo–Mori | `∫₀¹ tˢ ds` | `PetzKuboMori.kuboMoriMetric` |

Kubo–Mori's response is `1` at `t = 1` and `(t − 1) / log t` elsewhere on the positive half-line. `PetzStandardMetrics.exampleQubit_pauliX_lengths` gives squared lengths `4` for SLD and `16 / 3` for the harmonic metric on the same Pauli X tangent at `diag(3/4, 1/4)`. The external client also instantiates contraction on a channel from two to three levels. [Standard responses](../QuantumMonotoneMetrics/Examples/Standard.lean) · [Kubo–Mori response](../QuantumMonotoneMetrics/Examples/KuboMori.lean) · [Qubit example](../QuantumMonotoneMetrics/Examples/Qubit.lean) · [External client](../examples/consumer/Consumer.lean)

## Recovery in v1.1

`FaithfulRecovery.tangent_recovery_defect` bounds the squared trace norm and the square-root-response metric of the recovery error by the metric loss. The reference state and its channel image are faithful, and the recovery map is the unrotated Petz channel. The proof identifies this channel with the adjoint for the square-root-response metric, applies contraction in the recovery direction, and uses Schatten Hölder to control the trace norm. `FaithfulRecovery.state_recovery_error_le` applies the bound to the difference from the reference and uses the exact recovery of the reference. [Petz channel](../QuantumMonotoneMetrics/Recovery/FaithfulRecovery.lean) · [Quantitative bounds](../QuantumMonotoneMetrics/Recovery/PetzRecovery.lean)

`BKMFisherFamily.sufficient_iff_fisher_preservation` states sufficiency as the existence of one CPTP map recovering the entire family. `BKMFisherFamily.fisher_preservation_iff_reference_recovery` gives the equivalence with recovery by the unrotated Petz map at any chosen parameter. Both use differentiability on an open real interval, faithful input and output states, and the same rectangular channel throughout. Open `Matrix.Norms.L2Operator` with `open scoped` when writing the matrix derivative hypotheses. [BKM equivalences](../QuantumMonotoneMetrics/Recovery/BKMFamily.lean)

Pointwise BKM preservation gives equality of logarithmic scores under pullback. Integrating the score identity gives equality of logarithmic increments from the reference to each state. Along the line segment joining that pair, the difference of trace pairings with the matrix logarithms has nonnegative derivative by metric contraction and equal endpoint values by the increment identity. Its derivative at the reference vanishes, giving zero BKM loss in the direction of the state difference. The BKM and square-root-response losses integrate the same nonnegative resolvent loss against positive weights. Vanishing of the BKM integral forces the square-root-response loss to vanish, so the quantitative Petz theorem recovers the state difference. The paper obtains recovery via relative-entropy equality and Petz’s sufficiency theorem. Conversely, differentiating any channel recovery identity gives tangent recovery, and contraction in both directions gives metric preservation. [Logarithmic increments](../QuantumMonotoneMetrics/Recovery/BKMLogIncrements.lean) · [Line segment](../QuantumMonotoneMetrics/Recovery/BKMChord.lean) · [Resolvent transfer](../QuantumMonotoneMetrics/Recovery/BKMRecovery.lean) · [Recovery implies preservation](../QuantumMonotoneMetrics/Recovery/BKMScore.lean)

## Relation to the literature

Petz and Sudár classified the monotone metrics on faithful states, with traceless Hermitian tangents, by symmetric operator monotone functions (*Geometries of quantum states*, 1996, §IV), completing a programme of Morozova and Chentsov. Petz gave the corresponding classification on the full matrix space in *Monotone metrics on matrix spaces* (1996).

Lean classifies pointwise real inner products on the traceless Hermitian tangents at faithful states. Smooth dependence on the state and the classification on the full complex matrix space are outside this theorem. [Petz](https://doi.org/10.1016/0024-3795(94)00211-8) · [Petz and Sudár](https://doi.org/10.1063/1.531535)

The recovery results formalize the Hermitian, faithful-output case of Gao, Li, Marvian and Rouzé’s Theorem 4.10 and the faithful-output BKM case of their Theorem 5.1, with unrotated Petz recovery. [arXiv:2302.02341v1](https://arxiv.org/abs/2302.02341v1)
