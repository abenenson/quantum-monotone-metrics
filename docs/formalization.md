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

## Relation to the literature

Petz and Sudár classified the monotone metrics on faithful states, with traceless Hermitian tangents, by symmetric operator monotone functions (*Geometries of quantum states*, 1996, §IV), completing a programme of Morozova and Chentsov. Petz gave the corresponding classification on the full matrix space in *Monotone metrics on matrix spaces* (1996).

Lean classifies pointwise real inner products on the traceless Hermitian tangents at faithful states. Smooth dependence on the state and the classification on the full complex matrix space are outside this theorem. [Petz](https://doi.org/10.1016/0024-3795(94)00211-8) · [Petz and Sudár](https://doi.org/10.1063/1.531535)
