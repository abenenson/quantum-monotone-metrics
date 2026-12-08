# Finite quantum monotone metrics in Lean

[![Lean CI](https://github.com/abenenson/quantum-monotone-metrics/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/quantum-monotone-metrics/actions/workflows/lean.yml)

This library formalizes the finite classification of quantum monotone metrics in both directions. `PetzClassification.normalizedMetricEquivResponse` is a Lean equivalence between normalized monotone metric families and positive, normalized, symmetric operator-monotone responses. [Classification](QuantumMonotoneMetrics/Classification.lean)

Petz and Sudár classified the monotone metrics on faithful states, with traceless Hermitian tangents, by symmetric operator monotone functions (*Geometries of quantum states*, 1996, §IV), completing a programme of Morozova and Chentsov. Petz gave the corresponding classification on the full matrix space in *Monotone metrics on matrix spaces* (1996). [Petz](https://doi.org/10.1016/0024-3795(94)00211-8) · [Petz and Sudár](https://doi.org/10.1063/1.531535)

The states are positive-definite complex matrices of trace one. Tangents are traceless Hermitian matrices, and the metric is real bilinear and positive on nonzero tangents. A bundled completely positive trace-preserving map may have different input and output matrix sizes. Contraction applies when the output at the chosen state is positive definite. The family is pointwise in the state. [Types and contraction](QuantumMonotoneMetrics/StateMetric.lean)

Normalization assigns squared length four to `diag(1, −1)` at `I₂/2`. For a response $f$, the eigenbasis formula at eigenvalues $p_i>0$ pairs two tangents $A,B$ by

$$
g_\rho(A,B)=\sum_{i,j}\frac{\mathrm{Re}(\overline{A_{ij}} B_{ij})}{p_j f(p_i/p_j)}.
$$

The formula works in any orthonormal diagonalizing basis, including at repeated eigenvalues. The diagonal restriction is the classical Fisher metric at this scale. An unnormalized family carries one common positive Fisher scale. [Eigenbasis formula](QuantumMonotoneMetrics/FullMetricFormula.lean) · [Fisher restriction](QuantumMonotoneMetrics/FisherRestriction.lean)

## Import and examples

```lean
import QuantumMonotoneMetrics

#check PetzClassification.normalizedMetricEquivResponse
#check PetzFullMetricFormula.metric_eq_sum_pairResponse
```

`QuantumMonotoneMetrics.Examples` provides the SLD, harmonic, Wigner–Yanase, and Kubo–Mori responses and their contractive metrics. The Fisher-normalized SLD metric `PetzStandardMetrics.buresMetric` is four times the usual Bures metric convention. At the same Pauli X tangent to `diag(3/4, 1/4)`, the library checks SLD squared length `4` and harmonic squared length `16 / 3`. [Examples](QuantumMonotoneMetrics/Examples.lean) · [Qubit calculation](QuantumMonotoneMetrics/Examples/Qubit.lean)

The formalization note maps the hypotheses, the two proofs, and the four examples to their Lean declarations. [Formalization note](docs/formalization.md)

## Build and verification

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The lockfile specifies the Lean 4.35.0 dependency set, including Mathlib, Physlib and the compatible [classical Čencov library](https://github.com/abenenson/cencov-petz).

```sh
lake exe cache get
bash scripts/check.sh
```

The check builds the package with warnings fatal, runs the scoped linters, audits transitive axioms, and checks an imported client. The client applies the Kraus lift of a classical Markov kernel from two to three levels to a diagonal state and a diagonal tangent, demonstrating classical contraction. It also checks a metric formula for a tangent with off-diagonal entries and the two qubit squared lengths along a noncommuting tangent. To build it as a separate Lake project, run `lake update` and `lake build --wfail` from `examples/consumer`. Its configuration uses the checkout two directories above it. [Client](examples/consumer/Consumer.lean)

The formalization is distributed under Apache-2.0. [License](LICENSE) · [Notices](NOTICE.md) · [Citation](CITATION.cff)
