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

## Recovery and sufficiency in v1.1

The recovery module exposes the quantitative Petz bound and both forms of BKM sufficiency.

```lean
import QuantumMonotoneMetrics.Recovery

#check FaithfulRecovery.tangent_recovery_defect
#check FaithfulRecovery.state_recovery_error_le
#check BKMFisherFamily.sufficient_iff_fisher_preservation
#check BKMFisherFamily.fisher_preservation_iff_reference_recovery
```

The results allow finite CPTP maps $\Phi$ between different matrix dimensions. At a faithful reference $\sigma$ with faithful image $\tau=\Phi(\sigma)$, the unrotated Petz channel is

$$
R_{\sigma,\Phi}(Y)=
\sigma^{1/2}\Phi^*(\tau^{-1/2}Y\tau^{-1/2})\sigma^{1/2}.
$$

**Quantitative Petz recovery.** Let $g$ be the normalized metric with response $f(t)=\sqrt t$. For a traceless Hermitian tangent $X$, set $E=X-R_{\sigma,\Phi}(\Phi(X))$. Then

$$
\|E\|_1^2\ \le\ g_\sigma(E,E)\ \le\
g_\sigma(X,X)-g_\tau(\Phi(X),\Phi(X)).
$$

Here $\|\cdot\|_1$ is the full trace norm. For any density matrix $\rho$, taking $X=\rho-\sigma$ bounds $\|\rho-R_{\sigma,\Phi}(\Phi(\rho))\|_1^2$ by the same metric deficit. The bound formalizes the Hermitian, faithful-output case of Li Gao, Haojian Li, Iman Marvian and Cambyse Rouzé’s Theorem 4.10. [Lean statements](QuantumMonotoneMetrics/Recovery/PetzRecovery.lean) · [arXiv:2302.02341v1, Theorem 4.10](https://arxiv.org/pdf/2302.02341v1#page=18)

**BKM sufficiency.** Let $t\mapsto\rho_t$ be a differentiable family of faithful states on a nonempty open interval $(a,b)$, $X_t=\frac{d}{dt}\rho_t$, and let the fixed channel $\Phi$ have faithful outputs $\tau_t=\Phi(\rho_t)$ throughout the interval. Preservation of BKM Fisher information means

$$
g^{\mathrm{BKM}}_{\rho_t}(X_t,X_t)=g^{\mathrm{BKM}}_{\tau_t}(\Phi(X_t),\Phi(X_t))
\qquad\text{for every }t\in(a,b).
$$

The BKM response is $f(t)=(t-1)/\log t$ with $f(1)=1$. In the sufficiency form of Gao, Li, Marvian and Rouzé’s Theorem 5.1, preservation is equivalent to the existence of a CPTP map $R$ satisfying $R(\tau_t)=\rho_t$ for every $t\in(a,b)$. The Lean theorem specializes this equivalence to BKM with faithful inputs and outputs. [arXiv:2302.02341v1, Theorem 5.1](https://arxiv.org/pdf/2302.02341v1#page=20)

**Fixed-reference Petz recovery.** For any chosen $o\in(a,b)$, preservation is also equivalent to $R_{\rho_o,\Phi}(\tau_t)=\rho_t$ for every $t\in(a,b)$, using the unrotated Petz channel at that reference. [Lean equivalences](QuantumMonotoneMetrics/Recovery/BKMFamily.lean)

## Import and examples

```lean
import QuantumMonotoneMetrics

#check PetzClassification.normalizedMetricEquivResponse
#check PetzFullMetricFormula.metric_eq_sum_pairResponse
```

`QuantumMonotoneMetrics.Examples` provides the SLD, harmonic, Wigner–Yanase, and Kubo–Mori responses and their contractive metrics. The Fisher-normalized SLD metric `PetzStandardMetrics.buresMetric` is four times the usual Bures metric convention. At the same Pauli X tangent to `diag(3/4, 1/4)`, the library checks SLD squared length `4` and harmonic squared length `16 / 3`. [Examples](QuantumMonotoneMetrics/Examples.lean) · [Qubit calculation](QuantumMonotoneMetrics/Examples/Qubit.lean)

The formalization note maps the classification, recovery proofs and examples to their Lean declarations. [Formalization note](docs/formalization.md)

## Build and verification

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The lockfile specifies the Lean 4.35.0 dependency set, including Mathlib, Physlib and the compatible [classical Čencov library](https://github.com/abenenson/cencov-petz).

```sh
lake exe cache get
bash scripts/check.sh
```

The check builds the package with warnings fatal, runs the scoped linters, audits transitive axioms, and checks an imported client. The client applies the Kraus lift of a classical Markov kernel from two to three levels and checks the Petz bound on a noncommuting tangent. It also uses the fixed-reference Petz equivalence to recover a differentiable qubit family after a channel attaches a faithful qubit. To build it as a separate Lake project, run `lake update` and `lake build --wfail` from `examples/consumer`. Its configuration uses the checkout two directories above it. [Client](examples/consumer/Consumer.lean)

The formalization is distributed under Apache-2.0. [License](LICENSE) · [Notices](NOTICE.md) · [Citation](CITATION.cff)
