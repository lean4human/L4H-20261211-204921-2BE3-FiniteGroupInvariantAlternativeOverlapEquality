# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equality of overlap functions for a finite group and an invariant alternative

## Original statement

    For real $s$, define the finite-copy logarithmic overlap, the unrestricted logarithmic overlap, and the asymptotic logarithmic overlap by
    $$
    \psi_n(s)=\log\operatorname{Tr}\!\left(\rho_{0,n}^{\,s}\rho_{1,n}^{\,1-s}\right),\qquad
    \psi^\circ(s)=\log\operatorname{Tr}\!\left(\rho_0^{\,s}\rho_1^{\,1-s}\right),\qquad
    \psi(s)=\lim_{n\to\infty}\frac{\psi_n(s)}{n}.
    $$
    The last expression is defined wherever its extended real limit exists. For every group, representation, and pair of states satisfying the assumptions, does $\psi(s)=\psi^\circ(s)$ hold for every $s$ in the domain of $\psi$? Lemma Three dot One guarantees that this domain contains $[0,2]$ under these assumptions.

## Source or original work

    Fumio Hiai, Milán Mosonyi and Masahito Hayashi, Quantum hypothesis testing with group symmetry, Journal of Mathematical Physics, volume 50, article 103304, 2009. DOI 10.1063/1.3234186. Final paragraph of Section Seven on page twenty-seven. The authors conjecture equality of the asymptotic and unrestricted overlap functions when the group is finite and the alternative state is invariant.

## Definitions and assumptions

    Let $G$ be any finite group and $u$ a unitary representation of $G$ on a finite-dimensional complex Hilbert space $H$. Let $\rho_0$ and $\rho_1$ be density matrices on $H$, meaning positive semidefinite matrices of trace one. The alternative state $\rho_1$ is invariant under $G$, so $u_g\rho_1u_g^*=\rho_1$ for every $g\in G$.
    
    For $k\in\{0,1\}$ and every positive integer $n$, define the averaged density matrix on $H^{\otimes n}$ by
    $$
    \rho_{k,n}=\frac{1}{|G|}\sum_{g\in G}u_g^{\otimes n}\rho_k^{\otimes n}(u_g^{\otimes n})^*.
    $$
    Define real powers by applying the power function to the eigenvalues, with $0^s=0$ for every $s\in\mathbb R$. In particular, $\rho^0$ is the support projection. Use the extended real convention $\log 0=-\infty$.
