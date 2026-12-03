# Statements and scope

Let $T\gt0$ and let $f_0$ be a nonnegative compactly supported $C^1$ probability density on $\mathbb R^6$. Start the particles independently with density $f_0$, independently of the standard Brownian motions driving their velocities. The interaction is the repulsive force $K(x)=x/|x|^3$ away from the origin, with the usual $1/N$ mean-field normalization and self-interaction omitted. The vanishing diffusion coefficient is $\nu_N$, with noise amplitude $\sqrt{2\nu_N}$.

With $J_N=\log N$ and $L_N=\log(N^{2/3}\nu_N)$, the two main results assume positive $\nu_N\to0$ and respectively that the lower limit of $L_N/J_N^{1/2}$ or $L_N/J_N^{1/3}$ exceeds a threshold depending on $T,f_0$. The constants in the path and tagged estimates are chosen before the diffusion sequence, for fixed $T,f_0$. The path quantities use $C([0,T];\mathbb R^6)$ with the supremum norm; the empirical $W_1$ estimate at individual times uses the Euclidean phase-space metric. The upper bound on both squared path errors is
```math
C_{T,f_0}\exp\bigl(-\min\{\log(1/\nu_N), L_N\}/100\bigr).
```
This bound holds eventually in $N$ for each family of particle systems covered by the assumptions. The empirical phase-space estimate is convergence to zero of the expectation of the supremum in time of $W_1$, not a separate quantitative $W_1$ rate.

The corollaries give the same conclusions for $\nu_N=N^{-\delta}$ with fixed $0\lt\delta\lt2/3$, and for $\nu_N=N^{-2/3}\exp(\ell_N)$ with $\ell_N/\sqrt{\log N}\to\infty$ and $\ell_N/\log N\to0$. They are two cases of one corollary in the source.

In the end-to-end statements, the classical solution is unique for nonnegative time within the explicitly defined $C^1$ solution class with locally bounded support. The characteristic flow is unique on $[0,T]$ in its stated class. The proof uses a Lean formalization of the repulsive part of the classical well-posedness theorem sufficient for this application. The end-to-end statements preserve all four original conclusions and the launch and diffusion qualifications.

The results do not assert convergence at zero noise, for arbitrary smaller positive diffusion, for other dimensions or interaction laws, or at infinite times. They do not assert a necessity or sharpness theorem. The Lean types are authoritative; this page is a guide to them.

