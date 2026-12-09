# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The fixed-classical-equilibrium Wasserstein extension of Lopes–Oliveira’s question

## Original statement

    For each integer $d\ge 2$ and each real Hölder potential $\phi$ on the one-sided full shift $\Omega_d$, fix the unique classical equilibrium probability $\mu_\phi$ for $\phi$. Does there exist a finite real constant $c=c(d,\phi)$ such that, for every Borel probability $\nu$ on $\Omega_d$,
    $$
    W_1(\nu,\mu_\phi)\le c\,\sqrt{P_{\mathrm{ni}}(\phi)-h_{\mathrm{ni}}(\nu)-\int_{\Omega_d}\phi\,d\nu}\,?
    $$

## Source or original work

    Lopes and Oliveira, arXiv:2611.13904v1, §8, p. 36, final paragraph. TrureTuring issue #30524 fixes the classical equilibrium as the target in their proposed extension.

## Definitions and assumptions

    The space is $\Omega_d=\{1,\ldots,d\}^{\{1,2,\ldots\}}$ with the shift $(\sigma x)_i=x_{i+1}$ and Borel $\sigma$-algebra $\mathcal F_d$. Its metric is $r(x,x)=0$ and $r(x,y)=2^{-\min\{i\ge1:x_i\ne y_i\}}$ for $x\ne y$. Hölder continuity is with respect to $r$.
    
    Let $\mathcal M$ be the Borel probabilities and $\mathcal M_\sigma$ the shift-invariant ones. The law $\mu_\phi$ uniquely maximizes $\int\phi\,d\rho+h_{\mathrm{KS}}(\rho)$ over $\rho\in\mathcal M_\sigma$, where $h_{\mathrm{KS}}$ is the Kolmogorov–Sinai entropy of the shift. With $I_j=\mathbf 1_{\{x_1=j\}}$ and $p_j^\rho=\mathbb E_\rho[I_j\mid \sigma^{-1}\mathcal F_d]$, set
    $$
    h_{\mathrm{ni}}(\rho)=-\int_{\Omega_d}\sum_{j=1}^d p_j^\rho(x)\log p_j^\rho(x)\,d\rho(x),
    \qquad
    P_{\mathrm{ni}}(\phi)=\sup_{\rho\in\mathcal M}\left(\int_{\Omega_d}\phi\,d\rho+h_{\mathrm{ni}}(\rho)\right).
    $$
    Here $0\log 0=0$, and the conditioning uses the entire future. For $\nu,\mu\in\mathcal M$, $W_1(\nu,\mu)=\inf_{\pi\in\Pi(\nu,\mu)}\int_{\Omega_d\times\Omega_d}r(x,y)\,d\pi(x,y)$, where $\Pi(\nu,\mu)$ is the set of all Borel probability couplings with marginals $\nu$ and $\mu$.
