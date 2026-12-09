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

## Source attribution

Authors: Artur O. Lopes, Elismar R. Oliveira

Location: arXiv:2611.13904v1, Theorem 26 (p. 23) and Example 45 (p. 31) imply the disproof for the fixed classical equilibrium. The broader question is in §8, final paragraph (p. 36). TrureTuring issue #30524 records the fixed-target formulation.

Registration kind: `written-result`

Artur O. Lopes and Elismar R. Oliveira, arXiv:2611.13904v1 (10 November 2026), Theorem 26 and Example 45, supply the pressure and entropy identities for the same binary law. Its deficit is zero and it is non-invariant, so it has positive Wasserstein distance from the classical equilibrium. TrureTuring issue #30524 records the precise formulation. The Lean refutation of that formulation is D5.S3.Entropy.LopesOliveiraWassersteinRefutation.result at revision 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5.

Previous manuscript commit: `db1f9f198aaf0db3339f1800ca773aa089842610`

## 中文题面

对每个整数 $d\ge 2$ 及单边全移位空间 $\Omega_d$ 上的每个实值 Hölder 势函数 $\phi$，固定 $\phi$ 的唯一经典平衡概率测度 $\mu_\phi$。是否存在有限实常数 $c=c(d,\phi)$，使得对 $\Omega_d$ 上的每个 Borel 概率测度 $\nu$ 都有
$$
W_1(\nu,\mu_\phi)\le c\,\sqrt{P_{\mathrm{ni}}(\phi)-h_{\mathrm{ni}}(\nu)-\int_{\Omega_d}\phi\,d\nu}\,?
$$

## 中文假设

设 $\Omega_d=\{1,\ldots,d\}^{\{1,2,\ldots\}}$，移位为 $(\sigma x)_i=x_{i+1}$，Borel $\sigma$-代数记作 $\mathcal F_d$。度量满足 $r(x,x)=0$，且当 $x\ne y$ 时 $r(x,y)=2^{-\min\{i\ge1:x_i\ne y_i\}}$。Hölder 连续性相对于 $r$ 而言。

记 $\mathcal M$ 为所有 Borel 概率测度，$\mathcal M_\sigma$ 为其中的移位不变测度。$\mu_\phi$ 是 $\int\phi\,d\rho+h_{\mathrm{KS}}(\rho)$ 在 $\rho\in\mathcal M_\sigma$ 上的唯一最大化测度，其中 $h_{\mathrm{KS}}$ 是该移位的 Kolmogorov–Sinai 熵。令 $I_j=\mathbf 1_{\{x_1=j\}}$，$p_j^\rho=\mathbb E_\rho[I_j\mid \sigma^{-1}\mathcal F_d]$，定义
$$
h_{\mathrm{ni}}(\rho)=-\int_{\Omega_d}\sum_{j=1}^d p_j^\rho(x)\log p_j^\rho(x)\,d\rho(x),
\qquad
P_{\mathrm{ni}}(\phi)=\sup_{\rho\in\mathcal M}\left(\int_{\Omega_d}\phi\,d\rho+h_{\mathrm{ni}}(\rho)\right).
$$
约定 $0\log 0=0$，条件期望以整个未来为条件。对 $\nu,\mu\in\mathcal M$，定义 $W_1(\nu,\mu)=\inf_{\pi\in\Pi(\nu,\mu)}\int_{\Omega_d\times\Omega_d}r(x,y)\,d\pi(x,y)$，其中 $\Pi(\nu,\mu)$ 是边缘分布分别为 $\nu$ 和 $\mu$ 的所有 Borel 概率耦合。
