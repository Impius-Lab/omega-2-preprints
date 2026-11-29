# Fast Multiplication in Taft Hopf Algebras, Non-Solvable Projective Wreath Constructions, and Fiber-Untwisting Barriers for Group-Theoretic Matrix Multiplication

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637810.svg)](https://doi.org/10.5281/zenodo.24637810) · **Permanent Zenodo Record:** [`https://doi.org/10.5281/zenodo.24637810`](https://doi.org/10.5281/zenodo.24637810)

**Author:** Houssem Aguentil (`Aguentil H.`) — Impius-Lab (`2aghous94@gmail.com`)
**Date:** November 2026
**MSC 2020:** Primary `68Q17`, `16T05`, `20C15`; Secondary `15A69`, `20B20`, `20D15`, `05B10`

---

## Overview

This directory contains the self-contained LaTeX source, bibliography, compiled PDF preprint, arXiv source bundle, and zero-dependency Python 3.12 verification suite for Paper 3 of the algebraic complexity preprint trilogy:

1. **Taft Hopf Algebra Quiver Isomorphism, $O(n^{\omega+o(1)})$ Complexity, and Strict Alder–Strassen Separation (`Section 3`)**:
   - Explicit Fourier-idempotent isomorphism over any field $\mathbb{F}$ containing a primitive $n$-th root of unity $\omega_n$ ($\mathrm{char}(\mathbb{F}) \nmid n$) between the $n^2$-dimensional pointed Taft Hopf algebra $\mathrm{Taft}_n = \langle g, x \mid g^n = 1,\, x^n = 0,\, gx = \omega_n xg\rangle$ and a $\{0,1\}$ carry-truncated cyclic quiver algebra $\mathrm{Quiv}_n$, together with a two-term toric degeneration from $\langle n,n,n\rangle$ proving $\underline{R}_{\mathbb{F}}(T_{\mathrm{Taft}_n}) \le \underline{R}_{\mathbb{F}}(\langle n,n,n\rangle)$ and $R_{\mathbb{F}}(T_{\mathrm{Taft}_n}) \le 2\,R_{\mathbb{F}}(\langle n,n,n\rangle)$ whenever $|\mathbb{F}^\times| > n$ (and unconditionally for $n \in \{2,3,4\}$).
   - Exact Sweedler border-rank separation $\underline{R}_{\mathbb{F}}(T_{\mathrm{Taft}_2}) = 5 < 6 = R_{\mathbb{F}}(T_{\mathrm{Taft}_2})$ ($\mathrm{char}(\mathbb{F}) \neq 2$), symbolic Winograd-elimination proof that $R_{\mathbb{F}}(T_{\mathrm{Taft}_3}) \in \{16, 17, 18\}$ strictly exceeds the Alder–Strassen lower bound $2n^2 - n = 15$ over every field containing $\omega_3$ (including $\mathbb{F}_4$ in characteristic $2$), unimodular ($|\det_{\mathbb{Z}}| = 1$) Koszul border-rank bounds $\underline{R}_{\mathbb{F}}(T_{\mathrm{Taft}_3}) \in [12, 17]$, and progression-free diagonal capacity $z_c(T_{\mathrm{Taft}_{5^d}}) = \Omega(n^{2\ln 3/\ln 5 - o(1)}) = \Omega(n^{1.3652 - o(1)})$.

2. **Mackey–Pigeonhole Stabilizer Drop, Non-Solvable Zappa–Szép Wreaths, and Fixed-Base Sub-Strassen Constructions (`Sections 4–5`)**:
   - Twisted missing-residue triple product family $\langle 2(n-1), n, 2\rangle$ in $\mathbb{Z}_n \wr S_2$ of volume $4n(n-1) > (7n^2 - 3n)/2 = R_{\mathbb{C}}(T_{\mathbb{C}[\mathbb{Z}_n \wr S_2]})$ for $n \ge 6$, $s = 1$ leg-surjectivity lockout, and central Salem–Spencer $s \ge 2$ lifts.
   - Exact Bell set-partition falling-factorial polynomial formula for $P_{\mathbb{Z}_n \wr_\Omega G_0}(\alpha) = \sum_{\rho \in \mathrm{Irr}(G)} d_\rho^\alpha$, alternating saturation threshold $n \le m - 2$ ($20.69\times$ $P_G(3)$ drop on $\mathbb{Z}_2 \wr A_7$), $\frac{1}{3}|\mathrm{PGL}(2,q)|$ maximum-degree law on $\mathbb{Z}_2 \wr_{\mathbb{P}^1(\mathbb{F}_q)} \mathrm{PGL}(2,q)$ for $q \in \{4,5,7,8,9\}$ with sharp $q = 9 \to 11$ transition on $\mathrm{PSL}(2,11)$, infinite Borel–Singer Zappa–Szép factorizations $\mathrm{PGL}(2,q) = B_q \cdot C_{q+1}$ (simple $\mathrm{PSL}(2, 2^k)$), and exhaustive $501$-subgroup Zappa–Szép indecomposability of $A_6 \cong \mathrm{PSL}(2,9)$.
   - At fixed tiny base $n = 10$, a single orbit-folded triple in $\mathbb{Z}_{10} \wr_{\mathbb{P}^1(\mathbb{F}_{23})} \mathrm{PSL}(2,23)$ achieves $\omega_{\mathrm{CKSU}} \le 2.798264 < 14/5 < \log_2 7$ and $s_0 = 9$ folded orbits in simple $\mathbb{Z}_{10} \wr_{\mathbb{P}^1(\mathbb{F}_{32})} \mathrm{PSL}(2,32)$ achieve $\omega_{\mathrm{CKSU}} \le 2.771368 < \log_2 7$ (converging along $q_k = 2^{2k+1}$ to $\log_8(4000/27) \approx 2.40363226$), whereas the matched symmetric wreath $\mathbb{Z}_{10} \wr S_{24}$ ($d_{\max} \approx 2.837 \times 10^{20}$) has an empty feasible set across all $\beta \ge 2$.

3. **Universal Diagonal-Sheet Fiber Untwisting and Regular-Orbit Cancellation Barrier (`Section 6`)**:
   - Universal coset fiber untwisting for arbitrary normal-abelian extensions $1 \to \tilde{A} \to \mathcal{G} \to \tilde{Q} \to 1$ and Two-Scale Fiber Split barring bounded-index wreath powers $(\mathbb{Z}_{n_j} \wr S_m)^{r_j}$ from $\omega = 2$ relative to pure abelian groups.
   - Universal Diagonal-Sheet Fiber-Untwisting Theorem bounding $\sum_k (a_k b_k c_k)^\tau \le |G_0|^2 M_\tau(\tilde{A})$ across all semidirect products $\tilde{A} \rtimes G_0$ (sharp exponent $2$), collapsing shared-coset Zappa–Szép and full-$G_0$ orbit-folded constructions to $|G_0|^{\beta-1} M_{\beta/3}^{\mathrm{STPP}}(\tilde{A})$, paired with regular-orbit dominance on $\mathbb{P}^1(\mathbb{F}_q)$ ($|\mathrm{Fix}(g)| \le 2$) and Two-Stratum Amplification along $q + n_q \to \infty$ to prove $\omega_{\mathrm{ab}}^{\mathrm{STPP}} \le \liminf_{q + n_q \to \infty} \omega_{\mathrm{CKSU}}^{\mathrm{ZS/fold}}(\mathbb{Z}_{n_q} \wr_{\mathbb{P}^1(\mathbb{F}_q)} G_0(q)) \le \omega_{\mathrm{puzzle}}^{\mathrm{CKSU}} < 2.41$.

4. **Unbounded-Nilpotency $p$-Groups, Unitriangular Super-$|G|$ $\mathrm{TPP}$s, and Iterated Subnormal Pinch (`Section 7`)**:
   - Self-contained Taussky classification and closed-form character-degree polynomial $P_G(\alpha) = 4 + (2^{k-2} - 1)2^\alpha$ for maximal-class $2$-groups ($D_{2^k}, Q_{2^k}$ for $k \ge 3$; $SD_{2^k}$ for $k \ge 4$), non-normal abelian coset untwisting ($[G : A]^3 M_\tau(A)$), cohomology-free non-split normal sheet untwisting ($|G/H|^2 M_\tau(H)$ via the transversal $2$-cocycle $\lambda(x, u) = g_{xu}(g_x g_u)^{-1} \in H$, barring bounded-abelian-index powers $(D_{2^k})^{r_k}, (Q_{2^k})^{r_k}, (SD_{2^k})^{r_k}$ from $\omega = 2$ against $C_0^{r_k}|G_k|^{r_k}$), and exhaustive $157$-pair order-$8$/$16$ census ($D_{16} = 20$ at $\langle 5,2,2\rangle$ vs. $Q_{16} = SD_{16} = 16$).
   - Iterated Sylow wreath master recurrence $P_{W_k(p)}(\alpha) = p^{\alpha-1} P_{W_{k-1}(p)}(\alpha)^p + (p - p^{\alpha-1})P_{W_{k-1}(p)}(p\alpha)$ ($d_{\max}(W_k(2)) = \frac{1}{4}|W_{k-1}(2)|$ for $k \ge 3$ vs. $|W_{k-1}(p)|$ for $p \ge 3$, $\mu_{\mathrm{ab}}(W_k(p)) = |W_{k-1}(p)|$, $k(W_k(2)) < 2^{2^{k-1}}$, $k(W_k(3)) < 3^{7\cdot 3^{k-3}}$) and characteristic-free symplectic proof of Schur's $|A_{\max}(\mathrm{UT}(d,\mathbb{F}_p))| = p^{\lfloor d^2/4\rfloor}$, $d_{\max} = \iota_{\mathrm{ab}} = \mu_{\mathrm{ab}} = p^{\lfloor(d-1)^2/4\rfloor}$, and closed-form Higman–Isaacs polynomials $P_{\mathrm{UT}(d,\mathbb{F}_p)}(\alpha)$ ($d = 3, 4, 5$).
   - Three explicit super-$|G|$ twisted $\mathrm{TPP}$ families: hyperbolic-center $\langle 3p-4, p, p\rangle$ (unique global maximum $\langle 5,3,3\rangle = 45 > 43$ across all $89$ shapes of $\mathrm{Heis}_3$) and Paley-clique $\langle |C|p, p, p\rangle$ (reaching $5|\mathrm{Heis}_{61}| = 1{,}134{,}905$) in $\mathrm{Heis}_p = \mathrm{UT}(3,\mathbb{F}_p)$, plus an anisotropic norm-form $\langle p^3, p^2, p^2\rangle$ of superlinear volume $p^7 = |\mathrm{UT}(4,\mathbb{F}_p)|^{7/6}$ in $\mathrm{UT}(4,\mathbb{F}_p)$ across all primes $p \ge 2$.
   - Iterated Subnormal Sheet-Untwisting Inequality $M_\tau(G) \le [G : A]^2 M_\tau(A)$ along any subnormal series onto abelian $A$ (giving $M_\tau(G) \le \mu_{\mathrm{ab}}(G)^2 M_\tau(A_{\max})$ for all finite nilpotent groups, sharp exponent $2$), Witt lower-central index decay $\theta_{\mathrm{ab}}(F_{m,c,p}) \to 0$, and complete $14$-family nilpotent/solvable escape pinch ($5 + 7 + 2 = 14$, $0$ nilpotent survivors).

---

## Directory Contents

- `main.tex` — Self-contained `amsart` LaTeX manuscript (`38` pages).
- `references.bib` — Primary-source BibTeX database (`43` entries).
- `taft_hopf_wreath_barriers.pdf` — Compiled PDF manuscript.
- `verify_paper3.py` — Standalone 100% pure Python 3.12 standard-library verification and mutation-testing script (`0` third-party dependencies).
- `arxiv_paper3.tar.gz` — Ready-to-upload arXiv source archive (`main.tex`, `main.bbl`, `references.bib`, `verify_paper3.py`).

---

## Standalone Verification & Compilation

### 1. Run all 12 mathematical verification suites (`~23 s`, pure Python 3.12 stdlib)
```bash
python verify_paper3.py
```

### 2. Run the 24-mutation adversarial self-test (`--selftest`)
```bash
python verify_paper3.py --selftest
```

### 3. Compile the PDF manuscript
```bash
tectonic main.tex
```
