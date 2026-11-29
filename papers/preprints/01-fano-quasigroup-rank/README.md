# Exact Tensor Rank, Border Rank, and Supermultiplicative Real Subrank of the Fano Steiner Quasigroup

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637760.svg)](https://doi.org/10.5281/zenodo.24637760) · **Permanent Zenodo Record:** [`https://doi.org/10.5281/zenodo.24637760`](https://doi.org/10.5281/zenodo.24637760)

**Author:** Houssem Aguentil (`Aguentil H.`) — Impius-Lab (`2aghous94@gmail.com`)

**MSC 2020:** Primary `68Q17`, `15A69`; Secondary `14N07`, `05B07`, `11R04`

## Overview

This directory contains the self-contained LaTeX source, compiled PDF, arXiv submission archive, and zero-dependency exact verification suite for the paper *Exact Tensor Rank, Border Rank, and Supermultiplicative Real Subrank of the Fano Steiner Quasigroup*.

Let $(P, \circ)$ be the $7$-element Steiner quasigroup on the Fano projective plane $\mathrm{PG}(2,2) = \mathbb{F}_2^3 \setminus \{0\}$ ($x \circ y = x + y$ for $x \neq y$ and $x \circ x = x$), with $7 \times 7 \times 7$ multiplication tensor $T_{\mathrm{Fan}}$ and $6 \times 6 \times 6$ mean-zero core $\bar{T}_{\mathrm{Fan}}$ ($M^{\otimes 3} T_{\mathrm{Fan}} = 49\, e_0^{\otimes 3} \oplus \bar{T}_{\mathrm{Fan}}$). The paper establishes:

1. **Exact Rank and Border Rank ($11$ and $10$) with Quadratic Duality ($\mathbb{Q}(\sqrt{5})$ and $\mathbb{Q}(\sqrt{2})$):** Via the punctured Walsh--Hadamard circuit decomposition $T_{\mathrm{Fan}} = W + \Delta_7$ ($R_{\mathbb{Q}}(W) = \underline{R}_{\mathbb{C}}(W) = 8$, $Q_{\mathbb{Q}}(W) = 6$, $Q_{\mathrm{coord}}(W) = 2$), $5$-slice skew-Koszul flattenings with nonvanishing Bareiss integer minors across all characteristics $\neq 2$ on $T_{\mathrm{Fan}}$ (and $\notin \{2, 7\}$ on $\bar{T}_{\mathrm{Fan}}$), explicit $C_3$-equivariant ($3+3+3+1=10$) golden-ratio Waring decompositions over $\mathbb{Q}(\sqrt{5})$, and explicit Sylow-$2$ $D_4$-equivariant ($4+4+1+1=10$) silver-ratio Waring decompositions over $\mathbb{Q}(\sqrt{2})$ (denominators coprime to $5$),
   $$R_{\mathbb{Q}(\sqrt{5})}(\bar{T}_{\mathrm{Fan}}) = R_{\mathbb{Q}(\sqrt{2})}(\bar{T}_{\mathrm{Fan}}) = R_{\mathbb{R}}(\bar{T}_{\mathrm{Fan}}) = R_{\mathbb{C}}(\bar{T}_{\mathrm{Fan}}) = \underline{R}_{\mathbb{C}}(\bar{T}_{\mathrm{Fan}}) = 10,$$
   $$R_{\mathbb{Q}(\sqrt{5})}(T_{\mathrm{Fan}}) = R_{\mathbb{Q}(\sqrt{2})}(T_{\mathrm{Fan}}) = R_{\mathbb{R}}(T_{\mathrm{Fan}}) = R_{\mathbb{C}}(T_{\mathrm{Fan}}) = \underline{R}_{\mathbb{C}}(T_{\mathrm{Fan}}) = 11.$$
2. **Rational Rank Bounds, Smooth $4$-Dimensional $\mathrm{VSP}(X_{\mathrm{Fan}}, 10)$ Geometry, Complete $179$-Subgroup $\mathrm{GL}(3,2)$ Galois Obstruction, and Characteristic-$2$ / Finite-Field Spectrum:** Explicit $12$-term rational, $11$-term $\mathbb{Q}(\sqrt{6})$, and parametric $11$-term $\mathbb{Q}(\sqrt{D(t_1)})$ symmetric Waring decompositions prove $R_{\mathbb{Q}}(\bar{T}_{\mathrm{Fan}}) \in [10, 12]$ and $R_{\mathbb{Q}}(T_{\mathrm{Fan}}) \in [11, 13]$ (with a $2$-adic valuation obstruction on symmetric $V_4^{\mathrm{cap}}$ $4+2+2+2+1=11$), while modular Macaulay and Waring-differential certificates prove that $X_{\mathrm{Fan}} \subset \mathbb{P}^5_{\mathbb{C}}$ is smooth and $\mathrm{VSP}(X_{\mathrm{Fan}}, 10)$ is smooth of exact dimension $60 - 56 = 4$ at both the $\mathbb{Q}(\sqrt{5})$ golden-ratio and $\mathbb{Q}(\sqrt{2})$ silver-ratio $\mathbb{Q}$-points. Subgroup lattice closure across all $179$ subgroups of $\mathrm{GL}(3,2)$ proves $R_{\mathbb{Q}}^{\mathrm{sym}, G}(\bar{T}_{\mathrm{Fan}}) \ge 11 > 10 = R_{\mathbb{C}}(\bar{T}_{\mathrm{Fan}})$ across all $108$ subgroups in $\{V_4^{\mathrm{cap}}, V_4^{\mathrm{star}}, D_4, S_3, A_4^{\mathrm{pt}}, A_4^{\mathrm{cap}}, S_4^{\mathrm{pt}}, S_4^{\mathrm{cap}}, C_7, F_{21}, \mathrm{GL}(3,2)\}$ ($R_{\mathbb{C}}^{\mathrm{sym}, G} \ge 14$ whenever $7 \mid |G|$). In characteristic $2$, exhaustive $2^{22}$ binary nullspace enumeration pins $R_{\mathbb{F}_2}^{\mathrm{sym}}(\bar{T}_{\mathrm{Fan}}) = 13$ and $R_{\mathbb{F}_2}^{\mathrm{sym}}(T_{\mathrm{Fan}}) = 14$ ($R_{\mathbb{F}_4}^{\mathrm{sym}}(\bar{T}_{\mathrm{Fan}}) \le 10$), Singer--Fourier transformation over $\mathbb{F}_8$ ($25$ unit atoms, $R_{\overline{\mathbb{F}}_2}(N_6) = R_{\mathbb{F}_2}(N_6) = 5 > 4$) establishes $R_{\mathbb{F}_8}(\bar{T}_{\mathrm{Fan}}) \in [9, 12]$ and $R_{\mathbb{F}_8}(T_{\mathrm{Fan}}) \in [10, 13]$, generic $\overline{\mathbb{F}}_2$ skew-Koszul flattenings cap at $9$ on $\bar{T}_{\mathrm{Fan}}$ ($10$ on $T_{\mathrm{Fan}}$), and three arithmetic splitting mechanisms yield exact $R_{\mathbb{F}_p}(\bar{T}_{\mathrm{Fan}}) = 10$ across $18 / 28$ primes $p \le 107$ (including doubly-inert $p = 107$).
3. **Single-Copy Free Subrank ($5 > 4$), Three-Copy Real Supermultiplicativity ($79 > 76$ and $149 > 140$), and Binomial Value Lift ($V_{\mathbb{C}}(T_{\mathrm{Fan}}) \ge 1 + \sqrt{19} > 2\sqrt{7}$):** Sylvester rank bounds, Macaulay slice-rank stratification, and an exact rational Newton--Kantorovich certificate establish $Q_{\mathbb{R}}(T_{\mathrm{Fan}}) = Q_{\mathbb{C}}(T_{\mathrm{Fan}}) = 5 > 4 = Q_{\mathrm{coord}}(T_{\mathrm{Fan}})$. Over a totally real degree-$16$ radical number field $K_{16} = \mathbb{Q}[r_1, s_3, u_3] \subset \mathbb{R}$, two- and three-copy Kronecker slack-transfer couplings and binomial direct-sum expansion of $(\Delta_1 \oplus \bar{T}_{\mathrm{Fan}})^{\otimes N}$ certify
   $$Q_{\mathbb{R}}(\bar{T}_{\mathrm{Fan}}^{\otimes 2}) \ge 19 > 16, \quad Q_{\mathbb{R}}(T_{\mathrm{Fan}}^{\otimes 2}) \ge 28 > 27 > 25, \quad Q_{\mathbb{R}}(\bar{T}_{\mathrm{Fan}}^{\otimes 3}) \ge 79 > 76,$$
   $$Q_{\mathbb{R}}(T_{\mathrm{Fan}}^{\otimes 3}) \ge 149 > 140, \qquad Q_{\mathbb{R}}(T_{\mathrm{Fan}}^{\otimes 4}) \ge 808 > 784 = 28^2,$$
   lifting Strassen's asymptotic subrank and value via $S_N = 2S_{N-1} + 18S_{N-2}$ to $V_{\mathbb{C}}(T_{\mathrm{Fan}}) \in [1 + \sqrt{19}, 7]$ ($1 + \sqrt{19} \approx 5.3588989 > 2\sqrt{7} \approx 5.2915026$), alongside the classification of all $63$ sum-free affine hyperplanes in $P^2$ ($14\, S_{28} + 49\, S_{24}$, $W_{18} \cong_{\mathbb{Q}} H_9 \oplus H_9$).

## Contents

- `main.tex` — Self-contained `amsart` LaTeX manuscript.
- `references.bib` — BibTeX bibliography.
- `fano_quasigroup_rank.pdf` — Compiled PDF manuscript.
- `verify_paper1.py` — Standalone exact verification suite (`23` theorem checks + `20` live `--selftest` mutations) written in 100% pure Python 3.12 standard library (`fractions`, `itertools`, `math`, `sys`, `time`; zero external packages).
- `arxiv_paper1.tar.gz` — Ready-to-upload arXiv source archive (`main.tex`, `main.bbl`, `references.bib`, `verify_paper1.py`).

## Reproducing All Checks and Compiling

Run the exact verification suite and its fail-first mutation self-test with any Python $\ge 3.10$ interpreter (no third-party packages required):

```bash
python3 verify_paper1.py
python3 verify_paper1.py --selftest
```

Compile the manuscript using `tectonic` (or `pdflatex` + `bibtex`):

```bash
tectonic main.tex
```
