# Sub-Quantum Geometric Rank on Tensor Powers, All-Field Subrank Gaps, and Collapse of Grassmannian Rank Loci

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637787.svg)](https://doi.org/10.5281/zenodo.24637787) · **Permanent Zenodo Record:** [`https://doi.org/10.5281/zenodo.24637787`](https://doi.org/10.5281/zenodo.24637787)

**Author:** Houssem Aguentil (`Aguentil H.`) — Impius-Lab (`2aghous94@gmail.com`)

**MSC 2020:** Primary `68Q17`, `15A69`; Secondary `14M12`, `14N07`, `20C30`

## Overview

This directory contains the self-contained LaTeX source, compiled PDF, arXiv submission archive, and zero-dependency exact verification suite for the paper *Sub-Quantum Geometric Rank on Tensor Powers, All-Field Subrank Gaps, and Collapse of Grassmannian Rank Loci*.

Let $\mathrm{GR}(T)$ denote the geometric rank of a $3$-tensor $T$ (Kopparty, Moshkovitz, and Zuiddam), which bounds border subrank via $\underline{Q}_{\mathbb{C}}(T) \le \mathrm{GR}(T) \le \operatorname{sr}_{\mathbb{C}}(T)$. On quantum-uniform $n\times n\times n$ tensors, multiplicative spectral functionals such as the balanced quantum functional $F^{\mathrm{bal}}(T) = F^{(1/3,1/3,1/3)}(T)$ and minimum quantum ceiling $F^{\min}(T) = \min_\theta F^\theta(T)$ yield only the trivial flattening bound $\underline{Q}_{\mathbb{C}}(T^{\otimes N}) \le n^N$. Studying the quantum-uniform $4 \times 4 \times 4$ bipartite partial-transpose tensor $CD_2$ alongside the general-$q$ cornerless and exceptional Coppersmith--Winograd level-$(1,1,2)$ constituent families $CD_q$ and $E_q$, higher determinantal rank loci, and $S_2$ Schur--Weyl decompositions, the paper establishes:

1. **All-Field Rank Separation and Sub-$F^{\min}$ Geometric Rank on $CD_q^{\otimes N}$:** Over every field $\mathbb{F}$ (including $\operatorname{char}(\mathbb{F}) = 2$), $\underline{R}_{\mathbb{F}}(CD_2) = 6 < 7 = R_{\mathbb{F}}(CD_2)$ and $Q_{\mathbb{F}}(CD_2) = 2 < 3 = Q_{\mathrm{toric}}(CD_2) = \mathrm{GR}(CD_2)$. For all $q \ge 2$ and $N \ge 1$, the constant partial-transpose skew-symmetrization algebra $\mathcal{N}_N$ has exact dimension $2^{N-1}$ ($\operatorname{char}(\mathbb{F}) \neq 2$), proving
   $$\underline{Q}_{\mathbb{C}}(CD_q^{\otimes N}) \;\le\; \mathrm{GR}(CD_q^{\otimes N}) \;\le\; (2q)^N - 2^{N-1} \;<\; (2q)^N \;=\; F^{\min}(CD_q^{\otimes N}) \;\le\; F^{\mathrm{bal}}(CD_q^{\otimes N}).$$
2. **Exact $N=2$, Tightened $N=3$, and Supermultiplicative $N=4$ Determinations on $CD_2^{\otimes N}$:**
   - At $N = 2$: $\mathrm{GR}(CD_2^{\otimes 2}) = 14 < 16$, $Q_{\mathbb{F}}(CD_2^{\otimes 2}) \le 13 < 14$ over every field $\mathbb{F}$, and
     $$Q_{\mathrm{coord}}(CD_2^{\otimes 2}) = 9 \;<\; Q_{\mathrm{toric}}^{S_2}(CD_2^{\otimes 2}) = 11 \;<\; Q_{\mathrm{toric}}(CD_2^{\otimes 2}) = 13.$$
   - At $N = 3$: determinantal stratification across all $495$ sorted partial-transpose rank $4$-tuples via an idempotent commutator fiber formula ($\dim = 2a_0 a_1$) proves $56 \le \mathrm{GR}(CD_2^{\otimes 3}) \le 60$ ($\ge 57$ across the open invertible-block locus, with $491$ of $495$ profiles $\ge 60$), while an explicit $51$-atom global $\mathbb{Z}[\varepsilon]$-lift certifies $Q_{\mathrm{toric}}(CD_2^{\otimes 3}) \ge 51$ and $\underset{\sim}{Q}_{\mathbb{F}}(CD_2) \ge 51^{1/3} > \sqrt{13} > 3$.
   - At $N = 4$: complete stratification across all $\binom{24}{8} = 735{,}471$ sorted partial-transpose rank $8$-tuples proves $197 \le \mathrm{GR}(CD_2^{\otimes 4}) \le 248$ ($197 > 196 = 14^2 = \mathrm{GR}(CD_2^{\otimes 2})^2$), while an explicit $181$-atom global $\mathbb{Z}[\varepsilon]$-lift certifies $Q_{\mathrm{toric}}(CD_2^{\otimes 4}) \ge 181 > 169 = 13^2 = Q_{\mathrm{toric}}(CD_2^{\otimes 2})^2$.
3. **General-$q$ $CD_q$, Exceptional $E_q$, and Entangled $E_q^{\otimes 2}$ Subrank Laws:** Across $q \ge 1$, $Q_{\mathrm{coord}}(CD_q) = \lfloor 4q/3 \rfloor$, $Q_{\mathrm{coord}}(E_q) = \max(q + 1, \lfloor 4q/3 \rfloor)$ (exhibiting a König phase jump $8 > 7$ at $q = 6$), $Q_{\mathbb{F}}(CD_q) \le 2q - 2$ ($q \ge 2$, pinning $Q_{\mathbb{F}}(CD_3) = 4$) and $Q_{\mathbb{F}}(E_q) \le 2q - 2$ ($q \ge 4$), $\mathrm{GR}(CD_q^{\otimes 2}) \in \{4q^2 - 3, 4q^2 - 2\}$, $\mathbb{Q}(i)$ Bell-pencil contractions on $E_q^{\otimes 2}$, and entangled two-copy toric subranks $Q_{\mathrm{toric}}(E_q^{\otimes 2}) = 4q^2 - 1 = 15, 35, 63, 99$ pinning $\mathrm{GR}(E_q^{\otimes 2}) \in \{4q^2 - 1, 4q^2\}$ ($2 \le q \le 5$; $\mathrm{GR}(E_1^{\otimes 2}) = 4$).
4. **Universal Grassmannian Collapse, Schur--Weyl Anatomy, and $15$-Tensor Complexity Atlas:** Projective Grassmannian rank-drop codimensions on $\mathrm{Gr}(2, V_1)$ fail zero-padding monotonicity ($3 < 4$), whereas their border-monotone repair $\mathrm{GR}_{k,r}(T)$ satisfies $\mathrm{GR}_{k,r}(T) + r \ge \mathrm{GR}(T)$ universally; the four active $S_2$ Schur--Weyl sectors of $CD_2^{\otimes 2}$ have exact geometric ranks $(9, 5, 5, 5)$; every subrank-optimal border degeneration of $\langle n,n,n\rangle^{\otimes 2}$ ($n \ge 3$) must break $S_2$-symmetry; and a $15$-tensor complexity atlas compares nine algebraic, geometric, and spectral invariants.

## Contents

- `main.tex` — Self-contained `amsart` LaTeX manuscript.
- `references.bib` — BibTeX bibliography.
- `geometric_rank_subquantum.pdf` — Compiled PDF manuscript.
- `verify_paper2.py` — Standalone exact verification suite (`12` theorem checks + `19` live `--selftest` mutations) written in 100% pure Python 3.12 standard library (`fractions`, `itertools`, `math`, `random`, `sys`, `time`; zero external packages).
- `arxiv_paper2.tar.gz` — Ready-to-upload arXiv source archive (`main.tex`, `main.bbl`, `references.bib`, `verify_paper2.py`).

## Reproducing All Checks and Compiling

Run the exact verification suite and its fail-first mutation self-test with any Python $\ge 3.10$ interpreter (no third-party packages required):

```bash
python3 verify_paper2.py
python3 verify_paper2.py --selftest
```

Compile the manuscript using `tectonic` (or `pdflatex` + `bibtex`):

```bash
tectonic main.tex
```
