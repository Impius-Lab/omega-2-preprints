# Orbit-Equivariant Vertex Switching, Unpooled Wreath-Orbit Eighth- and Sixteenth-Power Laser Certificates ($`\omega \le 2.371193407`$, $`\omega_{\ell^*=5} \le 2.371196091`$), and Rectangular Border-Apolarity Barriers for Coppersmith--Winograd Core Tensors

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637856.svg)](https://doi.org/10.5281/zenodo.24637856) · **Permanent Zenodo Record:** [`https://doi.org/10.5281/zenodo.24637856`](https://doi.org/10.5281/zenodo.24637856)

**Author:** Houssem Aguentil (Impius-Lab, `2aghous94@gmail.com`)
**MSC 2020:** Primary `68Q17`, `15A69`; Secondary `14N07`, `90C26`, `94A17`

---

## Overview

This archive contains the self-contained LaTeX monograph (`v4`), BibTeX bibliography, losslessly compressed dyadic certificate bundle (`OVP5` `v4`), and zero-dependency Python 3.12+ standard-library verification engine for the paper *Orbit-Equivariant Vertex Switching, Unpooled Wreath-Orbit Eighth- and Sixteenth-Power Laser Certificates ($`\omega \le 2.371193407`$, $`\omega_{\ell^*=5} \le 2.371196091`$), and Rectangular Border-Apolarity Barriers for Coppersmith--Winograd Core Tensors*:

- `main.tex`, `references.bib` (and `main.bbl` inside `arxiv_paper4.tar.gz`): LaTeX source and BibTeX database (`amsart`, `11pt`, `35` pages, zero overfull boxes, zero warnings).
- `combination_loss_eq_barriers.pdf`: Compiled `35`-page monograph PDF (`tectonic`).
- `l4_q5_dyadic.bin.zlib`: Losslessly compressed `OVP5` `v4` (`14,732,667` bytes = `14.050 MiB < 14.5 MiB`, SHA-256 `8169fbb06a42fe16c65bb566d9c67786320b6154a7a1186f705570427c499097`, `16` per-stream 4-plane byte-transposed `zlib(9)` integer streams, `2,070 / 4,590` exact-copy pointer bypasses, `24.9x` lossless compression of `> 350 MiB` raw Stage-4 JSON certificates against a `10.80 MiB` Shannon/LZMA2 entropy floor) dyadic rational certificate bundle ($`D = 2^{30}`$) containing:
  - Multi-`q` ($`q \in \{4, 5, 6\}`$) second-power ($`\ell^* = 2`$) Equation 11 certificates (`2.382181754`, `2.374326067`, `2.374539978`);
  - Classical symmetric fourth-power (`[VW12]`/`[LG14]`) baseline certificate at $`q = 5`$ (`<= 2.3729255`);
  - Unreduced `17,808`-parameter (`2,968` canonical Region-0) fourth-power ($`\ell^* = 3`$, $`CW_5^{\otimes 4}`$) certificate proving $`\omega \le 2\,371\,316\,817 / 10^9 = 2.371316817 < 2.371339`$ (`[ADV+25]`);
  - Stage-4 unconstrained sequence (`807,010` canonical / `4,842,060` `6`-region sequence parameters, `89.87%` `[ADV+25]` -> `[Dup+26]` gap capture) and full `6`-root-region $`B_8`$ wreath-orbit (`603,340` canonical / `3,620,040` `6`-region orbit parameters, `86/105` switched shapes, `0` ties, `89.72%` capture) eighth-power ($`\ell^* = 4`$, $`CW_5^{\otimes 8}`$) certificates proving:
```math
\omega \le \frac{37\,257\,141\,476\,211\,941\,245\,424\,602\,704\,028\,293}{15\,712\,400\,925\,169\,278\,302\,710\,900\,096\,011\,187} \le \frac{2\,371\,193\,407}{10^9} = 2.371193407
```
```math
\omega_{\mathrm{wreath}} \le \frac{18\,628\,576\,122\,205\,644\,920\,263\,815\,415\,066\,076}{7\,856\,201\,921\,318\,689\,380\,078\,882\,651\,122\,895} \le \frac{2\,371\,193\,652}{10^9} = 2.371193652
```
  - Stage-4 $`B_{16}`$ wreath-orbit (`B = 30` 2D `(parent Z, sym_split_asym)` Level-4 banks + `25,338` unpooled `c_zero4` boundary child overrides = `18,795,787` canonical / `112,774,722` `6`-region orbit parameters representing `5,207,789,652` unreduced sequence parameters across $`3^{16} = 43\,046\,721`$ ternary chunks in `3,261.5 MiB < 3.6 GiB` peak single-GPU VRAM, `382/465` switched shapes with `0` ties, slashing Stage-2's `83.33%` `Bank 7` bottleneck `21.51x` to `<= 3.87%` across `30/30` active banks, `88.22%` `[ADV+25]` -> `[Dup+26]` gap capture) sixteenth-power ($`\ell^* = 5`$, $`CW_5^{\otimes 16}`$) certificate proving:
```math
\omega_{\ell^*=5} \le \frac{626\,162\,500\,198\,939\,994\,110\,872\,800\,042\,013}{264\,070\,315\,648\,635\,703\,703\,222\,987\,553\,518} \le \frac{2\,371\,196\,091}{10^9} = 2.371196091
```
- `verify_paper4.py`: 100% standalone Python 3.12+ standard-library-only verifier (`0` third-party packages, `0` external imports) executing `18` end-to-end theorem gates (`P1`--`P10` for Part I, `Q1`--`Q8` for Part II) on one CPU thread plus a `25`-mutant fail-first `--selftest` (`25/25` live RED mutants `M01`--`M25`, including `M24` uncoupled single-shape isosceles switching failure and `M25` asymmetric 2D bank routing complement violation).
- `arxiv_paper4.tar.gz`: Deterministic `arXiv` submission source archive (`main.tex`, `main.bbl`, `references.bib`, `verify_paper4.py`, `l4_q5_dyadic.bin.zlib`, `README.md`).

---

## Reproduction Commands

Requires Python 3.12+ (standard library only) and a standard TeX engine (`tectonic` or `pdflatex` + `bibtex`):

```bash
# 1. Run all 18 standalone exact integer / rational theorem gates (exit 0):
python3 verify_paper4.py

# 2. Run the 25-mutant fail-first audit (25/25 caught RED, exit 0):
python3 verify_paper4.py --selftest

# 3. Compile the monograph PDF cleanly:
tectonic main.tex
```
