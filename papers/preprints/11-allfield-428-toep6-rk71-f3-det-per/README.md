# Paper 11 — Unconditional All-Field Lower Bounds for $`\langle 4, 2, 8 \rangle`$ Matrix Multiplication, World-Record Binary Toeplitz Circuits, Artin–Schreier Multiplication, and Machine-Checked Characteristic-3 Determinant–Permanent Separations

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Classification:** Computational Complexity / Algebraic Geometry / Commutative Algebra (`cs.CC`, `math.AG`, `math.AC`)
**Zenodo DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25174222.svg)](https://doi.org/10.5281/zenodo.25174222)

## Summary

This preprint establishes unconditional all-field bilinear lower bounds for matrix multiplication, a new record binary Toeplitz circuit and characteristic-free spectral theory, an improved Artin–Schreier tower bound for finite-field multiplication, and the first machine-checked characteristic-$`3`$ determinant–permanent bilinear rank separations:

- **Unconditional All-Field Bilinear Matrix Multiplication Bounds:** Combines a universal all-field Cubic-Prolongation Cap (`Satz C`), Porteous determinantal classes, Gotzmann's persistence theorem, and `6` $`\mathbb{Z}`$-unimodular minors (`|det| = 1`) to close all `51/51` residual branches of $`\langle 4, 2, 8 \rangle`$ at $`r = 49`$ over *every* field $`K`$, proving $`50 \le R_K(\langle 4, 2, 8 \rangle) \le 51`$. Over $`\mathrm{Gr}(2, 5)`$, the Porteous obstruction reaches $`230\,\sigma_{3,3}`$ (vs. $`126\,\sigma_{3,3}`$), eliminating `96/112` branches of $`\langle 4, 2, 9 \rangle`$ at $`r = 55`$. Also certifies exact $`R_{\mathbb{F}_2}(\langle 3, 2, 16 \rangle) = 79`$ (`mask_sha256` prefix `dab13b42d35098f7`), the `11`-rung $`\langle 3, 2, m \rangle`$ staircase, and the exact $`\mathrm{Slope}_{165}`$ linear combination.
- **Binary Toeplitz Circuits (`TOEP6_RK71`, `71` ANDs), Riccati–Hamiltonian Spectrum & Artin–Schreier $`C_8 / \mathbb{F}_{16}`$:** Constructs `TOEP6_RK71` using `71` AND gates (`-7` ANDs vs. `78`, exhaustive verification over all `4,194,304` input pairs / `150,994,944` output bits, live `AXIOM v12.2.0` BV-LRAT proof of `72,102` RUP steps with `0` RAT), proves a characteristic-free Riccati–Hamiltonian spectral identity for $`\mathrm{Toep}_n`$ closing all `511/511` $`\mathrm{Toep}_5(\mathbb{F}_2)`$ cosets and exhibiting the $`n = 6`$ $`\Phi_9`$ counterexample (`0x7b5`), and establishes an Artin–Schreier $`C_8 / \mathbb{F}_{16}`$ construction beating Gathen–Shokrollahi (`T_{13} <= 56,487`, `T_{14} <= 120,159`).
- **First Machine-Checked Exact $`\mathbb{F}_3`$ Determinant–Permanent Separations:** Proves $`R_{\mathbb{F}_3}(\mathrm{per}_3) = 4 < 5 = R_{\mathbb{F}_3}(\det_3)`$ and $`R_{\mathbb{F}_3}(\mathrm{per}_4) = 8 < 12 = R_{\mathbb{F}_3}(\det_4)`$ via exact Glynn / Laplace witnesses and `8/8` RUP-only bit-vector LRAT certificates totaling `122,944` RUP steps (`195,046` grand total RUP steps across all `9` BV-LRAT proofs with `0` RAT steps and `0` SMT calls).
- **Comparative Algebraic-Transcendence Verification Notes:** Independently verifies the `1,431` Hoffman $`\{2, 3\}`$-words through weight `24` ($`d_{30} = 1,897`$), outward `Decimal(135)` brackets for the plastic constant $`\rho \in [1.324717957244746, 1.324717957244747]`$ and Machin $`\pi`$ convergents (`355/113` spike), and the `17`-challenge / `38`-theorem / `13`-module `openai/math` Family `382` inventory.

## Files

- `main.tex` & `references.bib` — self-contained `20`-page manuscript source (Sections 1–6 main mathematical body + Appendices A–C for raw BV-LRAT receipt digests, explicit Listing 1 `TOEP6_RK71` and matrix-multiplication witnesses, and primary-source / Family `382` ledgers; `23` references, pure LF).
- `allfield_428_toep6_f3_det_per.pdf` — compiled PDF (`Tectonic`, `20` pages, `0` warnings, `0` overfull/underfull boxes).
- `arxiv_paper11.tar.gz` — deterministic USTAR/gzip (`mtime=0`) arXiv submission archive containing `main.bbl`, `main.tex`, and `references.bib`.
- `verify_paper11.py` — standalone MIT-licensed, zero-dependency Python 3.12+ verifier (`0` AST floats, `< 2 s`) reproducing all Sections 2–5 theorems, receipt schemas, `main.tex` Listing 1 + headline-number parity, and a `39`-mutant `--selftest` suite.

## Inner Member & Deliverable SHA-256 Digests

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `main.tex` | `84,492` | `4049938608cabde3bad36ff569b373742a4bc4505021438af7daf72499842666` |
| `references.bib` | `7,996` | `76247829507cb9282c97f64ca9462aea2d491a02ea95212d83d2b7521b05d252` |
| `main.bbl` (packed inside `arxiv_paper11.tar.gz`) | `5,569` | `dde18e7013e8815b98a95d0cf754d898182a6ec29628cc8df2dee05fa1772c9e` |
| `allfield_428_toep6_f3_det_per.pdf` | `267,961` | `9191053706625d69312b656ab66ca8ecea9b753041d94314079f179bfede657b` |
| `verify_paper11.py` | `135,602` | `fe92edc4c216cd1f937d4815c6d6f097b834ec91071f4b911c0a033750f12d77` |

## Verification

```bash
python3 verify_paper11.py
python3 verify_paper11.py --selftest
```
