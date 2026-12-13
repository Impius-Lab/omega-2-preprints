# Paper 7 (v2) — Zero-Trust Bit-Vector LRAT Certification of Bound-Aware Post-Quantum NTT and STARK Small-Field Kernels

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25151348.svg)](https://doi.org/10.5281/zenodo.25151348)

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Classification:** Cryptographic Engineering / Post-Quantum Cryptography & Formal Verification (`IACR ePrint`, `cs.CR`, `cs.LO`)
**Version:** v2 (December 2026; permanent Zenodo concept DOI `10.5281/zenodo.25151348`)

## Summary

This expanded second version establishes exact, one-integer-sharp arithmetic correctness boundaries and zero-trust RUP-only bit-vector LRAT certificates across `63` production post-quantum NTT, STARK small-field, binary-field SIMD, HQC, and symmetric S-box kernels:

- **Unified Zero-Trust BV-LRAT Ledger (`63` Kernels, `314` Obligations, `17` Negative Controls):** Certifies `61` live bit-vector kernels across `5` `AXIOM v12.2.0` source modules (`46,100` B total: `ML-KEM` `8`, `ML-DSA` `4`, Prime-Field STARK `7`, `Plonky3 PR #2609` `20`, Binary-Field SIMD/Flock/HQC/`AES-66` `22`) plus `2` raw-CNF $`\mathbb{F}_{2^4}`$ lower-bound proofs (`inv16_5out`, `inv16_6out`): `337,986` variables, `1,093,115` original clauses, `3,063,400` RUP steps, `0` RAT steps, `0` SMT solver calls, and `13,277,363` us (`13.28 s`) live trusted checking time, backed by `17` live fail-closed negative controls (`14` single-unit boundary/logic rejections + `3` BLAKE3 IR/bundle digest mismatches).
- **NIST FIPS 203 `ML-KEM` ($`q = 3,329`$) & FIPS 204 `ML-DSA` ($`q = 8,380,417`$):** Proves exact one-integer-sharp validity intervals for Barrett, Montgomery, and split-limb signed Plantard ($`l = 16, \alpha = 3`$), including the `65,535`-integer discrete Plantard lower extension `[-1,527,254,272, 2,549,612,543]`, the `-1,665` arithmetic floor-shift asymmetry (`c = 2,357,137,410`), exact `7`-layer ML-KEM lazy envelopes ($`9q \le 32,767 < 10q`$, sum-only INTT requiring two Barrett layers `(2, 5)`), sharp ML-DSA Montgomery `[-17,996,808,479,301,632, 17,996,808,470,921,215]`, unique minimal full-`i32` centered Barrett shift `s = 53` (`m = 1,074,791,297`), and `8`-layer ML-DSA tightness ($`256q \le 2^{31} - 1 < 257q`$).
- **Prime-Field STARKs & `Plonky3 PR #2609`:** Certifies `M31` and `BabyBear` signed-`62` non-overflow bounds ($`2P^2 < 2^{63} - 1`$), the sharp `BabyBear` Montgomery domain $`x < P(2^{32} + 1)`$, and Rank-`7` `QM31` and `BabyBear^4` quartic multipliers (`-22.22%` / `[-22.23, -22.22]%` vs. Karatsuba-`9`). For `Plonky3 PR #2609`'s branch-free `from_monty`, proves the universal Proth--Monty31 equivalence $`P(P-2) + 1 \equiv 0 \pmod{2^{32}} \iff 2^{16} \mid (P - 1)`$ (one-bit sharp at $`v_2(P-1) = 15`$, residue $`2^{30}`$) and the exact $`2/2^{32}`$ release-mode canonicality dichotomy returning non-canonical $`P`$ instead of `0` on literally $`\{P, 2P\}`$ for both `BabyBear` and `KoalaBear` (`20` composable byte-split NAF LRAT proofs, `562,527` RUP steps).
- **Binary-Field SIMD (`Plonky3`/`Flock`), Unique HQC Pascal Root & Flat `AES-66`:** Certifies Plonky3's `VGF2P8AFFINEQB` $`\mathbb{F}_{2^{64}}`$ repeated squaring ($`K \in \{3, 6, 12, 24\}`$) and all `4` remaining binary-field SIMD production modules (`6` Rust files @ `43c843ce`: Wiedemann towers $`\mathbb{F}_{2^{32,64,128}}`$, folded `PCLMULQDQ` reductions, subfield `GFNI` additive NTT butterflies, and Flock byte-sliced `Poly192` folding). Proves $`y = \mathtt{0x03} = x + 1`$ (upper-triangular Pascal matrix, packed `GFNI` constant `0xffaacc88f0a0c080`) is the unique involutory root ($`T^2 = I`$) conjugating HQC $`\mathtt{0x11d} \leftrightarrow \mathtt{0x11b}`$ across all `65,536` pairs, halving `GFNI` constant register pressure `2 -> 1`. Certifies flat `AES-66` (`66` `VPTERNLOGD` gates, depth `20`, `11/66` arity $`\le 2`$, `[-41.60, -41.59]%` vs. `113`, `9,376` RUP) and exact core lower bounds `inv16_5out = 8` and `inv16_6out = 9` (`1,484,910` RUP; `24` binary/symmetric proofs totaling `1,664,373` RUP).
- **Contextual Audits (`pqc-mlir`, Gupta, `FastBool` & `GLLY26`):** Closes the stated modular-arithmetic verification gap of `pqc-mlir` (`arXiv:2612.14665v1`), verifies Gupta's (`arXiv:2610.30383v3`) forward-NTT fault rank ceilings over $`\mathbb{F}_{3329}`$ and $`\mathbb{F}_{8380417}`$ plus Power2Round erasure probability in $`(2^{-72}, 2^{-71})`$, proves exact `2/3/3` minimal `FastBool` (`ePrint 2026/3264`) $`2P`$ wraparound counts via Fermat's two-squares theorem (`Goldilocks: 2`, `BabyBear: 3` via $`79 \parallel 8P+2`$, `KoalaBear: 3` via $`27{,}827 \parallel 8P+2`$), and verifies `GLLY26` (`ePrint 2026/3253`) depth-`1` DFT-pattern group convolutions (`2n - 1` scalar multiplications for $`n \in \{8, 16, 32\}`$).

## Files and Checksums

| File | Bytes | SHA-256 | Description |
| --- | ---: | --- | --- |
| `pqc_stark_bv_lrat.pdf` | 299,584 | `c3a96cd5f828979e48e0a5bc0d4e26e7e232036f16912dbe886847c39209a9ee` | Compiled 26-page v2 PDF (`Tectonic`, `0` warnings) |
| `main.tex` | 108,865 | `4f22c58a7a547e423fa97791f3f2c6f4108077f0054154dcef576555fd2cb6aa` | Self-contained LaTeX manuscript source (`13/13` prose lint) |
| `references.bib` | 8,727 | `6222ef766c62600b8bc8ada51876c723653da512b587b726b22654c957a0eddd` | Complete BibTeX bibliography (`25` references) |
| `arxiv_paper7.tar.gz` | 41,711 | `615e8d8d340ac3f85e09d5e142660202dd113757dd1c726e871708cb14e6b096` | Deterministic submission tarball (`main.bbl`, `main.tex`, `references.bib`) |
| `verify_paper7.py` | 143,005 | `049b002736f3ba244a53979e98650effbd36833bb856be9e7a36b57b5cb6989e` | Zero-dependency Python 3.12+ verifier (`0` AST floats, `63/63` `main.tex` parity, `43/43` `--selftest` mutants) |

## Verification

Run the zero-dependency Python 3.12+ verification suite (~3.5 s default, ~8.5 s with `--selftest`):

```bash
python3 -B -W error verify_paper7.py
python3 -B -W error verify_paper7.py --selftest
```
