# Paper 7 — Zero-Trust Bit-Vector LRAT Certification of Bound-Aware Post-Quantum NTT and STARK Small-Field Kernels

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Classification:** Cryptographic Engineering / Post-Quantum Cryptography & Formal Verification (`IACR ePrint`, `cs.CR`, `cs.LO`)

## Summary

This paper establishes exact, one-integer-sharp arithmetic correctness boundaries and zero-trust bit-vector LRAT certificates for bound-aware post-quantum NTT and STARK small-field kernels:

- **Zero-Trust BV-LRAT Ledger (`19` Kernels, `7` Negative Controls):** Certifies `19` machine-level kernels across `ML-KEM` (`8`), `ML-DSA` (`4`), and STARK fields (`7`) using `AXIOM v12.2.0` (`CaDiCaL` + RUP-only LRAT checker): `204,833` variables, `657,644` clauses, `836,500` RUP steps, `0` RAT steps, `0` SMT solver calls, and `5,040,782` us (`5.04 s`) total checking time across `3` source modules (`7,936` B), verified by `7` live fail-closed tamper controls (`6` `E0330` sharp boundary rejections + `1` `E0331` BLAKE3 binary-IR hash rejection).
- **NIST FIPS 203 `ML-KEM` ($`q = 3,329`$) & FIPS 204 `ML-DSA` ($`q = 8,380,417`$):** Proves exact one-integer-sharp validity intervals for Barrett, Montgomery, and split-limb signed Plantard ($`l = 16, \alpha = 3`$), including the `65,535`-integer discrete Plantard lower-bound extension to `[-1,527,254,272, 2,549,612,543]`, the `-1,665` arithmetic floor-shift asymmetry (`c = 2,357,137,410`), exact `7`-layer ML-KEM lazy envelopes ($`9q \le 32,767 < 10q`$, sum-only INTT requiring two Barrett layers `(2, 5)`), sharp ML-DSA Montgomery `[-17,996,808,479,301,632, 17,996,808,470,921,215]`, unique minimal full-`i32` centered Barrett shift `s = 53` (`m = 1,074,791,297`), and `8`-layer ML-DSA tightness ($`256q \le 2^{31} - 1 < 257q`$).
- **STARK Fields, `VGF2P8AFFINEQB` $`\mathbb{F}_{2^{64}}`$, & Contextual Audits:** Certifies `M31` and `BabyBear` signed-`62` non-overflow bounds ($`2P^2 < 2^{63} - 1`$), the sharp `BabyBear` Montgomery domain $`x < P(2^{32} + 1)`$, Rank-`7` `QM31` and `BabyBear^4` quartic multipliers (`-22.22%` vs. Karatsuba-`9`), and Plonky3's `VGF2P8AFFINEQB` $`\mathbb{F}_{2^{64}}`$ repeated squaring ($`K \in \{3, 6, 12, 24\}`$) with Itoh-Tsujii inversion; closes the stated kernel verification gap of `pqc-mlir` (`arXiv:2612.14665v1`) and independently verifies Gupta's (`arXiv:2610.30383v3`) forward-NTT twiddle-perturbation rank ceilings over $`\mathbb{F}_{3329}`$ and $`\mathbb{F}_{8380417}`$.

## Files

- `main.tex` & `references.bib` — self-contained manuscript source.
- `pqc_stark_bv_lrat.pdf` — compiled PDF (`Tectonic 0.17.0`, `18` pages).
- `arxiv_paper7.tar.gz` — clean submission source tarball (`main.tex`, `main.bbl`, `references.bib`).
- `verify_paper7.py` — standalone zero-dependency Python 3.12+ verifier reproducing all FIPS 203/204 reduction and NTT/INTT bounds, STARK Rank-7 and `VGF2P8AFFINEQB` $`\mathbb{F}_{2^{64}}`$ identities, `pqc-mlir` arithmetic checks, Gupta sparse modular Gaussian elimination, embedded `AXIOM v12.2.0` module/receipt/tamper checks, and a `26`-mutant fail-closed `--selftest` suite.

## Verification

```bash
python3 verify_paper7.py
python3 verify_paper7.py --selftest
```
