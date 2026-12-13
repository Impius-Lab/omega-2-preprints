# Paper 6 (v2) — Exact Ternary-Logic Gate Complexity of Ascon, All 28 Symmetric 4-Bit S-Boxes, and a Flat 66-Gate Depth-20 AVX-512 AES S-Box

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25010994.svg)](https://doi.org/10.5281/zenodo.25010994)

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Classification:** Cryptographic Engineering / Symmetric Cryptography (`IACR ePrint`, `ToSC`, `cs.CR`)
**Version:** v2 (December 2026; concept DOI `10.5281/zenodo.25010994`)

## Summary

This paper establishes exact `VPTERNLOGD` (AVX-512 3-input Boolean gate) complexities across the NIST SP 800-232 Ascon 5-bit S-box, Keccak's $`\chi_5`$ layer, and all 28 pairwise-distinct (30 named) symmetric 4-bit cryptographic S-boxes, while giving a flat 66-gate depth-20 FIPS 197 AES S-box and explicit ternary-logic brackets for three 5-bit APN bijections. Every lower bound and equivalence proof is certified by machine-checked RUP-only LRAT proofs (`158` proofs, `49,398,588` RUP additions, `12.47 GB` UNSAT LRAT, `0` RAT steps).

- **Ascon (`NIST SP 800-232`) & Keccak $`\chi_5`$:** Exact $`\mathrm{VPT}(\mathrm{Ascon}) = 9`$ at minimum possible depth `3` (`3 + 3 + 3` strictly unchained layers, `-47.06%` vs the standard `17`-operation formula), paired with a lossless `36`-shard $`r = 8`$ UNSAT LRAT refutation (`44,582` vars, `509,259` clauses, `22,488,128` RUP additions, `6.56 GB` LRAT, `75.02 s` checking). Keccak $`\chi_5`$ attains the bijection floor $`\mathrm{VPT}(\chi_5) = 5`$ at depth `1`.
- **Complete Exact 28-Box (30-Named) 4-Bit Atlas:** Specializing the four-way $`(I_{\mathrm{pre}}, R \cup I_{\mathrm{post}}, S)`$ DAG partition to $`(n, r) = (4, 7)`$ yields `25` disjoint canonical SAT shards, closing all 28 distinct (30 named, with exact aliases `MANTIS = Midori S_b0` and `LED = PRESENT`) 4-bit S-boxes with zero open entries and exact histogram:
  - $`r = 4`$ (`3` boxes): Prøst, Piccolo, SKINNY-4
  - $`r = 5`$ (`1` box): LBlock $`S_0`$
  - $`r = 6`$ (`5` boxes): GIFT, Luffa v2, Midori $`S_{b0}`$/MANTIS, NOEKEON, RECTANGLE
  - $`r = 7`$ (`16` boxes): PRESENT/LED, PRINCE, QARMA $`s_0, s_1, s_2`$, $`\mathbb{F}_{16}^{\mathrm{NB}}`$ inv., $`\mathbb{F}_{16}^{\mathrm{poly}}`$ inv., Midori $`S_{b1}`$, SPONGENT, TWINE, Serpent $`S_0, S_1, S_2, S_4, S_5, S_6`$ (fixing Serpent $`S_0`$ functional depth from `6` to `5`)
  - $`r = 8`$ (`3` boxes): KLEIN, Serpent $`S_3`$, Serpent $`S_7`$ (`93` verified $`r = 7`$ shards across QARMA $`s_2`$ and the three `VPT = 8` boxes totaling `22,971,145` RUP additions, `5.05 GB` LRAT; plus `22` unsharded $`r^* - 1`$ proofs totaling `1,934,609` RUP additions)
- **Flat `AES-66` Depth-20 Champion, Inversion Staircase & Algebraic Rigidity:** Sweeping `8,160` Canright / Boyar–Peralta composite tower bases with cross-stage `VPTERNLOGD` fusion achieves `66` gates at depth `20` (`16 + 13 + 12 + 25`, `11/66 = 16.67%` gates of active arity $`\le 2`$, `-41.59%` vs the `113`-operation Boyar–Peralta / RustCrypto fixsliced baseline, `-2` gates below `68`-gate FMA-ternary lowerings, `-14.29%` vs un-fused `77`-gate Canright), bit-exact on all `256/256` FIPS 197 inputs and certified by a `9,376`-step bit-vector LRAT proof. The central $`\mathbb{F}_{16}`$ normal-basis inversion bundle satisfies exact complexities $`7, 8, 9`$ for $`4`$-, $`5`$-, and $`6`$-output bundles (`1,484,910` RUP additions for $`k = 5, 6`$) and $`\ge 11`$ for all `9` outputs. Direct verification over $`\mathbb{F}_{2^8}`$ confirms AES algebraic rigidity ($`|\mathrm{Stab}(J_8)| = 8`$ vs $`|\mathrm{Stab}(S_{\mathrm{AES}})| = 1`$, $`\Gamma_{01} = \mathtt{0xe7}`$ of order `255`, exact small-$`n`$ densities $`p_3 = 1/8`$, $`p_4 = 5/168`$, $`p_5 = 1/21{,}504`$).
- **Explicit 5-Bit APN Brackets:** Combining $`r = 7`$ LRAT lower bounds (`423,734` RUP additions) with depth-2 enumeration ($`|G_1| = 1{,}140`$) and two-stage quadratic $`\mathrm{GL}_5(\mathbb{F}_2)`$ basis conjugation gives $`\mathrm{VPT}(\text{FIDES-5}) \in [8, 12]`$ (exact depth-2 minimum `12`), $`\mathrm{VPT}(\text{SC2000-5}) \in [8, 23]`$, and $`\mathrm{VPT}(\mathbb{F}_{32}\text{ inv.}) \in [8, 24]`$.
- **Compiler-Checked Drop-In C99/AVX-512 Headers:** `ascon_vpternlogd9.h`, `aes66_vpternlogd.h`, and `sbox4_atlas28_vpternlogd.h` build cleanly under GCC `14.2.0` (`-std=c99 -O3 -Wall -Wextra -Werror`) and compile under `-mavx512f` to exact `VPTERNLOGD` counts (`9`, `66`, and `4..8`) with zero auxiliary bitwise instructions and zero mid-kernel vector spills.

## Files and Checksums

| File | Bytes | SHA-256 | Description |
| --- | ---: | --- | --- |
| `ascon_vpternlogd_sbox_optimality.pdf` | 269,540 | `e4336cde8afc9baa9d7ac69a6d248c7360d98511513c162a6fbeba6e1dee4f54` | Compiled 24-page v2 PDF (`Tectonic`, `0` warnings) |
| `main.tex` | 93,428 | `770f72d9334beec2d2d6c3666b07b5a9dd5c8a9a1e752bf316db9234113d6771` | Self-contained LaTeX manuscript source (`13/13` prose lint) |
| `references.bib` | 15,423 | `e3c616ee174a5ac9a72fb77b8931266e2660775aa03732dba9d51acd0135daea` | Complete BibTeX bibliography (`38` references) |
| `arxiv_paper6.tar.gz` | 38,511 | `0c1db27fd5b836e231c98e4e1b812a5f58b2904767882ec5384fff488d4542d7` | Deterministic submission tarball (`main.bbl`, `main.tex`, `references.bib`) |
| `ascon_vpternlogd9.h` | 4,773 | `a3356ce71f9710d9480317f3de5e4c8496102c1cf70f13f46b070167cb3a2ae2` | MIT C99 + AVX-512 9-gate depth-3 Ascon S-box header |
| `aes66_vpternlogd.h` | 13,050 | `39069cff3fbbe3db15c9bb0b39e48db1d2c04c0e1cc48ce80a9d1dc5420d7843` | MIT C99 + AVX-512 flat 66-gate depth-20 FIPS 197 AES S-box header |
| `sbox4_atlas28_vpternlogd.h` | 45,088 | `7992e2ad01e1592676ccc5091ba28d431a3f96bbd1e80a6e8369968d43d41d69` | MIT C99 + AVX-512 header for all 28 distinct (30 named) 4-bit S-boxes |
| `verify_paper6.py` | 473,948 | `c8998212872d44d56d9654ce661afb60da02f43b0c8636108dffc52245ecbe1c` | Zero-dependency Python 3.12+ verifier (`10/10` suites, `46/46` `--selftest` mutants) |

## Verification

Run the zero-dependency Python 3.12+ verification suite (takes ~1.1 s default, ~3.2 s with `--selftest`):

```bash
python3 -B -W error verify_paper6.py
python3 -B -W error verify_paper6.py --selftest
```
