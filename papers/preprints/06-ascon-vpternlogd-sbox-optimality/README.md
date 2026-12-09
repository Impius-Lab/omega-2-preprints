# Paper 6 — Exact Ternary-Logic Gate Complexity of the Ascon and Lightweight 4-Bit Cryptographic S-Boxes

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Classification:** Cryptographic Engineering / Symmetric Cryptography (`IACR ePrint`, `cs.CR`)

## Summary

This paper establishes exact `VPTERNLOGD` (AVX-512 3-input Boolean gate) complexity for the NIST SP 800-232 Ascon 5-bit S-box, six flagship 4-bit block-cipher S-boxes, and Keccak's 5-bit $`\chi_5`$ layer, backed by zero-gap canonical DAG partitioning and independent RUP-only LRAT proof verification:

- **Ascon (`NIST SP 800-232`):** Exact $`\mathrm{VPT}(\mathrm{Ascon}) = 9`$ achieved at minimum possible depth `3` by a strictly unchained circuit (`3 + 3 + 3` parallel layers, `4` internal gates + `5` parallel outputs, `-47.06%` vs standard `17`-operation bitsliced Ascon). The $`r = 8`$ lower bound partitions all unchained and chained topologies losslessly into `36` disjoint SAT shards (`44,582` vars, `509,259` clauses), refuted via `CaDiCaL 2.1.3` and verified independently (`22,488,128` RUP additions, `6.56 GB` LRAT, `75.02 s` pure RUP checking).
- **Six 4-Bit S-Boxes & Keccak $`\chi_5`$:** Exact optimal gate counts `SKINNY-4 = 4` (depth `2`), `GIFT = 6` (depth `3`), `Midori S_b0 = 6` (depth `2`, unchained involution), `PRESENT = 7` (depth `3`), `PRINCE = 7` (depth `5`), `SERPENT S0 = 7` (depth `6`, functional depth `4`), and `Keccak chi_5 = 5` (depth `1`, `5 x 0xD2`), with all `5/5` nontrivial $`r - 1`$ lower bounds verified via RUP-only LRAT proofs (`338,572` additions, `72.92 MB`, `1.06 s` checking).
- **Drop-In C99/AVX-512 Header:** `ascon_vpternlogd9.h` compiles under GCC `14.2.0 -O3 -mavx512f` to exactly `9` `vpternlogd` instructions, `8` live `zmm` registers, and `0` stack spills.

## Files

- `main.tex` & `references.bib` — self-contained IACR ePrint manuscript source.
- `ascon_vpternlogd_sbox_optimality.pdf` — compiled PDF (`Tectonic 0.17.0`).
- `eprint_paper6.tar.gz` — clean submission source tarball (`main.tex`, `main.bbl`, `references.bib`).
- `ascon_vpternlogd9.h` — standalone MIT-licensed C99 + AVX-512 header (`_mm512_ternarylogic_epi32` + portable `uint64_t` fallback).
- `verify_paper6.py` — standalone zero-dependency Python 3.12+ verifier (all `8/8` S-boxes, constructive 4-mode DAG canonicalizer, byte-for-byte regeneration + SHA-256 of all `41/41` UNSAT CNFs, and full pure-Python RUP replay of real UNSAT proofs `ascon_r8_k1_o0` and `GIFT_r5`).

## Verification

```bash
python3 verify_paper6.py
python3 verify_paper6.py --selftest
```
