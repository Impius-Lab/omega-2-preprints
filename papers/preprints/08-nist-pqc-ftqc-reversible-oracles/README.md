# Paper 8 (v2) — Zero-Garbage Reversible Quantum Oracles for NIST Symmetric, Elliptic-Curve, and Post-Quantum Primitives Under qLDPC, Distributed WCA, and MAXDEPTH Constraints

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25151426.svg)](https://doi.org/10.5281/zenodo.25151426)

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Version:** Version 2 (December 2026; extends v1 under concept DOI `10.5281/zenodo.25151426`)
**Classification:** Quantum Computing / Post-Quantum Cryptography (`quant-ph`, `cs.CR`)

## Summary

This preprint constructs, verifies, and re-prices a unified benchmark of zero-garbage ($`U^\dagger U = I`$, zero SWAPs, zero dirty ancillas) reversible quantum oracles across all three NIST cryptographic pillars in one uniform Gidney temporary logical-AND gate basis (`4` $`T`$ gates and `6` internal CNOTs per `CCZ`):

- **Hybrid Markowitz–Xiang CNOT Synthesis & Four-Way Duality (`13` Zero-Ancilla Records, `3,663` Gates):** Proves that uniform weight-3 binary diffusion matrices with pairwise row/column overlap $`\le 1`$ stall pure two-sided Xiang synthesis at step `0` (gain `-1`) and recover greedy gain `+1` via one Markowitz minimum-fill pivot (`+2` fill-in). Combining this pivot with four-way linear duality yields zero-ancilla, zero-SWAP, zero-DAG-cancellation upper bounds of `17,652` CNOTs ($`P \neq I`$) and `18,468` CNOTs ($`P = I`$) for `Ascon-p^{12}`, `152,136` linear CNOTs for `Keccak-f[1600]` (`1,219`-CNOT $`M_\theta`$, depth `231`), and `97` CNOTs (`CD = 26`, $`P \neq I`$) / `105` CNOTs (`CD = 24`, $`P = I`$) for `AES MixColumns`.
- **Fifteen Zero-Garbage Symmetric & FIPS 202 Sponge Oracles:** Single-object `OpenQASM 3.0` and strict linear-Soquet `Qualtran` oracles for `AES-128/192/256`, `SHA-256`, `SHA-512`, `BLAKE3`, `ChaCha20`, `Ascon-p^{12}`, `Keccak-f[1600]`, `Poseidon2b-T_{10}`, four full 24-round NIST FIPS 202 sponges (`SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256` in `1,601` in-place permutation qubits and `2,240` CCZ/round, cutting qubits by `49.97%` and per-round non-Clifford gates by `30.00%` against 3-round `3,200`-qubit Qiskit baselines), and `ML-KEM-768-Core`.
- **Open FIPS 203 `ML-KEM` & FIPS 204 `ML-DSA` Solinas Quantum Cores:**
  - *FIPS 203 `ML-KEM` ($`q = 3{,}329`$):* Complete 10-primitive zero-garbage library including total-domain `AddMod3329Total`/`SubMod3329Total` (`66`q, `116` CCZ), parity-reduced `DblMod3329` (`27`q, `23` CCZ), exhaustive $`\mathrm{CBD}_2`$ and $`\mathrm{CBD}_3`$, all `128` bit-reversed twiddles (`94,979` CCZ), `MultiplyNTTs` (`641,420` CCZ), and 7-layer `NTT_3329`/`INTT_3329` (`3,099`q, `758,964` CCZ, `6,939,456` CNOTs), yielding `K-PKE.KeyGen` cores of `6,784,768` / `12,270,372` / `19,601,504` CCZ for `ML-KEM-512/768/1024`.
  - *FIPS 204 `ML-DSA` ($`q = 2^{23} - 2^{13} + 1 = 8{,}380{,}417`$):* Twelve wired strict linear-Soquet `Qualtran` blocks exploiting a one-shot 46-bit Solinas fold. General `SolinasMulModQ23` (`191`q, `2,505` CCZ) cuts 23-bit Horner multiplication by `27.96%` and reversible Montgomery multiplication by `60.26%`; all `255` twiddles save `44.20%`; 8-layer `MLDSA-NTT-256` (`6,032`q, `2,018,562` CCZ, `20,278,596` CNOTs) cuts NAF-doubling by `41.60%`; paired with zero-division `Power2Round13` (`44`q, `21` CCZ), `HighBitsLowBits65` (`94`q, `204` CCZ), and exhaustive `HintVerify65` (`11`q, `8` CCZ), yielding `ML-DSA-44/65/87` KeyGen cores of `32,589,328` / `52,974,870` / `85,447,454` CCZ.
- **Open Zero-Garbage `Curve25519` & `secp256k1` Quantum Cores (`16` Wired `Qualtran` Blocks):** Parameterized pseudo-Mersenne arithmetic ($`p = 2^n - c`$) yields `ModAddPM`/`ModSubPM` ($`4n - 2`$ CCZ), parity-reduced `ModDblPM` ($`2n - 2`$ CCZ), zero-swap pre-rotated-ring Horner `ModMulPM` ($`7n^2 - 10n + 4`$ CCZ: `452,629` and `456,196` CCZ), Bennett-pebbled Fermat inversion (`0` exceptions), and `738`/`741`-round Bernstein–Yang `safegcd` (`6,418,540` and `6,469,825` CCZ, cutting Fermat by `280.00x–322.63x`). Proves the exact 13-bit `safegcd` sign separation separating $`(g - f)/2`$ from buggy $`(f - g)/2`$ on `(5,839, 5,658)` (`40` vs. `41` rounds), proves the `Curve25519` 8-torsion ($`P_8`$) exception-free coset invariant, verifies `secp256k1` 6-symmetry GLV compression (`65,536 -> 10,924` points), and directly reproduces the Long et al. ping-pong Binary-GCD counterexamples ($`d = 1 \to 512`$, $`d = 3 \to 1{,}135`$, $`d = 2^{255} \to 1{,}239`$, exceeding their `768`-round cap).
- **Unified `qLDPC`, ECC Hardware, 19-QPU Distributed WCA & Integer `MAXDEPTH` Re-Pricing:** Exact `Fraction` + 135-digit directed outward `Decimal` re-pricing across six 2019–2026 qLDPC models, direct BB48/BB72 cultivation (`6,200` qubit-layers per CCZ), four dedicated ECC hardware/network models (including `19,397` physical qubits / `25.69` days trapped-ion WCA and `20.88912` s/WPA networked superconducting attacks), and Brodutch et al.'s 19-QPU distributed WCA (`+64.39%` total qubits, `11.557x` per-QPU trap shrink) shows `14/15` symmetric/ML-KEM, `7/10` ECC-Shor, and `11/13` cross-family oracles turning CNOT-dominated. Exact integer `MAXDEPTH` bounds (`2^{40}`, `2^{64}`, `2^{96}`) cover `19` symmetric, ML-KEM, and ML-DSA oracles, quantifying the exact `81/25` (`3.24x`) parallel-instance $`m^*`$ blowup omitted by forward-S-box-only AES models.

## Calibrated Verification Tiers

To keep every reversibility claim transparent, Paper 8 v2 separates three distinct verification tiers:

1. **Algebraic & Exhaustive Proofs:** Exact $`\mathbb{F}_2`$ basis propagation across all $`N`$ unit vectors, symbolic $`U^\dagger U = I`$ adjoint replay, exact $`\mathbb{Z}[\zeta_8, 1/2]`$ temporary-AND unitarity, bit-sliced exhaustive $`2^{24}`$-state (`16,777,216`-state) Python verification of `AddMod3329Total`/`SubMod3329Total`, exhaustive checks of `DblMod3329` (`3,329`), $`\mathrm{CBD}_2`$ (`16`), $`\mathrm{CBD}_3`$ (`64`), and `HintVerify65` (`64`), analytical $`2^{23}`$-state bijection proofs for `DblModQ23`/`Power2Round13`, exhaustive downscaled $`p \in \{5, 13, 29\}`$ modular and $`\mathbb{F}_{13}`$ ECC unitary proofs, and exhaustive `AXIOM v12.2.0` `q01` runs on circuits with $`\le 8`$ input qubits.
2. **Executable Strict Linear-Soquet `Qualtran` Simulation:** AST-validated pure-Python execution across all FIPS 202, ML-KEM, `16` ECC, and `12` ML-DSA `Bloq` classes with single-use linear-Soquet tracking (`0` dirty ancillas, `0` stale wires) and firing active-gate phase-leak detection.
3. **Live `AXIOM v12.2.0` Wide-Circuit `q01` Regression Audits:** Source inspection of `AXIOM v12.2.0` confirms that `audit --mode q01` runs exhaustively only up to `8` input qubits; on wider split-register (`d[]`, `anc[]`) circuits (`> 8` input qubits), `q01` executes a structural gate check plus a deterministic `82`-vector regression audit (`all-0`, `all-1`, `16` one-hot, `64` SplitMix64). Across all `44` archived split-register probes (`13` FIPS 202/ML-KEM, `16` ECC, `15` ML-DSA), `33` clean circuits pass and all `11` negative controls (`5` unguarded out-of-domain kernels + `6` tamper controls) fail closed. Wide-circuit `q01` audits are never presented as exhaustive $`2^n`$ or SMT proofs.

## Files & Inner Checksums

| File | Description | Size (bytes) | SHA-256 |
| --- | --- | ---: | --- |
| `main.tex` | Self-contained arXiv manuscript source (`28` pages, `45` references) | `117,947` | `04445be6dc993c72f75c78cfb2164d32e61ce8939362e0d40345eb097c120989` |
| `references.bib` | Complete `45`-entry BibTeX database (`0` missing, `0` uncited) | `16,076` | `2082a4aa0b122af92740cc3c6a905ed177f1826dfe2a5590ab7fbc07457f1582` |
| `verify_paper8.py` | Zero-dependency Python 3.12+ verifier (`0` AST floats, `41`-mutant `--selftest`, `main.tex` parity) | `200,779` | `a0b07a29097459c26ed0f5f35f28066a8f6c827269128ba7c6fb8ccb0f005dfc` |
| `nist_pqc_ftqc_oracles.pdf` | Compiled PDF (`Tectonic 0.17.0`, `28` pages, `0` warnings/overfull/underfull) | `318,647` | `c42a7efbbf9e361ca74ce984951eb38616dcb94deedcf593fd25266eb82814cb` |

- `arxiv_paper8.tar.gz` — clean deterministic arXiv submission tarball containing pure-LF `main.bbl`, `main.tex`, and `references.bib` (verified via isolated Tectonic compilation with `0` warnings).

## Verification

```bash
python3 verify_paper8.py
python3 verify_paper8.py --selftest
```
