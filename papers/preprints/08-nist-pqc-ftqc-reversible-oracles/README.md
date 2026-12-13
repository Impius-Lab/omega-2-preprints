# Paper 8 — Zero-Garbage Reversible Quantum Oracles for NIST Symmetric and Post-Quantum Primitives Under qLDPC Cultivation and MAXDEPTH Constraints

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Classification:** Quantum Computing / Post-Quantum Cryptography (`quant-ph`, `cs.CR`)

## Summary

This preprint constructs, verifies, and re-prices a unified suite of `15` zero-garbage ($`U^\dagger U = I`$), known-answer-verified reversible quantum oracles across modern `qLDPC` magic-state cultivation architectures and exact integer NIST `MAXDEPTH` depth caps:

- **Hybrid Markowitz--Xiang CNOT Synthesis & Four-Way Duality (`13` Zero-Ancilla Records, `3,663` Gates):** Proves that uniform weight-3 binary diffusion matrices with pairwise row/column overlap $`\le 1`$ stall pure two-sided Xiang synthesis at step `0` (gain `-1`) and recover greedy gain `+1` via a single Markowitz minimum-fill pivot (`+2` fill-in). Combining this pivot with four-way linear duality yields zero-ancilla, zero-SWAP, zero-DAG-cancellation upper bounds of `17,652` CNOTs ($`P \neq I`$) and `18,468` CNOTs ($`P = I`$) for `Ascon-p^{12}`, `152,136` linear CNOTs for `Keccak-f[1600]` (`1,219`-CNOT $`M_\theta`$, depth `231`), and `97` CNOTs (`CD = 26`, $`P \neq I`$) / `105` CNOTs (`CD = 24`, $`P = I`$) for `AES MixColumns`.
- **Complete `15`-Oracle Benchmark Suite (Uniform Gidney Temporary-AND Basis):** Single-object `OpenQASM 3.0` + `Qualtran` oracles for `AES-128/192/256`, `SHA-256`, `SHA-512`, `BLAKE3`, `ChaCha20`, `Ascon-p^{12}`, `Keccak-f[1600]`, `Poseidon2b-T_{10}`, four full 24-round NIST FIPS 202 sponges (`SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256` in `1,601` in-place permutation qubits and `2,240` CCZ/round, cutting qubits by `49.97%` and per-round non-Clifford gates by `30.00%` over 3-round `3,200`-qubit Qiskit baselines), and `ML-KEM-768-Core`.
- **Open FIPS 203 `ML-KEM` Reversible Arithmetic Core & Live Reversibility Audit:** Zero-garbage modular arithmetic over $`\mathbb{Z}_{3329}`$ (`AddMod3329`/`SubMod3329` at `39`q / `47` CCZ; total-domain `AddMod3329Total`/`SubMod3329Total` at `66`q / `116` CCZ certified clean across all $`2^{24}`$ states by `AXIOM v12.2.0` `q01`; parity-reduced `DblMod3329` at `27`q / `23` CCZ; exhaustive $`\mathrm{CBD}_2`$ and $`\mathrm{CBD}_3`$; all `128` bit-reversed twiddles; `BaseCaseMultiply`/`MultiplyNTTs`; and full 7-layer, 256-coefficient $`\mathrm{NTT}_{3329}`$/$`\mathrm{INTT}_{3329}`$ in `3,099`q, `758,964` CCZ, `6,939,456` CNOTs), giving exact `K-PKE.KeyGen` arithmetic cores for `ML-KEM-512/768/1024` (`6,784,768` / `12,270,372` / `19,601,504` CCZ).
- **Exact `qLDPC` Re-Pricing & Integer NIST `MAXDEPTH` Frontier:** Exact `Fraction` + 135-digit directed outward `Decimal` re-pricing across six 2019--2026 architectures shows up to `14/15` oracles turning CNOT-dominated under direct BB48/BB72 cultivation (`6,200` qubit-layers per CCZ), while exact integer `MAXDEPTH` evaluation (`2^{40}`, `2^{64}`, `2^{96}`) quantifies the exact `9/5` (`1.80x`) forward $`T`$-count gap and `81/25` (`3.24x`) parallel-instance $`m^*`$ blowup omitted by forward-S-box-only AES models.

## Files

- `main.tex` & `references.bib` — self-contained arXiv manuscript source (`20` pages, `32` references).
- `nist_pqc_ftqc_oracles.pdf` — compiled PDF (`Tectonic 0.17.0`).
- `arxiv_paper8.tar.gz` — clean deterministic submission source tarball (`main.tex`, `main.bbl`, `references.bib`).
- `verify_paper8.py` — standalone MIT-licensed, zero-dependency Python 3.12+ verifier reproducing the Markowitz--Xiang Step-0 stall proof, all `13/13` embedded CNOT schedules (`3,663` gates), all `4/4` 24-round FIPS 202 sponges + $`\mathbb{Z}[\zeta_8, 1/2]`$ temporary-AND unitarity + phase-leak checks, the complete FIPS 203 `ML-KEM` reversible core + split-register QASM3 SHA-256 digests, all `15 x 6` qLDPC spacetime-volume bounds, exact integer NIST `MAXDEPTH` frontier, and a `27`-mutant `--selftest` suite.

## Verification

```bash
python3 verify_paper8.py
python3 verify_paper8.py --selftest
```
