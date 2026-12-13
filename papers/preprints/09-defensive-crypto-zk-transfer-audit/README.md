# Paper 9 (Version 2) — Closing the Formal-Model-to-Implementation Transfer Gap: A 39-Rule Fail-Closed Audit Architecture and Bit-Vector LRAT Certificates for Cryptographic, Zero-Knowledge, and Post-Quantum Systems

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25151485.svg)](https://doi.org/10.5281/zenodo.25151485)

**Author:** Houssem Aguentil (Impius-Lab, Algiers, Algeria — `2aghous94@gmail.com`)
**Classification:** Cryptographic Engineering / Formal Verification (`IACR ePrint`, `cs.CR`)
**Version:** December 2026 (Version 2)

## Summary

Version 2 upgrades Paper 9 to a unified **39-rule** fail-closed defensive audit architecture (`20` built-in compiler-level rules + `4` protocol extensions + `15` newly evaluated stateful transfer-gap rules, zero reuse of reserved `A13`) backed by **21 RUP-only bit-vector LRAT proofs** (`AXIOM v12.2.0`), outward-rounded arbitrary-precision decimal interval arithmetic (`Decimal(135)`, zero floating-point operations), and an exhaustive formalization-transfer mapping:

- **15 Evaluated Stateful Audit Rules (`179` Contracts, `95/95` TP = `100%`, `0/84` FP = `0%`):**
  - *Rules 1–6 (`72` contracts: `37/37` TP, `0/35` FP):* KDF Key-Preprocessing (`A12`, `Bro26` PBKDF2/`scrypt`/HKDF), STARK Challenger & FRI (`A02h`, `Plonky3` + `BaseFoldIOP.lean`), CKKS Reaction-Oracle (`A11e`, `BCKL26` `CoeffsToSlots`), ML-KEM Canonical Modulus (`A14a`, `FIPS 203` Sec. 7.2), ML-KEM Failure-Rate Scope (`A14b`, `DT26` exact rational), and ML-DSA Masked Release (`A14c`, `FP26` cross-ISA dual-token release).
  - *Rules 7–11 (`57` contracts: `30/30` TP, `0/27` FP):* Cross-Ecosystem zkVM & Merkle Guard (`A02i`, `8` published 2026 advisories across `arkworks`, `SP1`, `RISC Zero`, `OpenVM`, `gnark`), ML-DSA Hint/Decompose (`A14d`, `RustCrypto` + `ZLC26` ILWE), SLH-DSA & Dual-Oracle PQC (`A14e`, `liboqs` + `DFSF26` `PQCImplement-Bench`), ML-KEM Hardware FO & HQC GFNI (`A14f`, `RMD26` + `JPK+26` $0\mathrm{x}11\mathrm{d} \leftrightarrow 0\mathrm{x}11\mathrm{b}$), and WebAssembly Abstract-Interpreter Soundness (`A15a`, `Wil26` *Proteus*).
  - *Rules 12–15 (`50` contracts: `28/28` TP, `0/22` FP):* ZK Compiler-Pass & CICO Guard (`A02j`, `CCFV26` *PLINK* `addMod32` `1,024` canonical vs. `496` unguarded forgeries + `Pol26` *Polocolo* $\mathbb{F}_{101}$ CICO witness), ML-KEM Hertzbleed Constant-Time Compression (`A14g`, `YLL+26`, exhaustive `16,645/16,645` Barrett CT evaluations + `256`-coeff NTT barrier), Even-Modulus RLWE Ramification (`A14h`, `Sap26`, exact $2^{-(d+1)}$ parity distinguisher vs. $q = 3329$ immunity), and Rust Memory-Audit & LLM-Crypto Boundaries (`A15b`, `Fer26` *FerroLens* + `KES26` + `Feu26`).
- **21 RUP-Only Bit-Vector LRAT Certificates (`95,085` RUP Steps, `0` RAT, `0` SMT):** Three independently hash-bound `AXIOM v12.2.0` (`Tier3BvLratZeroTrust`, `cadical_lrat`, `axiom-bv-lrat-tcb+axiom-lrat-tcb`) modules (`5 + 8 + 8 = 21` contracts, `34` obligations, `36,979` variables, `115,928` original clauses, `95,085` RUP steps, `0` RAT, `0` SMT, `11/11` tamper rejections via `E0330`/`E0331`), spanning `18` cryptographic/systems boundary contracts plus `3` binary-determinant benchmark contracts ($\det_2, \det_3, \det_4$ from `Rag26`).
- **Exact Outward Bounds & Transfer Mapping:** Certifies $e^{-8} \in [0.00033546, 0.00033547] < 0.001$ for DeepMind's `BaseFoldIOP.lean`, $2 / \log_2 3 \in [1.261859, 1.261860] < 2$ for CKKS reaction oracles, the `7,735`/`7,785`-digit reduced ML-KEM-768 rational $P_* = N_* / D_*$ ($-\log_2 P_* \in [164.810716, 164.810717]$, `164.81` passes / `164.82` fails), `FerroLens` precision $394/485 \in [81.2371, 81.2372]\%$, exact integer crossovers for `openai/math` Family 379, and all `16` truth-table states of `Diffo`'s `5` Lean transfer-failure classes.

## Files & Digests

| File | Bytes | SHA-256 | Description |
| :--- | ---: | :--- | :--- |
| `main.tex` | `122,763` | `a36b69b40efda4d7c1f3a3d260d76614c8c6337d87aac6531be35e8ed60ff516` | Self-contained 28-page v2 manuscript source (Sections 1–8 + Appendices A–B; `13/13` prose-lint gates green, pure LF) |
| `references.bib` | `16,095` | `e953bb51e23c442879462811d1c3ae65870c7f78e72fe185725bb48839de11a1` | Complete 45-entry BibTeX bibliography (`alpha.bst`, pure ASCII/LF) |
| `defensive_crypto_zk_transfer_audit.pdf` | `312,240` | `28ec4b767f8c3113c42fbdb2becf8c73902cbcd79bf9830d24e9127030f19cae` | Compiled 28-page PDF (`Tectonic`, `0` errors, `0` warnings, `0` overfull/underfull boxes) |
| `arxiv_paper9.tar.gz` | `51,832` | `a0369e395b97aebf4f22d86416f6c085f6c1020d81be1937f2f97d379cae69f2` | Deterministic USTAR/gzip (`mtime=0`) submission archive containing `main.bbl`, `main.tex`, `references.bib` |
| `verify_paper9.py` | `225,125` | `c3da130bd0f5280dd09c21858cb2ce38cdbd8c2a34ea5831ce28e19399c0a2d4` | Standalone MIT-licensed zero-dependency Python 3.12+ verifier (`0` AST floats, all `15` rules / `179` contracts, `21` LRAT receipt ledgers, `main.tex` parity, `62`-mutant `--selftest`) |

## Verification

```bash
python3 -B -W error verify_paper9.py
python3 -B -W error verify_paper9.py --selftest
```
