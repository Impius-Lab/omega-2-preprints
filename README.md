# `omega-2-preprints` — Algebraic Complexity, PQC, FTQC & Formal Verification Preprints (With Zero-Dependency Exact Verifiers)

**Author:** Houssem Aguentil (`Aguentil H.`) — Impius-Lab (`2aghous94@gmail.com`)

This public repository mirrors the self-contained LaTeX sources (`amsart` / IACR ePrint), compiled PDFs, deterministic `arXiv` / ePrint source bundles, C99/AVX-512 kernels, compressed certificate artifacts, and **zero-dependency Python 3.12+ standard-library verification & mutation-testing suites** (`0` third-party packages) for nine companion preprints spanning algebraic complexity, exact exponential algorithms, symmetric and post-quantum cryptographic engineering, fault-tolerant quantum oracles, and formal verification:

---

## Preprint Index & Permanent CERN Zenodo DOIs

| # | Preprint | Pages | Permanent Zenodo DOI | Directory & Artifacts |
| :---: | :--- | :---: | :--- | :--- |
| **1** | **Exact Tensor Rank, Border Rank, and Supermultiplicative Real Subrank of the Fano Steiner Quasigroup** | `33` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637760.svg)](https://doi.org/10.5281/zenodo.24637760) | [`papers/preprints/01-fano-quasigroup-rank/`](./papers/preprints/01-fano-quasigroup-rank/) · [PDF](./papers/preprints/01-fano-quasigroup-rank/fano_quasigroup_rank.pdf) · [`verify_paper1.py`](./papers/preprints/01-fano-quasigroup-rank/verify_paper1.py) |
| **2** | **Sub-Quantum Geometric Rank on Tensor Powers, All-Field Subrank Gaps, and Collapse of Grassmannian Rank Loci** | `32` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637787.svg)](https://doi.org/10.5281/zenodo.24637787) | [`papers/preprints/02-geometric-rank-subquantum/`](./papers/preprints/02-geometric-rank-subquantum/) · [PDF](./papers/preprints/02-geometric-rank-subquantum/geometric_rank_subquantum.pdf) · [`verify_paper2.py`](./papers/preprints/02-geometric-rank-subquantum/verify_paper2.py) |
| **3** | **Fast Multiplication in Taft Hopf Algebras, Non-Solvable Projective Wreath Constructions, and Fiber-Untwisting Barriers for Group-Theoretic Matrix Multiplication** | `38` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637810.svg)](https://doi.org/10.5281/zenodo.24637810) | [`papers/preprints/03-taft-hopf-and-wreath-barriers/`](./papers/preprints/03-taft-hopf-and-wreath-barriers/) · [PDF](./papers/preprints/03-taft-hopf-and-wreath-barriers/taft_hopf_wreath_barriers.pdf) · [`verify_paper3.py`](./papers/preprints/03-taft-hopf-and-wreath-barriers/verify_paper3.py) |
| **4** | **Orbit-Equivariant Vertex Switching, Unpooled Wreath-Orbit Eighth- and Sixteenth-Power Laser Certificates ($`\omega \le 2.371193407`$, $`\omega_{\ell^*=5} \le 2.371196091`$), and Rectangular Border-Apolarity Barriers for Coppersmith–Winograd Core Tensors** | `35` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637856.svg)](https://doi.org/10.5281/zenodo.24637856) | [`papers/preprints/04-combination-loss-compression-and-eq-barriers/`](./papers/preprints/04-combination-loss-compression-and-eq-barriers/) · [PDF](./papers/preprints/04-combination-loss-compression-and-eq-barriers/combination_loss_eq_barriers.pdf) · [`verify_paper4.py`](./papers/preprints/04-combination-loss-compression-and-eq-barriers/verify_paper4.py) · [`l4_q5_dyadic.bin.zlib`](./papers/preprints/04-combination-loss-compression-and-eq-barriers/l4_q5_dyadic.bin.zlib) |
| **5** | **Polynomial-Space Exact Max-Cut in $`O^*(1.9716^n)`$ Time via Multi-Tip $`k`$-Clique** | `12` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25010892.svg)](https://doi.org/10.5281/zenodo.25010892) | [`papers/preprints/05-woeginger-maxcut-polyspace/`](./papers/preprints/05-woeginger-maxcut-polyspace/) · [PDF](./papers/preprints/05-woeginger-maxcut-polyspace/woeginger_maxcut_polyspace.pdf) · [`verify_paper5.py`](./papers/preprints/05-woeginger-maxcut-polyspace/verify_paper5.py) |
| **6** | **Exact Ternary-Logic Gate Complexity of the Ascon and Lightweight 4-Bit Cryptographic S-Boxes** | `14` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25010994.svg)](https://doi.org/10.5281/zenodo.25010994) | [`papers/preprints/06-ascon-vpternlogd-sbox-optimality/`](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/) · [PDF](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/ascon_vpternlogd_sbox_optimality.pdf) · [`ascon_vpternlogd9.h`](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/ascon_vpternlogd9.h) · [`verify_paper6.py`](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/verify_paper6.py) |
| **7** | **Zero-Trust Bit-Vector LRAT Certification of Bound-Aware Post-Quantum NTT and STARK Small-Field Kernels** | `18` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25151348.svg)](https://doi.org/10.5281/zenodo.25151348) | [`papers/preprints/07-pqc-stark-bv-lrat-certification/`](./papers/preprints/07-pqc-stark-bv-lrat-certification/) · [PDF](./papers/preprints/07-pqc-stark-bv-lrat-certification/pqc_stark_bv_lrat.pdf) · [`verify_paper7.py`](./papers/preprints/07-pqc-stark-bv-lrat-certification/verify_paper7.py) |
| **8** | **Zero-Garbage Reversible Quantum Oracles for NIST Symmetric and Post-Quantum Primitives Under qLDPC Cultivation and MAXDEPTH Constraints** | `20` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25151426.svg)](https://doi.org/10.5281/zenodo.25151426) | [`papers/preprints/08-nist-pqc-ftqc-reversible-oracles/`](./papers/preprints/08-nist-pqc-ftqc-reversible-oracles/) · [PDF](./papers/preprints/08-nist-pqc-ftqc-reversible-oracles/nist_pqc_ftqc_oracles.pdf) · [`verify_paper8.py`](./papers/preprints/08-nist-pqc-ftqc-reversible-oracles/verify_paper8.py) |
| **9** | **Closing the Formal-Model-to-Implementation Transfer Gap: Fail-Closed Audit Rules and Bit-Vector LRAT Certificates for KDF, STARK, FHE, and PQC Specifications** | `19` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25151485.svg)](https://doi.org/10.5281/zenodo.25151485) | [`papers/preprints/09-defensive-crypto-zk-transfer-audit/`](./papers/preprints/09-defensive-crypto-zk-transfer-audit/) · [PDF](./papers/preprints/09-defensive-crypto-zk-transfer-audit/defensive_crypto_zk_transfer_audit.pdf) · [`verify_paper9.py`](./papers/preprints/09-defensive-crypto-zk-transfer-audit/verify_paper9.py) |

---

## Summary of Main Results

1. **[Paper 1 — Fano Steiner Quasigroup (`10.5281/zenodo.24637760`)](./papers/preprints/01-fano-quasigroup-rank/README.md)** (`MSC 68Q17, 15A69, 14N07`):
   - Pins complex, real, $`\mathbb{Q}(\sqrt{5})`$, and $`\mathbb{Q}(\sqrt{2})`$ rank and border rank of the $`7\times 7\times 7`$ Fano Steiner quasigroup multiplication tensor $`T_{\mathrm{Fan}}`$ at **`11`** (and **`10`** on its $`6\times 6\times 6`$ mean-zero core $`\bar{T}_{\mathrm{Fan}}`$), establishes $`R_{\mathbb{Q}}(\bar{T}_{\mathrm{Fan}}) \in [10, 12]`$, smooth $`4`$-dimensional $`\mathrm{VSP}(X_{\mathrm{Fan}}, 10)`$ geometry, and $`179`$-subgroup $`\mathrm{GL}(3,2)`$ Galois obstructions ($`R_{\mathbb{Q}}^{\mathrm{sym}, G}(\bar{T}_{\mathrm{Fan}}) \ge 11 > 10`$ across `108` subgroups; $`R_{\mathbb{F}_2}^{\mathrm{sym}}(T_{\mathrm{Fan}}) = 14`$).
   - Proves strict real subrank supermultiplicativity over a totally real degree-`16` radical field $`K_{16} \subset \mathbb{R}`$: $`Q_{\mathbb{R}}(T_{\mathrm{Fan}}) = 5 > 4`$, $`Q_{\mathbb{R}}(\bar{T}_{\mathrm{Fan}}^{\otimes 2}) \ge 19 > 16`$, $`Q_{\mathbb{R}}(T_{\mathrm{Fan}}^{\otimes 2}) \ge 28 > 25`$, $`Q_{\mathbb{R}}(T_{\mathrm{Fan}}^{\otimes 3}) \ge 149 > 140`$, and $`Q_{\mathbb{R}}(T_{\mathrm{Fan}}^{\otimes 4}) \ge 808 > 784`$, lifting $`V_{\mathbb{C}}(T_{\mathrm{Fan}}) \in [1 + \sqrt{19}, 7]`$.

2. **[Paper 2 — Sub-Quantum Geometric Rank (`10.5281/zenodo.24637787`)](./papers/preprints/02-geometric-rank-subquantum/README.md)** (`MSC 68Q17, 15A69, 14M12, 14N07`):
   - Proves $`R_{\mathbb{F}}(CD_2) = 7 > 6 = \underline{R}_{\mathbb{F}}(CD_2)`$ over *every* field $`\mathbb{F}`$ (including $`\mathrm{char}(\mathbb{F}) = 2`$) and constructs a $`2^{N-1}`$-dimensional partial-transpose skew-symmetrization algebra establishing $`\underline{Q}_{\mathbb{C}}(CD_q^{\otimes N}) \le \mathrm{GR}(CD_q^{\otimes N}) \le (2q)^N - 2^{N-1} < (2q)^N = F^{\min}(CD_q^{\otimes N})`$ across all $`q \ge 2, N \ge 1`$.
   - Establishes $`\mathrm{GR}(CD_2^{\otimes 2}) = 14 < 16`$ ($`Q_{\mathbb{F}} \le 13`$), $`56 \le \mathrm{GR}(CD_2^{\otimes 3}) \le 60`$ ($`Q_{\mathrm{toric}} \ge 51`$), strict $`N = 4`$ supermultiplicativity $`197 \le \mathrm{GR}(CD_2^{\otimes 4}) \le 248`$ ($`197 > 14^2 = 196`$, $`Q_{\mathrm{toric}} \ge 181 > 13^2 = 169`$), exact entangled two-copy toric subranks $`Q_{\mathrm{toric}}(E_q^{\otimes 2}) = 4q^2 - 1 = 15, 35, 63, 99`$ ($`2 \le q \le 5`$), and the Universal Grassmannian Collapse Theorem $`\mathrm{GR}_{k,r}(T) + r \ge \mathrm{GR}(T)`$.

3. **[Paper 3 — Taft Hopf Algebras & Wreath Barriers (`10.5281/zenodo.24637810`)](./papers/preprints/03-taft-hopf-and-wreath-barriers/README.md)** (`MSC 68Q17, 16T05, 20C15`):
   - Proves $`\underline{R}_{\mathbb{F}}(T_{\mathrm{Taft}_n}) \le \underline{R}_{\mathbb{F}}(\langle n,n,n\rangle)`$ via carry-truncated quiver isomorphism ($`O(n^{\omega + o(1)})`$), pins $`\underline{R}_{\mathbb{F}}(T_{\mathrm{Taft}_2}) = 5 < 6 = R_{\mathbb{F}}(T_{\mathrm{Taft}_2})`$, and proves symbolically across all fields containing $`\omega_3`$ (including $`\mathbb{F}_4`$) that $`R_{\mathbb{F}}(T_{\mathrm{Taft}_3}) \in \{16, 17, 18\} > 15`$ strictly exceeds the Alder–Strassen bound.
   - Exhibits fixed-base sub-Strassen orbit-folded triples in $`\mathbb{Z}_{10} \wr_{\mathbb{P}^1(\mathbb{F}_{23})} \mathrm{PSL}(2,23)`$ ($`\omega_{\mathrm{CKSU}} \le 2.798264 < \log_2 7`$) and $`\mathbb{Z}_{10} \wr_{\mathbb{P}^1(\mathbb{F}_{32})} \mathrm{PSL}(2,32)`$ ($`\le 2.771368`$), proves Universal Diagonal-Sheet Fiber Untwisting ($`\sum (a_k b_k c_k)^\tau \le |G_0|^2 M_\tau(\tilde{A})`$), and pinches all `14` benchmark unbounded-nilpotency $`p`$-group escape families via $`M_\tau(G) \le [G : A]^2 M_\tau(A)`$.

4. **[Paper 4 — Wreath-Orbit Laser Certificates & $`E_q`$ Barriers (`10.5281/zenodo.24637856`)](./papers/preprints/04-combination-loss-compression-and-eq-barriers/README.md)** (`MSC 68Q17, 15A69, 14N07`):
   - Proves a non-concave $`6 \to 1`$ root-equivariant reduction, Hexagonal Split Marginal Rigidity, and Strategy-3 $`B_{2^{\ell-1}}`$ wreath-orbit compression (`277.1x` on $`CW_5^{\otimes 16}`$, reducing `5,207,789,652` raw sequence parameters to `18,795,787` canonical parameters across `B = 30` 2D banks + `25,338` unpooled `c_zero4` leaves), certifying $`\omega \le 2.371193407`$ on $`CW_5^{\otimes 8}`$ (`89.87%` of `[ADV+25] -> [Dup+26]`) and $`\omega_{\ell^*=5} \le 2.371196091`$ on $`CW_5^{\otimes 16}`$ (`88.22%` capture) in outward-rounded `Q15.112` interval arithmetic over $`D = 2^{30}`$.
   - Proves the all-$`(q, N)`$ Symmetric-Syzygy $`p = 1`$ Koszul Boundary Theorem $`\mathrm{rank} K_1^{(0)}(E_q^{\otimes N}) \le (2q)^{2N} - 1`$ and an unconditional $`N = 2`$ border-degeneration floor $`\omega^* \ge 2.34194 > 2.3349`$ on $`E_5^{\otimes 2}`$ ($`\ge 2.34123`$ on $`E_6^{\otimes 2}`$).

5. **[Paper 5 — Polynomial-Space Exact Max-Cut via Multi-Tip $`k`$-Clique (`10.5281/zenodo.25010892`)](./papers/preprints/05-woeginger-maxcut-polyspace/README.md)** (`MSC 68Q25, 68W40, 05C85`, `cs.DS`):
   - Resolves Woeginger's Open Problem `4.7(b)` for unweighted and $`\mathrm{poly}(n)`$-weighted `Max-Cut`, `Max-DiCut`, `#Max-Cut`, and `#Max-2-SAT`: already at $`k = 8`$ ($`m = 3, p = r = 1, q = 676`$), $`8`$-clique counting runs in $`O(N^{7.913655})`$ time and $`O(\log N)`$ space, giving $`O^*(1.985094^n)`$ time and $`O(n)`$ space (below $`1.99^n`$).
   - Scaling $`p = \alpha m`$ and $`r = \beta m`$ jointly converges to a unique global optimal alphabet $`q^* = 422`$ (certified globally over $`[3, \infty)`$ via `409`-box interval branch-and-bound + $`q \ge 2^{24}`$ tail), achieving $`O^*(1.971524^n)`$ time in $`O(n)`$ space, alongside exact $`k = 5`$ cancellation obstructions and strict $`\mathbb{Z}_2`$ domination over prime $`\mathbb{Z}_3`$ ($`1.973696^n`$) and $`\mathbb{Z}_5`$ ($`1.979513^n`$).

6. **[Paper 6 — Exact Ternary-Logic Gate Complexity of Ascon & 4-Bit S-Boxes (`10.5281/zenodo.25010994`)](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/README.md)** (`IACR ePrint`, `cs.CR`):
   - Establishes exact $`\mathrm{VPT}(\mathrm{Ascon}) = 9`$ for the NIST SP 800-232 5-bit S-box via a depth-`3` strictly unchained `3 + 3 + 3` parallel witness (`-47.06%` vs `17` bit-ops; drop-in C99/AVX-512 header `ascon_vpternlogd9.h` compiles under GCC `14.2.0` to `9` `vpternlogd` insns, `8` `zmm` registers, `0` spills) and a zero-gap `36`-shard canonical DAG refutation at $`r = 8`$ (`22,488,128` RUP additions, `6.56 GB` LRAT, `75.02 s` independent RUP checking).
   - Certifies exact ternary gate counts across six flagship 4-bit S-boxes and Keccak $`\chi_5`$: `SKINNY-4 = 4` (depth `2`), `GIFT = 6` (depth `3`), `Midori S_b0 = 6` (depth `2`), `PRESENT = 7` (depth `3`), `PRINCE = 7` (depth `5`), `Serpent S_0 = 7` (depth `6`; functional depth `4`), and $`\chi_5 = 5`$ (depth `1`), with all `5/5` nontrivial $`r - 1`$ lower bounds backed by RUP-only LRAT proofs (`338,572` additions, `72.92 MB`, `1.06 s` checking).

7. **[Paper 7 — Zero-Trust Bit-Vector LRAT Certification of Post-Quantum NTT & STARK Small-Field Kernels (`10.5281/zenodo.25151348`)](./papers/preprints/07-pqc-stark-bv-lrat-certification/README.md)** (`cs.CR`, `cs.LO`):
   - Certifies `19` machine-level kernels across NIST FIPS 203 `ML-KEM` (`8`), FIPS 204 `ML-DSA` (`4`), and STARK fields (`7`: `M31`, `BabyBear`, `QM31`, `BabyBear^4`) via `AXIOM v12.2.0` RUP-only bit-vector LRAT (`204,833` variables, `657,644` clauses, `836,500` RUP steps, `0` RAT steps, `0` SMT calls, `5.04 s` checking, plus `7/7` fail-closed tamper controls).
   - Proves one-integer-sharp validity intervals for Barrett, Montgomery, and split-limb signed Plantard reductions (including the `65,535`-integer Plantard lower-bound extension to `[-1,527,254,272, 2,549,612,543]`, exact `7`-layer ML-KEM and `8`-layer ML-DSA lazy NTT/INTT envelopes, unique minimal full-`i32` ML-DSA Barrett shift `s = 53`), verifies Rank-`7` `QM31`/`BabyBear^4` and Plonky3 `VGF2P8AFFINEQB` $`\mathbb{F}_{2^{64}}`$ squaring/inversion, and audits `pqc-mlir` and Gupta's forward-NTT twiddle-perturbation ranks.

8. **[Paper 8 — Zero-Garbage Reversible Quantum Oracles for NIST Symmetric & PQC Primitives Under qLDPC & MAXDEPTH (`10.5281/zenodo.25151426`)](./papers/preprints/08-nist-pqc-ftqc-reversible-oracles/README.md)** (`quant-ph`, `cs.CR`):
   - Proves the Step-`0` Markowitz–Xiang stall theorem for overlap-`<= 1` weight-`3` diffusion matrices and synthesizes `13` zero-ancilla CNOT records (`17,652`/`18,468` CNOTs for `Ascon-p^{12}`, `152,136` linear CNOTs for `Keccak-f[1600]`, `97`/`105` CNOTs for `AES MixColumns`) alongside a unified `15`-oracle zero-garbage Gidney temporary-AND suite (`AES-128/192/256`, `SHA-256/512`, `BLAKE3`, `ChaCha20`, `Ascon-p^{12}`, `Keccak-f[1600]`, `Poseidon2b-T_{10}`, four full 24-round FIPS 202 sponges in `1,601` qubits / `2,240` CCZ per round, and `ML-KEM-768-Core`).
   - Builds the open FIPS 203 `ML-KEM` reversible arithmetic core (total-domain `AddMod3329Total`/`SubMod3329Total` at `66` qubits / `116` CCZ certified clean across all $`2^{24}`$ states; full `NTT_3329`/`INTT_3329` at `3,099` qubits / `758,964` CCZ), re-prices all `15` oracles across `6` 2019–2026 architectures (`14/15` CNOT-dominated under `6,200` ql/CCZ BB48/BB72 cultivation), and evaluates exact integer NIST `MAXDEPTH` frontiers (`9/5` forward $`T`$-count gap, `81/25` parallel $`m^*`$ blowup).

9. **[Paper 9 — Closing the Formal-Model-to-Implementation Transfer Gap for KDF, STARK, FHE, and PQC Specifications (`10.5281/zenodo.25151485`)](./papers/preprints/09-defensive-crypto-zk-transfer-audit/README.md)** (`cs.CR`):
   - Establishes six fail-closed executable audit rules spanning KDF key preprocessing, STARK challenger/FRI transcripts, CKKS reaction oracles, FIPS 203 canonical modulus/DFR scoping, and FIPS 204 masked release (`72` contracts, `37/37` true positives, `0/35` false positives), backed by `5` `AXIOM v12.2.0` RUP-only bit-vector LRAT certificates (`30,762` RUP steps, `0` RAT, `3/3` tamper rejections) covering `Plonky3` `CVE-2026-46654` and `FIPS 203` Sec. 7.2 `[0, 3328]` decoding.
   - Replays DeepMind's `BaseFoldIOP.lean` in exact rationals and outward `Decimal(135)` arithmetic to formalize the interactive-to-Fiat-Shamir transfer gap, certifies outward bounds for CKKS (`2 / \log_2 3 \in [1.261859, 1.261860]`) and the exact `7,735`/`7,785`-digit `ML-KEM-768` rational failure probability (`-\log_2 P_* \in [164.810716, 164.810717]`), and verifies all `16` truth-table states of `Diffo`'s `5`-class Lean transfer-failure taxonomy.

---

## Standalone Verification (Zero Third-Party Packages Required)

Every verifier uses **100% pure Python 3.12+ standard library** (`fractions`, `decimal`, `itertools`, `math`, `zlib`, `struct`, `hashlib`) and includes a fail-first adversarial `--selftest` mutation suite:

```bash
python3 papers/preprints/01-fano-quasigroup-rank/verify_paper1.py
python3 papers/preprints/01-fano-quasigroup-rank/verify_paper1.py --selftest

python3 papers/preprints/02-geometric-rank-subquantum/verify_paper2.py
python3 papers/preprints/02-geometric-rank-subquantum/verify_paper2.py --selftest

python3 papers/preprints/03-taft-hopf-and-wreath-barriers/verify_paper3.py
python3 papers/preprints/03-taft-hopf-and-wreath-barriers/verify_paper3.py --selftest

python3 papers/preprints/04-combination-loss-compression-and-eq-barriers/verify_paper4.py
python3 papers/preprints/04-combination-loss-compression-and-eq-barriers/verify_paper4.py --selftest

python3 papers/preprints/05-woeginger-maxcut-polyspace/verify_paper5.py
python3 papers/preprints/05-woeginger-maxcut-polyspace/verify_paper5.py --selftest

python3 papers/preprints/06-ascon-vpternlogd-sbox-optimality/verify_paper6.py
python3 papers/preprints/06-ascon-vpternlogd-sbox-optimality/verify_paper6.py --selftest

python3 papers/preprints/07-pqc-stark-bv-lrat-certification/verify_paper7.py
python3 papers/preprints/07-pqc-stark-bv-lrat-certification/verify_paper7.py --selftest

python3 papers/preprints/08-nist-pqc-ftqc-reversible-oracles/verify_paper8.py
python3 papers/preprints/08-nist-pqc-ftqc-reversible-oracles/verify_paper8.py --selftest

python3 papers/preprints/09-defensive-crypto-zk-transfer-audit/verify_paper9.py
python3 papers/preprints/09-defensive-crypto-zk-transfer-audit/verify_paper9.py --selftest
```

---

## License

- **Manuscripts (`*.tex`, `*.bib`, `*.pdf`)**: [Creative Commons Attribution 4.0 International (`CC-BY-4.0`)](https://creativecommons.org/licenses/by/4.0/)
- **Verification Suites, C Headers & Certificate Bundles (`verify_paper*.py`, `*.h`, `*.bin.zlib`)**: [MIT License](./LICENSE)
