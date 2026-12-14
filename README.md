# `omega-2-preprints` — Algebraic Complexity, PQC, FTQC & Formal Verification Preprints (With Zero-Dependency Exact Verifiers)

**Author:** Houssem Aguentil (`Aguentil H.`) — Impius-Lab (`2aghous94@gmail.com`)

This public repository mirrors the self-contained LaTeX sources (`amsart` / IACR ePrint), compiled PDFs, deterministic `arXiv` / ePrint source bundles, C99/AVX-512 kernels, compressed certificate artifacts, and **zero-dependency Python 3.12+ standard-library verification & mutation-testing suites** (`0` third-party packages) for eleven companion preprints spanning algebraic complexity, quantum information & copositive optimization, exact exponential algorithms, symmetric and post-quantum cryptographic engineering, fault-tolerant quantum oracles, and formal verification:

---

## Preprint Index & Permanent CERN Zenodo DOIs

| # | Preprint | Pages | Permanent Zenodo DOI | Directory & Artifacts |
| :---: | :--- | :---: | :--- | :--- |
| **1** | **Exact Tensor Rank, Border Rank, and Supermultiplicative Real Subrank of the Fano Steiner Quasigroup** | `33` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637760.svg)](https://doi.org/10.5281/zenodo.24637760) | [`papers/preprints/01-fano-quasigroup-rank/`](./papers/preprints/01-fano-quasigroup-rank/) · [PDF](./papers/preprints/01-fano-quasigroup-rank/fano_quasigroup_rank.pdf) · [`verify_paper1.py`](./papers/preprints/01-fano-quasigroup-rank/verify_paper1.py) |
| **2** | **Sub-Quantum Geometric Rank on Tensor Powers, All-Field Subrank Gaps, and Collapse of Grassmannian Rank Loci** | `32` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637787.svg)](https://doi.org/10.5281/zenodo.24637787) | [`papers/preprints/02-geometric-rank-subquantum/`](./papers/preprints/02-geometric-rank-subquantum/) · [PDF](./papers/preprints/02-geometric-rank-subquantum/geometric_rank_subquantum.pdf) · [`verify_paper2.py`](./papers/preprints/02-geometric-rank-subquantum/verify_paper2.py) |
| **3** | **Fast Multiplication in Taft Hopf Algebras, Non-Solvable Projective Wreath Constructions, and Fiber-Untwisting Barriers for Group-Theoretic Matrix Multiplication** | `38` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637810.svg)](https://doi.org/10.5281/zenodo.24637810) | [`papers/preprints/03-taft-hopf-and-wreath-barriers/`](./papers/preprints/03-taft-hopf-and-wreath-barriers/) · [PDF](./papers/preprints/03-taft-hopf-and-wreath-barriers/taft_hopf_wreath_barriers.pdf) · [`verify_paper3.py`](./papers/preprints/03-taft-hopf-and-wreath-barriers/verify_paper3.py) |
| **4** | **Orbit-Equivariant Vertex Switching, Unpooled Wreath-Orbit Eighth- and Sixteenth-Power Laser Certificates ($`\omega \le 2.371193407`$, $`\omega_{\ell^*=5} \le 2.371196091`$), and Rectangular Border-Apolarity Barriers for Coppersmith–Winograd Core Tensors** | `35` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24637856.svg)](https://doi.org/10.5281/zenodo.24637856) | [`papers/preprints/04-combination-loss-compression-and-eq-barriers/`](./papers/preprints/04-combination-loss-compression-and-eq-barriers/) · [PDF](./papers/preprints/04-combination-loss-compression-and-eq-barriers/combination_loss_eq_barriers.pdf) · [`verify_paper4.py`](./papers/preprints/04-combination-loss-compression-and-eq-barriers/verify_paper4.py) · [`l4_q5_dyadic.bin.zlib`](./papers/preprints/04-combination-loss-compression-and-eq-barriers/l4_q5_dyadic.bin.zlib) |
| **5** | **Polynomial-Space Exact Max-Cut in $`O^*(1.9716^n)`$ Time via Multi-Tip $`k`$-Clique** | `12` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25010892.svg)](https://doi.org/10.5281/zenodo.25010892) | [`papers/preprints/05-woeginger-maxcut-polyspace/`](./papers/preprints/05-woeginger-maxcut-polyspace/) · [PDF](./papers/preprints/05-woeginger-maxcut-polyspace/woeginger_maxcut_polyspace.pdf) · [`verify_paper5.py`](./papers/preprints/05-woeginger-maxcut-polyspace/verify_paper5.py) |
| **6** | **Exact Ternary-Logic Gate Complexity of Ascon, All 28 Symmetric 4-Bit S-Boxes, and a Flat 66-Gate Depth-20 AVX-512 AES S-Box** (`v2`) | `24` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25174317.svg)](https://doi.org/10.5281/zenodo.25174317) | [`papers/preprints/06-ascon-vpternlogd-sbox-optimality/`](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/) · [PDF](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/ascon_vpternlogd_sbox_optimality.pdf) · [`ascon_vpternlogd9.h`](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/ascon_vpternlogd9.h) · [`aes66_vpternlogd.h`](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/aes66_vpternlogd.h) · [`sbox4_atlas28_vpternlogd.h`](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/sbox4_atlas28_vpternlogd.h) · [`verify_paper6.py`](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/verify_paper6.py) |
| **7** | **Zero-Trust Bit-Vector LRAT Certification of Bound-Aware Post-Quantum NTT and STARK Small-Field Kernels** (`v2`) | `26` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25174394.svg)](https://doi.org/10.5281/zenodo.25174394) | [`papers/preprints/07-pqc-stark-bv-lrat-certification/`](./papers/preprints/07-pqc-stark-bv-lrat-certification/) · [PDF](./papers/preprints/07-pqc-stark-bv-lrat-certification/pqc_stark_bv_lrat.pdf) · [`verify_paper7.py`](./papers/preprints/07-pqc-stark-bv-lrat-certification/verify_paper7.py) |
| **8** | **Zero-Garbage Reversible Quantum Oracles for NIST Symmetric, Elliptic-Curve, and Post-Quantum Primitives Under qLDPC, Distributed WCA, and MAXDEPTH Constraints** (`v2`) | `28` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25174716.svg)](https://doi.org/10.5281/zenodo.25174716) | [`papers/preprints/08-nist-pqc-ftqc-reversible-oracles/`](./papers/preprints/08-nist-pqc-ftqc-reversible-oracles/) · [PDF](./papers/preprints/08-nist-pqc-ftqc-reversible-oracles/nist_pqc_ftqc_oracles.pdf) · [`verify_paper8.py`](./papers/preprints/08-nist-pqc-ftqc-reversible-oracles/verify_paper8.py) |
| **9** | **Closing the Formal-Model-to-Implementation Transfer Gap: A 39-Rule Fail-Closed Audit Architecture and Bit-Vector LRAT Certificates for Cryptographic, Zero-Knowledge, and Post-Quantum Systems** (`v2`) | `28` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25151484.svg)](https://doi.org/10.5281/zenodo.25151484) | [`papers/preprints/09-defensive-crypto-zk-transfer-audit/`](./papers/preprints/09-defensive-crypto-zk-transfer-audit/) · [PDF](./papers/preprints/09-defensive-crypto-zk-transfer-audit/defensive_crypto_zk_transfer_audit.pdf) · [`verify_paper9.py`](./papers/preprints/09-defensive-crypto-zk-transfer-audit/verify_paper9.py) |
| **10** | **Breaking the 112-Vertex Barrier for Entanglement-Assisted Shannon Capacity, Constructive Strongly Regular Separators, and a Genuinely Six-Dimensional Non-Horn Matrix in $`\mathrm{int}\,\mathcal{K}_6^{(2)} \setminus \mathcal{K}_6^{(1)}`$** | `19` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25174131.svg)](https://doi.org/10.5281/zenodo.25174131) | [`papers/preprints/10-quantum-shannon-sub112-parrilo-cop6/`](./papers/preprints/10-quantum-shannon-sub112-parrilo-cop6/) · [PDF](./papers/preprints/10-quantum-shannon-sub112-parrilo-cop6/quantum_shannon_sub112_cop6.pdf) · [`verify_paper10.py`](./papers/preprints/10-quantum-shannon-sub112-parrilo-cop6/verify_paper10.py) |
| **11** | **Unconditional All-Field Lower Bounds for $`\langle 4,2,8\rangle`$ Matrix Multiplication, World-Record Binary Toeplitz Circuits, Artin–Schreier Multiplication, and Machine-Checked Characteristic-3 Determinant–Permanent Separations** | `20` | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25174222.svg)](https://doi.org/10.5281/zenodo.25174222) | [`papers/preprints/11-allfield-428-toep6-rk71-f3-det-per/`](./papers/preprints/11-allfield-428-toep6-rk71-f3-det-per/) · [PDF](./papers/preprints/11-allfield-428-toep6-rk71-f3-det-per/allfield_428_toep6_f3_det_per.pdf) · [`verify_paper11.py`](./papers/preprints/11-allfield-428-toep6-rk71-f3-det-per/verify_paper11.py) |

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

6. **[Paper 6 `v2` — Exact Ternary-Logic Complexity of Ascon, All 28 4-Bit S-Boxes & Flat `AES-66` (`10.5281/zenodo.25174317`)](./papers/preprints/06-ascon-vpternlogd-sbox-optimality/README.md)** (`IACR ePrint`, `cs.CR`):
   - Establishes exact $`\mathrm{VPT}(\mathrm{Ascon}) = 9`$ (depth-`3` strictly unchained `3 + 3 + 3` parallel witness, `-47.06%`, `36`-shard $`r = 8`$ LRAT `22,488,128` RUP) and completes **100% of the `28/28` distinct (`30/30` named) 4-bit symmetric-cipher `VPTERNLOGD` atlas** (histogram `{4: 3, 5: 1, 6: 5, 7: 16, 8: 3}`, including `QARMA_s2 = 7` and the first three proved `VPT = 8` boxes `KLEIN`, `SERPENT_S3`, `SERPENT_S7` via `93`-shard `22,971,145`-RUP LRAT closure), plus first 5-bit APN brackets (`FIDES-5 in [8, 12]`, `SC2000-5 in [8, 23]`, `GF32_inv in [8, 24]`).
   - Synthesizes the flat **`AES-66`** depth-`20` AVX-512 S-box (`-41.59%` vs `[BP10]`, `9,376`-step BV-LRAT, `256/256` FIPS 197, `inv16_5out = 8`, `inv16_6out = 9`, `|Stab(S_AES)| = 1` vs `8`), accompanied by three GCC-verified C99/AVX-512 headers (`ascon_vpternlogd9.h`, `aes66_vpternlogd.h`, `sbox4_atlas28_vpternlogd.h`; `158` total RUP-only LRAT proofs, `49,398,588` RUP additions, `0` RAT).

7. **[Paper 7 `v2` — Zero-Trust Bit-Vector LRAT Certification of Post-Quantum NTT & STARK Small-Field Kernels (`10.5281/zenodo.25174394`)](./papers/preprints/07-pqc-stark-bv-lrat-certification/README.md)** (`cs.CR`, `cs.LO`):
   - Certifies **`63` production kernels (`314` obligations, `337,986` vars, `1,093,115` clauses, `3,063,400` RUP steps, `0` RAT, `0` SMT calls, `17/17` tamper rejections)** across NIST FIPS 203 `ML-KEM` (`8`), FIPS 204 `ML-DSA` (`4`), STARK fields (`7`: `M31`, `BabyBear`, `QM31`, `BabyBear^4`), `Plonky3`/`Flock`/`HQC` `GFNI`/`PCLMULQDQ` + `AES-66`/`inv16` (`24`), and `Plonky3 PR #2609` Proth-Monty31 byte-split NAF (`20`).
   - Proves one-integer-sharp Barrett/Montgomery/Plantard/NTT bounds, the unique involutory `HQC` `0x11d <-> 0x11b` Pascal root (`y = 0x03`, $`T^2 = I`$), the universal $`2^{16} \mid (P - 1)`$ Proth-Monty31 theorem + `{P, 2P}` canonicality dichotomy, `Dao26` `FastBool` exact `(2, 3, 3)` Fermat two-squares minima, and `GLLY26` depth-`1` DFT-pattern convolutions.

8. **[Paper 8 `v2` — Zero-Garbage Reversible Quantum Oracles for NIST Symmetric, ECC & PQC Primitives (`10.5281/zenodo.25174716`)](./papers/preprints/08-nist-pqc-ftqc-reversible-oracles/README.md)** (`quant-ph`, `cs.CR`):
   - Covers all three cryptographic pillars in the uniform Gidney temporary-AND basis: `15` symmetric + `FIPS 202` + `FIPS 203 ML-KEM` oracles (including Markowitz–Xiang CNOT records `Ascon-p^{12} = 17,652` CX, `Keccak-f[1600] = 152,136` CX, `AES MC = 97` CX, and exhaustive $`2^{24}`$-state `AddMod3329Total`), the first open zero-garbage **`Curve25519` & `secp256k1`** cores (`16` linear-Soquet `Qualtran` Bloqs, `BY19` `safegcd` sign-separation proof, `[Lon+26]` ping-pong BGCD counterexamples), and the first open zero-garbage **FIPS 204 `ML-DSA`** core (`12` Bloqs: 1-shot Solinas `MLDSA_NTT_256` `-41.60%` CCZ, `SolinasMulModQ23` `-60.26%` vs Montgomery).
   - Re-prices all families across `6` 2019–2026 qLDPC architectures, `[BMD+26]` 19-QPU distributed WCA (`11.56x` per-QPU shrink), and exact integer NIST `MAXDEPTH` caps, explicitly separating exhaustive/algebraic proofs from `82`-vector wide-circuit `AXIOM v12.2.0` `q01` regression audits.

9. **[Paper 9 `v2` — Closing the Formal-Model-to-Implementation Transfer Gap: 39-Rule Fail-Closed Audit Architecture (`10.5281/zenodo.25151484`)](./papers/preprints/09-defensive-crypto-zk-transfer-audit/README.md)** (`cs.CR`):
   - Establishes a unified **`39`-rule fail-closed defensive audit architecture** (`15` newly evaluated stateful rules across `179` orthogonal contracts: **`95/95` TP = `100%` recall, `0/84` FP = `0%`**) covering `12+` published 2026 Tier-1 zkVM/PQC advisories (`arkworks`, `SP1`, `RISC0`, `OpenVM`, `gnark`, `Plonky3`, `RustCrypto ml-dsa`, `liboqs SLH-DSA`), *PLINK* (`496` `addMod32` forgeries), *Polocolo*, `16,645/16,645` ML-KEM Hertzbleed Barrett CT, even-modulus RLWE, *Proteus* Wasm, and *FerroLens*.
   - Backed by **`21` live `AXIOM v12.2.0` RUP-only BV-LRAT proofs (`95,085` RUP, `0` RAT, `0` SMT, `11/11` tamper rejections)**, the `BaseFoldIOP.lean` Transfer-Gap Theorem, outward `Decimal(135)` CKKS & `7,735`/`7,785`-digit `ML-KEM-768` rational DFR bounds, and the `16`-state `Diffo` transfer-failure partition.

10. **[Paper 10 — Breaking the 112-Vertex Barrier for Entanglement-Assisted Shannon Capacity & Open `COP_6` Separator (`10.5281/zenodo.25174131`)](./papers/preprints/10-quantum-shannon-sub112-parrilo-cop6/README.md)** (`quant-ph`, `math.CO`, `math.OC`):
    - Proves $`v = 112`$ is the exact minimum separating primitive SRG (exhausting all `201` feasible $`v \le 120`$ tuples), yet constructs **all `4` non-isomorphic `109`-vertex deletions of $`Q^-(5,3)`$** strictly beating BOTH Lovász $`\vartheta`$ and Schrijver $`\vartheta'`$ (improving Dec 9, 2026 `arXiv:2612.15316` from `112` to `109`), alongside explicit $`A^2`$-verified constructions of all `8` separating primitive SRGs ($`v \le 319`$, incl. exact integer `O(BvLS_243) <= 32 < 45` & `Co_3`), the universal `GQ(s,t)` iff $`(q,q^2)`$ theorem, and `O_2(McLaughlin) <= 43.102485 < 55` (`>22.5x` sharper).
    - Resolves open `COP_6` $`\mathrm{int}\,\mathcal{K}_6^{(2)} \setminus \mathcal{K}_6^{(1)}`$ via a genuinely 6D non-Horn matrix $`N_6`$ (`6/6` principal `5x5` submatrices in $`\mathrm{SPN}_5`$), certified via exact `126/126` rational SOS, a pure-integer dual `-866787/2000 < 0`, and a literal $`36 \times 36`$ PPT Dicke state witness.

11. **[Paper 11 — Unconditional All-Field $`\langle 4,2,8\rangle`$ Lower Bounds, `TOEP6_RK71`, Artin–Schreier & Exact $`\mathbb{F}_3`$ $`\det/\mathrm{per}`$ Separations (`10.5281/zenodo.25174222`)](./papers/preprints/11-allfield-428-toep6-rk71-f3-det-per/README.md)** (`cs.CC`, `math.AG`, `math.AC`):
    - Proves unconditional all-field $`50 \le R_K(\langle 4,2,8\rangle) \le 51`$ over *every* field $`K`$ (`51/51` branches killed via universal `Satz C` Cubic-Prolongation + Porteous + Gotzmann + `6` $`\mathbb{Z}`$-unimodular minors), lifts $`\langle 4,2,9\rangle`$ $\mathrm{Gr}(2,5)$ Porteous to `230` (`96/112` killed), and certifies exact $`R_{\mathbb{F}_2}(\langle 3,2,16\rangle) = 79`$.
    - Exhibits world-record **`TOEP6_RK71`** (`71` ANDs, `-7` vs `78`, `4,194,304/4,194,304` verified, `72,102`-RUP LRAT), proves the char-free Riccati–Hamiltonian `Toep_n` spectral identity (`511/511` `Toep_5` cosets), beats `[GS96]` via Artin–Schreier $`C_8/\mathbb{F}_{16}`$ ($`T_{13} \le 56,487`$, $`T_{14} \le 120,159`$), and delivers the first machine-checked exact $`\mathbb{F}_3`$ separations $`R_{\mathbb{F}_3}(\mathrm{per}_3) = 4 < 5 = R_{\mathbb{F}_3}(\det_3)`$ and $`R_{\mathbb{F}_3}(\mathrm{per}_4) = 8 < 12 = R_{\mathbb{F}_3}(\det_4)`$ (`8/8` LRATs, `122,944` RUP).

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

python3 papers/preprints/10-quantum-shannon-sub112-parrilo-cop6/verify_paper10.py
python3 papers/preprints/10-quantum-shannon-sub112-parrilo-cop6/verify_paper10.py --selftest

python3 papers/preprints/11-allfield-428-toep6-rk71-f3-det-per/verify_paper11.py
python3 papers/preprints/11-allfield-428-toep6-rk71-f3-det-per/verify_paper11.py --selftest
```

---

## License

- **Manuscripts (`*.tex`, `*.bib`, `*.pdf`)**: [Creative Commons Attribution 4.0 International (`CC-BY-4.0`)](https://creativecommons.org/licenses/by/4.0/)
- **Verification Suites, C Headers & Certificate Bundles (`verify_paper*.py`, `*.h`, `*.bin.zlib`)**: [MIT License](./LICENSE)
