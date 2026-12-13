#!/usr/bin/env python3
"""Standalone pure-stdlib verification script for Paper 6 v2:
  Exact Ternary-Logic Gate Complexity of Ascon, All 28 Symmetric 4-Bit S-Boxes,
  and a Flat 66-Gate Depth-20 AVX-512 AES S-Box
  (Houssem Aguentil, Impius-Lab, Algiers, Algeria, 2026)

Zero external dependencies (Python 3.12+ stdlib only; zero AST floats). Verifies:
  1. Official NIST SP 800-232 Ascon 5-bit S-box, exact 2-VPT counts [0,1,10,1,8],
     optimal 9-gate depth-3 unchained schedule, and Keccak chi_5 (5 gates, depth 1).
  2. Constructive (I_pre, R U I_post, S) DAG canonicalization and 100% literal CNF
     clause satisfaction for both n = 5 (4 modes) and n = 4 (25-shard encoder).
  3. Byte-for-byte deterministic regeneration & SHA-256 of all 36/36 Ascon r = 8
     UNSAT CNFs (44,582 vars, 509,259 clauses, 8,184,546 bytes, manifest fb6c9dd8a2deb921).
  4. Complete exact 28/28 distinct (30/30 named) 4-bit symmetric-cipher S-box atlas
     with exact histogram {4:3, 5:1, 6:5, 7:16, 8:3}, all 22/22 unsharded r*-1 CNFs,
     and the 93-shard r = 7 closure (QARMA_s2=7, KLEIN=SERPENT_S3=SERPENT_S7=8).
  5. Flat 66-gate depth-20 FIPS 197 AES S-box (256/256, 11/66 <= 2-in, -41.59%),
     exact inv16_kout staircase (4,5,6,7,9 outputs), and live ZZ26a/ZZ26b rigidity.
  6. Explicit 5-bit APN brackets (FIDES-5 [8,12] with |G_1| = 1,140, SC2000-5 [8,23],
     GF32_inv [8,24]) and all 3 unsharded r = 7 UNSAT CNFs (1,155 vars, 13,389 clauses).
  7. Pure-Python line-by-line RUP replay of four embedded real UNSAT LRAT proofs
     (ascon_r8_k1_o0, GIFT_r5, KLEIN k1_o1, SERPENT_S7 k1_o3) and 158-proof accounting.
  8. Direct C-source parsing and bit-exact evaluation of every _u64 and _avx512 kernel
     in ascon_vpternlogd9.h, aes66_vpternlogd.h, and sbox4_atlas28_vpternlogd.h.
  9. Programmatic main.tex parity check verifying Table 1, Table 3, Tables 7-10 gate
     schedules, headline figures, and zero raw hash telemetry before \\appendix.
 10. Zero-AST-float and pure-LF hygiene audit, plus --selftest (>= 36 fail-first mutants).

Usage:
  python3 verify_paper6.py
  python3 verify_paper6.py --selftest
"""

from __future__ import annotations

import ast
import base64
from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
from itertools import combinations
from pathlib import Path
import re
import sys
import time
import zlib

SCRIPT_DIR = Path(__file__).resolve().parent


# =============================================================================
# 0. Exact Rational / Decimal Outward Rounding & Core Boolean / GF(2^m) Primitives
# =============================================================================

def _frac_bounds(frac: Fraction, prec: int = 135) -> tuple[Decimal, Decimal]:
    num_d = Decimal(frac.numerator)
    den_d = Decimal(frac.denominator)
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        lo = num_d / den_d
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_CEILING
        hi = num_d / den_d
    return lo, hi


def _fmt_dn(val: Decimal, places: int) -> str:
    q = Decimal(10) ** (-places)
    with localcontext() as ctx:
        ctx.prec = 140
        ctx.rounding = ROUND_FLOOR
        return f"{val.quantize(q):f}"


def _fmt_up(val: Decimal, places: int) -> str:
    q = Decimal(10) ** (-places)
    with localcontext() as ctx:
        ctx.prec = 140
        ctx.rounding = ROUND_CEILING
        return f"{val.quantize(q):f}"


def _pct_delta_bounds(new_val: int, ref_val: int) -> tuple[str, str]:
    lo, hi = _frac_bounds(Fraction(100 * (new_val - ref_val), ref_val), 135)
    return _fmt_dn(lo, 2), _fmt_up(hi, 2)


def _pct_ratio_bounds(num: int, den: int) -> tuple[str, str]:
    lo, hi = _frac_bounds(Fraction(100 * num, den), 135)
    return _fmt_dn(lo, 2), _fmt_up(hi, 2)


def _gf_mul(a: int, b: int, poly: int, bits: int) -> int:
    res = 0
    hi_bit = 1 << (bits - 1)
    mask = (1 << bits) - 1
    red = poly & mask
    for _ in range(bits):
        if b & 1:
            res ^= a
        carry = a & hi_bit
        a = (a << 1) & mask
        if carry:
            a ^= red
        b >>= 1
    return res


def _gf_pow(a: int, exp: int, poly: int, bits: int) -> int:
    res = 1
    base = a
    e = exp
    while e > 0:
        if e & 1:
            res = _gf_mul(res, base, poly, bits)
        base = _gf_mul(base, base, poly, bits)
        e >>= 1
    return res


def _gf_inv(a: int, poly: int, bits: int) -> int:
    return 0 if a == 0 else _gf_pow(a, (1 << bits) - 2, poly, bits)


def _fips197_sbox_table() -> tuple[int, ...]:
    """Compute exact 256-entry FIPS 197 AES S-box from first principles."""
    out: list[int] = []
    for x in range(256):
        inv = _gf_inv(x, 0x11B, 8)
        s = inv
        for sh in (1, 2, 3, 4):
            s ^= ((inv << sh) | (inv >> (8 - sh))) & 0xFF
        out.append(s ^ 0x63)
    return tuple(out)


def _gf16_nb_inv_table() -> tuple[int, ...]:
    """Compute Canright GF(16) normal-basis inversion lookup table from first principles."""
    def gf4_mul_nb(x: int, y: int) -> int:
        a0, a1 = x & 1, (x >> 1) & 1
        b0, b1 = y & 1, (y >> 1) & 1
        m = (a0 ^ a1) & (b0 ^ b1)
        return (m ^ (a0 & b0)) | ((m ^ (a1 & b1)) << 1)

    def gf16_mul_nb(x: int, y: int) -> int:
        g0, g1 = x & 3, (x >> 2) & 3
        h0, h1 = y & 3, (y >> 2) & 3
        p = gf4_mul_nb(gf4_mul_nb(g0 ^ g1, h0 ^ h1), 1)
        return (gf4_mul_nb(g0, h0) ^ p) | ((gf4_mul_nb(g1, h1) ^ p) << 2)

    return tuple(
        0 if x == 0 else next(y for y in range(1, 16) if gf16_mul_nb(x, y) == 15)
        for x in range(16)
    )


def _gate_active_slots(imm: int) -> tuple[bool, bool, bool]:
    """Return active flags for input slots (a, b, c) of a VPTERNLOGD 8-bit immediate."""
    act = []
    for s_idx in range(3):
        bit = 1 << (2 - s_idx)
        act.append(any(((imm >> m) & 1) != ((imm >> (m ^ bit)) & 1) for m in range(8)))
    return (act[0], act[1], act[2])


def _gate_active_arity(imm: int) -> int:
    a, b, c = _gate_active_slots(imm)
    return int(a) + int(b) + int(c)


def _sbox_du_and_props(tbl: tuple[int, ...], n_in: int) -> tuple[bool, int, list[int], list[int]]:
    n_rows = 1 << n_in
    is_bij = len(tbl) == n_rows and set(tbl) == set(range(n_rows))
    du = 0
    for dx in range(1, n_rows):
        cnt = Counter(tbl[x] ^ tbl[x ^ dx] for x in range(n_rows))
        m = max(cnt.values())
        if m > du:
            du = m
    ess: list[int] = []
    degs: list[int] = []
    for o in range(n_in):
        sh = n_in - 1 - o
        f = [(tbl[x] >> sh) & 1 for x in range(n_rows)]
        ess.append(sum(1 for b in range(n_in) if any(f[x] != f[x ^ (1 << b)] for x in range(n_rows))))
        anf = f[:]
        for b in range(n_in):
            step = 1 << b
            for x in range(n_rows):
                if x & step:
                    anf[x] ^= anf[x ^ step]
        degs.append(max((x.bit_count() for x in range(n_rows) if anf[x]), default=0))
    return is_bij, du, ess, degs


def _eval_vpt_dag(
    n_in: int,
    gates: tuple[tuple[int, int, int, int], ...],
    outs: tuple[int, ...],
    tbl: tuple[int, ...],
    msb_first: bool = True,
    outs_are_gate_idx: bool = True,
) -> tuple[int, int, int]:
    """Evaluate a VPTERNLOGD DAG on all 2^n_in inputs.
    Returns (wire_dag_depth, functional_depth, count_arity_le2).
    Raises AssertionError on any index/semantics mismatch.
    """
    n_rows = 1 << n_in
    w_depths = [0] * n_in
    f_depths = [0] * n_in
    ar_le2 = 0
    for k, (a, b, c, imm) in enumerate(gates):
        lim = n_in + k
        if not (0 <= a < lim and 0 <= b < lim and 0 <= c < lim and 0 <= imm <= 255):
            raise AssertionError(f"DAG_GATE_BOUNDS_FAIL: k={k} gate={(a, b, c, imm)}")
        w_depths.append(1 + max(w_depths[a], w_depths[b], w_depths[c]))
        act = _gate_active_slots(imm)
        act_d = [f_depths[w] for w, flag in zip((a, b, c), act) if flag]
        f_depths.append(1 + (max(act_d) if act_d else 0))
        if sum(1 for flag in act if flag) <= 2:
            ar_le2 += 1
    for x in range(n_rows):
        ws = [(x >> b_i) & 1 for b_i in range(n_in)]
        for a, b, c, imm in gates:
            ws.append((imm >> ((ws[a] << 2) | (ws[b] << 1) | ws[c])) & 1)
        got = 0
        if msb_first:
            for o_slot in outs:
                w_idx = (n_in + o_slot) if outs_are_gate_idx else o_slot
                got = (got << 1) | ws[w_idx]
        else:
            for b_pos, o_slot in enumerate(outs):
                w_idx = (n_in + o_slot) if outs_are_gate_idx else o_slot
                got |= ws[w_idx] << b_pos
        if got != tbl[x]:
            raise AssertionError(f"DAG_EVAL_MISMATCH: x={x} got={got} exp={tbl[x]}")
    return max(w_depths[n_in:], default=0), max(f_depths[n_in:], default=0), ar_le2


def _dag_sha16(gates: tuple[tuple[int, int, int, int], ...], outs: tuple[int, ...]) -> str:
    canon = "\n".join(f"{a},{b},{c},{imm}" for a, b, c, imm in gates) + "|" + ",".join(map(str, outs))
    return hashlib.sha256(canon.encode("ascii")).hexdigest()[:16]


def _dag_sha16_semi(gates: tuple[tuple[int, int, int, int], ...], outs: tuple[int, ...]) -> str:
    canon = ";".join(f"{a},{b},{c},{imm}" for a, b, c, imm in gates) + "|outs=" + ",".join(map(str, outs))
    return hashlib.sha256(canon.encode("ascii")).hexdigest()[:16]


def _flip_slot_imm(imm_v: int, s_idx: int) -> int:
    sh = 2 - s_idx
    res = 0
    for m in range(8):
        if (imm_v >> (m ^ (1 << sh))) & 1:
            res |= 1 << m
    return res


def _eval_ascon_dag(gs: list[tuple[int, int, int, int]], omap: dict[int, int]) -> list[int]:
    slot_by_o = {o: g_k for g_k, o in omap.items()}
    out_tbl: list[int] = []
    for x in range(32):
        ws = [(x >> b) & 1 for b in range(5)]
        for a, b, c, imm in gs:
            ws.append((imm >> ((ws[a] << 2) | (ws[b] << 1) | ws[c])) & 1)
        val = 0
        for o in range(5):
            val = (val << 1) | ws[5 + slot_by_o[o]]
        out_tbl.append(val)
    return out_tbl


# =============================================================================
# 1. Pure-Python DIMACS Parser & Fail-Closed RUP-Only LRAT Verifier
# =============================================================================

def _parse_dimacs_bytes(raw: bytes) -> tuple[int, list[list[int]]]:
    n_vars = 0
    clauses: list[list[int]] = []
    for raw_l in raw.decode("ascii").splitlines():
        s = raw_l.strip()
        if not s or s.startswith("c"):
            continue
        if s.startswith("p cnf"):
            n_vars = int(s.split()[2])
            continue
        lits = [int(t) for t in s.split()]
        if lits and lits[-1] == 0:
            clauses.append(lits[:-1])
    return n_vars, clauses


def _verify_lrat_pure_py(n_vars: int, clauses: list[list[int]], lrat_text: str) -> tuple[bool, int, int, str]:
    """Pure-Python fail-closed RUP-only LRAT checker (rejects missing hints, non-unit, RAT hints, missing empty clause)."""
    db: dict[int, list[int]] = {i + 1: list(cl) for i, cl in enumerate(clauses)}
    n_add = 0
    n_del = 0
    derived_empty = False
    for line_no, raw_line in enumerate(lrat_text.splitlines(), 1):
        toks = raw_line.strip().split()
        if not toks:
            continue
        if len(toks) >= 2 and toks[1] == "d":
            if toks[-1] != "0":
                return False, n_add, n_del, f"L{line_no}: del line missing 0 terminator"
            for tok in toks[2:-1]:
                cid = int(tok)
                if cid not in db:
                    return False, n_add, n_del, f"L{line_no}: del unknown cid {cid}"
                del db[cid]
                n_del += 1
            continue
        cid = int(toks[0])
        if cid in db:
            return False, n_add, n_del, f"L{line_no}: duplicate cid {cid}"
        try:
            z1 = toks.index("0", 1)
            z2 = toks.index("0", z1 + 1)
        except ValueError:
            return False, n_add, n_del, f"L{line_no}: malformed add line"
        if z2 != len(toks) - 1:
            return False, n_add, n_del, f"L{line_no}: trailing tokens after hints"
        cl = [int(t) for t in toks[1:z1]]
        hints = [int(t) for t in toks[z1 + 1 : z2]]
        asgn: dict[int, bool] = {}
        taut = False
        for lit in cl:
            v = -lit if lit < 0 else lit
            if v < 1 or v > n_vars:
                return False, n_add, n_del, f"L{line_no}: literal {lit} out of range"
            val = lit < 0
            if v in asgn and asgn[v] != val:
                taut = True
            asgn[v] = val
        if taut:
            return False, n_add, n_del, f"L{line_no}: tautological clause"
        conflict = False
        for h in hints:
            if h < 0:
                return False, n_add, n_del, f"L{line_no}: RAT hint {h} unsupported in RUP-only verifier"
            hcl = db.get(h)
            if hcl is None:
                return False, n_add, n_del, f"L{line_no}: unknown hint cid {h}"
            sat = False
            unassigned: list[int] = []
            for lit in hcl:
                v = -lit if lit < 0 else lit
                if v in asgn:
                    if asgn[v] == (lit > 0):
                        sat = True
                        break
                else:
                    unassigned.append(lit)
            if sat:
                continue
            if len(unassigned) == 0:
                conflict = True
                break
            if len(unassigned) == 1:
                ul = unassigned[0]
                asgn[-ul if ul < 0 else ul] = (ul > 0)
            else:
                return False, n_add, n_del, f"L{line_no}: hint {h} non-unit ({len(unassigned)} open)"
        if not conflict:
            return False, n_add, n_del, f"L{line_no}: RUP check did not reach conflict"
        db[cid] = cl
        n_add += 1
        if len(cl) == 0:
            derived_empty = True
            break
    if not derived_empty:
        return False, n_add, n_del, "Empty clause never derived"
    return True, n_add, n_del, "VERIFIED_RUP"


# =============================================================================
# 2. Ground-Truth Data Tables & Embedded Compact Real UNSAT LRAT Proofs
# =============================================================================

def _data_ascon_sbox() -> tuple[int, ...]:
    return (
        0x04, 0x0B, 0x1F, 0x14, 0x1A, 0x15, 0x09, 0x02,
        0x1B, 0x05, 0x08, 0x12, 0x1D, 0x03, 0x06, 0x1C,
        0x1E, 0x13, 0x07, 0x0E, 0x00, 0x0D, 0x11, 0x18,
        0x10, 0x0C, 0x01, 0x19, 0x16, 0x0A, 0x0F, 0x17,
    )


def _data_ascon_9gate_witness() -> list[tuple[int, int, int, int]]:
    return [
        (0, 3, 4, 0x96), (0, 1, 4, 0x3C), (2, 3, 5, 0x9A), (1, 2, 3, 0x66),
        (3, 6, 7, 0x36), (1, 7, 8, 0x9C), (0, 1, 8, 0x65), (4, 6, 8, 0x56),
        (3, 6, 7, 0x6C),
    ]


def _data_keccak_chi5() -> tuple[tuple[int, ...], tuple[int, ...], tuple[tuple[int, int, int, int], ...]]:
    tbl = tuple(
        sum(
            ((((x >> (4 - i)) & 1) ^ (((((x >> (4 - ((i + 1) % 5))) & 1) ^ 1) & ((x >> (4 - ((i + 2) % 5))) & 1)))) << (4 - i))
            for i in range(5)
        )
        for x in range(32)
    )
    gates = (
        (4, 3, 2, 0xD2),
        (3, 2, 1, 0xD2),
        (2, 1, 0, 0xD2),
        (1, 0, 4, 0xD2),
        (0, 4, 3, 0xD2),
    )
    return tbl, (0, 1, 2, 3, 4), gates


def _compute_ascon_2vpt_counts(tbl: tuple[int, ...]) -> tuple[int, int, list[int]]:
    """Enumerate all normalized 3-input depth-1 5-bit functions (1,145 total; 1,140 non-input G_1)
    and count 2-gate realizations N_2(y_0..y_4) for Ascon.
    """
    in_tts = {sum(((x >> b) & 1) << x for x in range(32)) for b in range(5)}
    g0_set: set[int] = set()
    for a, b, c in combinations(range(5), 3):
        for imm in range(2, 256, 2):
            tt_bits = 0
            for x in range(32):
                idx = (((x >> a) & 1) << 2) | (((x >> b) & 1) << 1) | ((x >> c) & 1)
                if (imm >> idx) & 1:
                    tt_bits |= 1 << x
            if tt_bits != 0:
                g0_set.add(tt_bits)
    g1_non_input = len(g0_set - in_tts)
    pairs = list(combinations(range(5), 2))
    out_tts = [sum(((tbl[x] >> (4 - o)) & 1) << x for x in range(32)) for o in range(5)]
    counts = [0] * 5
    for g0 in g0_set:
        for o in range(5):
            yt = out_tts[o]
            ok = False
            for a, b in pairs:
                seen = [-1] * 8
                good = True
                for x in range(32):
                    idx = (((x >> a) & 1) << 2) | (((x >> b) & 1) << 1) | ((g0 >> x) & 1)
                    yb = (yt >> x) & 1
                    if seen[idx] == -1:
                        seen[idx] = yb
                    elif seen[idx] != yb:
                        good = False
                        break
                if good:
                    ok = True
                    break
            if ok:
                counts[o] += 1
    return len(g0_set), g1_non_input, counts


def _data_ascon_r8_36() -> tuple[tuple[str, str, int | None, tuple[int, ...], int, int, int, str, int, int, int, str, str, int, int], ...]:
    """All 36 certified LRAT Ascon r=8 shards (1 unch + 5 k1 + 5 k2 + 5 k3_ex1 + 20 k3_ge2)."""
    return (
        ('ascon_r8_unch', 'unchained', None, (), 1132, 12724, 191176, '9732010aaded74eda7a7d49a4663aa577e9212b7931db1f3a4287aeb343025fd', 196627, 190531, 45957003, 'e476ff9abb0dad5c3e76bcc84111555bff734721100d2ae7cc2684f6d27690e3', 'e060d63dfa3dba253232ea932e341855f51e8be2af1a3864a3a62741195b4da8', 472322, 6179),
        ('ascon_r8_k1_o0', 'k1_general', 1, (0,), 1296, 15145, 248113, '4dd471637be032e90d0587aeb7ed94b5f6c178656b1448d70e33d5a8d4766317', 1597, 3712, 196223, '868fa180fbd636d9301d0133f2813ea2ec10f53d3ba03cf1992ecbca52e311a0', '99181bdeb846b8fc2bc6d76d1366f63d23ad11133949d5b60f60a97c8f41916c', 5666, 45),
        ('ascon_r8_k1_o1', 'k1_general', 1, (1,), 1296, 15145, 248113, 'c8532953c1ac0261c2f73ebf177dd7f6a4de38648dfb4fceed9320a619b900be', 171426, 162319, 39317472, '0cb4cabc25f3173e7ac0c1fd039a19a0934d8481e64437ca050441dfb542a623', '7673145cf5070afbbeb63f9f90fbc26900117b44e2b54cc4bff8a6a2381af589', 389462, 3898),
        ('ascon_r8_k1_o2', 'k1_general', 1, (2,), 1296, 15145, 248113, '58d84ed1c7b623fe1793505b124a60c8c53cc10fbec3e3b0e00098c392eb6d9a', 437638, 420090, 107702272, '196b01345056cd083e95e57fa9308f5664b5ddab3362cba94bb4730633f2c606', '9704cb4291cee6105839347b8732ad08eaf34af27212c64e17f8856830d89b6c', 1069199, 12703),
        ('ascon_r8_k1_o3', 'k1_general', 1, (3,), 1296, 15145, 248113, '81252932618236c320a94db763abf7c11f5ee0575dc9830555658d2206698342', 77763, 80325, 16731866, '45f4d6a378a5a30df1d004354faedc72b146b2dba0a2f7e51ac30281bdfe3cbf', '5976fd79ca05618b86d43ec589b54608ef2bc57399d825d7399e747921b2b531', 158537, 1650),
        ('ascon_r8_k1_o4', 'k1_general', 1, (4,), 1296, 15145, 248113, 'b3f4af02fa77a1deedca5f8e01a2d6ed6c8e00f74aaa1cc9e79a3a435f39492d', 233745, 215392, 55280285, '3d3366295844435390dd11f84729e48db13726b354923682ed4c606115866336', '43cb990dfda4deaf376b6f04fb4ea0cfa911a96970ac394dde7e3ecf90f89136', 550966, 6123),
        ('ascon_r8_k2_o0', 'k1_general', 2, (0,), 1290, 15053, 247295, 'c73a38bc9806e661a48a408d9ae5fb179ea3d0ffc2da87e22e6e6db88e352de7', 453466, 442564, 128329804, '1124c3de7e06b281e6a1b09e701416ce05b1aec76af74ac77009348de6d7a1e8', '2626f5a12875c27c7a930896f7d5e347fc2827383d673efd6ce641fd6a65b654', 1261545, 15533),
        ('ascon_r8_k2_o1', 'k1_general', 2, (1,), 1290, 15053, 247295, '3a619294a6774d01907242f9f40a0dabbd5530947d1760586efacb7ec301f65d', 775232, 764601, 252503761, 'a911e43c1dee5949364ab878a400511bbd400ecb673016e9106cc06846b8f362', '729d2579ca39c54d5c90aa35f7d283e4eb5ca9a04540dee3f10abbb8021c8bc8', 2522336, 32576),
        ('ascon_r8_k2_o2', 'k1_general', 2, (2,), 1290, 15053, 247295, '05b6417274c3e40aa2d0ddae50e01d2b6c73810cadcb5c2bb5ddd85d0302fed3', 1317607, 1282444, 421060249, '87059e43e7a77ca50217f042bd6197460f3c752f50cc9c57a66ce0c2b6c56fe8', 'bcfa01c47298456f86e268a018e93e0a12095e7e265c5fcfb8d1d9d3bffc242d', 4452430, 60610),
        ('ascon_r8_k2_o3', 'k1_general', 2, (3,), 1290, 15053, 247295, '2338b8fd88ad8626b5a709557f5148cbfc2798f293b71674788ae183b8a5f0da', 678723, 662179, 191247594, '5f57c8c8f9a0e3d620fea586a36b98b3cce689ae3e6e5b5b6be1a9992ae7f67d', 'ceb36143bbedc49183840de517d4f388e439a5c7f639fb6cd40165eaa4483a4b', 1985106, 28176),
        ('ascon_r8_k2_o4', 'k1_general', 2, (4,), 1290, 15053, 247295, 'f396eca56f881f0b8e0003d6e2ca3497054cbf511019ccef800e6a939d34df86', 915570, 905169, 307498221, '31d4907edc2a56f2e5fcb678ea73fab473f94e7689b6bf38d725105e6144616d', 'b32a9c29fe62c9202b8408be5fc90f5d81a78cf45975a8ef619e07a214830904', 3063799, 42073),
        ('ascon_r8_k3_ex1_o0', 'k3_exact1', None, (0,), 1132, 12713, 191142, '8d4fc14338bab22123449f7debeb31558e89fa2bb60091b9600ce064ad516ead', 204975, 206501, 50568656, '66f848939d355f7df21525508c7abc0c14ac827906d8716a8c6ae20fb422fb23', 'c6c72faf5a8c7c614ff849fdc03d1942436b2a9777d838d7f22e0dfc59c5fb66', 521484, 7029),
        ('ascon_r8_k3_ex1_o1', 'k3_exact1', None, (1,), 1132, 12713, 191142, '60148c450c7d21d3b0c664d7f6287486c28dd1e53dc0687a6a4fa6d5f7298a08', 243359, 239451, 61921194, '8228f583538a694fdf2d157b8a3ea99d48d101d098d06202c92b6f9e7c55ba69', 'd83ff2c22b002440a25c3bfd1cb85af40f528b5963c7a286d94a47d0d5c8c850', 621926, 8409),
        ('ascon_r8_k3_ex1_o2', 'k3_exact1', None, (2,), 1132, 12713, 191142, '0e3c2fe16a8cd85317735f8d7f08fd21b588ae40a2e0d0f1a4e5e86a6b939a56', 335132, 319913, 85800442, '9a8b5ddd7b3dec7b591745c3a3f659dec766000b0975a965e0872c4d57d1661a', 'ff0388c1d0ae0b80831f69678569b85493fb73ab0e35e47a774b00b709c9ec31', 869741, 11721),
        ('ascon_r8_k3_ex1_o3', 'k3_exact1', None, (3,), 1132, 12713, 191142, '51ebac8f183fedcf9fffc27f66b12dbda14b781b03320c8ff6304b5f0bdf21fa', 242306, 240729, 63003542, '940bbdb0e7f30655edf0dd437d8bdecfa9099373774c1cde94af295cbb4e0504', '61976d592204992fd023ca0932fc55a5cd6ea4b2c8c5d7aeceb33f665c13cfaa', 670549, 8725),
        ('ascon_r8_k3_ex1_o4', 'k3_exact1', None, (4,), 1132, 12713, 191142, 'acbaea1780627097f076e97ccf64575707947889d9d49e85752eba40a0b2f5c2', 301851, 298703, 80242958, '2384407e9db60804c7d12d36a08414012b8797d0a57d5c27e4c670ecb7795db7', '56efc8634b0dc9102ca72b71bd9fd321b70c752dace870140ea3b72a2767bdc5', 821563, 11298),
        ('ascon_r8_k3_ge2_o0_o1', 'k3_ge2', None, (0, 1), 1243, 14099, 228031, '2fbf714473189a0d2639644938fe054ae203511010853b91ff17cc79e91b0378', 289527, 281811, 71637926, 'a77b069104475b8aa045951feabe12e930bf706823d44376c5c05dfb9564e808', '1269d206995dd498773e28ccce8ad110b7db727dc47f71422ced95db6106af44', 728331, 9615),
        ('ascon_r8_k3_ge2_o0_o2', 'k3_ge2', None, (0, 2), 1243, 14099, 228031, '9d80fd36f0571340256f9c0955cdce4586a85196be85e09d1c36b16cdc33ef95', 571049, 527646, 155861330, '65414311cf2998ef8988f4ca01d0475754b4f226da53a76d09bbf97990f90c5f', 'f5c89701d6fe277f92bcde13e6b84dae9c12874876bb3eeb8e9818764133cd98', 1586526, 24632),
        ('ascon_r8_k3_ge2_o0_o3', 'k3_ge2', None, (0, 3), 1243, 14099, 228031, '369917e96f8ddb53a7a76d65e57d71f78cc5654fb31ff7e089e96872f4192308', 323390, 325429, 84026958, 'b02937706bf17a4d940478d4975823da2aa17fbf497ad20f1fab29b8b544b598', 'dfbde3eb5ca44671e00f154aac4a64611f3ae47b3ad878ea9f15c1d62a1a8042', 874370, 11249),
        ('ascon_r8_k3_ge2_o0_o4', 'k3_ge2', None, (0, 4), 1243, 14099, 228031, '4f5fb6002bd05ba6b844fbf40703fe314a473ab89e6f77a08c1f720093c3fdd5', 779736, 731162, 220816731, '4370eb83a7b05b011d2a09bc96e335511211c2d785c6d0ae08d79b881ae0bc3a', '9e4522a2b0898544d2029bb16461113d22f6f9bcb286e5299c58a16695839d78', 2249997, 38596),
        ('ascon_r8_k3_ge2_o1_o0', 'k3_ge2', None, (1, 0), 1243, 14099, 228031, '580408c9a4535b277dcf40f2f0a3223c3ee6ae66aa66c1d57fa0221713ac2f90', 305747, 292862, 76807321, 'e172d2fc3b1ffad452f13cc0833662a2267f4a73dbd275d01e62cb8add3dd90a', '11fd254a0894dd11e3a86109cc745906df37231238659429da1de8574ccadf23', 823882, 10495),
        ('ascon_r8_k3_ge2_o1_o2', 'k3_ge2', None, (1, 2), 1243, 14099, 228031, 'da7af483bcdb13f3e2e1161c81760a79f79285500e4cbbae8f1d33e4c580e312', 936878, 941842, 266545548, '985fdc4e5570ecc270bb7bfaaee72a7727eda249110a743104f0c3cdf8f46aee', '916eb79fbef76305f51a3acc2916619178102c42267a5b10f497f4bcd3d43dfd', 2744016, 47850),
        ('ascon_r8_k3_ge2_o1_o3', 'k3_ge2', None, (1, 3), 1243, 14099, 228031, 'f43e2752390daec1e5781a90c00de56578aabc56896d462609fc39f176787508', 1165905, 1136456, 362769417, '1a83c17d548176482ae27ecdd8c97573690c669234d1ea0bde8d7e123e28e57c', 'ad64a8e5ee97d811496a4adb2521d257d99d8b774a8ab7846f9a48970f0544fa', 3821751, 67794),
        ('ascon_r8_k3_ge2_o1_o4', 'k3_ge2', None, (1, 4), 1243, 14099, 228031, '027ae1227d7a74e9250d60ad3116f5bd6133074a86d51c639a4af0e4ddd10e42', 891397, 865602, 271027904, '284ca6aed8ecaee2c45ccbd8c8984a1a25f17ece4656a4454627e973a0b6227b', 'd6591ffe38b7fbad0ef333fb2fc0f42d8f0ce2c272e51e65a9760d27508e3166', 2770039, 43821),
        ('ascon_r8_k3_ge2_o2_o0', 'k3_ge2', None, (2, 0), 1243, 14099, 228031, 'cf0c86c1b3fe533176fc40b606320c562c792a2c8e321f9414d9966585d01497', 881777, 879984, 263693179, '3ef63675814ae03b0a08507562779d4398fb979239ede8784d014142cb9146d8', '7cb6f356d5e14c3d11ab8bbd32a64504fdda7f2673835568afd55d4bf49485f3', 2690793, 44108),
        ('ascon_r8_k3_ge2_o2_o1', 'k3_ge2', None, (2, 1), 1243, 14099, 228031, '9f614c760fada2755da2b0fbdd8e6ab4e7aa02bc6c96b5a6e3135a27bc9fb3db', 1139492, 1119003, 358619880, '7feae165ac32b1ac5b86d06eeb85d2c4ad75532b950e94a50d7fec7f2e0b3946', '53821a8a25c05004ae2b72be227be73096358361102a35cd6f77c098177bdc67', 3742684, 61293),
        ('ascon_r8_k3_ge2_o2_o3', 'k3_ge2', None, (2, 3), 1243, 14099, 228031, 'bb9fecfc05bea3d7fb7968b21bd581ca1d43a8c9db3831cfe5aec2302c211bfd', 1082412, 1074350, 307599065, '3c51ebf255f178fbfae8c63a61bd13523cefe9d72aa02cd852ce3d1234918c33', '947ee11dd46eced1468bee911da9dfe697961e7ad6bbaa1f740d1e66dc7b2fe5', 3226498, 51705),
        ('ascon_r8_k3_ge2_o2_o4', 'k3_ge2', None, (2, 4), 1243, 14099, 228031, 'e20eae07913f0d37fa91f24638df8f2c646910009e4fbb2a91b91c7971902fdc', 984506, 976139, 286211896, '2fef85405415a0fa76ccddcdff44c371e7080791be7b49b2f992c55ba45d5149', 'f7b1f996ddc6f9510198a3ad14c87045499bb1cbd5748db4a25f2a1e1caef7d7', 2916142, 47215),
        ('ascon_r8_k3_ge2_o3_o0', 'k3_ge2', None, (3, 0), 1243, 14099, 228031, '97c29a59badd1bd1bfe54fa48e11400126f81ffe2c224feeb9662c365721c8c7', 316912, 305300, 80532224, '51370eed3d3a583375132ce60071bdda513fdb24cd59dbf27ce73dffc1f41568', 'f555d5b8b4a11ae001cf9279ac8cf493b2935e3dd92c92e84551dab295b0e442', 806898, 10858),
        ('ascon_r8_k3_ge2_o3_o1', 'k3_ge2', None, (3, 1), 1243, 14099, 228031, 'b26d658b8e1d16f984cd14347ef03e84134d6c7cdf6f235575a5042611740ea6', 1235406, 1231499, 390910877, 'e4768cc5f5c141eb06b6995ad7bcadfcc9e913f9c6ecf1a8429f29ed0925ebbc', 'd91154c02437a1feced9a410e2912cfb59e465b26b9028da2b091585aa1805db', 4252501, 71090),
        ('ascon_r8_k3_ge2_o3_o2', 'k3_ge2', None, (3, 2), 1243, 14099, 228031, '2dc1ea25e5c651744a8a7c1b20c12c7a706d78c71d62af45909c268db84c36f3', 790642, 782728, 216856771, '4aa7b3938d98dffb90ab6767fe316784d5a662a1c874df4810e41ab282fdc485', '4a0481721d52a41d408e38e718d757aa5d079b2e18438af85a0701ec769af48b', 3141625, 37700),
        ('ascon_r8_k3_ge2_o3_o4', 'k3_ge2', None, (3, 4), 1243, 14099, 228031, 'af8789ee7dcff354e771a02e8414a34d4411a824a7423a6b4379e4515ef892b7', 740014, 687637, 213004056, '0a8891859704c8226ea6b0adfb88eaf98e68826b7646efc5a1c26d49d1179075', '6ed40eb97302c6dc5a69d4b292cdefe1c987dc56fd9e80bd20dac44876ebe377', 3245308, 56900),
        ('ascon_r8_k3_ge2_o4_o0', 'k3_ge2', None, (4, 0), 1243, 14099, 228031, 'ac5d46fe8a9c43714cd24f8091809cab8aecd9fce80b6fecc843166be7322e1d', 1068033, 1042975, 331444752, 'e44f0df873fb4556bbbfd485f9b0918c9f2b932587156d26154e584c726f75aa', '25fb3daa2a9a9ed157c0102957bd97b7e715e0b14fbb6d1b8490779c8429daf0', 5328075, 78457),
        ('ascon_r8_k3_ge2_o4_o1', 'k3_ge2', None, (4, 1), 1243, 14099, 228031, 'e24a8e6ebd54c2e011e8e3a2c9f6874b7e2081c4b32c5a1088083e1fc0990789', 487880, 452855, 133168339, '5fb5b8454bbfbd859876ebeb66b3f7a485b21fea33f7cb230ac6b2e900d6c72e', 'c3d4649740bb1680463ed1d3de2955b472a2a6dae0f1825ea5e81af0423156a5', 1962549, 24747),
        ('ascon_r8_k3_ge2_o4_o2', 'k3_ge2', None, (4, 2), 1243, 14099, 228031, 'd2392c9cdba887cde082f6e2e30ada11eb11c1c12c6012f92e005d5e020011cb', 920614, 919898, 267982725, 'a8b483c3b28fd36a0088737c911e290c6a1ebbdb07c2755874257faaad49582d', '787b917ffefc604d8755bbcb6d8e4cb525cb4d5667e20d9226252a51899b4581', 4097740, 61852),
        ('ascon_r8_k3_ge2_o4_o3', 'k3_ge2', None, (4, 3), 1243, 14099, 228031, '63f589bd162d8518a288fe1a9490debd473a40eff4648cec9824d23ebebf5204', 989794, 978893, 292930543, '6d376256c8c3feebf1b589b46d7d939611511b1dae89d51212028810160b816c', '708cbc38e41f8413a15ad0e9a8111ccf4e07ad17e9c0b9a017f64cdf78c96fd4', 4569980, 69671),
    )


def _data_compact_ascon_r8_k1_o0() -> tuple[str, int, int, int, str, int, int, int, str, str, int, str]:
    """Embedded real r=8 Ascon UNSAT shard ascon_r8_k1_o0 certified LRAT proof."""
    return (
        'ascon_r8_k1_o0', 1296, 15145, 248113,
        '4dd471637be032e90d0587aeb7ed94b5f6c178656b1448d70e33d5a8d4766317', 1597, 3712, 196223,
        '868fa180fbd636d9301d0133f2813ea2ec10f53d3ba03cf1992ecbca52e311a0', '99181bdeb846b8fc2bc6d76d1366f63d23ad11133949d5b60f60a97c8f41916c', 5666,
        (
            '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'
            'fd5ixmfcx7N5//g+buWTHestnGto2m1icbrtW8yvjPt4tu4f3+dtlLmmxnMNTc9qLE63fYvZbIz7fLbvH99+axUdu4rb0bHxwVtF'
            'x8YRPy6RS+JiXDIXINCxKzp2Rceu6NgVHRt/p+HvNPydhr/T8Hca/k7D32n4Ow1/p+HvNPydhr/T8Hca/k7D32n4Ow1/p+HvNPyd'
            'hr/T8Hca/k7D32n4Ow07lWGnMuxUhp3KsFMZdirDTmXYqQw7lWGnMuxUhp3KsFMZdirDTmXYqQw7lWGnMuxUhp3KsFMZdirDTmXY'
            'qQw7lWGnMuxUhp3KsFMZdirDTmXYqQw7lWGnMuxUhp3KsFMZdirDTmXYqQw7lWGnMuxUhp3KsFMZdirDTmXYqQw7lWGnMuxUhp3K'
            'sFMZdirDTmXYqQw7lWGnMuxUhp3KsFMZdirDTmVNMgmaY6cy7FSGncqwUxl2KsNOZdipDDuVYacy7FSGncqwUxl2KsNOZdipDDuV'
            'Yacy7FSGncqwUxl2KsNOZdipMnaWjJ0lY2fJ2FkydpaMnSVjZ8mXnsNfhJ0lY2fJ2FkydpaMnSVjZ8nYWTJ2loydJWNnydhZMnaW'
            'jJ0lY2fJ2FkydpaMnSVjZ8nYWTJ2loydJWNnydhZMnaWjJ0lY2fJ2FkydpaMnSVjZ8nYWTJ2loydJWNnydhZMnaWjJ0lY2fJ2Fky'
            'dpaMnSVjZ8nYWTJ2loydJWNnydhZMnaWjJ0lY2fJ2FkydpaMnSVjZ8nYWTJ2loydJWNnydhZMnaWjJ0lY2fJ2FkydpaMnSVjZ8nY'
            'WTJ2loydJWNnydhZFF4maaGArhmypSgqBTlh+VcIEXYWxfsohEfhNYqAUbyK4kwUMVLAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX'
            '8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzA'
            'cwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX8FzAcwHPBTwX4Rl7VsGeVbBnFexZBXtW'
            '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'
            '04mH6cTDdOJhOvEwnXiYTjxMJx6mEw/TiYfpxMN04mE68TCdeJhOPEwnHqYTD9OJh+nEw3TiYTrxMJ14mE48TCcephMP00k56coU'
            '6fA4+SLjAgQ83uHxDo93eLzD4x0e7/B4h8c7PN7h8Q6Pd3i8w+MdHu/weIfmHZp3aN6heYfmHZp3aN6heYfmHZp3aN6heYfmHZp3'
            'aN6heYfmHZp3aN6hOXHznbj5Ttx8J26+EzffiZvvxM134ubHBjZewjXparpmXYuuVdema+c6XsZVsFmwWbBZsFmwWbBZsFmwWbBF'
            'sP7eItgi2CLYItgi2CLYItgi2CrYKtgq2CrYKtgq2CrYKtgq2CrYJtgm2CbYJtgm2CbYJtgm2CbYJtgu2C7YLtgu2C7YLtgu2C7Y'
            'LtgOLN4vrkHXqGvS1XTNuhZdq65NV8EGwQbBBsEGwQbBBsEGwQbBBsEGwUbBRsFGwUbBRsFGwUbBRsFGwUbBJsEmwSbBJsEmwSbB'
            'JsEmwSbBJsGaYE2w4qskvkriqyS+SuKrJL5K4qskvkriqyS+SuKrJL5K4qskvkriqyS+SuKrJL5K4qskvkriqyS+SuKrJL5K4qsk'
            'vkriqyS+SuKrJL5K4qskvkriqyS+SuKrJL5K4qskvkriqyS+SuKrJL5K4qskvkriqyS+SuKrJL5K4qskvkriqyS+SuKrJL5K4qsk'
            'vkriqyS+MvGVia+a6N5E9ya6N9G9ie5NdG+iexPdm+jeRPcmujfRvYnuTXRvonsT3Zvo3kT3Jro30b2J7k10b6J7E92b6N5E9ya6'
            'N9G9ie5NdG+iexPdm+jeRPcmujfRvYnuTXRvonsT3Zvo3kT3Jro30b2J7k10b6J7E92b6N5E9ya6N9G9ie5NdG+iexPdm+jeRPcm'
            'ujfRvYnuTXRvonsT3Zvo3kT3Jro30b2J7k10b6J7E92b6N5E9ya6N9G9ie5NdG+iexPdm+jeRPcuunfRvUuedMmTLnnSJU+65EmX'
            'POmSJ13ypEuedMmTLnnSJU+UYxm65EmXPFGOZOjiqy6+6uKrLr7q4qsuvuriqy6+6uKrLr7q4qsuvuriqy6+6uKrLr7q4qsuvuri'
            'qy6+6uKrLr7q4qsuvuriqy6+6uIr9sOgRIug3AmuRdeqa9O1c4VPkuRDknxIkg9J8iFJPiTJhyT5kCQfkuSDEjKCciy4CrYKtgq2'
            'CrYKtgq2CrYKtgm2CbYJtgm2CbYJtgm2CbYJtgm2C7YLtgu2C7YLtgu2C7YLtgsWPkmSD0nyQQkeQTkbXE3XrGvRteradBVsEGwQ'
            'bBBsEGwQbBBsEGwQbBBsEGwUbBRsFGwUbBRsFGwUbBRsFGwUbBJsEmwSbBJsEmwSbBJsEmwSbBKsCdYEa4I1wZpgxSccDrgK1gRr'
            'gs2CzYLNgs2CFV+Z+MrEVya+MvGVia9MfGXiKxNfmfjKxFcmvjLxlYmvTHxl4isTX5n4ysRXJr4y8ZWJr0x8ZeIrE1+Z+MrEVya+'
            'MvGVia9MfGXiKxNfmfjKxFcmvjLxlYmvTHxl4isTX5n4ysRXJr4y8ZWJr7L4Kouvsvgqi6+y+CqLr7L4Kouvsvgqi6+y+CqLr7L4'
            'Kouvut7b9d6u93a9t+u9ZEey3V26Bl2jrklX0zXrWnStujZdBRsEGwQbBBsEGwQbBBsEGwQbBBsEGwUbBRsFGwUbBRsFGwUbBRsF'
            'GwWbBJsEmwSbBJsEmwSbBJsEmwSbBGuCNcGaYE2wJlgTrAnWBGuCNcFmwWbBZsFmwWbBZsFmwWbBZsFmwRbBFsEWwRbBFsEWwRbB'
            'FsEWwRbBVsFWwVbBVsFWwVbBVsFWwVbBVsE2wTbBNsE2wTbBNsE2wTbBNsE2wXbBdsF2wXbBdsF2wXbBdsF2wYqvgvjKC4moZIei'
            '+4PC+4Pi+4MC/IMi/INC/INi/IOC/IOi/IPC/IPi/IMC/YMi/YNC/YNi/YOC/YOi/YPC/YPi/YMC/oMi/oNC/oNi/oOC/oOi/oPC'
            '/oPi/oMC/4Mi/4NC/4Ni/4OC/4Oi/4PC/4Pi/4MSAIIyAIJSAIJyAIKSAIKyAILSAILyAIISAYIyAYJSAYJyAYKSAYKyAYLSAYLy'
            'AYISAoIyAoJSAoJyAoKSAoKyAoLSAoLyAoISA4IyA4JSA4JyA4KSA4KyA4LSA4LyA4ISBIIyBIJSBIJyBIKSBIKyBILSBILyBIIS'
            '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'
            'jyZT6HQtd3cwufPJXxv++Z3p+eKw3j51u/XpSiX0L3ftTV8uiQXNzRG3P38aLGYmGmVVv5oQonRDU3yl0rHobO/JIJ5horwV0mFW'
            'lDDJH0ouobLeFzkd/frv5BLztJkq20LraxrmOS8qAkhMpHqV0DWmxT/nvtAGjSZVFLcuqIm5Kb4D2TJzT/ggpeeoNOA9+tAMpIf9'
            'kqaDRU6lKejxo+aAGpkk90wJ6Xv44vHr6o5AZ5o5sqotqoMr3WZaOPE7X/mRBuLh7coDUUZIpCRmxGIbVbxSOHd0+WdBiyNXCTNF'
            'jN+QoSmzSXygZUxPzSQvn6LCcshUvHDgS3fdbNOEuOej6ERj+KiKsvejM7PqyzGNWjSxDcSPKVZMm6TbpoD7okwifUVaH1COacuO'
            'mZ5zUdQueTQ52DEX2uEoO0SbTn4trlqUSSdzLdoUlMJCeTChKysFlbiNguQpioVW1QWFaN/LQbkPxW5yV5fOex+tZ+j+8cLNDE8Z'
            '9whMiW7MN9eB2l2+rbdp+XJ7yGHk8dIQK4bco1p0CtABQOUiUro3PXciEBjEwkcAFHSowmZfCEYsOK+L798qxyzOL1Stj9eUTJpe'
            'lq0lS2113ZJ4IUShlmqKPy01FRuD4pML7qVW2kH7NFdymXwbVAYrtIOOPoNCzF0hRbVUGTi+v7CxwK8Hn6Wgd2Us5pnFUFQGUA7P'
            'phxn0n2VK38zmbkY/FI/0Y9JZcrJZ/wj2YPsfG6wGa3ENLchZGnriH0wOgLG3yBcldeMESIhcVGFRu73ZpeZeu9PCNEHfH+342W/'
            '2yUoE6BC3/1u/+b73fGxsMp87VxUz1db+43xF8s7KW9eUXwciT3KbGMOlIfTDNnAvMx0Kr8sBBRv13zKzjaWTYY0QiO+TUqQZbd0'
            'mP2fLBPf4i06Ul1c0UsgN0WQ+0Jwu3pxAV1ITyw4fwr7YWEXK4o5FLbxzFZq6VaK4tboHDbeSO+ASDfIA+8IM3RHx+HK6SyO/JiP'
            'LWYjj31Y7O3LSwRnRrfgwsmvQ8e/DNq1G2vJ6CM1+ErEpJD6l+oV/8uYU6Jqq/phTPJ6VP34H8aU4oHOr4yaH8YM/wMPP/eLk5dt'
            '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'
        ),
    )


def _data_compact_gift_r5() -> tuple[str, int, int, int, str, int, int, int, str, str, int, str]:
    """Embedded real tight r=5 GIFT UNSAT proof certified LRAT proof."""
    return (
        'GIFT_r5', 475, 4207, 66414,
        '9f48c2c90589a2b4a956b4c81869526a483f2838b50c8d10a5b1cb86e8c53144', 2813, 2870, 436474,
        '67e53d9174d011db3d5b19b18dc50cdf32dc3362dd8cae0ac24fef10c0085b00', '42c8f60c9877ad84469b9254bab60aac2957bd37927b0c152697964cc49ead12', 7614,
        (
            'eNrMvVmSIzmyLPr/VhEbCBHHDOwn9r+GB1U1A+BOMjKruvvIFelkFzPpcMBg85jj1b5+vkqO80+af+r8075KueafMP/k+ad8Xf9f'
            'jlf/iiHOP2n+yfPP/Ov5Y/yo+w9++KWU8VXq/Mc6/7HOlev83ub3Nr+3+b3NN7W5civzz3xjm29s87k2f9fn7/r8XZ+/6/N3PX/V'
            'uZs6d1ML/rvMP33+GV91rl1r0svH3FGbf7DL+d/xmrurGT+q/oMffqm1zT9zhbmrOndV59vrfHudb6/z7XW+vc631/n2irf3+cY+'
            'n+vzd33+rs/fjfm7MX834lebu2lzN23ups3dtPmONt/R5tptnhgvD9fc0YRdnLCLE3YRsGsFP8r+gx9+aRMmbcKkNfzjXHm+vc23'
            't/n21vF9vmm+vc23N7x9zDeO+dyYvxvzd2P+bszfjfHVr0uLh6/vmOZOvnotvDIABq8vwX4Rv77nvV5f/HEJwf/2Zz5S55/21edx'
            '+jxOn5vsc5N9bq5PkPGHONYEfpzAjxP46bJ39QlH+8EPv/QJ1D6B2jv+ca48t9/n9vvcfh/4Pt80t9/n9sfc/rjC/BPnnzT/5Pmn'
            'zD91/mnzT/8aE5XG3NGYOxoTbGOCbTTh40TSiTTzJRNMIeLP+AqpfoV5mjB/H/o6cZhHDUDquWy4ruzP/xzfyjzX3Eiaa1zzz/zh'
            'RKIw3xnmeeb9kj6ur5QKHir+0M/xrc4l8Dyem893YEGaO0rzb8o87fxl9V/+HN8maFOev6+guAmRMqEx/7X5v/7oW7gy1pj3Oz8i'
            'PvCznPGBTU3inh/8XcfHBMdV8ETBEwVPFDxR8ETBEwVPFDxR8ETBExVPVDxR8UTFExVPVDxR8QQAfAE6V8UTDU80PNHwRMMTDU/g'
            'Ei5A8AI4roYnGp7oeKLjiY4nOp7oeKLjiY4nJj3MW7vwwfvDBU7ymh8ZHwUfFR/8XcfHXJl3FxKeSHgC1xEA24BrI3bwanlHIeEJ'
            'wDQApiETSfAEYBoA0wCYBsA0AKYBMA2AaQBMA2AaANMAmAbANACmATANgGkATANgGgDTAJgGwDQApgEwDYApkTY6QU9Um1uNc/k4'
            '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'
            'pCAjezRbnSWjF39fWiw61bszvDszX8s8fW4Pdxu+6EmPEeUo1jg9mbdsLN7WjXTJrM5uCIVhmNjBZLrAC9v4ZN11W/eh93FUvbHI'
            'zkarWVhg1KqB8oPXkN59P2D2BqFFWvIjYzBkJIJN6waGGIrxuWZ0BLyI7eVOO8WP0w5sVx+2AQRWluZqA0jSLrudDnPicGI8HZ4T'
            'T4xug3EcTfFme5EOjHVTlw5MOMRz36UkcRb2ejbeysBOucO77SPPAjNjR2z2SnKSqUqDYq6CNZI0RHfWSjDnpVon8Go004xcnFIy'
            'AVC+Pn0TlZGSJvTlip+PA7sAW7Ww322S2IUbqHkbD0pqkYGBQNdi8P30FYwGLIsQJ/pCMt2C7hs2T43mqivK1/5iapGmdJI5TS9b'
            'Gh42P1SpFc1UCbUjYmxmX/sazI2uxaHzq+GyZtRQ25wO/ZKj8H5y6Jh+ZlrgCZWeRpkyeMShzzmKQ9LcPc9APLBxme4OlN9AzaaR'
            'Q5uTT5wHEK1pT2jme7RiBR7MbtLE0pJwlpMjzQPbdGqdGKyIZT0ecFYow9DU1Ohp6JPqVAfLaqprPHMdNxrsWg/ejQe/qUt5iqwf'
            'Yf40uyFD60IiQ8Q7Iy+MgDpl4RcqTVCVsHtj59Te1FbwOGesgNKiqj1Gyfk1yZ+30IlrrfWYjvVzZldbzxtyIfO/km/opDH2c+3j'
            'buNab2q9h1pNFFM0wgRsPttjPE03GL6VcNKD7gnmouOCTJjwxH89qbw0fmh3yg1wRlHhJNTxKap9DZc/EHtvZVsVs5rktFCSdOZG'
            '+bKqzabY44vSnSlOqDvD4U/dOSdPYYTDjUr1419N0fYsV8z19fYMkf1ed+WyKY1t7dFu1b6A4Ldb2W6VAcr9j9LbTbvUn3Tq38G+'
            'WMxpBllE4cJXCxMhHEn0YKrJsRMT3UzWx7QOPZMjuIckw4P1rZc5ofJMs3zeCEl2cTEZ6e3lkByNxbB/lZoDzpY8o48qU/hqMQZJ'
            '7o08G8cXHXOyWdg7XomovH95cO+W4Zf07mR4qGvTFhB/rlc16/nm8ho0iWz1PYx5CF6IdixbItg1q7zrdKreio9Q4K3i4rsbKy3m'
            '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'
        ),
    )


def _data_compact_sbox4_r7_blobs() -> tuple[dict[str, object], ...]:
    """Two real compact r=7 UNSAT LRAT shards (base64+zlib) for live pure-Python RUP replay."""
    b64_klein = (
        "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"
        "UdlP"
    )
    b64_serp7 = (
        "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"
        "ashVQ65aVkQKBXLVkKsOnzt87vC5w+cOnzt87vC5w+cOnzt87vC5w+cOnzt87vC5w+cOnzt87vC5w+cOnzt87vC5w+cOnzt87vC5"
        "w+cOnzt87vC5w2fi40J8XIiPC/FxIT4uxMeF+LgQHxfi40J8XIiPC/FxIT4uxMeF+LgQHxfi40J8XIiPC/FxIT4uxMeF+LgQHxfi"
        "40J8XIiPC/FxIT4uxMeF+LgQHxv4YeCHgR8Gfhj4YeCHgR8Gfhj4YeCHgR8Gfhj4YeCHgR8Gfhj4YeCHgR8Gfhj4YeCHgR8Gfhj4"
        "YeCHgR8Gfhj4YeCHgR8Gfhj4YeCHgR8Gfhj4YeCHgR8Gfhj4YeCHgR8Gfhj4YeCHgR8Gfhh5TCOPaeQxjTymkcc08phGHtPIYxp5"
        "TCOPaeQxjTymkcc08phGHtPIYxp5TCOPaeQxjTymkcc08phGHtPIYxp5TCOPaeQxjTymkcc08phGHtPIYxp6ZOiRoUeGHhl6ZOiR"
        "oUeGHhl6ZOiRoUeGHhl6ZOiRoUeGHhl6ZOiRoUeGHhl6ZOiRoUeGHhmpMyMfNhsoWEdjHY11NNbRWEdjHY11NNbRWEdjHY11NNbR"
        "tA6DwqAwKAwKh8KhcCgcCofCoXAoHAqHwqGoUFQoKhQVigpFhQLZbchuQ3bblF3Hb3L8Jsdvcvwmx29y/CbHb3L8ptlUmkYDRYdi"
        "QDGgGFAMKAYUA4oBxYBiQDFlcm7lRZNoMk2hMRqnqTSNptNAkaBIUCQoEhQJigRFgiJBkaBIUGQoMhQZigxFhiJDkaHIUGQoMhQF"
        "igJFgaJAUaAoUBQoChQUm6hXOPUKp17h1CuceoVTr3DqFU69wqlXOPUKp17h1CuceoVTr3DqFU69wqlXOPUKp17h4KWDlw5eOnjp"
        "4KWDlw5eeo1xnWbODF46eOngpYOXDl46eOngpYOXDl46eOngpYOXDl46eOngpYOXDl46eOngpYOXDl46eOngpYOXDl46eOngpYOX"
        "Dl46eOngpYOXDl46eOngpYOXDl46eOngpYOXDl46eOngpYOXDl46eOnouaPnjp47eu7ouaPnjp47eu7ouaPnjp47eu7ouaPnjp47"
        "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"
    )
    return (
        {
            "sbox": "KLEIN",
            "shard": "k1_o1",
            "mode": "k1_general",
            "k1": 1,
            "pr": (1,),
            "vars": 660,
            "clauses": 6177,
            "cnf_sha16": '07753c5f3bed259d',
            "cnf_b3": "8c8a3f9939b15f1d",
            "lrat_bytes": 23467,
            "lrat_sha16": '21430359eed74b55',
            "lrat_b3": "854732f6cc2c3a7d",
            "commit_b3": "fdfc89eec20452d7",
            "rup": 266,
            "dels": 1088,
            "b64_zlib": b64_klein,
        },
        {
            "sbox": "SERPENT_S7",
            "shard": "k1_o3",
            "mode": "k1_general",
            "k1": 1,
            "pr": (3,),
            "vars": 660,
            "clauses": 6177,
            "cnf_sha16": '1645eee46c02f63e',
            "cnf_b3": "9bdf83ca123ee6fc",
            "lrat_bytes": 21882,
            "lrat_sha16": 'b0dc4453ccbabe70',
            "lrat_b3": "918c09e616bfa3ad",
            "commit_b3": "1e54abcd0e4d3e39",
            "rup": 246,
            "dels": 1078,
            "b64_zlib": b64_serp7,
        },
    )


def _data_cipher5_lrat() -> tuple[tuple[str, str, int, int, int, int, str, int, int, int, str, str, int, int], ...]:
    """All 5 non-trivial 4-bit S-box r-1 certified LRAT lower-bound receipts."""
    return (
        ('GIFT_r5', 'GIFT', 5, 475, 4207, 66414, '9f48c2c90589a2b4a956b4c81869526a483f2838b50c8d10a5b1cb86e8c53144', 2813, 2870, 436474, '67e53d9174d011db3d5b19b18dc50cdf32dc3362dd8cae0ac24fef10c0085b00', '42c8f60c9877ad84469b9254bab60aac2957bd37927b0c152697964cc49ead12', 7614, 66),
        ('Midori0_r5', 'Midori0', 5, 475, 4190, 66223, '65d3f0167a92c77a75a3337bbd6b823d05c98d3191b8639a9017dfc80bea960c', 4925, 6673, 751844, 'f3f116fbc92a261c65900517796a6570a92b596172840944379e83bc3c1fffcc', '34397253e8dfabdcf2370ef6c5c91e3af7c4b9269f63ee5b1d7b9552b03ef9a1', 12848, 97),
        ('PRESENT_r6', 'PRESENT', 6, 579, 5456, 86348, '949ee31301388f8a739e58db8e740fc98b4ea4f987ab992bb831648038b501eb', 97891, 92104, 20879523, '6cc814acb1a23f736d78edfc9de8b2d8fb9113234435911b041ad358bb937b0a', '9e72c4db77c2a6fafda0ad6b9b7b9aa52c6dc899db7b3e6fe64610a44626f663', 301376, 2559),
        ('PRINCE_r6', 'PRINCE', 6, 579, 5456, 86348, '77cf161a59a54aae7789085e5359bcbd8cd46629f188a65f430a4a4c2beacfba', 165169, 156143, 37252355, '5e42c49fbdf7cf6fa2843fdcb3dd104fcb9baf445f1539d6159a77a9d2dad01d', '70ab73d29904c1af53b19892150db0f9cf8a3b95af2d21149072e2ff30887a6c', 540404, 5078),
        ('SERPENT0_r6', 'SERPENT0', 6, 579, 5456, 86348, '729dcc59e6de6e1e5bdac6d5d3d9a3662f977710792dc309ce8520d750d70382', 67774, 68109, 13604304, '3e83b886e331af69fcb2a39519709026e24b1527c8b7b8aab7f064327f4f355b', 'be51f5967ff3f4abf35b6b156483430b143c9232cbf6d7ffb81075002b05d1ef', 198138, 1575),
    )


def _build_ascon_shard_cnf(
    r: int,
    mode: str,
    k1: int | None,
    pinned_reads: tuple[int, ...],
    corrupt: bool = False,
) -> tuple[int, int, bytes]:
    """Exact canonical (I_pre, R U I_post, S) partition CNF builder for r-gate Ascon VPTERNLOGD circuits."""
    ascon_tbl = _data_ascon_sbox()
    ascon_outs = [[(ascon_tbl[x] >> (4 - i)) & 1 for x in range(32)] for i in range(5)]
    if corrupt:
        ascon_outs[0][0] ^= 1
    n_in = 5
    n_rows = 32
    var_id = [0]
    lines: list[str] = []
    append = lines.append

    def new_var() -> int:
        var_id[0] += 1
        return var_id[0]

    fixed_out: dict[int, int] = {}
    if mode == "unchained":
        k1_eff = r - 5
        for idx, o in enumerate(range(5)):
            fixed_out[k1_eff + idx] = o
    elif mode == "k3_exact1":
        k1_eff = r - 5
        o1 = pinned_reads[0]
        fixed_out[k1_eff] = o1
        for idx, o in enumerate([x for x in range(5) if x != o1]):
            fixed_out[k1_eff + 1 + idx] = o
    elif mode == "k3_ge2":
        k1_eff = r - 5
        fixed_out[k1_eff] = pinned_reads[0]
        fixed_out[k1_eff + 1] = pinned_reads[1]
    elif mode == "k1_general":
        if k1 is None:
            raise ValueError("k1_general requires integer k1")
        k1_eff = k1
        fixed_out[k1_eff] = pinned_reads[0]
    else:
        raise ValueError(f"Unknown partition mode {mode!r}")

    sel: list[list[list[int]]] = []
    tt: list[list[int]] = []
    val: list[list[int] | None] = []
    for k in range(r):
        n_avail = n_in + k
        sk = [[new_var() for _ in range(n_avail)] for _ in range(3)]
        sel.append(sk)
        for s in range(3):
            sks = sk[s]
            append(" ".join(map(str, sks)) + " 0")
            for i in range(n_avail):
                vi = -sks[i]
                for j in range(i + 1, n_avail):
                    append(f"{vi} {-sks[j]} 0")
        sk0, sk1, sk2 = sk[0], sk[1], sk[2]
        for w in range(n_avail):
            v0, v1 = -sk0[w], -sk1[w]
            for wp in range(w + 1):
                append(f"{v0} {-sk1[wp]} 0")
                append(f"{v1} {-sk2[wp]} 0")
        append(f"{-sk0[n_avail - 2]} 0")
        append(f"{-sk0[n_avail - 1]} 0")
        append(f"{-sk1[0]} 0")
        append(f"{-sk1[n_avail - 1]} 0")
        append(f"{-sk2[0]} 0")
        append(f"{-sk2[1]} 0")
        tv = [new_var() for _ in range(8)]
        tt.append(tv)
        if k in fixed_out:
            val.append(None)
        else:
            val.append([new_var() for _ in range(n_rows)])

    for k in range(k1_eff):
        append(f"{-tt[k][0]} 0")
        append(" ".join(str(v) for v in tt[k][1:]) + " 0")
        uses = [sel[k2][s][n_in + k] for k2 in range(k + 1, r) for s in range(3)]
        append(" ".join(map(str, uses)) + " 0")

    for fk in sorted(fixed_out.keys()):
        for w in range(n_in):
            append(f"{-sel[fk][2][w]} 0")

    if mode == "unchained":
        for k in range(k1_eff + 1, r):
            for ow in range(k1_eff, k):
                for s in range(3):
                    append(f"{-sel[k][s][n_in + ow]} 0")
    elif mode == "k3_exact1":
        uses_k1 = [sel[k2][s][n_in + k1_eff] for k2 in range(k1_eff + 1, r) for s in range(3)]
        append(" ".join(map(str, uses_k1)) + " 0")
        for k in range(k1_eff + 2, r):
            for sw in range(k1_eff + 1, k):
                for s in range(3):
                    append(f"{-sel[k][s][n_in + sw]} 0")
    else:
        for pk in sorted(fixed_out.keys()):
            uses_pk = [sel[k2][s][n_in + pk] for k2 in range(pk + 1, r) for s in range(3)]
            append(" ".join(map(str, uses_pk)) + " 0")
        start_hi = max(fixed_out.keys()) + 1
        hi_slots = list(range(start_hi, r))
        rem_outs = [o for o in range(5) if o not in fixed_out.values()]
        n_rem = len(rem_outs)
        osel = [[new_var() for _ in hi_slots] for _ in range(n_rem)]
        is_out = [new_var() for _ in hi_slots]
        for idx_s, k in enumerate(hi_slots):
            for oi in range(n_rem):
                append(f"{-osel[oi][idx_s]} {is_out[idx_s]} 0")
            append(f"{-is_out[idx_s]} " + " ".join(str(osel[oi][idx_s]) for oi in range(n_rem)) + " 0")
            if mode == "k3_ge2":
                append(f"{is_out[idx_s]} 0")
            else:
                append(f"{is_out[idx_s]} {-tt[k][0]} 0")
                append(f"{is_out[idx_s]} " + " ".join(str(v) for v in tt[k][1:]) + " 0")
                for w in range(n_in + k1_eff):
                    append(f"{is_out[idx_s]} {-sel[k][2][w]} 0")
            for w in range(n_in):
                append(f"{-is_out[idx_s]} {-sel[k][2][w]} 0")
            for o1i in range(n_rem):
                for o2i in range(o1i + 1, n_rem):
                    append(f"{-osel[o1i][idx_s]} {-osel[o2i][idx_s]} 0")
            if k < r - 1:
                uses = [is_out[idx_s]] + [sel[k2][s][n_in + k] for k2 in range(k + 1, r) for s in range(3)]
                append(" ".join(map(str, uses)) + " 0")
        append(f"{is_out[-1]} 0")

        is_read = [new_var() for _ in hi_slots]
        for idx_s, k in enumerate(hi_slots):
            readers = [sel[k2][s][n_in + k] for k2 in range(k + 1, r) for s in range(3)]
            if not readers:
                append(f"{-is_read[idx_s]} 0")
            else:
                for rd in readers:
                    append(f"{-rd} {is_read[idx_s]} 0")
                append(f"{-is_read[idx_s]} " + " ".join(map(str, readers)) + " 0")
        for idx_s in range(len(hi_slots) - 1):
            append(f"{is_read[idx_s]} {-is_read[idx_s + 1]} 0")
        for idx_s in range(len(hi_slots) - 1):
            for oi1 in range(n_rem):
                for oi2 in range(oi1):
                    append(f"{is_read[idx_s]} {is_read[idx_s + 1]} {-osel[oi1][idx_s]} {-osel[oi2][idx_s + 1]} 0")

        for oi, o_orig in enumerate(rem_outs):
            append(" ".join(str(osel[oi][idx_s]) for idx_s in range(len(hi_slots))) + " 0")
            for i in range(len(hi_slots)):
                for j in range(i + 1, len(hi_slots)):
                    append(f"{-osel[oi][i]} {-osel[oi][j]} 0")
            ott = ascon_outs[o_orig]
            for idx_s, k in enumerate(hi_slots):
                okv = osel[oi][idx_s]
                vk = val[k]
                if vk is None:
                    raise AssertionError("CNF_INTERNAL: unexpected None val on hi_slot")
                for x in range(n_rows):
                    append(f"{-okv} {vk[x]} 0" if ott[x] else f"{-okv} {-vk[x]} 0")

    for k in range(r):
        n_avail = n_in + k
        inp = [[new_var() for _ in range(n_rows)] for _ in range(3)]
        for s in range(3):
            inps = inp[s]
            sks = sel[k][s]
            for w in range(n_avail):
                nsv = f"{-sks[w]} "
                if w < n_in:
                    for x in range(n_rows):
                        append(f"{nsv}{inps[x]} 0" if ((x >> w) & 1) else f"{nsv}{-inps[x]} 0")
                else:
                    gk = w - n_in
                    if gk in fixed_out:
                        ott = ascon_outs[fixed_out[gk]]
                        for x in range(n_rows):
                            append(f"{nsv}{inps[x]} 0" if ott[x] else f"{nsv}{-inps[x]} 0")
                    else:
                        gv = val[gk]
                        if gv is None:
                            raise AssertionError("CNF_INTERNAL: unexpected None gv")
                        for x in range(n_rows):
                            append(f"{nsv}{-gv[x]} {inps[x]} 0")
                            append(f"{nsv}{gv[x]} {-inps[x]} 0")
        i0s, i1s, i2s = inp[0], inp[1], inp[2]
        tv = tt[k]
        if k in fixed_out:
            ott = ascon_outs[fixed_out[k]]
            for x in range(n_rows):
                i0, i1, i2 = i0s[x], i1s[x], i2s[x]
                ni0, ni1, ni2 = -i0, -i1, -i2
                s_tv = tv if ott[x] else [-v for v in tv]
                append(f"{i0} {i1} {i2} {s_tv[0]} 0")
                append(f"{i0} {i1} {ni2} {s_tv[1]} 0")
                append(f"{i0} {ni1} {i2} {s_tv[2]} 0")
                append(f"{i0} {ni1} {ni2} {s_tv[3]} 0")
                append(f"{ni0} {i1} {i2} {s_tv[4]} 0")
                append(f"{ni0} {i1} {ni2} {s_tv[5]} 0")
                append(f"{ni0} {ni1} {i2} {s_tv[6]} 0")
                append(f"{ni0} {ni1} {ni2} {s_tv[7]} 0")
        else:
            ovs = val[k]
            if ovs is None:
                raise AssertionError("CNF_INTERNAL: unexpected None ovs")
            for x in range(n_rows):
                i0, i1, i2, ov = i0s[x], i1s[x], i2s[x], ovs[x]
                ni0, ni1, ni2, nov = -i0, -i1, -i2, -ov
                for idx, (p0, p1, p2) in enumerate((
                    (i0, i1, i2), (i0, i1, ni2), (i0, ni1, i2), (i0, ni1, ni2),
                    (ni0, i1, i2), (ni0, i1, ni2), (ni0, ni1, i2), (ni0, ni1, ni2),
                )):
                    tvi = tv[idx]
                    append(f"{p0} {p1} {p2} {-tvi} {ov} 0")
                    append(f"{p0} {p1} {p2} {tvi} {nov} 0")

    hdr = f"p cnf {var_id[0]} {len(lines)}\n"
    return var_id[0], len(lines), (hdr + "\n".join(lines) + "\n").encode("ascii")


def _canonicalize_ascon_dag(
    gates_raw: list[tuple[int, int, int, int]],
    out_slots_raw: list[int],
    n_in: int = 5,
    skip_pad: bool = False,
) -> tuple[str, int | None, tuple[int, ...], list[tuple[int, int, int, int]], dict[int, int]]:
    """Constructive Lemma 1 verifier: takes ANY valid r-gate DAG (including unused/constant internal gates,
    repeated/unordered inputs, unnormalized tt[0]=1, and arbitrary topological order) and maps it into one
    of the exact canonical (I_pre, R U I_post, S) shards while preserving all 5 output functions bit-for-bit."""
    r_tot = len(gates_raw)
    out_set = set(out_slots_raw)
    slot_to_o = {g_idx: o for o, g_idx in enumerate(out_slots_raw)}

    # 1) Prune unused or constant internal gates (replacing constant internal gates inside consumers), pad with used input-copy at front
    # First evaluate all gates on 32 inputs to identify constant internal gates
    wires_tt: list[int] = [sum(((x >> b) & 1) << x for x in range(32)) for b in range(n_in)]
    for a, b, c, imm in gates_raw:
        tt_g = 0
        for x in range(32):
            idx = (((wires_tt[a] >> x) & 1) << 2) | (((wires_tt[b] >> x) & 1) << 1) | ((wires_tt[c] >> x) & 1)
            if (imm >> idx) & 1:
                tt_g |= 1 << x
        wires_tt.append(tt_g)
    mask32 = (1 << 32) - 1

    # Reachability from outputs
    needed: set[int] = set(out_set)
    for k in range(r_tot - 1, -1, -1):
        if k in needed:
            a, b, c, _ = gates_raw[k]
            for w in (a, b, c):
                if w >= n_in:
                    gk = w - n_in
                    if wires_tt[w] not in (0, mask32):
                        needed.add(gk)

    # Fold constant internal wires into truth tables of consumers and drop unneeded internal gates
    kept_old = sorted(needed)
    n_dropped = r_tot - len(kept_old)
    pad_cnt = 0 if skip_pad else n_dropped

    # Build remapped gates: first `pad_cnt` dummy used copies of a primary input actually read by kept_old, then kept_old gates
    old_to_new: dict[int, int] = {w: w for w in range(n_in)}
    for idx_k, old_k in enumerate(kept_old):
        old_to_new[n_in + old_k] = n_in + pad_cnt + idx_k

    pad_in_w = 0
    if pad_cnt > 0:
        used_prim = [w for ok in kept_old for w in gates_raw[ok][:3] if w < n_in]
        pad_in_w = min(used_prim) if used_prim else 0

    # Pad wires: gate 0 copies x_{pad_in_w} on 3 distinct primary inputs (tt[0]==0), gate j copies prev gate
    new_gates: list[tuple[int, int, int, int]] = []
    if pad_cnt > 0:
        p3 = sorted([pad_in_w] + [w for w in range(n_in) if w != pad_in_w][:2])
        p_pos = p3.index(pad_in_w)
        p_imm0 = (0xF0, 0xCC, 0xAA)[p_pos]
        new_gates.append((p3[0], p3[1], p3[2], p_imm0))
        for j in range(1, pad_cnt):
            # proj(n_in + j - 1) using inputs (0, 1, n_in + j - 1) -> bit 0 is wire c -> 0xAA!
            new_gates.append((0, 1, n_in + j - 1, 0xAA))
        pad_wire = n_in + pad_cnt - 1
    else:
        pad_wire = -1

    pad_attached = (pad_cnt == 0)
    for old_k in kept_old:
        a, b, c, imm = gates_raw[old_k]
        # Fold any constant internal input wire into imm
        ws = [a, b, c]
        for s_idx in range(3):
            w = ws[s_idx]
            if w >= n_in and (w - n_in) not in needed:
                cbit = 1 if wires_tt[w] == mask32 else 0
                new_imm = 0
                sh = 2 - s_idx
                for m in range(8):
                    m_eff = (m | (1 << sh)) if cbit else (m & ~(1 << sh))
                    if (imm >> m_eff) & 1:
                        new_imm |= 1 << m
                imm = new_imm
                ws[s_idx] = 0
            else:
                ws[s_idx] = old_to_new[w]
                if (not pad_attached) and ws[s_idx] == pad_in_w:
                    ws[s_idx] = pad_wire
                    pad_attached = True
        # Ensure distinct sorted wires a < b < c by padding duplicates with unused available wire
        avail_n = n_in + len(new_gates)
        # If pad still not attached and we have a duplicate or we can swap x_0, attach to unused wire if needed
        if not pad_attached:
            # Find any wire slot we can depend on vacuously? No: x_0 is always used by Ascon outputs (ess >= 4), so pad_attached is True!
            pass
        # Deduplicate & sort (ws[0], ws[1], ws[2])
        uniq: list[int] = []
        for w in ws:
            if w not in uniq:
                uniq.append(w)
        for cand in range(avail_n):
            if len(uniq) == 3:
                break
            if cand not in uniq:
                uniq.append(cand)
        sorted_ws = sorted(uniq)
        pos_of = {w: idx_p for idx_p, w in enumerate(sorted_ws)}
        perm_imm = 0
        for m in range(8):
            bits3 = [(m >> 2) & 1, (m >> 1) & 1, m & 1]
            orig_idx = (bits3[pos_of[ws[0]]] << 2) | (bits3[pos_of[ws[1]]] << 1) | bits3[pos_of[ws[2]]]
            if (imm >> orig_idx) & 1:
                perm_imm |= 1 << m
        new_gates.append((sorted_ws[0], sorted_ws[1], sorted_ws[2], perm_imm))

    # 2) Compute canonical 4-way partition I_pre, R, I_post, S
    r_now = len(new_gates)
    new_out_slot = {o: pad_cnt + kept_old.index(old_k) for o, old_k in enumerate(out_slots_raw)}
    new_slot_to_o = {g_k: o for o, g_k in new_out_slot.items()}
    new_out_set = set(new_out_slot.values())

    # Ancestors of each gate & readers of each gate
    has_out_anc = [False] * r_now
    is_read_g = [False] * r_now
    for k, (a, b, c, _) in enumerate(new_gates):
        for w in (a, b, c):
            if w >= n_in:
                gk = w - n_in
                is_read_g[gk] = True
                if (gk in new_out_set) or has_out_anc[gk]:
                    has_out_anc[k] = True

    i_pre = [k for k in range(r_now) if (k not in new_out_set) and (not has_out_anc[k])]
    s_sinks = sorted([k for k in range(r_now) if (k in new_out_set) and (not is_read_g[k])], key=lambda gk: new_slot_to_o[gk])
    mid_r_ipost = [k for k in range(r_now) if (k not in i_pre) and (k not in s_sinks)]

    # Canonical topological order: I_pre < (R U I_post) < S (preserving relative order inside mid)
    order = i_pre + mid_r_ipost + s_sinks
    re_map = {w: w for w in range(n_in)}
    for new_k, old_k in enumerate(order):
        re_map[n_in + old_k] = n_in + new_k

    # Rewire and normalize internal gates (tt[0] == 0, flipping consumer bits when needed)
    flipped: set[int] = set()
    canon_gates: list[tuple[int, int, int, int]] = []
    canon_out: dict[int, int] = {}
    for new_k, old_k in enumerate(order):
        if old_k in new_slot_to_o:
            canon_out[new_k] = new_slot_to_o[old_k]
        a, b, c, imm = new_gates[old_k]
        ws = [re_map[a], re_map[b], re_map[c]]
        # Absorb flips of already-flipped inputs
        for s_idx in range(3):
            if ws[s_idx] in flipped:
                sh = 2 - s_idx
                f_imm = 0
                for m in range(8):
                    if (imm >> (m ^ (1 << sh))) & 1:
                        f_imm |= 1 << m
                imm = f_imm
        # Sort ws ascending
        sws = sorted(ws)
        pos_of = {w: idx_p for idx_p, w in enumerate(sws)}
        p_imm = 0
        for m in range(8):
            b3 = [(m >> 2) & 1, (m >> 1) & 1, m & 1]
            oi = (b3[pos_of[ws[0]]] << 2) | (b3[pos_of[ws[1]]] << 1) | b3[pos_of[ws[2]]]
            if (imm >> oi) & 1:
                p_imm |= 1 << m
        # Normalize internal gate so bit 0 == 0
        if (new_k not in canon_out) and (p_imm & 1):
            p_imm ^= 0xFF
            flipped.add(n_in + new_k)
        canon_gates.append((sws[0], sws[1], sws[2], p_imm))

    k1_val = len(i_pre)
    r_read_outs = [canon_out[k] for k in range(k1_val, r_now - len(s_sinks)) if k in canon_out]
    if not r_read_outs:
        return "unchained", None, (), canon_gates, canon_out
    if k1_val == r_now - 5:
        if len(r_read_outs) == 1:
            return "k3_exact1", None, (r_read_outs[0],), canon_gates, canon_out
        return "k3_ge2", None, (r_read_outs[0], r_read_outs[1]), canon_gates, canon_out
    return "k1_general", k1_val, (r_read_outs[0],), canon_gates, canon_out


def _verify_canon_satisfies_cnf(
    r: int,
    mode: str,
    k1: int | None,
    pins: tuple[int, ...],
    cg: list[tuple[int, int, int, int]],
    co: dict[int, int],
    corrupt_cnf: bool = False,
) -> bool:
    """Verify literal 100% clause satisfaction of canonicalized (cg, co) against _build_ascon_shard_cnf DIMACS bytes."""
    nv, nc, raw = _build_ascon_shard_cnf(r, mode, k1, pins, corrupt=corrupt_cnf)
    nv_p, clauses = _parse_dimacs_bytes(raw)
    if nv_p != nv or len(clauses) != nc:
        return False
    n_in = 5
    n_rows = 32
    fixed_out: dict[int, int] = {}
    if mode == "unchained":
        k1_eff = r - 5
        for idx, o in enumerate(range(5)):
            fixed_out[k1_eff + idx] = o
    elif mode == "k3_exact1":
        k1_eff = r - 5
        o1 = pins[0]
        fixed_out[k1_eff] = o1
        for idx, o in enumerate([x for x in range(5) if x != o1]):
            fixed_out[k1_eff + 1 + idx] = o
    elif mode == "k3_ge2":
        k1_eff = r - 5
        fixed_out[k1_eff] = pins[0]
        fixed_out[k1_eff + 1] = pins[1]
    else:
        if k1 is None:
            return False
        k1_eff = k1
        fixed_out[k1_eff] = pins[0]

    vid = 0
    sel_v: list[list[list[int]]] = []
    tt_v: list[list[int]] = []
    val_v: list[list[int] | None] = []
    for k in range(r):
        na = n_in + k
        sk: list[list[int]] = []
        for _ in range(3):
            row_s: list[int] = []
            for _ in range(na):
                vid += 1
                row_s.append(vid)
            sk.append(row_s)
        sel_v.append(sk)
        tv: list[int] = []
        for _ in range(8):
            vid += 1
            tv.append(vid)
        tt_v.append(tv)
        if k in fixed_out:
            val_v.append(None)
        else:
            vv: list[int] = []
            for _ in range(n_rows):
                vid += 1
                vv.append(vid)
            val_v.append(vv)

    hi_slots: list[int] = []
    rem_outs: list[int] = []
    osel_v: list[list[int]] = []
    is_out_v: list[int] = []
    is_read_v: list[int] = []
    if mode in ("k3_ge2", "k1_general"):
        hi_slots = list(range(max(fixed_out.keys()) + 1, r))
        rem_outs = [o for o in range(5) if o not in fixed_out.values()]
        for _ in rem_outs:
            orow: list[int] = []
            for _ in hi_slots:
                vid += 1
                orow.append(vid)
            osel_v.append(orow)
        for _ in hi_slots:
            vid += 1
            is_out_v.append(vid)
        for _ in hi_slots:
            vid += 1
            is_read_v.append(vid)

    inp_v: list[list[list[int]]] = []
    for _ in range(r):
        ki: list[list[int]] = []
        for _ in range(3):
            ri: list[int] = []
            for _ in range(n_rows):
                vid += 1
                ri.append(vid)
            ki.append(ri)
        inp_v.append(ki)
    if vid != nv:
        return False

    asgn: dict[int, bool] = {}
    wires = [[(x >> b) & 1 for x in range(n_rows)] for b in range(n_in)]
    for k, (a, b, c, imm) in enumerate(cg):
        na = n_in + k
        for s_i, ws_k in enumerate((a, b, c)):
            for w in range(na):
                asgn[sel_v[k][s_i][w]] = (w == ws_k)
        for bit in range(8):
            asgn[tt_v[k][bit]] = bool((imm >> bit) & 1)
        ow: list[int] = []
        vk = val_v[k]
        for x in range(n_rows):
            v0, v1, v2 = wires[a][x], wires[b][x], wires[c][x]
            asgn[inp_v[k][0][x]] = bool(v0)
            asgn[inp_v[k][1][x]] = bool(v1)
            asgn[inp_v[k][2][x]] = bool(v2)
            bv = (imm >> ((v0 << 2) | (v1 << 1) | v2)) & 1
            ow.append(bv)
            if vk is not None:
                asgn[vk[x]] = bool(bv)
        wires.append(ow)

    if hi_slots:
        for idx_s, k in enumerate(hi_slots):
            iso = k in co
            asgn[is_out_v[idx_s]] = iso
            for oi, o_orig in enumerate(rem_outs):
                asgn[osel_v[oi][idx_s]] = (iso and co[k] == o_orig)
            asgn[is_read_v[idx_s]] = any((n_in + k) in (cg[k2][0], cg[k2][1], cg[k2][2]) for k2 in range(k + 1, r))

    for cl in clauses:
        if not any((asgn[lit] if lit > 0 else not asgn[-lit]) for lit in cl):
            return False
    return True



def _data_sbox28_atlas() -> tuple[dict[str, object], ...]:
    """All 28 pairwise-distinct (30 named) symmetric 4-bit cryptographic S-boxes with exact optimal circuits."""
    return (
        {
            "name": "PROST", "c_fn": "sbox4_prost_vpt4", "tex_name": r"Pr{\o}st",
            "tbl": (0, 4, 8, 15, 1, 5, 14, 9, 2, 7, 10, 12, 11, 13, 6, 3),
            "r": 4, "depth": 3, "fdepth": 3, "du": 4, "inv": True, "ess": (3, 3, 4, 4), "degs": (2, 2, 3, 3),
            "outs": (0, 1, 2, 3),
            "gates": ((1, 2, 3, 0x78), (0, 1, 2, 0x78), (3, 4, 5, 0x78), (2, 5, 6, 0x78)),
            "lb_kind": "TRIVIAL",
        },
        {
            "name": "Piccolo", "c_fn": "sbox4_piccolo_vpt4", "tex_name": "Piccolo",
            "tbl": (14, 4, 11, 2, 3, 8, 0, 9, 1, 10, 7, 15, 6, 12, 5, 13),
            "r": 4, "depth": 2, "fdepth": 2, "du": 4, "inv": False, "ess": (3, 3, 4, 4), "degs": (2, 2, 3, 3),
            "outs": (1, 0, 2, 3),
            "gates": ((1, 2, 3, 0xA9), (0, 2, 3, 0xE1), (1, 2, 5, 0x36), (1, 4, 5, 0xE1)),
            "lb_kind": "TRIVIAL",
        },
        {
            "name": "SKINNY4", "c_fn": "sbox4_skinny4_vpt4", "tex_name": "SKINNY-4",
            "tbl": (12, 6, 9, 0, 1, 10, 2, 11, 3, 8, 5, 13, 4, 14, 7, 15),
            "r": 4, "depth": 2, "fdepth": 2, "du": 4, "inv": False, "ess": (3, 3, 4, 4), "degs": (2, 2, 3, 3),
            "outs": (0, 2, 1, 3),
            "gates": ((0, 2, 3, 0xE1), (1, 2, 4, 0xC9), (1, 2, 3, 0xA9), (1, 4, 6, 0xE1)),
            "lb_kind": "TRIVIAL",
        },
        {
            "name": "LBlock_S0", "c_fn": "sbox4_lblock_s0_vpt5", "tex_name": r"LBlock $S_0$",
            "tbl": (14, 9, 15, 0, 13, 4, 10, 11, 1, 2, 8, 3, 7, 6, 12, 5),
            "r": 5, "depth": 4, "fdepth": 4, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 2, 2),
            "outs": (2, 4, 3, 1),
            "gates": ((1, 2, 3, 0xB4), (0, 3, 4, 0x96), (0, 3, 4, 0x1B), (2, 4, 5, 0x39), (2, 6, 7, 0x78)),
            "lb_kind": "UNSHARDED", "r_lb": 4, "vars": 374, "clauses": 3100, "cnf_sha16": "9015972bbe7f5057",
            "rup": 115, "dels": 660, "lrat_bytes": 8134, "lrat_b3": "ba24623a2bc9eec5",
        },
        {
            "name": "GIFT", "c_fn": "sbox4_gift_vpt6", "tex_name": "GIFT",
            "tbl": (1, 10, 4, 12, 6, 15, 3, 9, 2, 13, 11, 7, 5, 0, 8, 14),
            "r": 6, "depth": 3, "fdepth": 3, "du": 6, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 2, 2),
            "outs": (4, 5, 2, 3),
            "gates": ((0, 1, 2, 0x56), (0, 1, 2, 0x6C), (3, 4, 5, 0x96), (4, 5, 6, 0x99), (0, 3, 5, 0x78), (4, 6, 8, 0x78)),
            "lb_kind": "UNSHARDED", "r_lb": 5, "vars": 475, "clauses": 4207, "cnf_sha16": "9f48c2c90589a2b4",
            "rup": 2813, "dels": 2870, "lrat_bytes": 436474, "lrat_b3": "42c8f60c9877ad84",
        },
        {
            "name": "Luffa_v2", "c_fn": "sbox4_luffa_v2_vpt6", "tex_name": "Luffa v2",
            "tbl": (13, 14, 0, 1, 5, 10, 7, 6, 11, 3, 9, 12, 15, 8, 2, 4),
            "r": 6, "depth": 4, "fdepth": 4, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (2, 4, 5, 3),
            "gates": ((0, 1, 3, 0x56), (0, 2, 3, 0x36), (1, 4, 5, 0x2D), (0, 5, 6, 0x4E), (0, 5, 6, 0x96), (4, 6, 8, 0xE1)),
            "lb_kind": "UNSHARDED", "r_lb": 5, "vars": 475, "clauses": 4207, "cnf_sha16": "fa4f67370400c58b",
            "rup": 1346, "dels": 1410, "lrat_bytes": 168603, "lrat_b3": "c41f98e719afd33d",
        },
        {
            "name": "Midori0", "c_fn": "sbox4_midori_sb0_vpt6", "tex_name": r"Midori $S_{b0}$",
            "tbl": (12, 10, 13, 3, 14, 11, 15, 7, 8, 9, 1, 5, 0, 2, 4, 6),
            "r": 6, "depth": 2, "fdepth": 2, "du": 4, "inv": True, "ess": (4, 4, 3, 4), "degs": (3, 3, 2, 3),
            "outs": (2, 3, 5, 4),
            "gates": ((0, 2, 3, 0x72), (0, 2, 3, 0x9A), (1, 4, 5, 0x1D), (1, 4, 5, 0x71), (1, 4, 5, 0xD4), (0, 2, 5, 0xE4)),
            "lb_kind": "UNSHARDED", "r_lb": 5, "vars": 475, "clauses": 4190, "cnf_sha16": "65d3f0167a92c77a",
            "rup": 4925, "dels": 6673, "lrat_bytes": 751844, "lrat_b3": "34397253e8dfabdc",
        },
        {
            "name": "NOEKEON", "c_fn": "sbox4_noekeon_vpt6", "tex_name": "NOEKEON",
            "tbl": (7, 10, 2, 12, 4, 8, 15, 0, 5, 9, 1, 14, 3, 13, 11, 6),
            "r": 6, "depth": 5, "fdepth": 5, "du": 4, "inv": True, "ess": (3, 4, 4, 4), "degs": (2, 2, 3, 3),
            "outs": (3, 2, 4, 5),
            "gates": ((1, 2, 3, 0xDE), (0, 1, 4, 0x5A), (2, 3, 5, 0x69), (0, 1, 2, 0x78), (5, 6, 7, 0xB4), (3, 6, 8, 0x78)),
            "lb_kind": "UNSHARDED", "r_lb": 5, "vars": 475, "clauses": 4190, "cnf_sha16": "f11d4eee414db27e",
            "rup": 3897, "dels": 3139, "lrat_bytes": 625709, "lrat_b3": "d6c7d64614878c83",
        },
        {
            "name": "RECTANGLE", "c_fn": "sbox4_rectangle_vpt6", "tex_name": "RECTANGLE",
            "tbl": (6, 5, 12, 10, 1, 14, 7, 9, 11, 0, 3, 13, 8, 15, 4, 2),
            "r": 6, "depth": 3, "fdepth": 3, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 2, 2),
            "outs": (5, 2, 3, 4),
            "gates": ((0, 1, 2, 0x96), (0, 1, 3, 0x56), (2, 4, 5, 0x39), (1, 3, 4, 0x95), (1, 2, 5, 0x96), (5, 6, 8, 0x78)),
            "lb_kind": "UNSHARDED", "r_lb": 5, "vars": 475, "clauses": 4207, "cnf_sha16": "b452d604b7878b60",
            "rup": 3216, "dels": 3781, "lrat_bytes": 455453, "lrat_b3": "ef37e22ed2305358",
        },
        {
            "name": "GF16_NB_inv", "c_fn": "sbox4_gf16_nb_inv_vpt7", "tex_name": r"$\F_{16}^{\mathrm{NB}}$ inv.",
            "tbl": (0, 4, 12, 8, 1, 10, 14, 13, 3, 11, 5, 9, 2, 7, 6, 15),
            "r": 7, "depth": 5, "fdepth": 5, "du": 4, "inv": True, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (4, 1, 6, 5),
            "gates": ((0, 1, 3, 0x1C), (0, 2, 4, 0x6A), (0, 3, 5, 0xD2), (1, 3, 5, 0xD8), (1, 6, 7, 0xD6), (2, 3, 6, 0x9C), (2, 7, 9, 0xD2)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "aeca6d9b5466fa04",
            "rup": 194827, "dels": 184853, "lrat_bytes": 40855612, "lrat_b3": "1a97915f906e0755",
        },
        {
            "name": "GF16_poly_inv", "c_fn": "sbox4_gf16_poly_inv_vpt7", "tex_name": r"$\F_{16}^{\mathrm{poly}}$ inv.",
            "tbl": (0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8),
            "r": 7, "depth": 7, "fdepth": 7, "du": 4, "inv": True, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (3, 4, 5, 6),
            "gates": ((1, 2, 3, 0xD2), (0, 2, 4, 0x1E), (2, 3, 5, 0x78), (3, 4, 6, 0x96), (5, 6, 7, 0xC6), (4, 7, 8, 0xB4), (4, 5, 9, 0xC6)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "9bd9f8b9cfc003c0",
            "rup": 61167, "dels": 59055, "lrat_bytes": 10985785, "lrat_b3": "c0f125e441390d74",
        },
        {
            "name": "Midori_Sb1", "c_fn": "sbox4_midori_sb1_vpt7", "tex_name": r"Midori $S_{b1}$",
            "tbl": (1, 0, 5, 3, 14, 2, 15, 7, 13, 10, 9, 11, 12, 8, 4, 6),
            "r": 7, "depth": 6, "fdepth": 6, "du": 4, "inv": True, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (1, 3, 6, 4),
            "gates": ((0, 2, 3, 0x8C), (1, 3, 4, 0x6E), (0, 1, 5, 0xC6), (0, 2, 6, 0x8E), (0, 4, 6, 0x27), (2, 5, 8, 0x3E), (0, 3, 9, 0xA1)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "002ac230fb96cf33",
            "rup": 178938, "dels": 161508, "lrat_bytes": 39164222, "lrat_b3": "ed12b28e4cc6b1a8",
        },
        {
            "name": "PRESENT", "c_fn": "sbox4_present_vpt7", "tex_name": "PRESENT",
            "tbl": (12, 5, 6, 11, 9, 0, 10, 13, 3, 14, 15, 8, 4, 7, 1, 2),
            "r": 7, "depth": 3, "fdepth": 3, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 2),
            "outs": (4, 6, 3, 5),
            "gates": ((1, 2, 3, 0xA6), (1, 2, 3, 0xE8), (1, 2, 3, 0x72), (0, 5, 6, 0x6A), (0, 5, 6, 0xA9), (0, 3, 4, 0x5A), (4, 7, 8, 0x87)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "949ee31301388f8a",
            "rup": 97891, "dels": 92104, "lrat_bytes": 20879523, "lrat_b3": "9e72c4db77c2a6fa",
        },
        {
            "name": "PRINCE", "c_fn": "sbox4_prince_vpt7", "tex_name": "PRINCE",
            "tbl": (11, 15, 3, 2, 10, 12, 9, 1, 6, 7, 8, 0, 14, 5, 13, 4),
            "r": 7, "depth": 5, "fdepth": 5, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (1, 4, 6, 5),
            "gates": ((0, 1, 3, 0x16), (0, 2, 4, 0xAD), (1, 3, 4, 0xC2), (1, 2, 5, 0x42), (2, 3, 6, 0xE6), (4, 7, 8, 0x96), (2, 6, 9, 0x1B)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "77cf161a59a54aae",
            "rup": 165169, "dels": 156143, "lrat_bytes": 37252355, "lrat_b3": "70ab73d29904c1af",
        },
        {
            "name": "QARMA_s0", "c_fn": "sbox4_qarma_s0_vpt7", "tex_name": "QARMA $s_0$",
            "tbl": (0, 14, 2, 10, 9, 15, 8, 11, 6, 4, 3, 7, 13, 12, 1, 5),
            "r": 7, "depth": 4, "fdepth": 4, "du": 4, "inv": True, "ess": (4, 3, 4, 4), "degs": (3, 2, 3, 3),
            "outs": (3, 4, 6, 2),
            "gates": ((0, 1, 3, 0xAC), (0, 1, 3, 0x74), (2, 4, 5, 0x74), (2, 4, 5, 0xB2), (0, 1, 3, 0xB2), (3, 5, 6, 0x1C), (2, 6, 9, 0x8E)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5435, "cnf_sha16": "1528c6d1f5fe29bf",
            "rup": 249446, "dels": 243847, "lrat_bytes": 60570104, "lrat_b3": "6f353c9e489b65f6",
        },
        {
            "name": "QARMA_s1", "c_fn": "sbox4_qarma_s1_vpt7", "tex_name": "QARMA $s_1$",
            "tbl": (10, 13, 14, 6, 15, 7, 3, 5, 9, 8, 0, 12, 11, 1, 2, 4),
            "r": 7, "depth": 4, "fdepth": 4, "du": 4, "inv": True, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (5, 6, 3, 1),
            "gates": ((0, 1, 3, 0x9A), (1, 2, 4, 0x4E), (2, 3, 4, 0xDE), (0, 2, 6, 0x5D), (0, 1, 6, 0x86), (1, 2, 8, 0x2B), (0, 3, 8, 0xB2)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "72d617f346e5ad6b",
            "rup": 193851, "dels": 178416, "lrat_bytes": 43829304, "lrat_b3": "c6a44ec63c9dd41f",
        },
        {
            "name": "QARMA_s2", "c_fn": "sbox4_qarma_s2_vpt7", "tex_name": "QARMA $s_2$",
            "tbl": (11, 6, 8, 15, 12, 0, 9, 14, 3, 7, 4, 5, 13, 2, 1, 10),
            "r": 7, "depth": 6, "fdepth": 6, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (5, 2, 4, 6),
            "gates": ((0, 1, 3, 0x98), (1, 2, 4, 0x26), (0, 4, 5, 0x9A), (1, 3, 6, 0xF8), (0, 5, 7, 0x61), (3, 4, 8, 0x93), (0, 2, 7, 0x29)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "f869a9da8d464b34",
            "rup": 81853, "dels": 79777, "lrat_bytes": 14431519, "lrat_b3": "1f4bd353188a6c96",
        },
        {
            "name": "SERPENT0", "c_fn": "sbox4_serpent_s0_vpt7", "tex_name": "Serpent $S_0$",
            "tbl": (3, 8, 15, 1, 10, 6, 5, 11, 14, 13, 4, 2, 7, 0, 9, 12),
            "r": 7, "depth": 6, "fdepth": 5, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (2, 3, 3, 3),
            "outs": (4, 6, 3, 5),
            "gates": ((0, 1, 3, 0xD4), (0, 1, 3, 0x36), (2, 4, 5, 0xE2), (0, 3, 6, 0x69), (2, 5, 7, 0x3C), (4, 7, 8, 0x96), (5, 7, 9, 0xE1)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "729dcc59e6de6e1e",
            "rup": 67774, "dels": 68109, "lrat_bytes": 13604304, "lrat_b3": "be51f5967ff3f4ab",
        },
        {
            "name": "SERPENT_S1", "c_fn": "sbox4_serpent_s1_vpt7", "tex_name": "Serpent $S_1$",
            "tbl": (15, 12, 2, 7, 9, 0, 5, 10, 1, 11, 14, 8, 6, 13, 3, 4),
            "r": 7, "depth": 6, "fdepth": 6, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 2, 3, 3),
            "outs": (4, 1, 5, 6),
            "gates": ((0, 1, 2, 0xA6), (0, 3, 4, 0x99), (0, 1, 3, 0xD4), (0, 1, 5, 0x9E), (2, 6, 7, 0x56), (2, 6, 8, 0x96), (4, 8, 9, 0x4B)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "b44fb49ed35d8e79",
            "rup": 63921, "dels": 62367, "lrat_bytes": 13089609, "lrat_b3": "59f862dc0aad9fbb",
        },
        {
            "name": "SERPENT_S2", "c_fn": "sbox4_serpent_s2_vpt7", "tex_name": "Serpent $S_2$",
            "tbl": (8, 6, 7, 9, 3, 12, 10, 15, 13, 1, 14, 4, 0, 11, 5, 2),
            "r": 7, "depth": 5, "fdepth": 5, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 2),
            "outs": (5, 6, 4, 1),
            "gates": ((0, 2, 3, 0x6A), (1, 2, 4, 0x96), (0, 1, 4, 0x36), (0, 2, 3, 0xAC), (4, 6, 7, 0x1E), (6, 7, 8, 0x93), (4, 6, 9, 0xB4)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "0e09b2a330b92ed4",
            "rup": 119970, "dels": 116725, "lrat_bytes": 26489185, "lrat_b3": "bf503ba3f6d45995",
        },
        {
            "name": "SERPENT_S4", "c_fn": "sbox4_serpent_s4_vpt7", "tex_name": "Serpent $S_4$",
            "tbl": (1, 15, 8, 3, 12, 0, 11, 6, 2, 5, 4, 10, 9, 14, 7, 13),
            "r": 7, "depth": 4, "fdepth": 4, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 2),
            "outs": (5, 6, 2, 4),
            "gates": ((0, 1, 3, 0x96), (2, 3, 4, 0x86), (1, 3, 5, 0x56), (1, 2, 4, 0x6C), (0, 3, 7, 0x59), (1, 4, 8, 0xC9), (4, 5, 7, 0x46)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "8dcf6ffa225ec905",
            "rup": 81042, "dels": 74770, "lrat_bytes": 16075639, "lrat_b3": "e107cddcc200338d",
        },
        {
            "name": "SERPENT_S5", "c_fn": "sbox4_serpent_s5_vpt7", "tex_name": "Serpent $S_5$",
            "tbl": (15, 5, 2, 11, 4, 10, 9, 12, 0, 3, 14, 8, 13, 6, 7, 1),
            "r": 7, "depth": 4, "fdepth": 4, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 2),
            "outs": (2, 5, 6, 4),
            "gates": ((0, 1, 3, 0x96), (0, 2, 4, 0xD6), (0, 3, 5, 0x65), (2, 3, 4, 0x78), (0, 1, 7, 0x59), (4, 5, 7, 0x1B), (3, 4, 8, 0x36)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "9022860dbe058745",
            "rup": 57459, "dels": 54384, "lrat_bytes": 11771643, "lrat_b3": "2d109a4d70e96c87",
        },
        {
            "name": "SERPENT_S6", "c_fn": "sbox4_serpent_s6_vpt7", "tex_name": "Serpent $S_6$",
            "tbl": (7, 2, 12, 5, 8, 4, 6, 11, 14, 9, 1, 15, 13, 3, 10, 0),
            "r": 7, "depth": 4, "fdepth": 4, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 2, 3),
            "outs": (5, 4, 6, 3),
            "gates": ((0, 1, 2, 0x96), (2, 3, 4, 0xD2), (0, 3, 4, 0x4E), (1, 5, 6, 0x39), (4, 5, 6, 0x87), (6, 7, 8, 0xB4), (0, 3, 4, 0x65)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "212fd802e8949ca5",
            "rup": 54241, "dels": 49107, "lrat_bytes": 10666840, "lrat_b3": "511c7ff8807d4db0",
        },
        {
            "name": "SPONGENT", "c_fn": "sbox4_spongent_vpt7", "tex_name": "SPONGENT",
            "tbl": (14, 13, 11, 0, 2, 1, 4, 15, 7, 10, 8, 5, 9, 12, 3, 6),
            "r": 7, "depth": 4, "fdepth": 4, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 2),
            "outs": (6, 1, 4, 5),
            "gates": ((1, 2, 3, 0xBC), (0, 3, 4, 0x95), (1, 3, 5, 0x36), (0, 1, 2, 0x78), (3, 5, 7, 0x65), (1, 3, 7, 0x96), (6, 8, 9, 0xE1)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "82d47043086aad3f",
            "rup": 172656, "dels": 163495, "lrat_bytes": 37406812, "lrat_b3": "10b4efed80f685f3",
        },
        {
            "name": "TWINE", "c_fn": "sbox4_twine_vpt7", "tex_name": "TWINE",
            "tbl": (12, 0, 15, 10, 2, 11, 9, 5, 8, 3, 13, 7, 1, 14, 6, 4),
            "r": 7, "depth": 3, "fdepth": 3, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (5, 6, 2, 3),
            "gates": ((0, 2, 3, 0x68), (1, 2, 3, 0xB6), (3, 4, 5, 0x9A), (0, 1, 4, 0xA6), (0, 3, 5, 0x9E), (0, 2, 8, 0x57), (1, 4, 8, 0xE1)),
            "lb_kind": "UNSHARDED", "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "b65f860faefc5674",
            "rup": 78092, "dels": 75072, "lrat_bytes": 16089269, "lrat_b3": "d868860cbd95ae78",
        },
        {
            "name": "KLEIN", "c_fn": "sbox4_klein_vpt8", "tex_name": "KLEIN",
            "tbl": (7, 4, 10, 9, 1, 15, 11, 0, 12, 3, 2, 6, 8, 14, 13, 5),
            "r": 8, "depth": 5, "fdepth": 5, "du": 4, "inv": True, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (5, 7, 6, 4),
            "gates": ((0, 1, 2, 0x6C), (0, 1, 2, 0x24), (0, 3, 5, 0x94), (2, 3, 6, 0x78), (1, 6, 7, 0x63), (3, 4, 6, 0xAC), (4, 7, 8, 0x92), (0, 7, 8, 0x96)),
            "lb_kind": "SHARD25", "sha16": "47c4fea7e44e86af",
            "unsat_shards": 25, "unsat_vars": 15719, "unsat_clauses": 144857,
            "rup": 5594797, "dels": 5315610, "lrat_bytes": 1205361320, "man_sha16": "143fbd4a78015f05",
        },
        {
            "name": "SERPENT_S3", "c_fn": "sbox4_serpent_s3_vpt8", "tex_name": "Serpent $S_3$",
            "tbl": (0, 15, 11, 8, 12, 9, 6, 3, 13, 1, 2, 4, 10, 7, 5, 14),
            "r": 8, "depth": 4, "fdepth": 4, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (7, 5, 2, 6),
            "gates": ((0, 2, 3, 0x38), (0, 1, 3, 0xA8), (1, 4, 5, 0x36), (0, 1, 3, 0x3A), (2, 5, 7, 0x36), (0, 4, 8, 0x96), (6, 7, 9, 0x9C), (1, 7, 8, 0x9A)),
            "lb_kind": "SHARD25", "sha16": "6c3fa7965975df97",
            "unsat_shards": 25, "unsat_vars": 15719, "unsat_clauses": 144857,
            "rup": 6077955, "dels": 5913542, "lrat_bytes": 1319618351, "man_sha16": "6d7c9521b0f9e5ee",
        },
        {
            "name": "SERPENT_S7", "c_fn": "sbox4_serpent_s7_vpt8", "tex_name": "Serpent $S_7$",
            "tbl": (1, 13, 15, 0, 14, 8, 2, 11, 7, 4, 12, 10, 9, 3, 5, 6),
            "r": 8, "depth": 4, "fdepth": 4, "du": 4, "inv": False, "ess": (4, 4, 4, 4), "degs": (3, 3, 3, 3),
            "outs": (1, 6, 4, 7),
            "gates": ((0, 1, 2, 0x46), (0, 3, 4, 0x9A), (0, 1, 2, 0x9C), (0, 3, 6, 0x1C), (1, 2, 7, 0x56), (4, 6, 7, 0xCE), (2, 3, 9, 0x9A), (5, 7, 9, 0x69)),
            "lb_kind": "SHARD25", "sha16": "e5bdda4beeb0a3f5",
            "unsat_shards": 25, "unsat_vars": 15719, "unsat_clauses": 144857,
            "rup": 5402010, "dels": 5191481, "lrat_bytes": 1171075163, "man_sha16": "3ed977ac077897ff",
        },
    )


def _data_qarma_s2_r7_closure() -> dict[str, object]:
    return {
        "sat_shard": "k2_o1", "sat_vars": 655, "sat_clauses": 6136, "sat_cnf_sha16": "f061efa710f6db6f",
        "dag_sha16": "f3190bdc13c244ad",
        "unsat_shards": 18, "unsat_vars": 11114, "unsat_clauses": 101741,
        "rup": 5896383, "dels": 5602693, "lrat_bytes": 1350580984, "man_sha16": "5f51feb976693404",
    }


def _data_aes66() -> dict[str, object]:
    return {
        "mode": "PB_top", "nu": 0x0C, "top": 16, "mul": 13, "inv": 12, "bot": 25,
        "r": 66, "depth": 20, "ar_le2": 11, "sha16": "fd3591c3b831fd2a",
        "bv_vars": 7867, "bv_clauses": 25458, "bv_rup": 9376, "bv_receipt": "994456485b51e144",
        "gates": (
            (0, 5, 6, 0x96), (1, 2, 5, 0x96), (0, 1, 4, 0x96), (0, 3, 9, 0x66),
            (0, 6, 9, 0x66), (0, 3, 9, 0x96), (3, 8, 9, 0x96), (2, 4, 8, 0x96),
            (3, 7, 10, 0x96), (0, 1, 16, 0x5A), (0, 14, 16, 0x66), (2, 7, 14, 0x96),
            (4, 12, 16, 0x96), (0, 8, 16, 0x96), (2, 8, 16, 0x96), (4, 7, 11, 0x96),
            (9, 14, 19, 0x6A), (16, 18, 20, 0x78), (0, 2, 23, 0x6C), (16, 19, 26, 0x6A),
            (15, 17, 26, 0x6A), (8, 12, 14, 0x6A), (1, 6, 11, 0x78), (10, 15, 21, 0x6C),
            (3, 13, 22, 0x78), (24, 27, 29, 0x96), (24, 28, 30, 0x96), (25, 27, 31, 0x96),
            (25, 28, 32, 0x96), (33, 34, 36, 0x1C), (33, 35, 37, 0x6A), (33, 36, 38, 0xD2),
            (34, 36, 38, 0xD8), (34, 39, 40, 0xD6), (35, 36, 39, 0x9C), (35, 40, 42, 0xD2),
            (38, 42, 43, 0x66), (38, 41, 42, 0x3C), (38, 42, 43, 0x3C), (41, 42, 43, 0x5A),
            (42, 44, 45, 0x66), (0, 9, 44, 0x88), (15, 46, 49, 0x6A), (0, 10, 38, 0x88),
            (20, 45, 51, 0x6A), (19, 48, 52, 0x6A), (22, 41, 51, 0x6A), (23, 47, 53, 0x6A),
            (6, 43, 54, 0x6A), (8, 42, 55, 0x6A), (16, 48, 56, 0x6A), (0, 47, 58, 0x6A),
            (18, 45, 59, 0x6A), (14, 44, 56, 0x6A), (57, 59, 61, 0x69), (21, 38, 60, 0x6A),
            (12, 42, 63, 0x95), (49, 52, 63, 0x69), (55, 56, 63, 0x96), (13, 41, 60, 0x6A),
            (17, 46, 64, 0x95), (58, 67, 68, 0x69), (11, 43, 57, 0x6A), (63, 67, 70, 0x96),
            (50, 53, 63, 0x96), (54, 62, 72, 0x69),
        ),
        "outs": (69, 64, 73, 55, 71, 65, 62, 66),
    }


def _data_inv16_staircase() -> tuple[dict[str, object], ...]:
    return (
        {"name": "inv16_4out", "k": 4, "r_lb": 6, "vars": 579, "clauses": 5456, "cnf_sha16": "aeca6d9b5466fa04", "rup": 194827, "dels": 184853, "lrat_bytes": 40855612, "b3": "1a97915f906e0755", "mode": "msb"},
        {"name": "inv16_5out", "k": 5, "r_lb": 7, "vars": 693, "clauses": 7046, "cnf_sha16": "9e9fbbdf8bfcf756", "rup": 508960, "dels": 503726, "lrat_bytes": 113439751, "b3": "0776bf9e19e3264a", "mode": "lsb"},
        {"name": "inv16_6out", "k": 6, "r_lb": 8, "vars": 812, "clauses": 8860, "cnf_sha16": "aa7136428438dd5d", "rup": 975950, "dels": 964651, "lrat_bytes": 231381543, "b3": "ee53e385f6588b33", "mode": "lsb"},
        {"name": "inv16_7out", "k": 7, "r_lb": 9, "vars": 936, "clauses": 10909, "cnf_sha16": "5f4a64e56d75f2a2", "rup": 0, "dels": 0, "lrat_bytes": 0, "b3": "-", "mode": "lsb"},
        {"name": "inv16_9out_r10", "k": 9, "r_lb": 10, "vars": 1065, "clauses": 12654, "cnf_sha16": "a06a81a14651c91f", "rup": 86686, "dels": 90345, "lrat_bytes": 17985005, "b3": "68fde6bdecc0c3fb", "mode": "func9"},
        {"name": "inv16_9out_r11", "k": 9, "r_lb": 11, "vars": 1199, "clauses": 15756, "cnf_sha16": "3e2c7dd24d93b9d1", "rup": 0, "dels": 0, "lrat_bytes": 0, "b3": "-", "mode": "lsb"},
    )


def _data_apn5_dags() -> tuple[dict[str, object], ...]:
    return (
        {
            "name": "FIDES-5", "tex_name": "FIDES-5",
            "tbl": (1, 0, 25, 26, 17, 29, 21, 27, 20, 5, 4, 23, 14, 18, 2, 28, 15, 8, 6, 3, 13, 7, 24, 16, 30, 9, 31, 10, 22, 12, 11, 19),
            "r": 12, "depth": 2, "deg": 2, "du": 2, "outs": (1, 4, 6, 9, 11),
            "gates": ((1, 2, 4, 0xD4), (0, 3, 5, 0xA6), (0, 1, 2, 0x28), (1, 2, 3, 0xD8), (4, 7, 8, 0x96), (0, 3, 4, 0xBE), (0, 7, 10, 0x96), (0, 1, 4, 0x60), (2, 3, 4, 0xCA), (0, 12, 13, 0x66), (0, 2, 3, 0x9A), (1, 4, 15, 0x95)),
            "sha16": "cd8953e337a3e73d", "r_lb": 7, "vars": 1155, "clauses": 13389,
            "cnf_sha16": "5dd76601054237d2", "rup": 240866, "dels": 232627, "lrat_bytes": 53626815, "b3": "e97a55eb2f2e4776",
        },
        {
            "name": "SC2000-5", "tex_name": "SC2000-5",
            "tbl": (20, 26, 7, 31, 19, 12, 10, 15, 22, 30, 13, 14, 4, 24, 9, 18, 27, 11, 1, 21, 6, 16, 2, 28, 23, 5, 8, 3, 0, 17, 29, 25),
            "r": 23, "depth": 4, "deg": 3, "du": 2, "outs": (18, 19, 20, 21, 22),
            "gates": ((0, 1, 2, 0x9E), (0, 2, 3, 0x96), (0, 3, 4, 0xE8), (1, 2, 4, 0x74), (1, 3, 4, 0x72), (2, 3, 4, 0x56), (2, 3, 4, 0xD2), (1, 2, 7, 0xA6), (1, 6, 11, 0x56), (2, 5, 9, 0xA6), (0, 6, 8, 0x56), (0, 5, 10, 0x6A), (14, 15, 16, 0xB2), (13, 15, 16, 0x1E), (13, 14, 16, 0xE4), (12, 13, 16, 0x5C), (12, 14, 15, 0x8E), (12, 13, 14, 0x96), (16, 18, 21, 0x69), (12, 13, 17, 0x9A), (14, 18, 22, 0x63), (15, 20, 22, 0xC6), (12, 15, 19, 0x56)),
            "sha16": "a70ce6964ebcc5f4", "r_lb": 7, "vars": 1155, "clauses": 13389,
            "cnf_sha16": "19804a1c1609e779", "rup": 138012, "dels": 125259, "lrat_bytes": 28362520, "b3": "0b6b45dc336faf17",
        },
        {
            "name": "GF32_inv", "tex_name": r"$\F_{32}$ inv.",
            "tbl": (0, 1, 18, 28, 9, 23, 14, 12, 22, 4, 25, 16, 7, 15, 6, 13, 11, 24, 2, 29, 30, 26, 8, 5, 17, 10, 21, 31, 3, 19, 20, 27),
            "r": 24, "depth": 4, "deg": 4, "du": 2, "outs": (19, 20, 21, 22, 23),
            "gates": ((0, 1, 2, 0x3C), (0, 2, 4, 0x96), (0, 2, 4, 0xCA), (0, 3, 4, 0x36), (1, 2, 3, 0x42), (1, 3, 4, 0x4E), (1, 3, 4, 0xB2), (3, 5, 7, 0xA6), (2, 6, 10, 0xA6), (2, 5, 11, 0x9A), (1, 6, 8, 0x6A), (4, 8, 9, 0x96), (14, 15, 16, 0x6C), (13, 15, 16, 0x90), (12, 15, 16, 0xB8), (12, 13, 16, 0x6A), (12, 14, 15, 0x60), (12, 13, 14, 0x6C), (12, 13, 14, 0x96), (12, 17, 20, 0x9C), (14, 18, 21, 0x96), (15, 20, 23, 0x6C), (16, 17, 22, 0x6A), (13, 14, 19, 0xA6)),
            "sha16": "f4846364267192fa", "r_lb": 7, "vars": 1155, "clauses": 13389,
            "cnf_sha16": "7d74741674c1b145", "rup": 44856, "dels": 44632, "lrat_bytes": 7393558, "b3": "ca095d42704c56bc",
        },
    )


# =============================================================================
# 3. Deterministic 4-Bit & General CNF Encoders + 25-Shard 4-Bit Canonicalizer
# =============================================================================

def _build_sym4_vpt_cnf(out_tts: list[list[int]], r: int, corrupt: bool = False) -> tuple[int, int, bytes]:
    """Deterministic zero-gap symmetry-broken 4-input VPTERNLOGD CNF encoder (4-bit S-boxes & inv16_kout)."""
    n_in = 4
    n_out = len(out_tts)
    n_rows = 16
    tts = [list(row) for row in out_tts]
    if corrupt:
        tts[0][0] ^= 1
    ess_cnts = [
        sum(1 for b in range(4) if any(tts[o][x] != tts[o][x ^ (1 << b)] for x in range(16)))
        for o in range(n_out)
    ]
    var_id = [0]
    lines: list[str] = []
    append = lines.append

    def new_var() -> int:
        var_id[0] += 1
        return var_id[0]

    sel: list[list[list[int]]] = []
    tt: list[list[int]] = []
    val: list[list[int]] = []
    for k in range(r):
        na = n_in + k
        sk = [[new_var() for _ in range(na)] for _ in range(3)]
        sel.append(sk)
        for s in range(3):
            sks = sk[s]
            append(" ".join(map(str, sks)) + " 0")
            for i in range(na):
                vi = -sks[i]
                for j in range(i + 1, na):
                    append(f"{vi} {-sks[j]} 0")
        sk0, sk1, sk2 = sk[0], sk[1], sk[2]
        for w in range(na):
            v0, v1 = -sk0[w], -sk1[w]
            for wp in range(w + 1):
                append(f"{v0} {-sk1[wp]} 0")
                append(f"{v1} {-sk2[wp]} 0")
        append(f"{-sk0[na - 2]} 0")
        append(f"{-sk0[na - 1]} 0")
        append(f"{-sk1[0]} 0")
        append(f"{-sk1[na - 1]} 0")
        append(f"{-sk2[0]} 0")
        append(f"{-sk2[1]} 0")
        tt.append([new_var() for _ in range(8)])
        val.append([new_var() for _ in range(n_rows)])

    osel = [[new_var() for _ in range(r)] for _ in range(n_out)]
    is_out = [new_var() for _ in range(r)]
    for k in range(r):
        for o in range(n_out):
            append(f"{-osel[o][k]} {is_out[k]} 0")
        append(f"{-is_out[k]} " + " ".join(str(osel[o][k]) for o in range(n_out)) + " 0")
        append(f"{is_out[k]} {-tt[k][0]} 0")
        append(f"{is_out[k]} " + " ".join(str(v) for v in tt[k][1:]) + " 0")
    for o in range(n_out):
        if ess_cnts[o] >= 4:
            append(f"{-osel[o][0]} 0")
            for k in range(1, r):
                for w in range(n_in):
                    append(f"{-osel[o][k]} {-sel[k][2][w]} 0")
        append(" ".join(map(str, osel[o])) + " 0")
        for i in range(r):
            for j in range(i + 1, r):
                append(f"{-osel[o][i]} {-osel[o][j]} 0")
        for k in range(r):
            okv = osel[o][k]
            ott = tts[o]
            vk = val[k]
            for x in range(n_rows):
                append(f"{-okv} {vk[x]} 0" if ott[x] else f"{-okv} {-vk[x]} 0")
    for k in range(r):
        for o1 in range(n_out):
            for o2 in range(o1 + 1, n_out):
                append(f"{-osel[o1][k]} {-osel[o2][k]} 0")
    append(f"{is_out[r - 1]} 0")
    for k in range(r - 1):
        uses = [is_out[k]] + [sel[k2][s][n_in + k] for k2 in range(k + 1, r) for s in range(3)]
        append(" ".join(map(str, uses)) + " 0")
    for k in range(r):
        na = n_in + k
        inp = [[new_var() for _ in range(n_rows)] for _ in range(3)]
        for s in range(3):
            inps = inp[s]
            sks = sel[k][s]
            for w in range(na):
                nsv = f"{-sks[w]} "
                if w < n_in:
                    for x in range(n_rows):
                        append(f"{nsv}{inps[x]} 0" if ((x >> w) & 1) else f"{nsv}{-inps[x]} 0")
                else:
                    gv = val[w - n_in]
                    for x in range(n_rows):
                        append(f"{nsv}{-gv[x]} {inps[x]} 0")
                        append(f"{nsv}{gv[x]} {-inps[x]} 0")
        i0s, i1s, i2s = inp[0], inp[1], inp[2]
        tv = tt[k]
        ovs = val[k]
        for x in range(n_rows):
            i0, i1, i2, ov = i0s[x], i1s[x], i2s[x], ovs[x]
            ni0, ni1, ni2, nov = -i0, -i1, -i2, -ov
            for idx, (p0, p1, p2) in enumerate((
                (i0, i1, i2), (i0, i1, ni2), (i0, ni1, i2), (i0, ni1, ni2),
                (ni0, i1, i2), (ni0, i1, ni2), (ni0, ni1, i2), (ni0, ni1, ni2),
            )):
                tvi = tv[idx]
                append(f"{p0} {p1} {p2} {-tvi} {ov} 0")
                append(f"{p0} {p1} {p2} {tvi} {nov} 0")
    hdr = f"p cnf {var_id[0]} {len(lines)}\n"
    return var_id[0], len(lines), (hdr + "\n".join(lines) + "\n").encode("ascii")


def _build_sbox4_vpt_cnf(sbox_tbl: tuple[int, ...], r: int, corrupt: bool = False) -> tuple[int, int, bytes]:
    outs = [[(sbox_tbl[x] >> (3 - i)) & 1 for x in range(16)] for i in range(4)]
    return _build_sym4_vpt_cnf(outs, r, corrupt=corrupt)


def _build_func_vpt_cnf(n_in: int, out_tts: list[list[int]], r: int, corrupt: bool = False) -> tuple[int, int, bytes]:
    """Deterministic general n_in -> n_out VPTERNLOGD CNF encoder (5-bit APN r=7 & inv16_9out r=10)."""
    n_out = len(out_tts)
    n_rows = 1 << n_in
    tts = [list(row) for row in out_tts]
    if corrupt:
        tts[0][0] ^= 1
    vid = [0]
    cl: list[list[int]] = []

    def nv() -> int:
        vid[0] += 1
        return vid[0]

    sel = [[[nv() for _ in range(n_in + k)] for _ in range(3)] for k in range(r)]
    tt = [[nv() for _ in range(8)] for _ in range(r)]
    val = [[nv() for _ in range(n_rows)] for _ in range(r)]
    osel = [[nv() for _ in range(r)] for _ in range(n_out)]
    for k in range(r):
        na = n_in + k
        for si in range(3):
            cl.append(sel[k][si])
            for a in range(na):
                for b in range(a + 1, na):
                    cl.append([-sel[k][si][a], -sel[k][si][b]])
        for a in range(na):
            for b in range(a + 1):
                cl.append([-sel[k][0][a], -sel[k][1][b]])
                cl.append([-sel[k][1][a], -sel[k][2][b]])
    for o in range(n_out):
        cl.append(osel[o])
        for a in range(r):
            for b in range(a + 1, r):
                cl.append([-osel[o][a], -osel[o][b]])
    for k in range(r):
        na = n_in + k
        for x in range(n_rows):
            inp = [nv(), nv(), nv()]
            for si in range(3):
                for w in range(na):
                    if w < n_in:
                        bit = (x >> w) & 1
                        cl.append([-sel[k][si][w], inp[si] if bit else -inp[si]])
                    else:
                        gv = val[w - n_in][x]
                        cl.append([-sel[k][si][w], -gv, inp[si]])
                        cl.append([-sel[k][si][w], gv, -inp[si]])
            for idx in range(8):
                b0, b1, b2 = (idx >> 2) & 1, (idx >> 1) & 1, idx & 1
                lits = [(-inp[0] if b0 else inp[0]), (-inp[1] if b1 else inp[1]), (-inp[2] if b2 else inp[2])]
                cl.append(lits + [-tt[k][idx], val[k][x]])
                cl.append(lits + [tt[k][idx], -val[k][x]])
    for x in range(n_rows):
        for o in range(n_out):
            obit = tts[o][x]
            for k in range(r):
                cl.append([-osel[o][k], val[k][x] if obit else -val[k][x]])
    cb = ("\n".join([f"p cnf {vid[0]} {len(cl)}"] + [" ".join(map(str, c)) + " 0" for c in cl]) + "\n").encode("ascii")
    return vid[0], len(cl), cb


def _sbox4_shards() -> tuple[tuple[str, str, int | None, tuple[int, ...]], ...]:
    shards: list[tuple[str, str, int | None, tuple[int, ...]]] = [("unch", "unchained", None, ())]
    for o in range(4):
        shards.append((f"k3e1_o{o}", "k3_exact1", None, (o,)))
    for o1 in range(4):
        for o2 in range(4):
            if o1 != o2:
                shards.append((f"k3g2_o{o1}o{o2}", "k3_ge2", None, (o1, o2)))
    for o in range(4):
        shards.append((f"k2_o{o}", "k1_general", 2, (o,)))
    for o in range(4):
        shards.append((f"k1_o{o}", "k1_general", 1, (o,)))
    return tuple(shards)


def _canonicalize_sbox4_dag(
    gates_raw: tuple[tuple[int, int, int, int], ...],
    out_slots_raw: tuple[int, ...],
) -> tuple[str, int | None, tuple[int, ...], tuple[tuple[int, int, int, int], ...], tuple[int, ...]]:
    """Constructive zero-gap canonicalizer for 4-bit S-box VPTERNLOGD DAGs into the 25 canonical shards."""
    n_in = 4
    r_tot = len(gates_raw)
    out_set = set(out_slots_raw)
    wires_tt = [sum(((x >> b) & 1) << x for x in range(16)) for b in range(n_in)]
    for a, b, c, imm in gates_raw:
        tt_g = 0
        for x in range(16):
            idx = (((wires_tt[a] >> x) & 1) << 2) | (((wires_tt[b] >> x) & 1) << 1) | ((wires_tt[c] >> x) & 1)
            if (imm >> idx) & 1:
                tt_g |= 1 << x
        wires_tt.append(tt_g)
    mask16 = 0xFFFF
    needed = set(out_set)
    for k in range(r_tot - 1, -1, -1):
        if k in needed:
            a, b, c, _ = gates_raw[k]
            for w in (a, b, c):
                if w >= n_in and wires_tt[w] not in (0, mask16):
                    needed.add(w - n_in)
    kept_old = sorted(needed)
    pad_cnt = r_tot - len(kept_old)
    old_to_new = {w: w for w in range(n_in)}
    for idx_k, ok in enumerate(kept_old):
        old_to_new[n_in + ok] = n_in + pad_cnt + idx_k
    in_refs = [w for ok in kept_old for w in gates_raw[ok][:3] if w < n_in]
    pad_in_w = min(in_refs) if in_refs else 0
    new_gates: list[tuple[int, int, int, int]] = []
    if pad_cnt > 0:
        p3 = sorted([pad_in_w] + [w for w in range(n_in) if w != pad_in_w][:2])
        p_imm0 = (0xF0, 0xCC, 0xAA)[p3.index(pad_in_w)]
        new_gates.append((p3[0], p3[1], p3[2], p_imm0))
        for j in range(1, pad_cnt):
            new_gates.append((0, 1, n_in + j - 1, 0xAA))
        pad_wire = n_in + pad_cnt - 1
    else:
        pad_wire = -1
    pad_attached = pad_cnt == 0
    for ok in kept_old:
        a, b, c, imm = gates_raw[ok]
        ws = [a, b, c]
        for s_idx in range(3):
            w = ws[s_idx]
            if w >= n_in and (w - n_in) not in needed:
                cbit = 1 if wires_tt[w] == mask16 else 0
                new_imm = 0
                sh = 2 - s_idx
                for m in range(8):
                    m_eff = (m | (1 << sh)) if cbit else (m & ~(1 << sh))
                    if (imm >> m_eff) & 1:
                        new_imm |= 1 << m
                imm = new_imm
                ws[s_idx] = 0
            else:
                ws[s_idx] = old_to_new[w]
                if (not pad_attached) and ws[s_idx] == pad_in_w:
                    ws[s_idx] = pad_wire
                    pad_attached = True
        avail_n = n_in + len(new_gates)
        uniq: list[int] = []
        for w in ws:
            if w not in uniq:
                uniq.append(w)
        for cand in range(avail_n):
            if len(uniq) == 3:
                break
            if cand not in uniq:
                uniq.append(cand)
        sws = sorted(uniq)
        pos_of = {w: i for i, w in enumerate(sws)}
        p_imm = 0
        for m in range(8):
            b3 = [(m >> 2) & 1, (m >> 1) & 1, m & 1]
            oi = (b3[pos_of[ws[0]]] << 2) | (b3[pos_of[ws[1]]] << 1) | b3[pos_of[ws[2]]]
            if (imm >> oi) & 1:
                p_imm |= 1 << m
        new_gates.append((sws[0], sws[1], sws[2], p_imm))
    r_now = len(new_gates)
    new_out_slot = {o: pad_cnt + kept_old.index(ok) for o, ok in enumerate(out_slots_raw)}
    new_slot_to_o = {gk: o for o, gk in new_out_slot.items()}
    new_out_set = set(new_out_slot.values())
    has_out_anc = [False] * r_now
    is_read_g = [False] * r_now
    for k, (a, b, c, _) in enumerate(new_gates):
        for w in (a, b, c):
            if w >= n_in:
                gk = w - n_in
                is_read_g[gk] = True
                if (gk in new_out_set) or has_out_anc[gk]:
                    has_out_anc[k] = True
    i_pre = [k for k in range(r_now) if (k not in new_out_set) and (not has_out_anc[k])]
    s_sinks = sorted(
        [k for k in range(r_now) if (k in new_out_set) and (not is_read_g[k])],
        key=lambda gk: new_slot_to_o[gk],
    )
    mid = [k for k in range(r_now) if (k not in i_pre) and (k not in s_sinks)]
    order = i_pre + mid + s_sinks
    re_map = {w: w for w in range(n_in)}
    for nk, ok in enumerate(order):
        re_map[n_in + ok] = n_in + nk
    flipped: set[int] = set()
    canon_gates: list[tuple[int, int, int, int]] = []
    canon_out: dict[int, int] = {}
    for nk, ok in enumerate(order):
        if ok in new_slot_to_o:
            canon_out[nk] = new_slot_to_o[ok]
        a, b, c, imm = new_gates[ok]
        ws = [re_map[a], re_map[b], re_map[c]]
        for s_idx in range(3):
            if ws[s_idx] in flipped:
                imm = _flip_slot_imm(imm, s_idx)
        sws = sorted(ws)
        pos_of = {w: i for i, w in enumerate(sws)}
        p_imm = 0
        for m in range(8):
            b3 = [(m >> 2) & 1, (m >> 1) & 1, m & 1]
            oi = (b3[pos_of[ws[0]]] << 2) | (b3[pos_of[ws[1]]] << 1) | b3[pos_of[ws[2]]]
            if (imm >> oi) & 1:
                p_imm |= 1 << m
        if (nk not in canon_out) and (p_imm & 1):
            p_imm ^= 0xFF
            flipped.add(n_in + nk)
        canon_gates.append((sws[0], sws[1], sws[2], p_imm))
    k1_val = len(i_pre)
    r_read_outs = [canon_out[k] for k in range(k1_val, r_now - len(s_sinks)) if k in canon_out]
    inv_outs = tuple(next(k for k, oo in canon_out.items() if oo == target) for target in range(4))
    if not r_read_outs:
        return "unchained", None, (), tuple(canon_gates), inv_outs
    if k1_val == r_now - 4:
        if len(r_read_outs) == 1:
            return "k3_exact1", None, (r_read_outs[0],), tuple(canon_gates), inv_outs
        return "k3_ge2", None, (r_read_outs[0], r_read_outs[1]), tuple(canon_gates), inv_outs
    return "k1_general", k1_val, (r_read_outs[0],), tuple(canon_gates), inv_outs


def _build_sbox4_shard_cnf(
    tbl: tuple[int, ...],
    r: int,
    mode: str,
    k1: int | None,
    pinned_reads: tuple[int, ...],
    corrupt: bool = False,
) -> tuple[int, int, bytes, dict[str, object]]:
    """Deterministic DIMACS CNF builder for the zero-gap 25-shard 4-bit S-box VPTERNLOGD encoding."""
    outs = [[(tbl[x] >> (3 - i)) & 1 for x in range(16)] for i in range(4)]
    if corrupt:
        outs[0][0] ^= 1
    n_in = 4
    n_rows = 16
    var_id = [0]
    lines: list[str] = []
    append = lines.append

    def new_var() -> int:
        var_id[0] += 1
        return var_id[0]

    fixed_out: dict[int, int] = {}
    if mode == "unchained":
        k1_eff = r - 4
        for idx, o in enumerate(range(4)):
            fixed_out[k1_eff + idx] = o
    elif mode == "k3_exact1":
        k1_eff = r - 4
        o1 = pinned_reads[0]
        fixed_out[k1_eff] = o1
        for idx, o in enumerate([x for x in range(4) if x != o1]):
            fixed_out[k1_eff + 1 + idx] = o
    elif mode == "k3_ge2":
        k1_eff = r - 4
        fixed_out[k1_eff] = pinned_reads[0]
        fixed_out[k1_eff + 1] = pinned_reads[1]
    elif mode == "k1_general":
        if k1 is None:
            raise ValueError("K1_REQUIRED")
        k1_eff = k1
        fixed_out[k1_eff] = pinned_reads[0]
    else:
        raise ValueError(f"UNKNOWN_SHARD_MODE: {mode}")

    sel: list[list[list[int]]] = []
    tt: list[list[int]] = []
    val: list[list[int] | None] = []
    for k in range(r):
        na = n_in + k
        sk = [[new_var() for _ in range(na)] for _ in range(3)]
        sel.append(sk)
        for s in range(3):
            sks = sk[s]
            append(" ".join(str(v) for v in sks) + " 0")
            for i in range(na):
                vi = -sks[i]
                for j in range(i + 1, na):
                    append(f"{vi} {-sks[j]} 0")
        sk0, sk1, sk2 = sk[0], sk[1], sk[2]
        for w in range(na):
            v0, v1 = -sk0[w], -sk1[w]
            for wp in range(w + 1):
                append(f"{v0} {-sk1[wp]} 0")
                append(f"{v1} {-sk2[wp]} 0")
        append(f"{-sk0[na - 2]} 0")
        append(f"{-sk0[na - 1]} 0")
        append(f"{-sk1[0]} 0")
        append(f"{-sk1[na - 1]} 0")
        append(f"{-sk2[0]} 0")
        append(f"{-sk2[1]} 0")
        tt.append([new_var() for _ in range(8)])
        val.append(None if k in fixed_out else [new_var() for _ in range(n_rows)])

    for k in range(k1_eff):
        append(f"{-tt[k][0]} 0")
        append(" ".join(str(v) for v in tt[k][1:]) + " 0")
        uses = [sel[k2][s][n_in + k] for k2 in range(k + 1, r) for s in range(3)]
        append(" ".join(str(v) for v in uses) + " 0")

    for fk in sorted(fixed_out.keys()):
        for w in range(n_in):
            append(f"{-sel[fk][2][w]} 0")

    osel: list[list[int]] | None = None
    is_out: list[int] | None = None
    is_read: list[int] | None = None
    hi_slots: list[int] = []
    rem_outs: list[int] = []
    if mode == "unchained":
        for k in range(k1_eff + 1, r):
            for ow in range(k1_eff, k):
                for s in range(3):
                    append(f"{-sel[k][s][n_in + ow]} 0")
    elif mode == "k3_exact1":
        uses_k1 = [sel[k2][s][n_in + k1_eff] for k2 in range(k1_eff + 1, r) for s in range(3)]
        append(" ".join(str(v) for v in uses_k1) + " 0")
        for k in range(k1_eff + 2, r):
            for sw in range(k1_eff + 1, k):
                for s in range(3):
                    append(f"{-sel[k][s][n_in + sw]} 0")
    else:
        for pk in sorted(fixed_out.keys()):
            uses_pk = [sel[k2][s][n_in + pk] for k2 in range(pk + 1, r) for s in range(3)]
            append(" ".join(str(v) for v in uses_pk) + " 0")
        start_hi = max(fixed_out.keys()) + 1
        hi_slots = list(range(start_hi, r))
        rem_outs = [o for o in range(4) if o not in fixed_out.values()]
        n_rem = len(rem_outs)
        osel = [[new_var() for _ in hi_slots] for _ in range(n_rem)]
        is_out = [new_var() for _ in hi_slots]
        for idx_s, k in enumerate(hi_slots):
            for oi in range(n_rem):
                append(f"{-osel[oi][idx_s]} {is_out[idx_s]} 0")
            append(f"{-is_out[idx_s]} " + " ".join(str(osel[oi][idx_s]) for oi in range(n_rem)) + " 0")
            if mode == "k3_ge2":
                append(f"{is_out[idx_s]} 0")
            else:
                append(f"{is_out[idx_s]} {-tt[k][0]} 0")
                append(f"{is_out[idx_s]} " + " ".join(str(v) for v in tt[k][1:]) + " 0")
                for w in range(n_in + k1_eff):
                    append(f"{is_out[idx_s]} {-sel[k][2][w]} 0")
            for w in range(n_in):
                append(f"{-is_out[idx_s]} {-sel[k][2][w]} 0")
            for o1i in range(n_rem):
                for o2i in range(o1i + 1, n_rem):
                    append(f"{-osel[o1i][idx_s]} {-osel[o2i][idx_s]} 0")
            if k < r - 1:
                uses = [is_out[idx_s]] + [sel[k2][s][n_in + k] for k2 in range(k + 1, r) for s in range(3)]
                append(" ".join(str(v) for v in uses) + " 0")
        append(f"{is_out[-1]} 0")

        is_read = [new_var() for _ in hi_slots]
        for idx_s, k in enumerate(hi_slots):
            readers = [sel[k2][s][n_in + k] for k2 in range(k + 1, r) for s in range(3)]
            if not readers:
                append(f"{-is_read[idx_s]} 0")
            else:
                for rd in readers:
                    append(f"{-rd} {is_read[idx_s]} 0")
                append(f"{-is_read[idx_s]} " + " ".join(str(v) for v in readers) + " 0")
        for idx_s in range(len(hi_slots) - 1):
            append(f"{is_read[idx_s]} {-is_read[idx_s + 1]} 0")
        for idx_s in range(len(hi_slots) - 1):
            for oi1 in range(n_rem):
                for oi2 in range(oi1):
                    append(f"{is_read[idx_s]} {is_read[idx_s + 1]} {-osel[oi1][idx_s]} {-osel[oi2][idx_s + 1]} 0")

        for oi, o_orig in enumerate(rem_outs):
            append(" ".join(str(osel[oi][idx_s]) for idx_s in range(len(hi_slots))) + " 0")
            for i in range(len(hi_slots)):
                for j in range(i + 1, len(hi_slots)):
                    append(f"{-osel[oi][i]} {-osel[oi][j]} 0")
            ott = outs[o_orig]
            for idx_s, k in enumerate(hi_slots):
                okv = osel[oi][idx_s]
                vk = val[k]
                assert vk is not None
                for x in range(n_rows):
                    append(f"{-okv} {vk[x]} 0" if ott[x] else f"{-okv} {-vk[x]} 0")

    inp_all: list[list[list[int]]] = []
    for k in range(r):
        na = n_in + k
        inp = [[new_var() for _ in range(n_rows)] for _ in range(3)]
        inp_all.append(inp)
        for s in range(3):
            inps = inp[s]
            sks = sel[k][s]
            for w in range(na):
                nsv = f"{-sks[w]} "
                if w < n_in:
                    for x in range(n_rows):
                        append(f"{nsv}{inps[x]} 0" if ((x >> w) & 1) else f"{nsv}{-inps[x]} 0")
                else:
                    gk = w - n_in
                    if gk in fixed_out:
                        ott = outs[fixed_out[gk]]
                        for x in range(n_rows):
                            append(f"{nsv}{inps[x]} 0" if ott[x] else f"{nsv}{-inps[x]} 0")
                    else:
                        gv = val[gk]
                        assert gv is not None
                        for x in range(n_rows):
                            append(f"{nsv}{-gv[x]} {inps[x]} 0")
                            append(f"{nsv}{gv[x]} {-inps[x]} 0")
        i0s, i1s, i2s = inp[0], inp[1], inp[2]
        tv = tt[k]
        if k in fixed_out:
            ott = outs[fixed_out[k]]
            for x in range(n_rows):
                i0, i1, i2 = i0s[x], i1s[x], i2s[x]
                ni0, ni1, ni2 = -i0, -i1, -i2
                s_tv = tv if ott[x] else [-v for v in tv]
                append(f"{i0} {i1} {i2} {s_tv[0]} 0")
                append(f"{i0} {i1} {ni2} {s_tv[1]} 0")
                append(f"{i0} {ni1} {i2} {s_tv[2]} 0")
                append(f"{i0} {ni1} {ni2} {s_tv[3]} 0")
                append(f"{ni0} {i1} {i2} {s_tv[4]} 0")
                append(f"{ni0} {i1} {ni2} {s_tv[5]} 0")
                append(f"{ni0} {ni1} {i2} {s_tv[6]} 0")
                append(f"{ni0} {ni1} {ni2} {s_tv[7]} 0")
        else:
            ovs = val[k]
            assert ovs is not None
            for x in range(n_rows):
                i0, i1, i2, ov = i0s[x], i1s[x], i2s[x], ovs[x]
                ni0, ni1, ni2, nov = -i0, -i1, -i2, -ov
                for idx, (p0, p1, p2) in enumerate((
                    (i0, i1, i2), (i0, i1, ni2), (i0, ni1, i2), (i0, ni1, ni2),
                    (ni0, i1, i2), (ni0, i1, ni2), (ni0, ni1, i2), (ni0, ni1, ni2),
                )):
                    tvi = tv[idx]
                    append(f"{p0} {p1} {p2} {-tvi} {ov} 0")
                    append(f"{p0} {p1} {p2} {tvi} {nov} 0")

    hdr = f"p cnf {var_id[0]} {len(lines)}\n"
    cnf_bytes = (hdr + "\n".join(lines) + "\n").encode("ascii")
    meta: dict[str, object] = {
        "sel": sel, "tt": tt, "val": val, "inp": inp_all,
        "fixed_out": fixed_out, "osel": osel, "is_out": is_out,
        "is_read": is_read, "hi_slots": hi_slots, "rem_outs": rem_outs,
    }
    return var_id[0], len(lines), cnf_bytes, meta


def _verify_sbox4_dag_satisfies_shard_cnf(
    cnf_bytes: bytes,
    meta: dict[str, object],
    gates: tuple[tuple[int, int, int, int], ...],
    outs: tuple[int, ...],
) -> int:
    n_in = 4
    asgn: dict[int, bool] = {}
    sel = meta["sel"]
    tt = meta["tt"]
    val = meta["val"]
    inp = meta["inp"]
    osel = meta["osel"]
    is_out = meta["is_out"]
    is_read = meta["is_read"]
    hi_slots = meta["hi_slots"]
    rem_outs = meta["rem_outs"]
    assert isinstance(sel, list) and isinstance(tt, list) and isinstance(val, list) and isinstance(inp, list)
    assert isinstance(hi_slots, list) and isinstance(rem_outs, list)

    wires: list[list[int]] = [[(x >> b) & 1 for x in range(16)] for b in range(n_in)]
    for k, (a, b, c, imm) in enumerate(gates):
        na = n_in + k
        for s, w_sel in enumerate((a, b, c)):
            for w in range(na):
                asgn[sel[k][s][w]] = (w == w_sel)
        for m in range(8):
            asgn[tt[k][m]] = bool((imm >> m) & 1)
        g_vals = [((imm >> ((wires[a][x] << 2) | (wires[b][x] << 1) | wires[c][x])) & 1) for x in range(16)]
        wires.append(g_vals)
        if val[k] is not None:
            for x in range(16):
                asgn[val[k][x]] = bool(g_vals[x])
        for s, w_sel in enumerate((a, b, c)):
            for x in range(16):
                asgn[inp[k][s][x]] = bool(wires[w_sel][x])

    if osel is not None and is_out is not None and is_read is not None:
        assert isinstance(osel, list) and isinstance(is_out, list) and isinstance(is_read, list)
        slot_to_o = {slot: o for o, slot in enumerate(outs)}
        read_set: set[int] = set()
        for a, b, c, _ in gates:
            for w in (a, b, c):
                if w >= n_in:
                    read_set.add(w - n_in)
        for idx_s, k in enumerate(hi_slots):
            asgn[is_out[idx_s]] = k in slot_to_o
            asgn[is_read[idx_s]] = k in read_set
            for oi, o_orig in enumerate(rem_outs):
                asgn[osel[oi][idx_s]] = (slot_to_o.get(k, -1) == o_orig)

    n_sat = 0
    for row_ln in cnf_bytes.decode("ascii").splitlines()[1:]:
        if not row_ln.strip():
            continue
        lits = [int(t) for t in row_ln.split()[:-1]]
        if not any(asgn[-lit if lit < 0 else lit] == (lit > 0) for lit in lits):
            raise AssertionError(f"CNF_CLAUSE_FALSIFIED: {row_ln}")
        n_sat += 1
    return n_sat


# =============================================================================
# 4. Pure-Python C99/AVX-512 Header Parser & Evaluator
# =============================================================================

_RE_C_FN = re.compile(
    r"static\s+inline\s+void\s+([a-zA-Z0-9_]+)\s*\(([^)]*)\)\s*\{(.*?)\n\}",
    re.S,
)
_RE_C_LOAD = re.compile(r"const\s+(?:uint64_t|__m512i)\s+([a-zA-Z0-9_]+)\s*=\s*\*([a-zA-Z0-9_]+)\s*;")
_RE_C_GATE = re.compile(
    r"const\s+(?:uint64_t|__m512i)\s+([a-zA-Z0-9_]+)\s*=\s*"
    r"(?:ascon_tern64|aes66_tern64|sbox4_tern64|_mm512_ternarylogic_epi32)\s*"
    r"\(\s*([a-zA-Z0-9_]+)\s*,\s*([a-zA-Z0-9_]+)\s*,\s*([a-zA-Z0-9_]+)\s*,\s*0x([0-9a-fA-F]+)u?\s*\)\s*;"
)
_RE_C_STORE = re.compile(r"\*([a-zA-Z0-9_]+)\s*=\s*([a-zA-Z0-9_]+)\s*;")
_RE_C_ALIAS = re.compile(r"([a-zA-Z0-9_]+)\s*\(\s*x0\s*,\s*x1\s*,\s*x2\s*,\s*x3\s*\)\s*;")


def _parse_c_kernels(header_text: str) -> dict[str, dict[str, object]]:
    kernels: dict[str, dict[str, object]] = {}
    for m in _RE_C_FN.finditer(header_text):
        fname = m.group(1)
        params = [p.strip().split("*")[-1].strip() for p in m.group(2).split(",") if p.strip()]
        body = m.group(3)
        loads = _RE_C_LOAD.findall(body)
        gates = [(dst, a, b, c, int(hx, 16)) for dst, a, b, c, hx in _RE_C_GATE.findall(body)]
        stores = _RE_C_STORE.findall(body)
        alias_m = _RE_C_ALIAS.search(body)
        kernels[fname] = {
            "params": params,
            "loads": loads,
            "gates": gates,
            "stores": stores,
            "alias_of": alias_m.group(1) if (alias_m and not gates) else None,
        }
    return kernels


def _eval_parsed_c_kernel(
    kernel: dict[str, object],
    n_in: int,
    exp_gates: int,
    tbl: tuple[int, ...],
    msb_first: bool,
) -> None:
    params = kernel["params"]
    loads = kernel["loads"]
    gates = kernel["gates"]
    stores = kernel["stores"]
    assert isinstance(params, list) and isinstance(loads, list) and isinstance(gates, list) and isinstance(stores, list)
    if len(params) != n_in or len(gates) != exp_gates or len(stores) != n_in:
        raise AssertionError(
            f"C_KERNEL_SHAPE_FAIL: params={len(params)} gates={len(gates)}!={exp_gates} stores={len(stores)}"
        )
    for x in range(1 << n_in):
        p_in: dict[str, int] = {}
        for i, pname in enumerate(params):
            p_in[pname] = ((x >> (n_in - 1 - i)) & 1) if msb_first else ((x >> i) & 1)
        env: dict[str, int] = {}
        for var, pname in loads:
            env[var] = p_in[pname]
        for dst, a, b, c, imm in gates:
            env[dst] = (imm >> ((env[a] << 2) | (env[b] << 1) | env[c])) & 1
        out_map = {pname: env[var] for pname, var in stores}
        got = 0
        if msb_first:
            for pname in params:
                got = (got << 1) | out_map[pname]
        else:
            for i, pname in enumerate(params):
                got |= out_map[pname] << i
        if got != tbl[x]:
            raise AssertionError(f"C_KERNEL_EVAL_MISMATCH: x={x} got={got} exp={tbl[x]}")


# =============================================================================
# 5. Modular Verification Suites (1..10)
# =============================================================================

def verify_ascon_and_keccak(corrupt: str = "") -> None:
    ascon_tbl = _data_ascon_sbox()
    for x in range(32):
        x0, x1, x2, x3, x4 = (x >> 4) & 1, (x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1
        x0 ^= x4
        x4 ^= x3
        x2 ^= x1
        t0_b = (x0 ^ 1) & x1
        t1_b = (x1 ^ 1) & x2
        t2_b = (x2 ^ 1) & x3
        t3_b = (x3 ^ 1) & x4
        t4_b = (x4 ^ 1) & x0
        x0 ^= t1_b
        x1 ^= t2_b
        x2 ^= t3_b
        x3 ^= t4_b
        x4 ^= t0_b
        x1 ^= x0
        x0 ^= x4
        x3 ^= x2
        x2 ^= 1
        if ((x0 << 4) | (x1 << 3) | (x2 << 2) | (x3 << 1) | x4) != ascon_tbl[x]:
            raise AssertionError("ASCON_RAW_FORMULA_FAIL")

    is_bij, du, ess, degs = _sbox_du_and_props(ascon_tbl, 5)
    if not (is_bij and du == 8 and ess == [5, 5, 4, 5, 4] and degs == [2, 2, 2, 2, 2]):
        raise AssertionError("ASCON_PROPS_FAIL")
    n_g0, n_g1, vpt2 = _compute_ascon_2vpt_counts(ascon_tbl)
    if corrupt == "vpt2":
        vpt2[0] = 1
    if n_g0 != 1145 or n_g1 != 1140 or vpt2 != [0, 1, 10, 1, 8]:
        raise AssertionError(f"ASCON_2VPT_FAIL: {n_g0} {n_g1} {vpt2}")

    gates9 = list(_data_ascon_9gate_witness())
    if corrupt == "ascon_gate":
        a0, b0, c0, i0 = gates9[4]
        gates9[4] = (a0, b0, c0, i0 ^ 1)
    if len(gates9) != 9:
        raise AssertionError("ASCON_9GATE_LEN_FAIL")
    depths = [0] * 5
    for k, (a, b, c, imm) in enumerate(gates9):
        if not (0 <= a < b < c < 5 + k):
            raise AssertionError("ASCON_9GATE_ORDER_FAIL")
        if k < 4 and (imm & 1) != 0:
            raise AssertionError("ASCON_9GATE_PARITY_FAIL")
        if k >= 4 and c >= 9:
            raise AssertionError("ASCON_9GATE_UNCHAINED_FAIL")
        depths.append(1 + max(depths[a], depths[b], depths[c]))
    if depths[5:] != [1, 1, 2, 1, 3, 3, 2, 2, 3]:
        raise AssertionError("ASCON_9GATE_DEPTHS_FAIL")
    wd, fd, _ = _eval_vpt_dag(5, tuple(gates9), (4, 5, 6, 7, 8), ascon_tbl)
    if wd != 3 or fd != 3:
        raise AssertionError("ASCON_9GATE_DEPTH_FAIL")
    ascon_red_lo, ascon_red_hi = _pct_delta_bounds(9, 17)
    if (ascon_red_lo, ascon_red_hi) != ("-47.06", "-47.05"):
        raise AssertionError(f"ASCON_PCT_FAIL: {(ascon_red_lo, ascon_red_hi)}")

    chi_tbl, chi_outs, chi_gates = _data_keccak_chi5()
    if corrupt == "keccak_gate":
        chi_gates = ((4, 3, 2, 0xD3),) + chi_gates[1:]
    c_bij, c_du, c_ess, c_degs = _sbox_du_and_props(chi_tbl, 5)
    if not (c_bij and c_du == 8 and c_ess == [3, 3, 3, 3, 3] and c_degs == [2, 2, 2, 2, 2]):
        raise AssertionError("KECCAK_PROPS_FAIL")
    cwd, cfd, _ = _eval_vpt_dag(5, chi_gates, chi_outs, chi_tbl)
    if cwd != 1 or cfd != 1:
        raise AssertionError("KECCAK_DEPTH_FAIL")


def verify_canonicalizers(corrupt: str = "") -> None:
    ascon_tbl = _data_ascon_sbox()
    gates9 = _data_ascon_9gate_witness()

    # n = 5 Ascon: all 4 canonical partition modes
    g9_reord = list(gates9[:4]) + list(reversed(gates9[4:]))
    g9_adv = [(0, 0, 0, 0x00)]
    for idx_g, (a, b, c, imm) in enumerate(g9_reord):
        na = a + 1 if a >= 5 else a
        nb = b + 1 if b >= 5 else b
        nc = c + 1 if c >= 5 else c
        nimm = imm ^ 0xFF if idx_g == 0 else imm
        if idx_g > 0:
            for si, w_chk in enumerate((na, nb, nc)):
                if w_chk == 6:
                    nimm = _flip_slot_imm(nimm, si)
        g9_adv.append((na, nb, nc, nimm))
    m_a, k1_a, p_a, cg_a, co_a = _canonicalize_ascon_dag(g9_adv, [9, 8, 7, 6, 5])
    if not (m_a == "unchained" and len(cg_a) == 10 and _eval_ascon_dag(cg_a, co_a) == list(ascon_tbl)):
        raise AssertionError("CANON_N5_UNCH_FAIL")
    if not _verify_canon_satisfies_cnf(10, m_a, k1_a, p_a, cg_a, co_a, corrupt_cnf=(corrupt == "n5_cnf")):
        raise AssertionError("CANON_N5_UNCH_SAT_FAIL")

    g_k1 = list(gates9) + [(0, 9, 13, 0x66), (0, 9, 14, 0x66)]
    m_b, k1_b, p_b, cg_b, co_b = _canonicalize_ascon_dag(g_k1, [4, 5, 6, 7, 10])
    if not (m_b == "k1_general" and k1_b == 5 and p_b == (0,) and _eval_ascon_dag(cg_b, co_b) == list(ascon_tbl)):
        raise AssertionError("CANON_N5_K1_FAIL")
    if not _verify_canon_satisfies_cnf(11, m_b, k1_b, p_b, cg_b, co_b):
        raise AssertionError("CANON_N5_K1_SAT_FAIL")

    g_k3e1 = list(gates9[:4]) + [gates9[8], gates9[4], gates9[5], gates9[6], gates9[7], (0, 9, 10, 0xCC)]
    m_c, k1_c, p_c, cg_c, co_c = _canonicalize_ascon_dag(g_k3e1, [5, 6, 7, 8, 9])
    if not (m_c == "k3_exact1" and p_c == (0,) and _eval_ascon_dag(cg_c, co_c) == list(ascon_tbl)):
        raise AssertionError("CANON_N5_K3E1_FAIL")
    if not _verify_canon_satisfies_cnf(10, m_c, k1_c, p_c, cg_c, co_c):
        raise AssertionError("CANON_N5_K3E1_SAT_FAIL")

    g_k3g2 = list(gates9[:4]) + [gates9[8], gates9[4], gates9[5], gates9[6], gates9[7], (9, 10, 11, 0xF0)]
    m_d, k1_d, p_d, cg_d, co_d = _canonicalize_ascon_dag(g_k3g2, [5, 6, 7, 8, 9])
    if not (m_d == "k3_ge2" and p_d == (0, 1) and _eval_ascon_dag(cg_d, co_d) == list(ascon_tbl)):
        raise AssertionError("CANON_N5_K3G2_FAIL")
    if not _verify_canon_satisfies_cnf(10, m_d, k1_d, p_d, cg_d, co_d):
        raise AssertionError("CANON_N5_K3G2_SAT_FAIL")

    # n = 4 25-shard constructive canonicalizer
    by_name = {str(r["name"]): r for r in _data_sbox28_atlas()}
    shards_25 = _sbox4_shards()
    shard_set = {(sm, sk, sp) for _, sm, sk, sp in shards_25}
    gift_g = by_name["GIFT"]["gates"]
    gift_o = by_name["GIFT"]["outs"]
    assert isinstance(gift_g, tuple) and isinstance(gift_o, tuple)
    adv_g = ((0, 0, 1, 60),) + tuple(
        (
            c + (1 if c >= 4 else 0),
            b + (1 if b >= 4 else 0),
            a + (1 if a >= 4 else 0),
            sum((((imm >> (((m & 1) << 2) | (m & 2) | ((m >> 2) & 1))) & 1) << m) for m in range(8)),
        )
        for a, b, c, imm in gift_g
    )
    adv_o = tuple(x + 1 for x in gift_o)
    for c_nm, c_tbl, c_g, c_o in (
        ("QARMA_s2", by_name["QARMA_s2"]["tbl"], by_name["QARMA_s2"]["gates"], by_name["QARMA_s2"]["outs"]),
        ("SERPENT_S4", by_name["SERPENT_S4"]["tbl"], by_name["SERPENT_S4"]["gates"], by_name["SERPENT_S4"]["outs"]),
        ("GF16_poly_inv", by_name["GF16_poly_inv"]["tbl"], by_name["GF16_poly_inv"]["gates"], by_name["GF16_poly_inv"]["outs"]),
        ("ADV_PADDED_GIFT7", by_name["GIFT"]["tbl"], adv_g, adv_o),
    ):
        assert isinstance(c_tbl, tuple) and isinstance(c_g, tuple) and isinstance(c_o, tuple)
        cmode, ck1, cpr, cg, co = _canonicalize_sbox4_dag(c_g, c_o)
        if corrupt == "n4_drop_shard" and c_nm == "QARMA_s2":
            cmode = "bad_mode"
        if corrupt == "n4_flip_gate" and c_nm == "ADV_PADDED_GIFT7":
            cg = ((cg[0][0], cg[0][1], cg[0][2], cg[0][3] ^ 1),) + cg[1:]
        _eval_vpt_dag(4, cg, co, c_tbl)
        if len(cg) != 7 or (cmode, ck1, cpr) not in shard_set:
            raise AssertionError(f"CANON_N4_GAP: {c_nm}")
        _, c_nc, c_cnf, c_meta = _build_sbox4_shard_cnf(c_tbl, 7, cmode, ck1, cpr, corrupt=(corrupt == "n4_cnf" and c_nm == "QARMA_s2"))
        c_sat = _verify_sbox4_dag_satisfies_shard_cnf(c_cnf, c_meta, cg, co)
        if c_sat != c_nc:
            raise AssertionError(f"CANON_N4_SAT_FAIL: {c_nm}")


def verify_ascon_r8_36_cnfs(corrupt: str = "") -> bytes:
    man36 = _data_ascon_r8_36()
    if len(man36) != 36:
        raise AssertionError("ASCON36_LEN_FAIL")
    seen_specs: set[tuple[str, int | None, tuple[int, ...]]] = set()
    k1_o0_raw = b""
    for idx, (name, mode, k1_v, pins, nv_e, nc_e, cb_e, csha_e, *_rest) in enumerate(man36):
        seen_specs.add((mode, k1_v, pins))
        nv_g, nc_g, raw_g = _build_ascon_shard_cnf(8, mode, k1_v, pins, corrupt=(corrupt == "shard0" and idx == 0))
        if nv_g != nv_e or nc_g != nc_e or len(raw_g) != cb_e:
            raise AssertionError(f"ASCON36_DIM_FAIL: {name}")
        if hashlib.sha256(raw_g).hexdigest() != csha_e:
            raise AssertionError(f"ASCON36_SHA_FAIL: {name}")
        if name == "ascon_r8_k1_o0":
            k1_o0_raw = raw_g
    exp_specs36: set[tuple[str, int | None, tuple[int, ...]]] = {("unchained", None, ())}
    for k1_s in (1, 2):
        for o1_s in range(5):
            exp_specs36.add(("k1_general", k1_s, (o1_s,)))
    for o1_s in range(5):
        exp_specs36.add(("k3_exact1", None, (o1_s,)))
    for o1_s in range(5):
        for o2_s in range(5):
            if o1_s != o2_s:
                exp_specs36.add(("k3_ge2", None, (o1_s, o2_s)))
    if seen_specs != exp_specs36:
        raise AssertionError("ASCON36_COVERAGE_FAIL")
    tot_rup = sum(r[8] for r in man36) + (1 if corrupt == "rup_sum" else 0)
    if (
        sum(r[4] for r in man36) != 44582
        or sum(r[5] for r in man36) != 509259
        or sum(r[6] for r in man36) != 8184546
        or tot_rup != 22488128
        or sum(r[9] for r in man36) != 21988694
        or sum(r[10] for r in man36) != 6559808984
    ):
        raise AssertionError("ASCON36_TOTALS_FAIL")
    man36_sha = hashlib.sha256("\n".join(f"{r[0]}:{r[7]}:{r[12]}" for r in man36).encode("ascii")).hexdigest()
    if man36_sha != "fb6c9dd8a2deb921b339594353de66a5a64408a4afc033183dc97db160d91e3b":
        raise AssertionError("ASCON36_MANIFEST_FAIL")
    return k1_o0_raw


def verify_sbox4_atlas28(corrupt: str = "") -> dict[str, bytes]:
    atlas = list(_data_sbox28_atlas())
    if corrupt == "drop_box":
        atlas = atlas[:-1]
    elif corrupt == "dup_tbl":
        row0 = dict(atlas[0])
        row0["tbl"] = atlas[1]["tbl"]
        atlas[0] = row0
    elif corrupt == "wrong_hist":
        row0 = dict(atlas[0])
        row0["r"] = 5
        atlas[0] = row0

    if len(atlas) != 28:
        raise AssertionError(f"ATLAS28_COUNT_FAIL: {len(atlas)}")
    if len({r["tbl"] for r in atlas}) != 28:
        raise AssertionError("ATLAS28_DISTINCT_FAIL")

    by_name: dict[str, dict[str, object]] = {}
    hist: dict[int, int] = {}
    unsh_vars = unsh_cls = unsh_rup = unsh_dels = unsh_bytes = unsh_cnt = 0
    gift_r5_raw = b""

    for row in atlas:
        nm = str(row["name"])
        tbl = row["tbl"]
        r_v = int(row["r"])
        gates = row["gates"]
        outs = row["outs"]
        assert isinstance(tbl, tuple) and isinstance(gates, tuple) and isinstance(outs, tuple)
        if corrupt == "serpent0_fdepth" and nm == "SERPENT0":
            row = dict(row)
            row["fdepth"] = 4
        if corrupt == "klein_gate" and nm == "KLEIN":
            gates = ((gates[0][0], gates[0][1], gates[0][2], gates[0][3] ^ 1),) + gates[1:]
        bij, du_v, ess_v, degs_v = _sbox_du_and_props(tbl, 4)
        inv_v = all(tbl[tbl[x]] == x for x in range(16))
        if not (bij and du_v == row["du"] and inv_v == row["inv"] and tuple(ess_v) == row["ess"] and tuple(degs_v) == row["degs"]):
            raise AssertionError(f"ATLAS28_PROPS_FAIL: {nm}")
        if len(gates) != r_v:
            raise AssertionError(f"ATLAS28_LEN_FAIL: {nm}")
        wd, fd, _ = _eval_vpt_dag(4, gates, outs, tbl)
        if wd != row["depth"] or fd != row["fdepth"]:
            raise AssertionError(f"ATLAS28_DEPTH_FAIL: {nm} wd={wd} fd={fd}")
        hist[r_v] = hist.get(r_v, 0) + 1
        by_name[nm] = row

        if row["lb_kind"] == "UNSHARDED":
            unsh_cnt += 1
            nv_g, nc_g, raw_g = _build_sbox4_vpt_cnf(
                tbl, int(row["r_lb"]), corrupt=(corrupt == "gift_cnf" and nm == "GIFT")
            )
            if nv_g != row["vars"] or nc_g != row["clauses"] or hashlib.sha256(raw_g).hexdigest()[:16] != row["cnf_sha16"]:
                raise AssertionError(f"ATLAS28_UNSH_CNF_FAIL: {nm}")
            unsh_vars += nv_g
            unsh_cls += nc_g
            unsh_rup += int(row["rup"])
            unsh_dels += int(row["dels"])
            unsh_bytes += int(row["lrat_bytes"])
            if nm == "GIFT":
                gift_r5_raw = raw_g

    if hist != {4: 3, 5: 1, 6: 5, 7: 16, 8: 3}:
        raise AssertionError(f"ATLAS28_HIST_FAIL: {hist}")
    if (
        unsh_cnt != 22 or unsh_vars != 12013 or unsh_cls != 111376
        or unsh_rup != 1934609 or unsh_dels != 1838265 or unsh_bytes != 415607942
    ):
        raise AssertionError(f"ATLAS28_UNSH22_TOTALS_FAIL: {unsh_cnt} {unsh_vars} {unsh_cls} {unsh_rup}")

    # First-principles derivations: SKINNY-4, GF16_NB_inv, GF16_poly_inv, and MANTIS/LED aliases
    skinny_tbl = by_name["SKINNY4"]["tbl"]
    assert isinstance(skinny_tbl, tuple)
    for x in range(16):
        b = [(x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1]
        for rnd in range(4):
            b[3] ^= 1 ^ (b[0] | b[1])
            if rnd < 3:
                b = [b[1], b[2], b[3], b[0]]
        if ((b[0] << 3) | (b[1] << 2) | (b[2] << 1) | b[3]) != skinny_tbl[x]:
            raise AssertionError("SKINNY4_RAW_FAIL")
    if by_name["GF16_NB_inv"]["tbl"] != _gf16_nb_inv_table():
        raise AssertionError("GF16_NB_RAW_FAIL")
    if by_name["GF16_poly_inv"]["tbl"] != tuple(_gf_inv(x, 0x13, 4) for x in range(16)):
        raise AssertionError("GF16_POLY_RAW_FAIL")
    mantis_tbl = (0xC, 0xA, 0xD, 0x3, 0xE, 0xB, 0xF, 0x7, 0x8, 0x9, 0x1, 0x5, 0x0, 0x2, 0x4, 0x6)
    led_tbl = (0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD, 0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2)
    if corrupt == "alias_led":
        led_tbl = (0xD,) + led_tbl[1:]
    if by_name["Midori0"]["tbl"] != mantis_tbl or by_name["PRESENT"]["tbl"] != led_tbl:
        raise AssertionError("ATLAS28_ALIAS_FAIL")

    # Verify v1 5-core manifest exact 64-hex SHA-256
    man5 = _data_cipher5_lrat()
    for name, cname, r_lb, nv_e, nc_e, cb_e, csha_e, *_rest in man5:
        tbl5 = by_name[cname]["tbl"]
        assert isinstance(tbl5, tuple)
        nv_g, nc_g, raw_g = _build_sbox4_vpt_cnf(tbl5, r_lb)
        if nv_g != nv_e or nc_g != nc_e or len(raw_g) != cb_e or hashlib.sha256(raw_g).hexdigest() != csha_e:
            raise AssertionError(f"CORE5_CNF_FAIL: {name}")
    man5_sha = hashlib.sha256("\n".join(f"{r[0]}:{r[6]}:{r[11]}" for r in man5).encode("ascii")).hexdigest()
    if man5_sha != "b3f0d01e420186eba1aba10c1b2bc7831d41428e10f5991a0cb527d92f1aa763":
        raise AssertionError("CORE5_MANIFEST_FAIL")

    # Verify 25-shard r = 7 closure (QARMA_s2 18 UNSAT + 1 SAT k2_o1, KLEIN/SERPENT_S3/SERPENT_S7 3x25 UNSAT)
    q_clos = _data_qarma_s2_r7_closure()
    q_tbl = by_name["QARMA_s2"]["tbl"]
    q_gates = by_name["QARMA_s2"]["gates"]
    q_outs = by_name["QARMA_s2"]["outs"]
    assert isinstance(q_tbl, tuple) and isinstance(q_gates, tuple) and isinstance(q_outs, tuple)
    if _dag_sha16_semi(q_gates, q_outs) != q_clos["dag_sha16"]:
        raise AssertionError("QARMA_S2_DAG_SHA_FAIL")
    qv, qc, qcnf, qmeta = _build_sbox4_shard_cnf(q_tbl, 7, "k1_general", 2, (1,), corrupt=(corrupt == "qarma_sat_cnf"))
    if qv != q_clos["sat_vars"] or qc != q_clos["sat_clauses"] or hashlib.sha256(qcnf).hexdigest()[:16] != q_clos["sat_cnf_sha16"]:
        raise AssertionError("QARMA_S2_SAT_CNF_FAIL")
    if _verify_sbox4_dag_satisfies_shard_cnf(qcnf, qmeta, q_gates, q_outs) != 6136:
        raise AssertionError("QARMA_S2_SAT_CLAUSES_FAIL")

    shards_25 = _sbox4_shards()
    if len(shards_25) != 25:
        raise AssertionError("SHARD25_LEN_FAIL")
    # Check QARMA_s2 first 18 UNSAT shards exact var/clause totals
    q18_v = q18_c = 0
    for _, sm, sk, sp in shards_25[:18]:
        sv, sc, _, _ = _build_sbox4_shard_cnf(q_tbl, 7, sm, sk, sp)
        q18_v += sv
        q18_c += sc
    if q18_v != q_clos["unsat_vars"] or q18_c != q_clos["unsat_clauses"]:
        raise AssertionError(f"QARMA18_DIMS_FAIL: {q18_v} {q18_c}")

    # Check KLEIN/SERPENT_S3/SERPENT_S7 25-shard dims + collect embedded CNF bytes for KLEIN k1_o1 and SERPENT_S7 k1_o3
    saved_cnfs: dict[str, bytes] = {"GIFT_r5": gift_r5_raw}
    vpt8_rup = 0
    sh93_rup = int(q_clos["rup"])
    sh93_dels = int(q_clos["dels"])
    sh93_bytes = int(q_clos["lrat_bytes"])
    sh93_vars = q18_v
    sh93_cls = q18_c
    for nm in ("KLEIN", "SERPENT_S3", "SERPENT_S7"):
        r8 = by_name[nm]
        t8 = r8["tbl"]
        g8 = r8["gates"]
        o8 = r8["outs"]
        assert isinstance(t8, tuple) and isinstance(g8, tuple) and isinstance(o8, tuple)
        if _dag_sha16_semi(g8, o8) != r8["sha16"]:
            raise AssertionError(f"VPT8_DAG_SHA_FAIL: {nm}")
        sv_sum = sc_sum = 0
        for s_tag, sm, sk, sp in shards_25:
            sv, sc, scnf, _ = _build_sbox4_shard_cnf(t8, 7, sm, sk, sp)
            sv_sum += sv
            sc_sum += sc
            if nm == "KLEIN" and s_tag == "k1_o1":
                saved_cnfs["KLEIN_k1_o1"] = scnf
            if nm == "SERPENT_S7" and s_tag == "k1_o3":
                saved_cnfs["SERPENT_S7_k1_o3"] = scnf
        if sv_sum != 15719 or sc_sum != 144857:
            raise AssertionError(f"SHARD25_DIMS_FAIL: {nm} {sv_sum} {sc_sum}")
        vpt8_rup += int(r8["rup"])
        sh93_rup += int(r8["rup"])
        sh93_dels += int(r8["dels"])
        sh93_bytes += int(r8["lrat_bytes"])
        sh93_vars += sv_sum
        sh93_cls += sc_sum

    if (
        vpt8_rup != 17074762 or sh93_vars != 58271 or sh93_cls != 536312
        or sh93_rup != 22971145 or sh93_dels != 22023326 or sh93_bytes != 5046635818
    ):
        raise AssertionError("SHARD93_TOTALS_FAIL")
    return saved_cnfs


def verify_aes66_inv16_rigidity(corrupt: str = "") -> None:
    aes = _data_aes66()
    fips_tbl = _fips197_sbox_table()
    gates = list(aes["gates"])  # type: ignore[arg-type]
    outs = list(aes["outs"])  # type: ignore[arg-type]
    if corrupt == "aes_gate":
        a0, b0, c0, i0 = gates[61]
        gates[61] = (a0, b0, c0, i0 ^ 1)
    elif corrupt == "aes_out":
        outs[0] = 68
    elif corrupt == "aes_sha":
        aes = dict(aes)
        aes["sha16"] = "fd3591c3b831fd2b"

    wd, fd, ar_le2 = _eval_vpt_dag(8, tuple(gates), tuple(outs), fips_tbl, msb_first=False, outs_are_gate_idx=False)
    sha16 = _dag_sha16(tuple(gates), tuple(outs))
    if not (len(gates) == 66 and wd == 20 and fd == 20 and ar_le2 == 11 and sha16 == aes["sha16"]):
        raise AssertionError(f"AES66_FAIL: n={len(gates)} wd={wd} fd={fd} ar2={ar_le2} sha={sha16}")
    if int(aes["top"]) + int(aes["mul"]) + int(aes["inv"]) + int(aes["bot"]) != 66:  # type: ignore[arg-type]
        raise AssertionError("AES66_STAGE_SUM_FAIL")

    if _pct_delta_bounds(66, 113) != ("-41.60", "-41.59"):
        raise AssertionError("AES66_PCT_113_FAIL")
    if _pct_delta_bounds(66, 77) != ("-14.29", "-14.28"):
        raise AssertionError("AES66_PCT_77_FAIL")
    if _pct_ratio_bounds(11, 66) != ("16.66", "16.67"):
        raise AssertionError("AES66_AR2_PCT_FAIL")
    if Fraction(66, 512) / Fraction(1, 64) != Fraction(33, 4):
        raise AssertionError("AES66_GFNI_RATIO_FAIL")
    ipb_lo, ipb_hi = _frac_bounds(Fraction(66, 512), 135)
    gfn_lo, gfn_hi = _frac_bounds(Fraction(1, 64), 135)
    if (_fmt_dn(ipb_lo, 4), _fmt_up(ipb_hi, 4)) != ("0.1289", "0.1290"):
        raise AssertionError("AES66_IPB_FAIL")
    if (_fmt_dn(gfn_lo, 4), _fmt_up(gfn_hi, 4)) != ("0.0156", "0.0157"):
        raise AssertionError("GFNI_IPB_FAIL")

    # Central inv16_kout sub-DAG extraction & CNF regeneration
    nb_inv = _gf16_nb_inv_table()
    b_nb = [[(nb_inv[x] >> i) & 1 for x in range(16)] for i in range(4)]
    out9_tts = [
        b_nb[0], b_nb[1], b_nb[2], b_nb[3],
        [b_nb[0][x] ^ b_nb[1][x] for x in range(16)],
        [b_nb[2][x] ^ b_nb[3][x] for x in range(16)],
        [b_nb[0][x] ^ b_nb[2][x] for x in range(16)],
        [b_nb[1][x] ^ b_nb[3][x] for x in range(16)],
        [b_nb[0][x] ^ b_nb[1][x] ^ b_nb[2][x] ^ b_nb[3][x] for x in range(16)],
    ]
    out9_func_order = [
        b_nb[0], b_nb[1], b_nb[2], b_nb[3],
        [b_nb[0][x] ^ b_nb[2][x] for x in range(16)],
        [b_nb[1][x] ^ b_nb[3][x] for x in range(16)],
        [b_nb[0][x] ^ b_nb[1][x] for x in range(16)],
        [b_nb[2][x] ^ b_nb[3][x] for x in range(16)],
        [b_nb[0][x] ^ b_nb[1][x] ^ b_nb[2][x] ^ b_nb[3][x] for x in range(16)],
    ]
    inv_sub = tuple((a - 33, b - 33, c - 33, imm) for a, b, c, imm in gates[29:41])
    if corrupt == "inv_subdag":
        inv_sub = ((inv_sub[0][0], inv_sub[0][1], inv_sub[0][2], inv_sub[0][3] ^ 1),) + inv_sub[1:]
    inv_ws: list[list[int]] = [[(x >> bit) & 1 for x in range(16)] for bit in range(4)]
    for a, b, c, imm in inv_sub:
        inv_ws.append([(imm >> ((inv_ws[a][x] << 2) | (inv_ws[b][x] << 1) | inv_ws[c][x])) & 1 for x in range(16)])
    found_9 = [next((wi for wi in range(4, 16) if inv_ws[wi] == row), -1) for row in out9_tts]
    if -1 in found_9 or len(set(found_9)) != 9:
        raise AssertionError(f"INV16_SUBDAG_FAIL: {found_9}")
    for k_pref, max_w in ((4, 10), (5, 11), (6, 12), (7, 13), (9, 15)):
        if max(found_9[:k_pref]) > max_w:
            raise AssertionError(f"INV16_PREFIX_BOUND_FAIL: {k_pref}")

    b_nb_msb = [[(nb_inv[x] >> (3 - i)) & 1 for x in range(16)] for i in range(4)]
    inv56_rup = 0
    for st in _data_inv16_staircase():
        st_nm = str(st["name"])
        st_mode = str(st["mode"])
        k_out = int(st["k"])
        r_lb = int(st["r_lb"])
        bad = (corrupt == "inv16_cnf" and st_nm == "inv16_5out")
        if st_mode == "msb":
            vn, cn, cb = _build_sym4_vpt_cnf(b_nb_msb, r_lb, corrupt=bad)
        elif st_mode == "func9":
            vn, cn, cb = _build_func_vpt_cnf(4, out9_func_order, r_lb, corrupt=bad)
        else:
            vn, cn, cb = _build_sym4_vpt_cnf(out9_tts[:k_out], r_lb, corrupt=bad)
        if vn != st["vars"] or cn != st["clauses"] or hashlib.sha256(cb).hexdigest()[:16] != st["cnf_sha16"]:
            raise AssertionError(f"INV16_CNF_FAIL: {st_nm}")
        if st_nm in ("inv16_5out", "inv16_6out"):
            inv56_rup += int(st["rup"])
    if inv56_rup != 1484910:
        raise AssertionError("INV16_56_RUP_FAIL")

    # Live ZZ26a/ZZ26b algebraic rigidity verification
    def _aes_lin(x: int) -> int:
        out = 0
        for r in range(8):
            bit = 0
            for s in (0, 4, 5, 6, 7):
                bit ^= (x >> ((r + s) & 7)) & 1
            out |= bit << r
        return out

    mat = [[_gf_pow(1 << i, 1 << k, 0x11B, 8) for k in range(8)] + [_aes_lin(1 << i)] for i in range(8)]
    for col in range(8):
        piv = next(r for r in range(col, 8) if mat[r][col] != 0)
        mat[col], mat[piv] = mat[piv], mat[col]
        invp = _gf_inv(mat[col][col], 0x11B, 8)
        mat[col] = [_gf_mul(v, invp, 0x11B, 8) for v in mat[col]]
        for r in range(8):
            if r != col and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][j] ^ _gf_mul(fac, mat[col][j], 0x11B, 8) for j in range(9)]
    lam = tuple(mat[i][8] for i in range(8))
    if corrupt == "zz_lambda":
        lam = (0x06,) + lam[1:]
    if lam != (0x05, 0x09, 0xF9, 0x25, 0xF4, 0x01, 0xB5, 0x8F):
        raise AssertionError("ZZ26_LAMBDA_FAIL")

    l1_sq = _gf_mul(lam[1], lam[1], 0x11B, 8)
    l0_cb = _gf_mul(_gf_mul(lam[0], lam[0], 0x11B, 8), lam[0], 0x11B, 8)
    g01 = _gf_mul(l1_sq, _gf_inv(l0_cb, 0x11B, 8), 0x11B, 8)
    if corrupt == "zz_gamma01":
        g01 ^= 1
    p15, p51, p85 = _gf_pow(g01, 15, 0x11B, 8), _gf_pow(g01, 51, 0x11B, 8), _gf_pow(g01, 85, 0x11B, 8)
    if g01 != 0xE7 or (p15, p51, p85) != (0x35, 0x50, 0xBC) or 1 in (p15, p51, p85):
        raise AssertionError("ZZ26_GAMMA01_FAIL")

    inv8 = [_gf_inv(x, 0x11B, 8) for x in range(256)]
    aj8 = [_aes_lin(inv8[x]) for x in range(256)]
    frob8 = [[_gf_pow(x, 1 << r, 0x11B, 8) for x in range(256)] for r in range(8)]
    stab_j8 = stab_aj8 = stab_saes = 0
    for r in range(8):
        fr = frob8[r]
        for a in range(1, 256):
            if all(_gf_mul(a, fr[inv8[x]], 0x11B, 8) == inv8[_gf_mul(a, fr[x], 0x11B, 8)] for x in (1, 2, 3)):
                if all(_gf_mul(a, fr[inv8[x]], 0x11B, 8) == inv8[_gf_mul(a, fr[x], 0x11B, 8)] for x in range(256)):
                    stab_j8 += 1
            if all(_gf_mul(a, fr[aj8[x]], 0x11B, 8) == aj8[_gf_mul(a, fr[x], 0x11B, 8)] for x in (1, 2, 3)):
                if all(_gf_mul(a, fr[aj8[x]], 0x11B, 8) == aj8[_gf_mul(a, fr[x], 0x11B, 8)] for x in range(256)):
                    stab_aj8 += 1
            if all(_gf_mul(a, fr[fips_tbl[x]], 0x11B, 8) == fips_tbl[_gf_mul(a, fr[x], 0x11B, 8)] for x in (0, 1, 2)):
                if all(_gf_mul(a, fr[fips_tbl[x]], 0x11B, 8) == fips_tbl[_gf_mul(a, fr[x], 0x11B, 8)] for x in range(256)):
                    stab_saes += 1
    if corrupt == "zz_stab_j8":
        stab_j8 = 7
    elif corrupt == "zz_stab_saes":
        stab_saes = 2
    if (stab_j8, stab_aj8, stab_saes) != (8, 1, 1):
        raise AssertionError("ZZ26_STAB_FAIL")

    def _count_nonrigid(n: int, poly: int) -> tuple[int, int]:
        q = 1 << n
        inv_n = [_gf_inv(x, poly, n) for x in range(q)]
        mul_n = [[_gf_mul(u, v, poly, n) for v in range(q)] for u in range(q)]
        frob_n = [[_gf_pow(x, 1 << rr, poly, n) for x in range(q)] for rr in range(n)]

        def _is_inv(cs: list[int]) -> bool:
            pivs: list[int] = []
            for b in range(n):
                x = 1 << b
                y = 0
                for i in range(n):
                    if cs[i]:
                        y ^= mul_n[cs[i]][frob_n[i][x]]
                for p in pivs:
                    if (y ^ p) < y:
                        y ^= p
                if y == 0:
                    return False
                pivs.append(y)
            return True

        nr_set: set[tuple[int, ...]] = set()
        for rr in range(n):
            for aa in range(1, q):
                if rr == 0 and aa == 1:
                    continue
                ia = inv_n[aa]
                opts: list[list[int]] = []
                for i in range(n):
                    rf = frob_n[i][ia]
                    vc = [0] + [cc for cc in range(1, q) if mul_n[aa][frob_n[rr][cc]] == mul_n[cc][rf]]
                    opts.append(vc)

                def _rec(idx_i: int, cur: list[int]) -> None:
                    if idx_i == n:
                        tcs = tuple(cur)
                        if tcs not in nr_set and _is_inv(cur):
                            nr_set.add(tcs)
                        return
                    for vv in opts[idx_i]:
                        _rec(idx_i + 1, cur + [vv])

                _rec(0, [])
        gl_ord = 1
        for i in range(n):
            gl_ord *= (q - (1 << i))
        return len(nr_set), gl_ord

    nr3, gl3 = _count_nonrigid(3, 0x0B)
    nr4, gl4 = _count_nonrigid(4, 0x13)
    nr5, gl5 = _count_nonrigid(5, 0x25)
    if corrupt == "zz_p4":
        nr4 = 601
    if (
        (nr3, gl3) != (21, 168) or Fraction(nr3, gl3) != Fraction(1, 8)
        or (nr4, gl4) != (600, 20160) or Fraction(nr4, gl4) != Fraction(5, 168)
        or (nr5, gl5) != (465, 9999360) or Fraction(nr5, gl5) != Fraction(1, 21504)
    ):
        raise AssertionError("ZZ26_PN_FAIL")


def verify_apn5_brackets(corrupt: str = "") -> None:
    if not (
        all(e.bit_count() == 2 for e in (9, 20, 24, 3, 10))
        and (9 * 20) % 31 == 25
        and (9 * 24) % 31 == 30
        and (3 * 10) % 31 == 30
    ):
        raise AssertionError("APN5_CONGRUENCE_FAIL")
    gf32_raw = tuple(_gf_inv(x, 0x25, 5) for x in range(32))
    tot_rup = tot_dels = tot_bytes = 0
    for row in _data_apn5_dags():
        nm = str(row["name"])
        tbl = row["tbl"]
        gates = row["gates"]
        outs = row["outs"]
        assert isinstance(tbl, tuple) and isinstance(gates, tuple) and isinstance(outs, tuple)
        if nm == "GF32_inv" and tbl != gf32_raw:
            raise AssertionError("GF32_INV_RAW_FAIL")
        if corrupt == nm:
            gates = ((gates[0][0], gates[0][1], gates[0][2], gates[0][3] ^ 1),) + gates[1:]
        bij, du_v, _, degs_v = _sbox_du_and_props(tbl, 5)
        if not (bij and du_v == 2 and max(degs_v) == row["deg"]):
            raise AssertionError(f"APN5_PROPS_FAIL: {nm}")
        wd, _, _ = _eval_vpt_dag(5, gates, outs, tbl)
        if len(gates) != row["r"] or wd != row["depth"] or _dag_sha16_semi(gates, outs) != row["sha16"]:
            raise AssertionError(f"APN5_DAG_FAIL: {nm}")
        out_tts = [[(tbl[x] >> (4 - o)) & 1 for x in range(32)] for o in range(5)]
        vn, cn, cb = _build_func_vpt_cnf(5, out_tts, int(row["r_lb"]), corrupt=(corrupt == "apn_cnf" and nm == "FIDES-5"))
        if vn != row["vars"] or cn != row["clauses"] or hashlib.sha256(cb).hexdigest()[:16] != row["cnf_sha16"]:
            raise AssertionError(f"APN5_CNF_FAIL: {nm}")
        tot_rup += int(row["rup"])
        tot_dels += int(row["dels"])
        tot_bytes += int(row["lrat_bytes"])
    if tot_rup != 423734 or tot_dels != 402518 or tot_bytes != 89382893:
        raise AssertionError("APN5_LRAT_TOTALS_FAIL")


def verify_embedded_lrat_replays(ascon_k1_o0_cnf: bytes, s4_cnfs: dict[str, bytes], corrupt: str = "") -> None:
    def _maybe_tamper(lrat_txt: str, tag: str) -> str:
        if corrupt == f"bad_hint_{tag}":
            return lrat_txt.replace(" 0 ", " 0 999999 ", 1)
        if corrupt == f"trunc_{tag}":
            return "\n".join(lrat_txt.splitlines()[:-1]) + "\n"
        if corrupt == f"rat_{tag}":
            lns = lrat_txt.splitlines()
            for i, ln in enumerate(lns):
                tks = ln.split()
                if len(tks) >= 4 and tks[1] != "d":
                    z1 = tks.index("0", 1)
                    if z1 + 1 < len(tks) - 1:
                        tks[z1 + 1] = "-" + tks[z1 + 1]
                        lns[i] = " ".join(tks)
                        break
            return "\n".join(lns) + "\n"
        if corrupt == f"bad_del_{tag}":
            return "1 d 999999 0\n" + lrat_txt
        return lrat_txt

    # 1. ascon_r8_k1_o0
    a_row = _data_compact_ascon_r8_k1_o0()
    a_lrat = zlib.decompress(base64.b64decode(a_row[11]))
    if len(a_lrat) != 196223 or hashlib.sha256(a_lrat).hexdigest() != a_row[8]:
        raise AssertionError("EMBED_ASCON_HASH_FAIL")
    a_nv, a_cls = _parse_dimacs_bytes(ascon_k1_o0_cnf)
    ok, adds, dels, msg = _verify_lrat_pure_py(a_nv, a_cls, _maybe_tamper(a_lrat.decode("ascii"), "ascon"))
    if not (ok and adds == 1597 and dels == 3712 and msg == "VERIFIED_RUP"):
        raise AssertionError(f"EMBED_ASCON_RUP_FAIL: {msg}")

    # 2. GIFT_r5
    g_row = _data_compact_gift_r5()
    g_lrat = zlib.decompress(base64.b64decode(g_row[11]))
    if len(g_lrat) != 436474 or hashlib.sha256(g_lrat).hexdigest() != g_row[8]:
        raise AssertionError("EMBED_GIFT_HASH_FAIL")
    g_nv, g_cls = _parse_dimacs_bytes(s4_cnfs["GIFT_r5"])
    ok, adds, dels, msg = _verify_lrat_pure_py(g_nv, g_cls, _maybe_tamper(g_lrat.decode("ascii"), "gift"))
    if not (ok and adds == 2813 and dels == 2870 and msg == "VERIFIED_RUP"):
        raise AssertionError(f"EMBED_GIFT_RUP_FAIL: {msg}")

    # 3 & 4. KLEIN k1_o1 and SERPENT_S7 k1_o3
    for blob in _data_compact_sbox4_r7_blobs():
        sbox = str(blob["sbox"])
        key = f"{sbox}_{blob['shard']}"
        tag = "klein" if sbox == "KLEIN" else "serp7"
        raw_cnf = s4_cnfs[key]
        if hashlib.sha256(raw_cnf).hexdigest()[:16] != blob["cnf_sha16"]:
            raise AssertionError(f"EMBED_CNF_SHA_FAIL: {key}")
        lrat_raw = zlib.decompress(base64.b64decode(str(blob["b64_zlib"])))
        if len(lrat_raw) != blob["lrat_bytes"] or hashlib.sha256(lrat_raw).hexdigest()[:16] != blob["lrat_sha16"]:
            raise AssertionError(f"EMBED_LRAT_SHA_FAIL: {key}")
        nv, cls = _parse_dimacs_bytes(raw_cnf)
        ok, adds, dels, msg = _verify_lrat_pure_py(nv, cls, _maybe_tamper(lrat_raw.decode("ascii"), tag))
        if not (ok and adds == blob["rup"] and dels == blob["dels"] and msg == "VERIFIED_RUP"):
            raise AssertionError(f"EMBED_RUP_FAIL ({key}): {msg}")

    # Grand 158-proof accounting (zero double-counting; inv16_4out == GF16_NB_inv)
    n_proofs = 36 + 22 + 93 + 3 + 3 + 1
    tot_unsat_rup = 22488128 + 1934609 + 22971145 + (508960 + 975950 + 86686) + 423734
    tot_all_rup = tot_unsat_rup + 9376
    tot_unsat_dels = 21988694 + 1838265 + 22023326 + (503726 + 964651 + 90345) + 402518
    tot_unsat_bytes = 6559808984 + 415607942 + 5046635818 + (113439751 + 231381543 + 17985005) + 89382893
    if not (
        n_proofs == 158 and tot_unsat_rup == 49389212 and tot_all_rup == 49398588
        and tot_unsat_dels == 47811525 and tot_unsat_bytes == 12474241936
    ):
        raise AssertionError("GRAND_LRAT_TOTALS_FAIL")


def verify_c_headers(corrupt: str = "") -> None:
    # 1. ascon_vpternlogd9.h
    ascon_h = (SCRIPT_DIR / "ascon_vpternlogd9.h").read_text(encoding="utf-8")
    if corrupt == "ascon_h":
        ascon_h = ascon_h.replace("0x36u", "0x37u", 1)
    ak = _parse_c_kernels(ascon_h)
    ascon_tbl = _data_ascon_sbox()
    for suf in ("u64", "avx512"):
        _eval_parsed_c_kernel(ak[f"ascon_sbox_vpt9_{suf}"], 5, 9, ascon_tbl, msb_first=True)

    # 2. aes66_vpternlogd.h
    aes_h = (SCRIPT_DIR / "aes66_vpternlogd.h").read_text(encoding="utf-8")
    if corrupt == "aes_h":
        aes_h = aes_h.replace("0x69);", "0x68);", 1)
    ek = _parse_c_kernels(aes_h)
    fips_tbl = _fips197_sbox_table()
    for suf in ("u64", "avx512"):
        _eval_parsed_c_kernel(ek[f"aes66_sbox_vpt66_{suf}"], 8, 66, fips_tbl, msb_first=False)

    # 3. sbox4_atlas28_vpternlogd.h (all 28 distinct + 2 aliases = 30 named x 2 backends = 60 kernels)
    s4_h = (SCRIPT_DIR / "sbox4_atlas28_vpternlogd.h").read_text(encoding="utf-8")
    if corrupt == "sbox4_h":
        s4_h = s4_h.replace("0x96u);", "0x97u);", 1)
    sk = _parse_c_kernels(s4_h)
    if len(sk) != 60:
        raise AssertionError(f"SBOX4_H_KERNEL_COUNT_FAIL: {len(sk)}")
    for row in _data_sbox28_atlas():
        c_fn = str(row["c_fn"])
        tbl = row["tbl"]
        r_v = int(row["r"])
        assert isinstance(tbl, tuple)
        for suf in ("u64", "avx512"):
            _eval_parsed_c_kernel(sk[f"{c_fn}_{suf}"], 4, r_v, tbl, msb_first=True)
    for alias_fn, target_fn in (
        ("sbox4_mantis_vpt6_u64", "sbox4_midori_sb0_vpt6_u64"),
        ("sbox4_mantis_vpt6_avx512", "sbox4_midori_sb0_vpt6_avx512"),
        ("sbox4_led_vpt7_u64", "sbox4_present_vpt7_u64"),
        ("sbox4_led_vpt7_avx512", "sbox4_present_vpt7_avx512"),
    ):
        if sk[alias_fn]["alias_of"] != target_fn:
            raise AssertionError(f"SBOX4_H_ALIAS_FAIL: {alias_fn}")


def verify_main_tex_parity(corrupt: str = "") -> None:
    tex = (SCRIPT_DIR / "main.tex").read_text(encoding="utf-8")
    if corrupt == "tex_headline":
        tex = tex.replace("49{,}398{,}588", "49{,}398{,}589", 1)
    elif corrupt == "tex_aes66_gate":
        tex = tex.replace("(54,62,72,\\mathtt{0x69})", "(54,62,72,\\mathtt{0x68})", 1)
    elif corrupt == "tex_sbox4_gate":
        tex = tex.replace("(5,7,9,\\mathtt{0x69})", "(5,7,9,\\mathtt{0x68})", 1)
    elif corrupt == "tex_apn5_gate":
        tex = tex.replace("(13,14,19,\\mathtt{0xA6})", "(13,14,19,\\mathtt{0xA7})", 1)
    elif corrupt == "tex_body_hash":
        tex = tex.replace("\\section{Introduction}", "\\section{Introduction}\nDead digest 0123456789abcdef.\n", 1)
    elif corrupt == "tex_tab3_lut":
        tex = tex.replace("\\texttt{048F 15E9 27AC BD63}", "\\texttt{048E 15E9 27AC BD63}", 1)

    # 1. Verify ZERO raw 16+ hex digest strings appear in main body before \\appendix
    app_idx = tex.index("\\appendix")
    body = tex[:app_idx]
    raw_hashes = re.findall(r"(?<![0-9a-fA-F])[0-9a-f]{16,}(?![0-9a-fA-F])", body)
    if raw_hashes:
        raise AssertionError(f"MAIN_TEX_BODY_HASH_LEAK: {raw_hashes}")

    # 2. Verify all key headline tokens & Zenodo concept DOI appear in main.tex
    tex_norm = tex.replace("{,}", ",")
    required_tokens = (
        "10.5281/zenodo.25010994",
        "22,488,128", "22,971,145", "1,934,609", "17,074,762",
        "1,484,910", "423,734", "9,376", "49,398,588",
        "8,160", "169", "1,145", "1,140", "2,040",
        "47.06\\%", "41.59\\%", "14.29\\%", "16.67\\%", "12.47",
        "44,582", "509,259", "6,559,808,984", "158",
    )
    for tok in required_tokens:
        if tok not in tex_norm:
            raise AssertionError(f"MAIN_TEX_TOKEN_MISSING: {tok}")

    # 3. Parse Table 1 (Ascon 9 gates) directly from main.tex & evaluate 32/32
    t1_m = re.search(r"\\label\{tab:ascon-circuit\}.*?\\end\{tabular\}", tex, re.S)
    assert t1_m is not None
    t1_gates = tuple(
        (int(a), int(b), int(c), int(hx, 16))
        for a, b, c, hx in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\).*?\\texttt\{0x([0-9A-Fa-f]{2})\}", t1_m.group(0))
    )
    if len(t1_gates) != 9:
        raise AssertionError(f"TEX_TAB1_LEN_FAIL: {len(t1_gates)}")
    _eval_vpt_dag(5, t1_gates, (4, 5, 6, 7, 8), _data_ascon_sbox())

    # 3b. Parse Table 3 (all 28 4-bit S-box lookup tables, DU, Inv, VPT, Depth) directly from main.tex
    t3_m = re.search(r"\\label\{tab:atlas28\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert t3_m is not None
    t3_rows = [ln.strip() for ln in t3_m.group(1).splitlines() if "&" in ln]
    atlas = _data_sbox28_atlas()
    if len(t3_rows) != 28:
        raise AssertionError(f"TEX_TAB3_LEN_FAIL: {len(t3_rows)}")
    for row_ln, ref in zip(t3_rows, atlas):
        cols = [c.strip() for c in row_ln.split("&")]
        hm = re.search(r"\\texttt\{([0-9A-Fa-f ]+)\}", cols[1])
        assert hm is not None
        parsed_tbl = tuple(int(ch, 16) for ch in hm.group(1).replace(" ", ""))
        parsed_du = int(re.sub(r"[^0-9]", "", cols[2]))
        parsed_inv = cols[3] == "Yes"
        parsed_vpt = int(re.sub(r"[^0-9]", "", cols[4]))
        dm = re.search(r"\$(\d+)\$", cols[5])
        assert dm is not None
        parsed_dep = int(dm.group(1))
        if (parsed_tbl, parsed_du, parsed_inv, parsed_vpt, parsed_dep) != (
            ref["tbl"], ref["du"], ref["inv"], ref["r"], ref["depth"]
        ):
            raise AssertionError(f"TEX_TAB3_ROW_MISMATCH: {ref['name']}")

    # 4. Parse Tables 7 & 8 (all 28 4-bit S-box gate schedules) directly from main.tex & evaluate 28 x 16/16
    s4_blocks = []
    for lbl in ("tab:app-sbox-1", "tab:app-sbox-2"):
        tm = re.search(rf"\\label\{{{lbl}\}}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
        assert tm is not None
        s4_blocks.append(tm.group(1))
    s4_rows_raw = [r.strip() for blk in s4_blocks for r in blk.split("\\\\[2pt]") if r.strip()]
    if len(s4_rows_raw) != 28:
        raise AssertionError(f"TEX_TAB78_ROW_COUNT_FAIL: {len(s4_rows_raw)}")
    for idx, (row_txt, row_ref) in enumerate(zip(s4_rows_raw, atlas)):
        om = re.search(r"\$\[(\d+),(\d+),(\d+),(\d+)\]\$", row_txt)
        assert om is not None, f"Missing outs in row {idx}"
        outs_p = tuple(int(om.group(i)) for i in range(1, 5))
        gates_p = tuple(
            (int(a), int(b), int(c), int(hx, 16))
            for a, b, c, hx in re.findall(r"\((\d+),(\d+),(\d+),\\mathtt\{0x([0-9A-Fa-f]{2})\}\)", row_txt)
        )
        tbl_ref = row_ref["tbl"]
        assert isinstance(tbl_ref, tuple)
        if len(gates_p) != row_ref["r"]:
            raise AssertionError(f"TEX_SBOX4_LEN_FAIL: {row_ref['name']}")
        wd, fd, _ = _eval_vpt_dag(4, gates_p, outs_p, tbl_ref)
        if wd != row_ref["depth"] or fd != row_ref["fdepth"]:
            raise AssertionError(f"TEX_SBOX4_DEPTH_FAIL: {row_ref['name']}")

    # 5. Parse Table 9 (complete 66-gate AES-66 circuit) directly from main.tex & evaluate 256/256
    t9_m = re.search(r"\\label\{tab:app-aes66\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert t9_m is not None
    aes_by_idx: dict[int, tuple[int, int, int, int]] = {}
    for g_idx, a, b, c, hx in re.findall(
        r"\$g_\{(\d+)\}\$\s*\(\$w_\{\d+\}\$\)\s*&\s*\$\((\d+),(\d+),(\d+),\\mathtt\{0x([0-9A-Fa-f]{2})\}\)\$",
        t9_m.group(1),
    ):
        aes_by_idx[int(g_idx)] = (int(a), int(b), int(c), int(hx, 16))
    if len(aes_by_idx) != 66 or set(aes_by_idx.keys()) != set(range(66)):
        raise AssertionError(f"TEX_TAB9_LEN_FAIL: {len(aes_by_idx)}")
    t9_pos = tex.index("\\label{tab:app-aes66}")
    t9_head = tex[t9_pos - 220 : t9_pos]
    out_wires = tuple(int(w) for w in re.findall(r"w_\{(\d+)\}", t9_head))
    if len(out_wires) != 8:
        raise AssertionError(f"TEX_TAB9_OUTS_FAIL: {out_wires}")
    aes_gates_p = tuple(aes_by_idx[k] for k in range(66))
    wd, fd, ar2 = _eval_vpt_dag(8, aes_gates_p, out_wires, _fips197_sbox_table(), msb_first=False, outs_are_gate_idx=False)
    if (wd, fd, ar2) != (20, 20, 11):
        raise AssertionError(f"TEX_TAB9_META_FAIL: {(wd, fd, ar2)}")

    # 6. Parse Table 10 (all 3 5-bit APN circuits) directly from main.tex & evaluate 32/32
    t10_m = re.search(r"\\label\{tab:app-apn5\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert t10_m is not None
    apn_rows_raw = [r.strip() for r in t10_m.group(1).split("\\\\[3pt]") if r.strip()]
    apn_ref = _data_apn5_dags()
    if len(apn_rows_raw) != 3:
        raise AssertionError(f"TEX_TAB10_ROW_COUNT_FAIL: {len(apn_rows_raw)}")
    for row_txt, ref in zip(apn_rows_raw, apn_ref):
        om = re.search(r"\$\[(\d+),(\d+),(\d+),(\d+),(\d+)\]\$", row_txt)
        assert om is not None
        outs_p = tuple(int(om.group(i)) for i in range(1, 6))
        gates_p = tuple(
            (int(a), int(b), int(c), int(hx, 16))
            for a, b, c, hx in re.findall(r"\((\d+),(\d+),(\d+),\\mathtt\{0x([0-9A-Fa-f]{2})\}\)", row_txt)
        )
        tbl_ref = ref["tbl"]
        assert isinstance(tbl_ref, tuple)
        wd, _, _ = _eval_vpt_dag(5, gates_p, outs_p, tbl_ref)
        if len(gates_p) != ref["r"] or wd != ref["depth"]:
            raise AssertionError(f"TEX_APN5_FAIL: {ref['name']}")


def verify_hygiene(inject_src: str = "") -> None:
    src = inject_src if inject_src else Path(__file__).resolve().read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"AST_FLOAT_LITERAL_FORBIDDEN: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("AST_FLOAT_CALL_FORBIDDEN")
    if not inject_src:
        for fname in (
            "main.tex", "references.bib", "ascon_vpternlogd9.h",
            "aes66_vpternlogd.h", "sbox4_atlas28_vpternlogd.h", "verify_paper6.py",
        ):
            raw = (SCRIPT_DIR / fname).read_bytes()
            if b"\r" in raw:
                raise AssertionError(f"CRLF_FORBIDDEN: {fname}")


# =============================================================================
# 6. Top-Level Runner & Comprehensive Fail-First --selftest (>= 36 Mutants)
# =============================================================================

def run_all() -> tuple[bytes, dict[str, bytes]]:
    t0_ns = time.perf_counter_ns()

    verify_ascon_and_keccak()
    print("[PASS 1/10] Ascon SP 800-232 9-gate depth-3 unchained witness (32/32, 2-VPT=[0,1,10,1,8]) & Keccak chi_5 (5, d=1).")

    verify_canonicalizers()
    print("[PASS 2/10] Constructive (I_pre, R U I_post, S) DAG canonicalizers & literal CNF satisfaction (n=5 4 modes + n=4 25-shard).")

    ascon_k1_o0_cnf = verify_ascon_r8_36_cnfs()
    print("[PASS 3/10] 36/36 Ascon r=8 CNFs regenerated byte-for-byte & SHA-256 verified (44,582 vars, 509,259 clauses, fb6c9dd8a2deb921).")

    s4_cnfs = verify_sbox4_atlas28()
    print("[PASS 4/10] Complete 28/28 distinct (30/30 named) 4-bit atlas ({4:3, 5:1, 6:5, 7:16, 8:3}), 22 unsharded + 93-shard r=7 closure.")

    verify_aes66_inv16_rigidity()
    print("[PASS 5/10] Flat AES-66 (256/256 FIPS 197, d=20, 11/66 <=2-in, -41.59%), inv16_kout staircase, & live ZZ26a/b rigidity.")

    verify_apn5_brackets()
    print("[PASS 6/10] 5-bit APN brackets (FIDES-5 [8,12] |G_1|=1,140, SC2000-5 [8,23], GF32_inv [8,24]) & 3 r=7 CNFs verified.")

    verify_embedded_lrat_replays(ascon_k1_o0_cnf, s4_cnfs)
    print("[PASS 7/10] 4 embedded real UNSAT LRAT proofs replayed in pure Python (Ascon, GIFT, KLEIN, SERPENT_S7; 158 proofs / 49,398,588 RUP).")

    verify_c_headers()
    print("[PASS 8/10] Direct C-source parsing & bit-exact evaluation of all 3 C99/AVX-512 headers (Ascon + AES-66 + 30x2 4-bit kernels).")

    verify_main_tex_parity()
    print("[PASS 9/10] main.tex parity verified (Tables 1, 3, 7-10 LUTs & gate schedules, headline figures, 0 pre-appendix hash leaks).")

    verify_hygiene()
    dt_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print(f"[PASS 10/10] Zero-AST-float & pure-LF hygiene verified (all 10 suites PASS in {dt_ms} ms).")
    return ascon_k1_o0_cnf, s4_cnfs


def run_selftest() -> None:
    t0_ns = time.perf_counter_ns()
    ascon_k1_o0_cnf, s4_cnfs = run_all()

    mutants: list[tuple[str, object]] = [
        ("ascon_2vpt_tamper", lambda: verify_ascon_and_keccak("vpt2")),
        ("ascon_9gate_tamper", lambda: verify_ascon_and_keccak("ascon_gate")),
        ("keccak_chi5_tamper", lambda: verify_ascon_and_keccak("keccak_gate")),
        ("canon_n5_cnf_tamper", lambda: verify_canonicalizers("n5_cnf")),
        ("canon_n4_drop_shard", lambda: verify_canonicalizers("n4_drop_shard")),
        ("canon_n4_flip_gate", lambda: verify_canonicalizers("n4_flip_gate")),
        ("canon_n4_cnf_tamper", lambda: verify_canonicalizers("n4_cnf")),
        ("ascon36_shard0_cnf", lambda: verify_ascon_r8_36_cnfs("shard0")),
        ("ascon36_rup_sum", lambda: verify_ascon_r8_36_cnfs("rup_sum")),
        ("atlas28_drop_box", lambda: verify_sbox4_atlas28("drop_box")),
        ("atlas28_dup_tbl", lambda: verify_sbox4_atlas28("dup_tbl")),
        ("atlas28_wrong_hist", lambda: verify_sbox4_atlas28("wrong_hist")),
        ("atlas28_serpent0_fdepth", lambda: verify_sbox4_atlas28("serpent0_fdepth")),
        ("atlas28_klein_gate", lambda: verify_sbox4_atlas28("klein_gate")),
        ("atlas28_gift_cnf", lambda: verify_sbox4_atlas28("gift_cnf")),
        ("atlas28_alias_led", lambda: verify_sbox4_atlas28("alias_led")),
        ("atlas28_qarma_sat_cnf", lambda: verify_sbox4_atlas28("qarma_sat_cnf")),
        ("aes66_flip_gate", lambda: verify_aes66_inv16_rigidity("aes_gate")),
        ("aes66_wrong_out", lambda: verify_aes66_inv16_rigidity("aes_out")),
        ("aes66_sha_drift", lambda: verify_aes66_inv16_rigidity("aes_sha")),
        ("inv16_subdag_tamper", lambda: verify_aes66_inv16_rigidity("inv_subdag")),
        ("inv16_5out_cnf_tamper", lambda: verify_aes66_inv16_rigidity("inv16_cnf")),
        ("zz26_lambda_tamper", lambda: verify_aes66_inv16_rigidity("zz_lambda")),
        ("zz26_gamma01_tamper", lambda: verify_aes66_inv16_rigidity("zz_gamma01")),
        ("zz26_stab_j8_tamper", lambda: verify_aes66_inv16_rigidity("zz_stab_j8")),
        ("zz26_stab_saes_tamper", lambda: verify_aes66_inv16_rigidity("zz_stab_saes")),
        ("zz26_p4_tamper", lambda: verify_aes66_inv16_rigidity("zz_p4")),
        ("apn5_fides_gate", lambda: verify_apn5_brackets("FIDES-5")),
        ("apn5_sc2000_gate", lambda: verify_apn5_brackets("SC2000-5")),
        ("apn5_gf32_gate", lambda: verify_apn5_brackets("GF32_inv")),
        ("apn5_cnf_tamper", lambda: verify_apn5_brackets("apn_cnf")),
        ("rup_ascon_bad_hint", lambda: verify_embedded_lrat_replays(ascon_k1_o0_cnf, s4_cnfs, "bad_hint_ascon")),
        ("rup_gift_trunc", lambda: verify_embedded_lrat_replays(ascon_k1_o0_cnf, s4_cnfs, "trunc_gift")),
        ("rup_klein_rat_hint", lambda: verify_embedded_lrat_replays(ascon_k1_o0_cnf, s4_cnfs, "rat_klein")),
        ("rup_serp7_bad_del", lambda: verify_embedded_lrat_replays(ascon_k1_o0_cnf, s4_cnfs, "bad_del_serp7")),
        ("hdr_ascon_tamper", lambda: verify_c_headers("ascon_h")),
        ("hdr_aes66_tamper", lambda: verify_c_headers("aes_h")),
        ("hdr_sbox4_tamper", lambda: verify_c_headers("sbox4_h")),
        ("tex_headline_tamper", lambda: verify_main_tex_parity("tex_headline")),
        ("tex_aes66_gate_tamper", lambda: verify_main_tex_parity("tex_aes66_gate")),
        ("tex_sbox4_gate_tamper", lambda: verify_main_tex_parity("tex_sbox4_gate")),
        ("tex_apn5_gate_tamper", lambda: verify_main_tex_parity("tex_apn5_gate")),
        ("tex_body_hash_leak", lambda: verify_main_tex_parity("tex_body_hash")),
        ("tex_tab3_lut_tamper", lambda: verify_main_tex_parity("tex_tab3_lut")),
        ("hygiene_float_lit", lambda: verify_hygiene("x = 1.5\n")),
        ("hygiene_float_call", lambda: verify_hygiene("x = float(1)\n")),
    ]
    caught = 0
    for name, fn in mutants:
        assert callable(fn)
        try:
            fn()
        except (AssertionError, ValueError, KeyError):
            caught += 1
        else:
            raise AssertionError(f"SELFTEST_MUTANT_ESCAPED: {name}")
    dt_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print(f"[SELFTEST PASS] {caught}/{len(mutants)} fail-first adversarial mutants rejected cleanly ({dt_ms} ms total).")


def main() -> int:
    if "--selftest" in sys.argv[1:]:
        run_selftest()
    else:
        run_all()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
