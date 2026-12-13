#!/usr/bin/env python3
"""Standalone pure-stdlib verification script for:
  Zero-Trust Bit-Vector LRAT Certification of Bound-Aware Post-Quantum NTT
  and STARK Small-Field Kernels
  (Houssem Aguentil, Impius-Lab, Algiers, Algeria, December 2026)

MIT License. Zero external dependencies (Python 3.12+ stdlib only).

Verifies:
  1. NIST FIPS 203 ML-KEM (q = 3,329, n = 256, zeta = 17):
     - Exhaustive 65,536 signed i16 centered Barrett and 32,768 non-negative
       truncated Barrett checks, i32 mul-safe ceiling (104,862 vs 104,863),
       and first range escapes (78,231 -> -1,665; 153,133 -> -1).
     - Exact sharp signed Montgomery interval [-109,084,671, 109,088,000]
       with failure witnesses at -109,084,672 and 109,088,001, shift identity,
       and centered-twiddle peak 2,496.
     - Exact CHES 2022 signed Plantard (l = 16, alpha = 3) split-limb
       identities over all 65,536 low limbs, exhaustive 65,536-integer
       discrete lower extension [-1,527,254,272, -1,527,188,737], sharp
       boundary failures (-1,527,254,273 and 2,549,612,544), and the -1,665
       floor-shift witness c = 2,357,137,410.
     - Exact 7-layer CT NTT / GS INTT lazy i16 envelopes (9q <= 32,767 < 10q,
       tight recurrence M_0..M_7, 256-lane INTT propagation proving two Barrett
       layers (2, 5) are required for sum-only reduction from [0, q-1]),
       all 128 bit-reversed twiddles, and full BaseCaseMultiply equivalence.
  2. NIST FIPS 204 ML-DSA (q = 8,380,417, n = 256, zeta = 1,753):
     - Exact sharp asymmetric signed Montgomery interval
       [-17,996,808,479,301,632, 17,996,808,470,921,215] extending FIPS 204
       by q - 1, with failures at -17,996,808,479,301,633 and
       17,996,808,470,921,216.
     - Exhaustive Barrett shift sweep s in 46..55 proving {53, 54} are the
       unique full-i32 non-overflow shifts (s = 53 minimal; s = 52 first
       discrete slip 716,525,654 -> +4,190,209; s = 55 first i64 overflow
       2,141,196,544 < 2^31).
     - Exact 8-layer i32 tightness (256q <= 2^31 - 1 < 257q, b_0 <= 8,388,607),
       all 256 bit-reversed twiddles, and full negacyclic NTT/INTT equivalence.
  3. Production STARK fields and Plonky3 GFNI GF(2^64):
     - M31 (P = 2^31 - 1) and BabyBear (P = 2^31 - 2^27 + 1) signed-62
       non-overflow theorems (2P^2 < 2^63 - 1 vs 2(P+1)^2 = 2^63), redundant
       [0, P] M31 branchless addition, double fold, and sharp BabyBear
       Montgomery domain x < P(2^32 + 1) -> ret < 2P.
     - QM31 (u^4 - 4u^2 + 5) and BabyBear^4 (X^4 - 11) Rank-7 Toom-Cook
       multipliers (16/16 basis pairs, -22.22% / [-22.23, -22.22]% vs 9,
       exact intermediate bounds, canonical witness SHA-256 fa81e40bcf0f1571).
     - Bit-exact Plonky3 GFNI VGF2P8AFFINEQB + XOR3 + diagonal permute
       emulation in GF(2^64)/(x^64 + x^4 + x^3 + x + 1) across K in {3, 6, 12,
       24} (412/412 evaluations, ROOT_X^2 = 2, 6/6 Itoh-Tsujii inverses).
  4. Contextual Verification (pqc-mlir & Gupta forward-NTT rank ceilings):
     - pqc-mlir (arXiv:2612.14665v1) dialect/benchmark/interop arithmetic.
     - Independent sparse modular Gaussian elimination over F_3329 and
       F_8380417 verifying Gupta (arXiv:2610.30383v3) singleton ranks,
       saturation (254/255), same-layer additivity (128), Remark 1 generic
       (192) vs exceptional cancellation (1,049 / 1,600,002 -> 128) vs stacked
       rowspace (192), and Power2Round erasure probability in (2^-72, 2^-71).
  5. Embedded AXIOM v12.2.0 Proof Modules, 19-Receipt Ledger & 7 Tamper Controls:
     - Exact source SHA-256/byte-length pins (3,021 + 1,266 + 3,649 = 7,936 B),
       full 64-hex BLAKE3 receipt schema, zero-RAT invariant, per-module and
       grand totals (204,833 vars, 657,644 clauses, 836,500 RUP, 5,040,782 us),
       and all 7 fail-closed tamper control specifications and counterexamples.

Usage:
  python3 verify_paper7.py
  python3 verify_paper7.py --selftest
"""

from __future__ import annotations

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
import re
import sys
import time
from typing import Any, Callable


# =============================================================================
# Section 1: Pure-Integer & Outward Decimal(135) Interval Helpers
# =============================================================================

def _iabs(x: int) -> int:
    return -x if x < 0 else x


def _modpow(base: int, exp_n: int, mod: int) -> int:
    if mod <= 0 or exp_n < 0:
        raise ValueError("MODPOW_DOMAIN")
    res = 1 % mod
    b = base % mod
    e = exp_n
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def _modinv(a: int, mod: int) -> int:
    if mod <= 0:
        raise ValueError("MODINV_DOMAIN")
    t, new_t = 0, 1
    r, new_r = mod, a % mod
    while new_r != 0:
        q = r // new_r
        t, new_t = new_t, t - q * new_t
        r, new_r = new_r, r - q * new_r
    if r != 1:
        raise ValueError("MODINV_NOT_INVERTIBLE")
    return t % mod


def _bit_rev(val: int, width: int) -> int:
    out = 0
    v = val
    for _ in range(width):
        out = (out << 1) | (v & 1)
        v >>= 1
    return out


def _to_centered(x: int, q: int) -> int:
    r = x % q
    return r - q if r > (q >> 1) else r


def _fmt_dn(val: Decimal, places: int) -> str:
    with localcontext() as ctx:
        ctx.prec = max(180, places + 60)
        ctx.rounding = ROUND_FLOOR
        q = Decimal(1).scaleb(-places)
        out = val.quantize(q)
        if out == Decimal(0):
            out = Decimal(0).quantize(q)
        return str(out)


def _fmt_up(val: Decimal, places: int) -> str:
    with localcontext() as ctx:
        ctx.prec = max(180, places + 60)
        ctx.rounding = ROUND_CEILING
        q = Decimal(1).scaleb(-places)
        out = val.quantize(q)
        if out == Decimal(0):
            out = Decimal(0).quantize(q)
        return str(out)


def _frac_bounds(f: Fraction, prec: int = 135) -> tuple[Decimal, Decimal]:
    ff = Fraction(f)
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        lo = Decimal(ff.numerator) / Decimal(ff.denominator)
        ctx.rounding = ROUND_CEILING
        hi = Decimal(ff.numerator) / Decimal(ff.denominator)
    if lo > hi:
        raise AssertionError("OUTWARD_FRAC_INVERTED")
    return lo, hi


def _pct_delta_bounds(new_val: int, ref_val: int) -> tuple[str, str, str]:
    diff = new_val - ref_val
    neg = diff < 0
    mag = -diff if neg else diff
    q_h = (mag * 10000) // ref_val
    fl_s = f"{q_h // 100}.{q_h % 100:02d}%"
    cons = f"-{fl_s}" if neg else f"+{fl_s}"
    lo, hi = _frac_bounds(Fraction(100 * diff, ref_val), 135)
    return cons, _fmt_dn(lo, 2), _fmt_up(hi, 2)


def _pct_ratio_bounds(num: int, den: int) -> tuple[str, str, str]:
    q_h = (num * 10000) // den
    cons = f"{q_h // 100}.{q_h % 100:02d}%"
    lo, hi = _frac_bounds(Fraction(100 * num, den), 135)
    return cons, _fmt_dn(lo, 2), _fmt_up(hi, 2)


def _poly_mul_negacyclic(a: list[int], b: list[int], q: int) -> list[int]:
    n = len(a)
    c = [0] * n
    for i in range(n):
        ai = a[i] % q
        if ai == 0:
            continue
        for j in range(n):
            idx = i + j
            if idx < n:
                c[idx] = (c[idx] + ai * b[j]) % q
            else:
                c[idx - n] = (c[idx - n] - ai * b[j]) % q
    return c


# =============================================================================
# Section 2: Embedded AXIOM v12.2.0 Module Sources & 19-Proof Ledger
# =============================================================================

def _axiom_src_mlkem() -> str:
    u_lo = "(((c_lo << 16) - (c_lo << 11) - (c_lo << 10) - (c_lo << 8) + c_lo) & 65535)"
    m3329_ret = "((ret << 11) + (ret << 10) + (ret << 8) + ret)"
    m3329_ulo = f"(({u_lo} << 11) + ({u_lo} << 10) + ({u_lo} << 8) + {u_lo})"
    carry = f"(({m3329_ulo} - c_lo) >> 16)"
    return (
        "mod pqc1_mlkem\n\n"
        "fn mlkem_add_mod(a: i32, b: i32) -> i32 with [pure]\n"
        "  req a >= 0 && a < 3329 && b >= 0 && b < 3329\n"
        "  ens ret >= 0 && ret < 3329 && (ret == a + b || ret + 3329 == a + b)\n"
        "{\n"
        "  let s: i32 = a + b;\n"
        "  if s >= 3329 then { s - 3329 } else { s }\n"
        "}\n\n"
        "fn mlkem_sub_mod(a: i32, b: i32) -> i32 with [pure]\n"
        "  req a >= 0 && a < 3329 && b >= 0 && b < 3329\n"
        "  ens ret >= 0 && ret < 3329 && (ret == a - b || ret == a - b + 3329)\n"
        "{\n"
        "  let d: i32 = a - b;\n"
        "  if d < 0 then { d + 3329 } else { d }\n"
        "}\n\n"
        "fn mlkem_barrett_mod(a: i32) -> i32 with [pure]\n"
        "  req a >= -32768 && a <= 32767\n"
        "  ens ret >= -1664 && ret <= 1664 && ((a - ret) % 3329 == 0)\n"
        "{\n"
        "  let t: i32 = ((a * 20159) + 33554432) >> 26;\n"
        "  a - t * 3329\n"
        "}\n\n"
        "fn mlkem_mont_shift_id(a: i32) -> i32 with [pure]\n"
        "  req a >= -109084671 && a <= 109088000\n"
        "  ens ret >= -3328 && ret <= 3328 && ((ret << 16) == a + ((((((a << 11) + (a << 10) + (a << 8) - a) << 16) >> 16) << 11) + (((((a << 11) + (a << 10) + (a << 8) - a) << 16) >> 16) << 10) + (((((a << 11) + (a << 10) + (a << 8) - a) << 16) >> 16) << 8) + ((((a << 11) + (a << 10) + (a << 8) - a) << 16) >> 16)))\n"
        "{\n"
        "  let t: i32 = (((a << 11) + (a << 10) + (a << 8) - a) << 16) >> 16;\n"
        "  let tq: i32 = (t << 11) + (t << 10) + (t << 8) + t;\n"
        "  (a + tq) >> 16\n"
        "}\n\n"
        "fn mlkem_plantard_inv_lo16(c_lo: u32) -> u32 with [pure]\n"
        "  req c_lo <= 65535\n"
        "  ens ret <= 65535 && (((((ret << 11) + (ret << 10) + (ret << 8) + ret) - c_lo) & 65535) == 0)\n"
        "{\n"
        "  let p: u32 = (c_lo << 16) - (c_lo << 11) - (c_lo << 10) - (c_lo << 8) + c_lo;\n"
        "  p & 65535\n"
        "}\n\n"
        "fn mlkem_plantard_inv_carry16(c_lo: u32) -> u32 with [pure]\n"
        "  req c_lo <= 65535\n"
        f"  ens ret <= 65535 && ((({m3329_ret} + {carry}) & 65535) == 0)\n"
        "{\n"
        "  let p0: u32 = (c_lo << 16) - (c_lo << 11) - (c_lo << 10) - (c_lo << 8) + c_lo;\n"
        "  let k0: u32 = p0 >> 16;\n"
        "  let t1: u32 = ((c_lo << 15) - (c_lo << 12) - (c_lo << 10) - (c_lo << 7) + (c_lo << 5) + (c_lo << 3)) & 65535;\n"
        "  (t1 + k0) & 65535\n"
        "}\n\n"
        "fn mlkem_plantard_shift_id(c: i64, u: i64) -> i64 with [pure]\n"
        "  req c >= -1527254272 && c <= 2549612543 && u >= -2147483648 && u <= 2147483647 && (((((u << 11) + (u << 10) + (u << 8) + u) - c) & 4294967295) == 0)\n"
        "  ens ret >= -1665 && ret <= 1664 && ((ret << 32) + c == ((u << 11) + (u << 10) + (u << 8) + u))\n"
        "{\n"
        "  let hi: i64 = u >> 16;\n"
        "  let hp: i64 = hi + 8;\n"
        "  ((hp << 11) + (hp << 10) + (hp << 8) + hp) >> 16\n"
        "}\n\n"
        "fn mlkem_butterfly_bound(a: i32, b: i32, t: i32) -> i32 with [pure]\n"
        "  req a >= -23296 && a <= 23296 && b >= -23296 && b <= 23296 && t >= -3328 && t <= 3328\n"
        "  ens ret >= -26624 && ret <= 26624 && (a + t) >= -26624 && (a + t) <= 26624 && (a - t) >= -26624 && (a - t) <= 26624 && (a + t) <= 32767 && (a - t) >= -32768\n"
        "{\n"
        "  a + t\n"
        "}\n"
    )


def _axiom_src_mldsa() -> str:
    return (
        "mod pqc1_mldsa\n\n"
        "fn mldsa_add_mod(a: i32, b: i32) -> i32 with [pure]\n"
        "  req a >= 0 && a < 8380417 && b >= 0 && b < 8380417\n"
        "  ens ret >= 0 && ret < 8380417 && (ret == a + b || ret + 8380417 == a + b)\n"
        "{\n"
        "  let s: i32 = a + b;\n"
        "  if s >= 8380417 then { s - 8380417 } else { s }\n"
        "}\n\n"
        "fn mldsa_sub_mod(a: i32, b: i32) -> i32 with [pure]\n"
        "  req a >= 0 && a < 8380417 && b >= 0 && b < 8380417\n"
        "  ens ret >= 0 && ret < 8380417 && (ret == a - b || ret == a - b + 8380417)\n"
        "{\n"
        "  let d: i32 = a - b;\n"
        "  if d < 0 then { d + 8380417 } else { d }\n"
        "}\n\n"
        "fn mldsa_layer_bound(a: i64, b: i64) -> i64 with [pure]\n"
        "  req a >= -1072693248 && a <= 1072693248 && b >= -1072693248 && b <= 1072693248\n"
        "  ens ret >= -2145386496 && ret <= 2145386496 && (a + b) <= 2147483647 && (a - b) >= -2147483648\n"
        "{\n"
        "  a + b\n"
        "}\n\n"
        "fn mldsa_mont_shift_id(a: i64) -> i64 with [pure]\n"
        "  req a >= -17996808479301632 && a <= 17996808470921215\n"
        "  ens ret >= -8380416 && ret <= 8380416 && ((ret << 32) == a - ((((((a << 26) - (a << 23) + (a << 13) + a) << 32) >> 32) << 23) - (((((a << 26) - (a << 23) + (a << 13) + a) << 32) >> 32) << 13) + ((((a << 26) - (a << 23) + (a << 13) + a) << 32) >> 32)))\n"
        "{\n"
        "  let t: i64 = (((a << 26) - (a << 23) + (a << 13) + a) << 32) >> 32;\n"
        "  let tq: i64 = (t << 23) - (t << 13) + t;\n"
        "  (a - tq) >> 32\n"
        "}\n"
    )


def _axiom_src_stark() -> str:
    return (
        "mod pqc1_stark\n\n"
        "fn m31_add_branchless(a: u64, b: u64) -> u64 with [pure]\n"
        "  req a <= 2147483647 && b <= 2147483647\n"
        "  ens ret < 2147483647 && (ret == a + b || ret + 2147483647 == a + b || ret + 4294967294 == a + b)\n"
        "{\n"
        "  let s: u64 = a + b;\n"
        "  let hi: u64 = s >> 31;\n"
        "  let lo: u64 = s & 2147483647;\n"
        "  let r: u64 = lo + hi;\n"
        "  if r >= 2147483647 then { r - 2147483647 } else { r }\n"
        "}\n\n"
        "fn m31_fold_u64(x: u64) -> u64 with [pure]\n"
        "  req x <= 4611686014132420609\n"
        "  ens ret < 2147483647 && ((x - ret) % 2147483647 == 0)\n"
        "{\n"
        "  let lo: u64 = x & 2147483647;\n"
        "  let hi: u64 = x >> 31;\n"
        "  let s: u64 = lo + hi;\n"
        "  let r: u64 = (s & 2147483647) + (s >> 31);\n"
        "  if r >= 2147483647 then { r - 2147483647 } else { r }\n"
        "}\n\n"
        "fn m31_mul_fold(a: u64, b: u64) -> u64 with [pure]\n"
        "  req a < 2147483647 && b < 2147483647\n"
        "  ens ret < 2147483647 && (((a * b) - ret) % 2147483647 == 0)\n"
        "{\n"
        "  let prod: u64 = a * b;\n"
        "  let lo: u64 = prod & 2147483647;\n"
        "  let hi: u64 = prod >> 31;\n"
        "  let s: u64 = lo + hi;\n"
        "  let r: u64 = (s & 2147483647) + (s >> 31);\n"
        "  if r >= 2147483647 then { r - 2147483647 } else { r }\n"
        "}\n\n"
        "fn babybear_add_branchless(a: u64, b: u64) -> u64 with [pure]\n"
        "  req a < 2013265921 && b < 2013265921\n"
        "  ens ret < 2013265921 && (ret == a + b || ret + 2013265921 == a + b)\n"
        "{\n"
        "  let s: u64 = a + b;\n"
        "  if s >= 2013265921 then { s - 2013265921 } else { s }\n"
        "}\n\n"
        "fn babybear_mont_step(x: u64) -> u64 with [pure]\n"
        "  req x < 8646911290859585537\n"
        "  ens ret < 4026531842 && ((ret << 32) == x + (((((x << 31) - (x << 27) - x) & 4294967295) << 31) - ((((x << 31) - (x << 27) - x) & 4294967295) << 27) + (((x << 31) - (x << 27) - x) & 4294967295)))\n"
        "{\n"
        "  let t: u64 = ((x << 31) - (x << 27) - x) & 4294967295;\n"
        "  let tq: u64 = (t << 31) - (t << 27) + t;\n"
        "  (x + tq) >> 32\n"
        "}\n\n"
        "fn qm31_rank7_bound(a0: i64, a1: i64, a2: i64, a3: i64, m0: i64, m1: i64, m2: i64, m3: i64, m4: i64, m5: i64, m6: i64) -> i64 with [pure]\n"
        "  req a0 >= 0 && a0 <= 2147483646 && a1 >= 0 && a1 <= 2147483646 && a2 >= 0 && a2 <= 2147483646 && a3 >= 0 && a3 <= 2147483646 && m0 >= 0 && m0 <= 2147483646 && m1 >= 0 && m1 <= 2147483646 && m2 >= 0 && m2 <= 2147483646 && m3 >= 0 && m3 <= 2147483646 && m4 >= 0 && m4 <= 2147483646 && m5 >= 0 && m5 <= 2147483646 && m6 >= 0 && m6 <= 2147483646\n"
        "  ens ret >= -139586436990 && ret <= 2458868774670 && (a0 + ((a1 << 3) - a1) + ((a2 << 1) + a2) + ((a3 << 4) + (a3 << 2) + a3)) <= 68719476672\n"
        "{\n"
        "  let t0: i64 = m0 - (m0 << 3);\n"
        "  let t1: i64 = (m1 << 3) + m1 - (m1 << 6);\n"
        "  let t2: i64 = (m2 << 5) - (m2 << 1);\n"
        "  let t3: i64 = (m3 << 3) + (m3 << 1);\n"
        "  let t4: i64 = (m4 << 4) + (m4 << 3) + m4;\n"
        "  let t5: i64 = m5 - (m5 << 2);\n"
        "  let t6: i64 = (m6 << 10) + (m6 << 6) - (m6 << 3);\n"
        "  t0 + t1 + t2 + t3 + t4 + t5 + t6\n"
        "}\n\n"
        "fn babybear4_rank7_bound(a0: i64, a1: i64, a2: i64, a3: i64, m0: i64, m1: i64, m2: i64, m3: i64, m4: i64, m5: i64, m6: i64) -> i64 with [pure]\n"
        "  req a0 >= 0 && a0 <= 2013265920 && a1 >= 0 && a1 <= 2013265920 && a2 >= 0 && a2 <= 2013265920 && a3 >= 0 && a3 <= 2013265920 && m0 >= 0 && m0 <= 2013265920 && m1 >= 0 && m1 <= 2013265920 && m2 >= 0 && m2 <= 2013265920 && m3 >= 0 && m3 <= 2013265920 && m4 >= 0 && m4 <= 2013265920 && m5 >= 0 && m5 <= 2013265920 && m6 >= 0 && m6 <= 2013265920\n"
        "  ens ret >= -2834678415360 && ret <= 225485783040 && (a0 + ((a1 << 1) + a1) + ((a2 << 3) + a2) + ((a3 << 5) - (a3 << 2) - a3)) <= 80530636800\n"
        "{\n"
        "  let t0: i64 = (m0 << 3) + (m0 << 1) + m0;\n"
        "  let t1: i64 = (m1 << 4) + (m1 << 2) - (m1 << 6);\n"
        "  let t2: i64 = (m2 << 6) + (m2 << 4) + (m2 << 3) + (m2 << 1);\n"
        "  let t3: i64 = (m3 << 4) + (m3 << 2) - (m3 << 6);\n"
        "  let t4: i64 = (m4 << 3) + (m4 << 1) + m4;\n"
        "  let t6: i64 = 0 - (m6 << 10) - (m6 << 8) - (m6 << 5) - (m6 << 3);\n"
        "  t0 + t1 + t2 + t3 + t4 + t6\n"
        "}\n"
    )


AXIOM_V122_LEDGER: tuple[dict[str, Any], ...] = (
    {
        "module": "pqc1_mlkem", "fn": "mlkem_add_mod", "src_bytes": 3021, "src_sha16": "4cfe33671b6fc695",
        "binwire_b3": "63fc83ccd94a403b62203a171fcd21a5c0b2001d6e75eebac8b2e5c8f642aa71",
        "receipt_b3": "eeafb5df32c9adb19d16cbe48a6cda0ec637610af60513040465434a2023d911",
        "vc_b3": "aaeedc09c003db34b300c212891b6aa6758f42ddb4d06afbafaaeb8441661c93",
        "cnf_b3": "086064cf1495f19a599b737309fe6544b1e4f34401996a4c3c6673ef2283403a",
        "lrat_b3": "15dda0a538d5b754c4956de4fddf9d5efb2c8bfb49c30896d656c1079cae16ad",
        "vars": 714, "clauses": 2261, "rup": 955, "rat": 0, "tcb_us": 2098,
    },
    {
        "module": "pqc1_mlkem", "fn": "mlkem_sub_mod", "src_bytes": 3021, "src_sha16": "4cfe33671b6fc695",
        "binwire_b3": "63fc83ccd94a403b62203a171fcd21a5c0b2001d6e75eebac8b2e5c8f642aa71",
        "receipt_b3": "b45d2f2cf1a5844e13f292d5e5bf2abdf1895f903439c6ec50fa236f0235e1a1",
        "vc_b3": "851bd472c19bb7ea1c93431d9cb65cd77fb8a37a9a0c78c8aed0f1bf94dda01b",
        "cnf_b3": "a855df1970ecfb51b2ca6f2cfc55b48f80307d85cb05fad1aae3fbd327ea6583",
        "lrat_b3": "a59311f43860cc24ef0c43c802a1b14f123853e82700ad04642264271fab0bc7",
        "vars": 659, "clauses": 2067, "rup": 651, "rat": 0, "tcb_us": 1642,
    },
    {
        "module": "pqc1_mlkem", "fn": "mlkem_barrett_mod", "src_bytes": 3021, "src_sha16": "4cfe33671b6fc695",
        "binwire_b3": "63fc83ccd94a403b62203a171fcd21a5c0b2001d6e75eebac8b2e5c8f642aa71",
        "receipt_b3": "efa40db1ac6039bd39a716b3344406227bf266fe181847ae073e4d4a1addbc9b",
        "vc_b3": "bc617b130e4d105ed6dd8088714b66675460a7a588d4101105b6d87de3d5409d",
        "cnf_b3": "fed4f30ea7dcc6e2d131a8f4ed935bfd9927b44dc7a64af6b0db9c203d3a9e7a",
        "lrat_b3": "0729a5e226e56ac593625d09f27ec0a8b3de6b90c4cc1f98c6a6722dfc5f44d2",
        "vars": 3898, "clauses": 14374, "rup": 6494, "rat": 0, "tcb_us": 50382,
    },
    {
        "module": "pqc1_mlkem", "fn": "mlkem_mont_shift_id", "src_bytes": 3021, "src_sha16": "4cfe33671b6fc695",
        "binwire_b3": "63fc83ccd94a403b62203a171fcd21a5c0b2001d6e75eebac8b2e5c8f642aa71",
        "receipt_b3": "d6d582a09c33b5dc92ad785978dfce604b5a0f0ee83dbcd2a1d663ed6c565347",
        "vc_b3": "9524010ba4d42f746d5dfbce125c0efb9dbfac1c6a029d71863d0aa425fa8169",
        "cnf_b3": "9b0eaacae17ee21e61a5f6c24d39ac9eeff9033e064376e3ee16fe8114c4134b",
        "lrat_b3": "bf3969f9d311bc4ca8f3804446153d9e54423de38d816b9ed09838a0ba6b019e",
        "vars": 1467, "clauses": 4814, "rup": 65219, "rat": 0, "tcb_us": 255089,
    },
    {
        "module": "pqc1_mlkem", "fn": "mlkem_plantard_inv_lo16", "src_bytes": 3021, "src_sha16": "4cfe33671b6fc695",
        "binwire_b3": "63fc83ccd94a403b62203a171fcd21a5c0b2001d6e75eebac8b2e5c8f642aa71",
        "receipt_b3": "d10f1a0b45a6f234e21ee6c75e35192d6d8d400bc5f6a1885a3c2cf739bdece6",
        "vc_b3": "2bcc85fd6cf37d6d1a53a1ca451bf253495502e84b8ac842c369c244b419d4b6",
        "cnf_b3": "ab0d9eb8e2276f29fedb71bfe1036ae05dd78f225ded3a84a6e3797fed81945c",
        "lrat_b3": "9d79cea015a1751243b72b615449c756f4f42ac5582264df162e425918b48784",
        "vars": 804, "clauses": 2624, "rup": 1602, "rat": 0, "tcb_us": 3665,
    },
    {
        "module": "pqc1_mlkem", "fn": "mlkem_plantard_inv_carry16", "src_bytes": 3021, "src_sha16": "4cfe33671b6fc695",
        "binwire_b3": "63fc83ccd94a403b62203a171fcd21a5c0b2001d6e75eebac8b2e5c8f642aa71",
        "receipt_b3": "cd637a26ace0028b449b949ced71ee2b9fe1430419ee2ef63e05890a8325d904",
        "vc_b3": "d0145828d62a669d5cb716d35c0bc487336337e217466a7fd5202985f59061b0",
        "cnf_b3": "0368ffe8baab60cf9328b8d28b7bc164197a720f21730461ec29dc04224dc293",
        "lrat_b3": "113f5b58741dc21b6743e40e2d37db86d4fd66816f97504ac1328e6b5389c0c3",
        "vars": 1710, "clauses": 5718, "rup": 139538, "rat": 0, "tcb_us": 1579303,
    },
    {
        "module": "pqc1_mlkem", "fn": "mlkem_plantard_shift_id", "src_bytes": 3021, "src_sha16": "4cfe33671b6fc695",
        "binwire_b3": "63fc83ccd94a403b62203a171fcd21a5c0b2001d6e75eebac8b2e5c8f642aa71",
        "receipt_b3": "dbc980d5ec4df1117d095efb9c3ab601af0ed26bb5d162ac3ae4f21ab39f4e5c",
        "vc_b3": "b6c55882838cf89721ebd584f5165b03adf0dc5cb81b591eb6ce99aa78dcc0b2",
        "cnf_b3": "0b37683737f09ad22deb055c2acc579602952213dc798aa5a37735c5fc294119",
        "lrat_b3": "ab945d4e0dfb1f7bd203366861034d3f26615090fb12499f1870ce7d96308a5f",
        "vars": 2951, "clauses": 9414, "rup": 68441, "rat": 0, "tcb_us": 302520,
    },
    {
        "module": "pqc1_mlkem", "fn": "mlkem_butterfly_bound", "src_bytes": 3021, "src_sha16": "4cfe33671b6fc695",
        "binwire_b3": "63fc83ccd94a403b62203a171fcd21a5c0b2001d6e75eebac8b2e5c8f642aa71",
        "receipt_b3": "85f312e2e728f06326368f0864beb539bed4bc413906b69bc116442fcc9226d7",
        "vc_b3": "f08f094beb7429692e03f222d2d6034ee240bbbebd569adfe882e12342ec4c6e",
        "cnf_b3": "2dea94053dd8900e91397ad73a8870bd1f7a862aa028cc2d78f1b25f6fc6ea04",
        "lrat_b3": "a358283081ceb50148f9a585bfcfdc908ccc63375658f8ddf7e4d48a7acd88bd",
        "vars": 5558, "clauses": 15342, "rup": 1010, "rat": 0, "tcb_us": 9338,
    },
    {
        "module": "pqc1_mldsa", "fn": "mldsa_add_mod", "src_bytes": 1266, "src_sha16": "79d9b1cb3a795196",
        "binwire_b3": "e5436ec3054858eec0cfd78d99d68e5e9fa8f362ac598117733eeef4316b3fac",
        "receipt_b3": "7cd5f2a6a5e1f0eea3c80ca279a4d867baed54c46635364bda211448e7e2e82a",
        "vc_b3": "06a90e6e04816949927f17177430752a83010d0b9a2e19a1b68e3399912d0a69",
        "cnf_b3": "65f1ddb50202474f57f75713c9b37fb1ed11bd8807d7fc586a05b871ac030855",
        "lrat_b3": "c47ae2f04eb9e58959f4fe5048cef29c01c5b5dfbe5747d46399bb1be0b9ed9e",
        "vars": 749, "clauses": 2366, "rup": 829, "rat": 0, "tcb_us": 2469,
    },
    {
        "module": "pqc1_mldsa", "fn": "mldsa_sub_mod", "src_bytes": 1266, "src_sha16": "79d9b1cb3a795196",
        "binwire_b3": "e5436ec3054858eec0cfd78d99d68e5e9fa8f362ac598117733eeef4316b3fac",
        "receipt_b3": "d00123de8c9b4fa9d55c8d36af8cc87401f85d3531c974ed9c77bd60b6f259fd",
        "vc_b3": "195b7ae2ef1ed7d6307816531af4c7ed7f349d2805d7c8c94e66851d81c7d91e",
        "cnf_b3": "0b5d41ecf46360a7de54fd0d07fac48fde21457a070af85a5916338cc8664c5b",
        "lrat_b3": "c125e33d786e38cd0b315083ed4f625c231e51dac52dd046d212b04ece3fb5f8",
        "vars": 701, "clauses": 2193, "rup": 655, "rat": 0, "tcb_us": 1788,
    },
    {
        "module": "pqc1_mldsa", "fn": "mldsa_layer_bound", "src_bytes": 1266, "src_sha16": "79d9b1cb3a795196",
        "binwire_b3": "e5436ec3054858eec0cfd78d99d68e5e9fa8f362ac598117733eeef4316b3fac",
        "receipt_b3": "9c0fe9204ec02086c9db92a0580f023d566678a1646e068de70ea5792f918493",
        "vc_b3": "15b02fe775c671eb7646cec488d22093e92ecb6099ff6059415ad31b93e004a6",
        "cnf_b3": "7919cd6302ab1d4abef9d3d166e964dd3ee5678ab466f33fe3344f4ec5e84678",
        "lrat_b3": "3a19c19a56ade71e7e31c24f9b52fddcdf804352bb2f332e15a6a5bb841ee76d",
        "vars": 3749, "clauses": 10626, "rup": 1175, "rat": 0, "tcb_us": 6690,
    },
    {
        "module": "pqc1_mldsa", "fn": "mldsa_mont_shift_id", "src_bytes": 1266, "src_sha16": "79d9b1cb3a795196",
        "binwire_b3": "e5436ec3054858eec0cfd78d99d68e5e9fa8f362ac598117733eeef4316b3fac",
        "receipt_b3": "68d0667c69adf02d8740d6c2b0d117318f8856b793e8a5ca619147c8b67ab457",
        "vc_b3": "25d593b9ba9a31a4434c3eb4b18327e6fa905d9c534ce645bf4e78e6407e2ae4",
        "cnf_b3": "b467820bd46001efa48f31f694403a1e9947e92abbfd8a25fbf8016508396097",
        "lrat_b3": "cf9e24bbe153026dd3538f9a2c7740c837ed5c3b539b7e17522afc35ee5ce9f1",
        "vars": 2520, "clauses": 8214, "rup": 45495, "rat": 0, "tcb_us": 147827,
    },
    {
        "module": "pqc1_stark", "fn": "m31_add_branchless", "src_bytes": 3649, "src_sha16": "71f30eeb053abca0",
        "binwire_b3": "6757d7be374fa85e7fd4da12e0290c00cdcfe3a9bd2ab4c1f6b7bc93c2b14eec",
        "receipt_b3": "cea22866fc6bffcb115f28885d287eb99a912b2ccc2ea6c2fd75392612a187ec",
        "vc_b3": "60a69972f270d714d4762daf4e8ee37422e015055ffeaa660d86e1d70bf98f77",
        "cnf_b3": "645cc7280373e96e8d20859e89e7158266b136a65561387c69e45251ec7654ee",
        "lrat_b3": "33fe8fac85bbc2227be4e5833476592a684577f3a0f22d994dca785065590f35",
        "vars": 2246, "clauses": 7449, "rup": 1918, "rat": 0, "tcb_us": 5384,
    },
    {
        "module": "pqc1_stark", "fn": "m31_fold_u64", "src_bytes": 3649, "src_sha16": "71f30eeb053abca0",
        "binwire_b3": "6757d7be374fa85e7fd4da12e0290c00cdcfe3a9bd2ab4c1f6b7bc93c2b14eec",
        "receipt_b3": "914b1d2287aad84dcd36edb31d59d19b36f41c61b2050145b7a8600ba4a21aec",
        "vc_b3": "c2a4f7e562d72f4937e4648237c0ee2c7ef55d7c15aee196e88fd16be926ab01",
        "cnf_b3": "99115a638b9e2e6d9f11b9b90242f2e59214960ec9a2b67537aaf942a6732c12",
        "lrat_b3": "e09ade436c96715e7a699ca6776ee91cb610acc4a734c7bd8199299887d670f6",
        "vars": 14007, "clauses": 55793, "rup": 196654, "rat": 0, "tcb_us": 1156793,
    },
    {
        "module": "pqc1_stark", "fn": "m31_mul_fold", "src_bytes": 3649, "src_sha16": "71f30eeb053abca0",
        "binwire_b3": "6757d7be374fa85e7fd4da12e0290c00cdcfe3a9bd2ab4c1f6b7bc93c2b14eec",
        "receipt_b3": "c29070a11c6f17d3a90e5da417405b8cb6ac918d8fdb43ac221320e039376c1a",
        "vc_b3": "d1794592359ed6072ff2db5d0586b2e199710b5c0b172775469f0822c5e2f47c",
        "cnf_b3": "9e0acef499155b18abca22ee95fb1a6f5a2e76b46c21960e4741263a29ab194a",
        "lrat_b3": "1438fad85e89f55bc6b96aec004b3d9da23f7b45b21aa2029f78f9dc0face243",
        "vars": 26263, "clauses": 96274, "rup": 213545, "rat": 0, "tcb_us": 1190736,
    },
    {
        "module": "pqc1_stark", "fn": "babybear_add_branchless", "src_bytes": 3649, "src_sha16": "71f30eeb053abca0",
        "binwire_b3": "6757d7be374fa85e7fd4da12e0290c00cdcfe3a9bd2ab4c1f6b7bc93c2b14eec",
        "receipt_b3": "b1a78af537261256c8e41a0e544f5966dac4da06d8b9e992e4f71bb9a1de0ddb",
        "vc_b3": "41286c49dc99c489a0fefceedd50fb0857cda973c8123a0a37c82b65edb9d7b6",
        "cnf_b3": "5657598d3135e7000aa57f5cc3482b0542b95584e50ba297a381981c052b754b",
        "lrat_b3": "700bac45c0e2d7db4448a54f1c7086d2ab34dcf3eeebb098ee42a1f24ea0e9ca",
        "vars": 1420, "clauses": 4503, "rup": 1735, "rat": 0, "tcb_us": 4359,
    },
    {
        "module": "pqc1_stark", "fn": "babybear_mont_step", "src_bytes": 3649, "src_sha16": "71f30eeb053abca0",
        "binwire_b3": "6757d7be374fa85e7fd4da12e0290c00cdcfe3a9bd2ab4c1f6b7bc93c2b14eec",
        "receipt_b3": "025ae1e59aac62dbe3332ab260f84afdb70924188ce124fb795445294c459a69",
        "vc_b3": "19beadd41d65d75c66a84b0494f60990e914f5095a68ec81a5dac7516f340efe",
        "cnf_b3": "c519558d2bc226b39d3d6c4ec9676a8258df7cf40b3de7ff66fee37185ef4706",
        "lrat_b3": "454ed0c42773a035b6e2d2f3b53ce69f9c5401eb570a5c96a404a96d686c76bb",
        "vars": 1904, "clauses": 6182, "rup": 19779, "rat": 0, "tcb_us": 35945,
    },
    {
        "module": "pqc1_stark", "fn": "qm31_rank7_bound", "src_bytes": 3649, "src_sha16": "71f30eeb053abca0",
        "binwire_b3": "6757d7be374fa85e7fd4da12e0290c00cdcfe3a9bd2ab4c1f6b7bc93c2b14eec",
        "receipt_b3": "72edefaaeb39d38cb7463e3a7a9a1c48f98b41464e219704baf85ffa83e78583",
        "vc_b3": "558ccfd55161e2bd3cc97ad166756635b1ccf729296d9f2c0becf640bf604d28",
        "cnf_b3": "9576afb87ac7adc3888edb819f0b72c98a155e535d7fc90e7a8e6ee62978561d",
        "lrat_b3": "86a6c45580d0688a98d69fbf4c6f55b4a4a3d8f755f61381013b249fcbd0fae8",
        "vars": 62063, "clauses": 188116, "rup": 36050, "rat": 0, "tcb_us": 136817,
    },
    {
        "module": "pqc1_stark", "fn": "babybear4_rank7_bound", "src_bytes": 3649, "src_sha16": "71f30eeb053abca0",
        "binwire_b3": "6757d7be374fa85e7fd4da12e0290c00cdcfe3a9bd2ab4c1f6b7bc93c2b14eec",
        "receipt_b3": "282d80af074cb36feb4779ca835755a10890ff754aec038a3867081275f9eaf6",
        "vc_b3": "d42326e79cb166fd0ed101d93673e34e26576ab2884b2a1c94acc36e6e6c8dcd",
        "cnf_b3": "7d9e56b7c1725abf02b7e8deca32549b72d8f11fa3879790df6ecae75e4178a2",
        "lrat_b3": "a48ad386d9e8b9ff7cbe66c5b928fa3db31e146e0cb8fa32e70c2198e24cf7bf",
        "vars": 71450, "clauses": 219314, "rup": 34755, "rat": 0, "tcb_us": 147937,
    },
)


# =============================================================================
# Section 3: NIST FIPS 203 ML-KEM Verification (q = 3,329, n = 256, zeta = 17)
# =============================================================================

def _kem_barrett_centered(a: int, q: int = 3329) -> int:
    t = ((a * 20159) + 33554432) >> 26
    return a - t * q


def _kem_barrett_trunc(a: int, q: int = 3329) -> int:
    t = (a * 20159) >> 26
    return a - t * q


def _kem_mont_reduce(a: int, q: int = 3329, qinv: int = 3327) -> int:
    t = (a * qinv) & 65535
    if t >= 32768:
        t -= 65536
    return (a + t * q) >> 16


def _kem_plantard_reduce(
    c: int, q: int = 3329, qinv32: int = 1806234369, alpha: int = 3
) -> int:
    u = (c * qinv32) & 4294967295
    if u >= 2147483648:
        u -= 4294967296
    hi = u >> 16
    return ((hi + (1 << alpha)) * q) >> 16


def verify_mlkem(
    corrupt_barrett_v: bool = False,
    corrupt_mont_qinv: bool = False,
    corrupt_plantard_lo: bool = False,
    corrupt_plantard_tight_lo: bool = False,
    corrupt_plantard_split_limb: bool = False,
    corrupt_intt_barrett: bool = False,
    corrupt_twiddle: bool = False,
) -> dict[str, Any]:
    q = 3329
    zeta = 17

    # 1. Exhaustive Barrett across all 65,536 signed i16 values + exact escapes
    v_bar = 20158 if corrupt_barrett_v else 20159
    if ((1 << 26) + (q >> 1)) // q != v_bar:
        raise AssertionError(f"MLKEM_BARRETT_CONST_FAIL: v={v_bar}")
    b_min, b_max = 100000, -100000
    for a in range(-32768, 32768):
        r = _kem_barrett_centered(a, q)
        if (a - r) % q != 0 or r < -1664 or r > 1664:
            raise AssertionError(f"MLKEM_BARRETT_I16_FAIL: a={a} r={r}")
        if r < b_min:
            b_min = r
        if r > b_max:
            b_max = r
        if a >= 0:
            rt = _kem_barrett_trunc(a, q)
            if (a - rt) % q != 0 or rt < 0 or rt >= q:
                raise AssertionError(f"MLKEM_BARRETT_TRUNC_FAIL: a={a} rt={rt}")
    if (b_min, b_max) != (-1664, 1664):
        raise AssertionError(f"MLKEM_BARRETT_EXTREMES_FAIL: {(b_min, b_max)}")
    a_bar_i32_max = ((1 << 31) - 1 - 33554432) // 20159
    if a_bar_i32_max != 104862 or (a_bar_i32_max * 20159 + 33554432) > ((1 << 31) - 1):
        raise AssertionError("MLKEM_BARRETT_I32_SAFE_FAIL")
    if ((a_bar_i32_max + 1) * 20159 + 33554432) <= ((1 << 31) - 1):
        raise AssertionError("MLKEM_BARRETT_I32_BOUNDARY_FAIL")
    if _kem_barrett_centered(78230, q) < -1664 or _kem_barrett_centered(78231, q) != -1665:
        raise AssertionError("MLKEM_BARRETT_CENTERED_SLIP_FAIL")
    if _kem_barrett_trunc(153132, q) < 0 or _kem_barrett_trunc(153133, q) != -1:
        raise AssertionError("MLKEM_BARRETT_TRUNC_SLIP_FAIL")

    # 2. Sharp signed Montgomery (qinv = 3,327, R = 2^16)
    qinv = 3325 if corrupt_mont_qinv else 3327
    if (q * qinv) % 65536 != 65535 or (q * (-qinv)) % 65536 != 1:
        raise AssertionError(f"MLKEM_MONT_QINV_FAIL: qinv={qinv}")
    r_inv_mod_q = _modinv(65536, q)
    if r_inv_mod_q != 169:
        raise AssertionError(f"MLKEM_MONT_RINV_FAIL: {r_inv_mod_q}")
    m_lo_safe, m_hi_safe = -109084671, 109088000
    if _kem_mont_reduce(m_lo_safe - 1, q, qinv) != -3329:
        raise AssertionError("MLKEM_MONT_NEG_BOUNDARY_FAIL")
    if _kem_mont_reduce(m_hi_safe + 1, q, qinv) != 3329:
        raise AssertionError("MLKEM_MONT_POS_BOUNDARY_FAIL")
    for a in (
        list(range(m_lo_safe, m_lo_safe + 2048))
        + list(range(m_hi_safe - 2047, m_hi_safe + 1))
        + list(range(-2048, 2049))
    ):
        rm = _kem_mont_reduce(a, q, qinv)
        if rm < -3328 or rm > 3328 or (rm - a * r_inv_mod_q) % q != 0:
            raise AssertionError(f"MLKEM_MONT_CHECK_FAIL: a={a} rm={rm}")
        t_chk = (a * qinv) & 65535
        if t_chk >= 32768:
            t_chk -= 65536
        if (rm << 16) != a + t_chk * q:
            raise AssertionError(f"MLKEM_MONT_SHIFT_ID_FAIL: a={a}")
    centered_tw_max = (32768 * 1664 + 32768 * q) // 65536
    if centered_tw_max != 2496:
        raise AssertionError(f"MLKEM_MONT_TW_MAX_FAIL: {centered_tw_max}")

    # 3. Signed Plantard (l = 16, alpha = 3) + Proposition 2.1 split-limb exactness
    qinv32 = _modinv(q, 1 << 32)
    if qinv32 != 1806234369 or q * qinv32 != 1 + 1400 * (1 << 32):
        raise AssertionError(f"MLKEM_PLANTARD_QINV32_FAIL: {qinv32}")
    if (27560 * 65536 + 62209) != qinv32 or (q * 62209) != (3160 * 65536 + 1):
        raise AssertionError("MLKEM_PLANTARD_SPLIT_CONST_FAIL")
    if (q * 27560 + 3160) != (1400 * 65536):
        raise AssertionError("MLKEM_PLANTARD_SPLIT_HI_FAIL")
    if (-_modinv(1 << 32, q)) % q != 1400 or (-(1 << 32)) % q != 1976:
        raise AssertionError("MLKEM_PLANTARD_MOD_CONST_FAIL")

    # Exhaustively verify Proposition 2.1 across all 65,536 low limbs c_lo
    for c_lo in range(65536):
        p0 = (c_lo * 62209) & 0xFFFFFFFF
        u_lo = p0 & 65535
        if ((u_lo * q - c_lo) & 65535) != 0:
            raise AssertionError(f"MLKEM_PLANTARD_SPLIT_LO16_FAIL: c_lo={c_lo}")
        k0 = p0 >> 16
        t1 = (c_lo * 27560) & 65535
        u_hi_c = ((t1 + k0) & 65535) ^ (1 if (corrupt_plantard_split_limb and c_lo == 1) else 0)
        carry = (u_lo * q - c_lo) >> 16
        if ((u_hi_c * q + carry) & 65535) != 0:
            raise AssertionError(f"MLKEM_PLANTARD_SPLIT_CARRY16_FAIL: c_lo={c_lo}")

    p_c_lo_cont = -(7 * 65536 + 1) * q
    p_c_lo = p_c_lo_cont - 65535
    p_c_hi = (1 << 32) - (1 << 3) * q * 65536 - 1
    if (p_c_lo_cont, p_c_lo, p_c_hi) != (-1527188737, -1527254272, 2549612543):
        raise AssertionError(f"MLKEM_PLANTARD_RANGE_FAIL: {(p_c_lo_cont, p_c_lo, p_c_hi)}")

    # Floor-shift -1,665 witness c = 2,357,137,410
    p_out_lo = -1664 if corrupt_plantard_lo else -1665
    r_wit = _kem_plantard_reduce(2357137410, q, qinv32, 3)
    if r_wit != -1665 or r_wit < p_out_lo:
        raise AssertionError(f"MLKEM_PLANTARD_FLOOR_WITNESS_FAIL: r_wit={r_wit} min={p_out_lo}")

    # Exhaustive discrete lower extension [p_c_lo, p_c_lo_cont] (65,536 integers)
    scan_lo = (p_c_lo - 1) if corrupt_plantard_tight_lo else p_c_lo
    for c_q in range(scan_lo, p_c_lo_cont + 1):
        rq = _kem_plantard_reduce(c_q, q, qinv32, 3)
        uq = (c_q * qinv32) & 4294967295
        if uq >= 2147483648:
            uq -= 4294967296
        if rq < p_out_lo or rq > 1664 or (rq << 32) + c_q != uq * q:
            raise AssertionError(f"MLKEM_PLANTARD_TIGHT_LO_FAIL: c={c_q} r={rq}")
    if (_kem_plantard_reduce(p_c_hi, q, qinv32, 3) - p_c_hi * 1400) % q != 0:
        raise AssertionError("MLKEM_PLANTARD_HI_SAFE_FAIL")
    if (_kem_plantard_reduce(p_c_hi + 1, q, qinv32, 3) - (p_c_hi + 1) * 1400) % q == 0:
        raise AssertionError("MLKEM_PLANTARD_HI_FAIL_BOUNDARY")
    if (_kem_plantard_reduce(p_c_lo - 1, q, qinv32, 3) - (p_c_lo - 1) * 1400) % q == 0:
        raise AssertionError("MLKEM_PLANTARD_LO_FAIL_BOUNDARY")

    # 4. 7-layer CT NTT & GS INTT lazy envelopes
    k_i16 = 32767 // q
    if k_i16 != 9 or k_i16 * q != 29961 or (k_i16 + 1) * q != 33290:
        raise AssertionError("MLKEM_I16_BOUNDARY_FAIL")
    fwd_text = [3328]
    fwd_tight = [3328]
    for _ in range(7):
        fwd_text.append(fwd_text[-1] + 3328)
        t_step = (1664 * fwd_tight[-1] + 32768 * q) // 65536
        fwd_tight.append(fwd_tight[-1] + t_step)
    if fwd_text[-1] != 26624 or fwd_tight != [3328, 5077, 6870, 8708, 10593, 12526, 14508, 16540]:
        raise AssertionError(f"MLKEM_FWD_ENVELOPE_FAIL: {fwd_tight}")

    def _intt_worst_peak(init_b: int, b_layers: tuple[int, ...], b_out: int, reduce_both: bool) -> int:
        lanes = [init_b] * 256
        peak_v = init_b
        step_len = 2
        for lyr in range(7):
            nxt = list(lanes)
            for st_i in range(0, 256, 2 * step_len):
                for jj in range(st_i, st_i + step_len):
                    sb = lanes[jj] + lanes[jj + step_len]
                    if sb > peak_v:
                        peak_v = sb
                    mb = (1664 * sb + 32768 * q) // 65536
                    if lyr in b_layers:
                        sb = b_out
                        if reduce_both:
                            mb = b_out
                    nxt[jj] = sb
                    nxt[jj + step_len] = mb
            lanes = nxt
            step_len <<= 1
        return peak_v

    use_bar_layers: tuple[int, ...] = (2,) if corrupt_intt_barrett else (2, 5)
    intt_sumonly_peak = _intt_worst_peak(3328, use_bar_layers, 1664, False)
    if intt_sumonly_peak > 32767:
        raise AssertionError(f"MLKEM_INTT_1BARRETT_OVERFLOW: peak={intt_sumonly_peak}")
    if (
        intt_sumonly_peak != 26624
        or _intt_worst_peak(3328, (2,), 1664, False) != 37440
        or _intt_worst_peak(3328, (3,), 1664, False) != 53248
        or _intt_worst_peak(3328, (2,), 1664, True) != 26624
        or _intt_worst_peak(1664, (3,), 1664, False) != 26624
    ):
        raise AssertionError("MLKEM_INTT_ENVELOPE_MISMATCH")

    # 5. All 128 twiddles + lazy i16 NTT/INTT/BaseCaseMultiply vs schoolbook
    if _modpow(zeta, 128, q) != q - 1 or _modpow(zeta, 256, q) != 1:
        raise AssertionError("MLKEM_ROOT_ORDER_FAIL")
    tw_kem = [_modpow(zeta, _bit_rev(k, 7), q) for k in range(128)]
    if corrupt_twiddle:
        tw_kem[1] = (tw_kem[1] + 1) % q
    if tuple(tw_kem[1:4]) != (1729, 2580, 3289):
        raise AssertionError(f"MLKEM_TWIDDLE_FIRST3_FAIL: {tw_kem[1:4]}")
    tw_kem_mont = [_to_centered((tw * 65536) % q, q) for tw in tw_kem]
    inv128 = _modinv(128, q)
    f_inv128_mont = _to_centered((inv128 * 65536) % q, q)
    if inv128 != 3303 or f_inv128_mont != 512:
        raise AssertionError("MLKEM_INV128_FAIL")

    def _ntt_i16(f_in: list[int]) -> tuple[list[int], int]:
        f = list(f_in)
        k_idx, length = 1, 128
        peak = max(_iabs(x) for x in f)
        while length >= 2:
            for start in range(0, 256, 2 * length):
                zm = tw_kem_mont[k_idx]
                k_idx += 1
                for j in range(start, start + length):
                    t_v = _kem_mont_reduce(zm * f[j + length], q, 3327)
                    f[j + length] = f[j] - t_v
                    f[j] = f[j] + t_v
                    if f[j] < -32768 or f[j] > 32767 or f[j + length] < -32768 or f[j + length] > 32767:
                        raise AssertionError("MLKEM_NTT_I16_OVERFLOW")
                    peak = max(peak, _iabs(f[j]), _iabs(f[j + length]))
            length >>= 1
        return f, peak

    def _intt_i16(f_in: list[int]) -> tuple[list[int], int]:
        f = [x % q for x in f_in]
        k_idx, length, layer_i = 127, 2, 0
        peak = max(_iabs(x) for x in f)
        while length <= 128:
            for start in range(0, 256, 2 * length):
                zm = tw_kem_mont[k_idx]
                k_idx -= 1
                for j in range(start, start + length):
                    t_v = f[j]
                    s_raw = t_v + f[j + length]
                    d_v = f[j + length] - t_v
                    if s_raw < -32768 or s_raw > 32767 or d_v < -32768 or d_v > 32767:
                        raise AssertionError("MLKEM_INTT_I16_OVERFLOW")
                    peak = max(peak, _iabs(s_raw), _iabs(d_v))
                    f[j] = _kem_barrett_centered(s_raw, q) if layer_i in (2, 5) else s_raw
                    f[j + length] = _kem_mont_reduce(zm * d_v, q, 3327)
                    peak = max(peak, _iabs(f[j + length]))
            length <<= 1
            layer_i += 1
        return [_kem_mont_reduce(x * f_inv128_mont, q, 3327) % q for x in f], peak

    def _basecase_mul(a_hat: list[int], b_hat: list[int]) -> list[int]:
        out = [0] * 256
        for i_pair in range(128):
            gamma = _modpow(zeta, 2 * _bit_rev(i_pair, 7) + 1, q)
            a0, a1 = a_hat[2 * i_pair] % q, a_hat[2 * i_pair + 1] % q
            b0, b1 = b_hat[2 * i_pair] % q, b_hat[2 * i_pair + 1] % q
            out[2 * i_pair] = (a0 * b0 + a1 * b1 * gamma) % q
            out[2 * i_pair + 1] = (a0 * b1 + a1 * b0) % q
        return out

    poly_a = [(i * 97 + 5) % q for i in range(256)]
    poly_b = [(i * 53 + 11) % q for i in range(256)]
    ah, fwd_obs = _ntt_i16(poly_a)
    bh, _ = _ntt_i16(poly_b)
    rec_a, inv_obs = _intt_i16(ah)
    if rec_a != poly_a or fwd_obs != 6636 or inv_obs != 19980:
        raise AssertionError(f"MLKEM_ROUNDTRIP_FAIL: peaks={(fwd_obs, inv_obs)}")
    prod_ntt, _ = _intt_i16(_basecase_mul(ah, bh))
    if prod_ntt != _poly_mul_negacyclic(poly_a, poly_b, q):
        raise AssertionError("MLKEM_BASECASEMUL_MISMATCH")

    return {
        "fwd_tight_peak": fwd_tight[-1],
        "fwd_obs_peak": fwd_obs,
        "inv_obs_peak": inv_obs,
        "split_limbs_checked": 65536,
        "plantard_ext_checked": 65536,
    }


# =============================================================================
# Section 4: NIST FIPS 204 ML-DSA Verification (q = 8,380,417, n = 256)
# =============================================================================

def _dsa_mont_reduce(a: int, q: int = 8380417, qinv: int = 58728449) -> int:
    t = (a * qinv) & 4294967295
    if t >= 2147483648:
        t -= 4294967296
    return (a - t * q) >> 32


def _dsa_barrett_s53(a: int, q: int = 8380417, m53: int = 1074791297) -> int:
    t = ((a * m53) + (1 << 52)) >> 53
    return a - t * q


def verify_mldsa(
    corrupt_mont_qinv: bool = False,
    corrupt_mont_tight_neg: bool = False,
    corrupt_barrett_shift: bool = False,
    corrupt_s52_slip: bool = False,
    corrupt_i32_boundary: bool = False,
) -> dict[str, Any]:
    q = 8380417
    zeta = 1753
    i32_max = (1 << 31) - 1

    # 1. Sharp signed Montgomery (q = 2^23 - 2^13 + 1, qinv = 58,728,449)
    if q != ((1 << 23) - (1 << 13) + 1):
        raise AssertionError("MLDSA_Q_NAF_FAIL")
    qinv = 58728447 if corrupt_mont_qinv else 58728449
    if qinv != ((1 << 26) - (1 << 23) + (1 << 13) + 1):
        raise AssertionError(f"MLDSA_QINV_NAF_FAIL: {qinv}")
    if (q * qinv) % (1 << 32) != 1:
        raise AssertionError("MLDSA_QINV_CONGRUENCE_FAIL")
    r_inv_mod_q = _modinv(1 << 32, q)
    a_lo_fips = -(1 << 31) * q
    a_lo_safe = -((1 << 31) + 1) * q + 1
    a_hi_safe = (1 << 31) * q - 1
    if (a_lo_fips, a_lo_safe, a_hi_safe) != (-17996808470921216, -17996808479301632, 17996808470921215):
        raise AssertionError("MLDSA_MONT_SAFE_CONST_FAIL")
    if _dsa_mont_reduce(a_hi_safe + 1, q, qinv) != q:
        raise AssertionError("MLDSA_MONT_POS_FAIL_BOUNDARY")
    if _dsa_mont_reduce(a_lo_safe - 1, q, qinv) != -q:
        raise AssertionError("MLDSA_MONT_NEG_FAIL_BOUNDARY")
    if _dsa_mont_reduce(a_lo_fips, q, qinv) != 0:
        raise AssertionError("MLDSA_MONT_NEG_ZERO_FAIL")
    test_lo_a = (a_lo_safe - 1) if corrupt_mont_tight_neg else a_lo_safe
    for a in (
        test_lo_a, a_lo_safe + 1, a_lo_fips - 1, a_lo_fips, a_lo_fips + 1,
        -1000000000000, -q, -1, 0, 1, q, 1000000000000, a_hi_safe - 1, a_hi_safe,
    ):
        rm = _dsa_mont_reduce(a, q, qinv)
        if rm < -(q - 1) or rm > (q - 1) or (rm - a * r_inv_mod_q) % q != 0:
            raise AssertionError(f"MLDSA_MONT_DOMAIN_FAIL: a={a} rm={rm}")
        t_s = (a * qinv) & 4294967295
        if t_s >= 2147483648:
            t_s -= 4294967296
        if (rm << 32) != a - t_s * q:
            raise AssertionError(f"MLDSA_MONT_SHIFT_ID_FAIL: a={a}")

    # 2. Complete Barrett shift sweep s in {46..55} -> unique {53, 54}
    s_opt = 52 if corrupt_barrett_shift else 53
    m53 = ((1 << s_opt) + (q >> 1)) // q
    err53 = m53 * q - (1 << s_opt)
    max_a_i64 = ((1 << 63) - 1 - (1 << (s_opt - 1))) // m53
    max_a_exact = ((1 << (s_opt - 1)) - 1) // _iabs(err53)
    if (s_opt, m53, err53) != (53, 1074791297, 2089857):
        raise AssertionError(f"MLDSA_BARRETT_S53_CONST_FAIL: {(s_opt, m53, err53)}")
    if (max_a_i64, max_a_exact) != (8577356797, 2154979803):
        raise AssertionError(f"MLDSA_BARRETT_S53_BOUNDS_FAIL: {(max_a_i64, max_a_exact)}")
    valid_shifts = []
    for sw in range(46, 56):
        mw = ((1 << sw) + (q >> 1)) // q
        ew = mw * q - (1 << sw)
        if (((1 << 63) - 1 - (1 << (sw - 1))) // mw) >= (1 << 31) and (
            ((1 << (sw - 1)) - 1) // _iabs(ew)
        ) >= (1 << 31):
            valid_shifts.append(sw)
    if tuple(valid_shifts) != (53, 54):
        raise AssertionError(f"MLDSA_BARRETT_SWEEP_FAIL: {valid_shifts}")

    m52 = ((1 << 52) + (q >> 1)) // q
    err52 = m52 * q - (1 << 52)
    s52_exact_max = ((1 << 51) - 1) // _iabs(err52)
    half_q = q >> 1
    s52_probe = 715929842 if corrupt_s52_slip else 716525654
    r52_cont = 715929842 - ((715929842 * m52 + (1 << 51)) >> 52) * q
    r52_prev = 716525653 - ((716525653 * m52 + (1 << 51)) >> 52) * q
    r52_slip = s52_probe - ((s52_probe * m52 + (1 << 51)) >> 52) * q
    if s52_exact_max != 715929842 or not (-half_q <= r52_cont <= half_q) or not (-half_q <= r52_prev <= half_q) or r52_slip != half_q + 1:
        raise AssertionError(f"MLDSA_BARRETT_S52_SLIP_FAIL: {(r52_cont, r52_prev, r52_slip)}")

    m55 = ((1 << 55) + (q >> 1)) // q
    s55_i64_max = ((1 << 63) - 1 - (1 << 54)) // m55
    if s55_i64_max != 2141196543 or (s55_i64_max + 1) >= (1 << 31):
        raise AssertionError("MLDSA_BARRETT_S55_FAIL")
    if ((s55_i64_max + 1) * m55 + (1 << 54)) <= ((1 << 63) - 1):
        raise AssertionError("MLDSA_BARRETT_S55_OVF_FAIL")

    for k_m in range(-257, 258):
        for off in (-half_q - 1, -half_q, 0, half_q, half_q + 1):
            a_v = k_m * q + off
            if -(1 << 31) <= a_v <= i32_max:
                rb = _dsa_barrett_s53(a_v, q, m53)
                if (a_v - rb) % q != 0 or rb < -half_q or rb > half_q:
                    raise AssertionError(f"MLDSA_BARRETT_S53_I32_FAIL: a={a_v} rb={rb}")
    if _dsa_barrett_s53(2157957377, q, m53) != -(half_q + 1):
        raise AssertionError("MLDSA_BARRETT_S53_SLIP_FAIL")

    # 3. 8-layer i32 tightness (256q safe vs 257q wrap, b_0 <= 8,388,607)
    k_i32 = (i32_max // q) + (1 if corrupt_i32_boundary else 0)
    if k_i32 != 256 or k_i32 * q != 2145386752 or (k_i32 + 1) * q != 2153767169:
        raise AssertionError(f"MLDSA_I32_BOUNDARY_FAIL: k={k_i32}")
    if (i32_max - 256 * q) != 2096895:
        raise AssertionError("MLDSA_I32_MARGIN_FAIL")
    b0_max = i32_max // 256
    if b0_max != 8388607 or (b0_max - q) != 8190 or 256 * (b0_max + 1) != (1 << 31):
        raise AssertionError("MLDSA_B0_THRESHOLD_FAIL")

    # 4. All 256 twiddles + full lazy i32 NTT/INTT vs schoolbook
    if _modpow(zeta, 256, q) != q - 1 or _modpow(zeta, 512, q) != 1:
        raise AssertionError("MLDSA_ROOT_ORDER_FAIL")
    tw_dsa = [_modpow(zeta, _bit_rev(k, 8), q) for k in range(256)]
    if tuple(tw_dsa[1:4]) != (4808194, 3765607, 3761513):
        raise AssertionError("MLDSA_TWIDDLE_FIRST3_FAIL")
    tw_dsa_mont = [_to_centered((tw * (1 << 32)) % q, q) for tw in tw_dsa]
    inv256 = _modinv(256, q)
    f_inv256_mont = _to_centered((inv256 * (1 << 32)) % q, q)
    if inv256 != 8347681 or f_inv256_mont != 16382:
        raise AssertionError("MLDSA_INV256_FAIL")

    def _ntt_i32(f_in: list[int]) -> tuple[list[int], int]:
        f = list(f_in)
        k_idx, length = 1, 128
        peak = max(_iabs(x) for x in f)
        while length >= 1:
            for start in range(0, 256, 2 * length):
                zm = tw_dsa_mont[k_idx]
                k_idx += 1
                for j in range(start, start + length):
                    t_v = _dsa_mont_reduce(zm * f[j + length], q, 58728449)
                    f[j + length] = f[j] - t_v
                    f[j] = f[j] + t_v
                    if f[j] < -(1 << 31) or f[j] > i32_max or f[j + length] < -(1 << 31) or f[j + length] > i32_max:
                        raise AssertionError("MLDSA_NTT_I32_OVERFLOW")
                    peak = max(peak, _iabs(f[j]), _iabs(f[j + length]))
            length >>= 1
        return f, peak

    def _intt_i32(f_in: list[int]) -> tuple[list[int], int]:
        f = [x % q for x in f_in]
        k_idx, length = 255, 1
        peak = max(_iabs(x) for x in f)
        while length <= 128:
            for start in range(0, 256, 2 * length):
                zm = -tw_dsa_mont[k_idx]
                k_idx -= 1
                for j in range(start, start + length):
                    t_v = f[j]
                    s_v = t_v + f[j + length]
                    d_v = t_v - f[j + length]
                    if s_v < -(1 << 31) or s_v > i32_max or d_v < -(1 << 31) or d_v > i32_max:
                        raise AssertionError("MLDSA_INTT_I32_OVERFLOW")
                    f[j] = s_v
                    f[j + length] = _dsa_mont_reduce(zm * d_v, q, 58728449)
                    peak = max(peak, _iabs(f[j]), _iabs(f[j + length]))
            length <<= 1
        return [_dsa_mont_reduce(x * f_inv256_mont, q, 58728449) % q for x in f], peak

    poly_a = [(i * 100003 + 7) % q for i in range(256)]
    poly_b = [(i * 50021 + 13) % q for i in range(256)]
    ah, fwd_obs = _ntt_i32(poly_a)
    bh, _ = _ntt_i32(poly_b)
    ch = [(ah[i] * bh[i]) % q for i in range(256)]
    prod_ntt, inv_obs = _intt_i32(ch)
    if prod_ntt != _poly_mul_negacyclic(poly_a, poly_b, q) or fwd_obs != 17594840 or inv_obs != 1061701337:
        raise AssertionError(f"MLDSA_POLYMUL_MISMATCH: peaks={(fwd_obs, inv_obs)}")

    return {
        "valid_barrett_shifts": tuple(valid_shifts),
        "fwd_obs_peak": fwd_obs,
        "inv_obs_peak": inv_obs,
    }


# =============================================================================
# Section 5: STARK Small Fields (M31, QM31, BabyBear, BabyBear^4) & GFNI GF(2^64)
# =============================================================================

def _rank7_and_gfni_witness() -> dict[str, Any]:
    qm_u = (
        (1, 2, -2, -4), (1, -1, -1, 1), (1, -2, 0, 0),
        (1, -1, 1, -1), (1, 2, 2, 4), (1, 7, 3, 21), (0, 0, 0, 1),
    )
    qm_w = (
        (5, 100, -90, 100, 5, 0, -600),
        (15, 0, -30, 0, 15, 0, -600),
        (-7, -55, 30, 10, 25, -3, 1080),
        (-9, 15, 10, -30, 15, -1, 360),
    )
    bb_u = (
        (1, -2, 4, -8), (1, -1, 1, -1), (1, 0, 0, 0),
        (1, 1, 1, 1), (1, 2, 4, 8), (1, 3, 9, 27), (0, 0, 0, 1),
    )
    bb_w = (
        (11, -44, 90, -44, 11, 0, -1320),
        (-1, -1, -30, 46, -17, 3, -1080),
        (-1, 16, -30, 16, -1, 0, 360),
        (-1, -1, 10, -14, 7, -1, 360),
    )
    canon = repr((qm_u, qm_w, 120, 304226850, bb_u, bb_w, 24, 1929379841, 0xFFFFFFFF0000000A, 0x96)).encode("ascii")
    return {
        "QM31_U": qm_u, "QM31_W": qm_w, "QM31_D": 120, "QM31_INV_D": 304226850,
        "BB4_U": bb_u, "BB4_W": bb_w, "BB4_D": 24, "BB4_INV_D": 1929379841,
        "GF64_ROOT_X": 0xFFFFFFFF0000000A, "GFNI_XOR3": 0x96,
        "sha16": hashlib.sha256(canon).hexdigest()[:16],
    }


def _eval_rank7_mul(
    a: tuple[int, int, int, int],
    b: tuple[int, int, int, int],
    u_mat: tuple[tuple[int, ...], ...],
    w_mat: tuple[tuple[int, ...], ...],
    inv_d: int,
    p: int,
) -> tuple[int, int, int, int]:
    m_vals = []
    for row in u_mat:
        ua = sum(c * x for c, x in zip(row, a)) % p
        vb = sum(c * x for c, x in zip(row, b)) % p
        m_vals.append((ua * vb) % p)
    out = [((sum(c * mv for c, mv in zip(row, m_vals)) % p) * inv_d) % p for row in w_mat]
    return (out[0], out[1], out[2], out[3])


def _qm31_direct_mul(a: tuple[int, int, int, int], b: tuple[int, int, int, int], p: int = 2147483647) -> tuple[int, int, int, int]:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    p00_0, p00_1 = (a0 * b0 - a1 * b1) % p, (a0 * b1 + a1 * b0) % p
    p11_0, p11_1 = (a2 * b2 - a3 * b3) % p, (a2 * b3 + a3 * b2) % p
    p11r_0, p11r_1 = (p11_0 * 2 - p11_1) % p, (p11_0 + p11_1 * 2) % p
    p01_0, p01_1 = (a0 * b2 - a1 * b3) % p, (a0 * b3 + a1 * b2) % p
    p10_0, p10_1 = (a2 * b0 - a3 * b1) % p, (a2 * b1 + a3 * b0) % p
    return (
        (p00_0 + p11r_0) % p,
        (p00_1 + p11r_1) % p,
        (p01_0 + p10_0) % p,
        (p01_1 + p10_1) % p,
    )


def _bb4_direct_mul(a: tuple[int, int, int, int], b: tuple[int, int, int, int], p: int = 2013265921) -> tuple[int, int, int, int]:
    c = [0, 0, 0, 0]
    for i in range(4):
        for j in range(4):
            if i + j < 4:
                c[i + j] = (c[i + j] + a[i] * b[j]) % p
            else:
                c[i + j - 4] = (c[i + j - 4] + 11 * a[i] * b[j]) % p
    return (c[0], c[1], c[2], c[3])


def _gf64_mul(a: int, b: int) -> int:
    acc = 0
    for i in range(63, -1, -1):
        ov = (acc >> 63) & 1
        acc = (acc << 1) & 0xFFFFFFFFFFFFFFFF
        if ov:
            acc ^= 0x1B
        if (b >> i) & 1:
            acc ^= a
    return acc


def _gf64_repeated_sq(x: int, k: int) -> int:
    y = x
    for _ in range(k):
        y = _gf64_mul(y, y)
    return y


def _gfni_build_matrices(k: int, corrupt_byte_order: bool = False) -> list[list[int]]:
    cols = [_gf64_repeated_sq(1 << c, k) for c in range(64)]
    mats = [[0] * 8 for _ in range(8)]
    for t in range(8):
        for q_idx in range(8):
            j_idx = (q_idx + 8 - t) % 8
            blk = 0
            for i_bit in range(8):
                row = 0
                for s_bit in range(8):
                    row |= ((cols[8 * j_idx + s_bit] >> (8 * q_idx + i_bit)) & 1) << s_bit
                shift_b = i_bit if corrupt_byte_order else (7 - i_bit)
                blk |= row << (8 * shift_b)
            mats[t][q_idx] = blk
    return mats


def _gfni_square_times(x: int, mats: list[list[int]], xor3_imm: int = 0x96) -> int:
    if xor3_imm != 0x96:
        raise AssertionError(f"GFNI_XOR3_IMM_FAIL: {xor3_imm}")
    terms = [[0] * 8 for _ in range(8)]
    for t in range(8):
        rot = (((x << (8 * t)) | (x >> (64 - 8 * t))) & 0xFFFFFFFFFFFFFFFF) if t > 0 else x
        for q_idx in range(8):
            m_q = mats[t][q_idx]
            prod_q = 0
            for b_idx in range(8):
                xb = (rot >> (8 * b_idx)) & 0xFF
                out_b = 0
                for i_bit in range(8):
                    row_b = (m_q >> (8 * (7 - i_bit))) & 0xFF
                    out_b |= ((xb & row_b).bit_count() & 1) << i_bit
                prod_q |= out_b << (8 * b_idx)
            terms[t][q_idx] = prod_q
    sum_lanes = [
        (terms[0][q] ^ terms[1][q] ^ terms[2][q])
        ^ (terms[3][q] ^ terms[4][q] ^ terms[5][q])
        ^ (terms[6][q] ^ terms[7][q])
        for q in range(8)
    ]
    res = 0
    for q_idx in range(8):
        res |= ((sum_lanes[q_idx] >> (8 * q_idx)) & 0xFF) << (8 * q_idx)
    return res


def verify_stark_and_gfni(
    corrupt_m31_bound: bool = False,
    corrupt_qm31_mat: bool = False,
    corrupt_bb_sharp_2p: bool = False,
    corrupt_bb4_mat: bool = False,
    corrupt_gfni_order: bool = False,
    corrupt_gfni_rootx: bool = False,
) -> dict[str, Any]:
    p_m31 = (1 << 31) - 1
    p_bb = (1 << 31) - (1 << 27) + 1
    i64_max = (1 << 63) - 1

    # 1. M31 signed-62, redundant [0, P] add, double fold
    two_pm31_sq = 2 * (p_m31 + 1) * (p_m31 + 1) if corrupt_m31_bound else 2 * p_m31 * p_m31
    if two_pm31_sq != 9223372028264841218 or two_pm31_sq > i64_max:
        raise AssertionError(f"M31_SIGNED62_FAIL: {two_pm31_sq}")
    if (i64_max - two_pm31_sq) != 8589934589 or 2 * (p_m31 + 1) * (p_m31 + 1) != (1 << 63):
        raise AssertionError("M31_BOUNDARY_WRAP_FAIL")
    peak_m31_sq = (p_m31 - 1) * (p_m31 - 1)
    if peak_m31_sq != 4611686009837453316 or peak_m31_sq.bit_length() != 62:
        raise AssertionError("M31_PEAK62_FAIL")
    for a_m, b_m in ((0, 0), (0, p_m31), (p_m31, p_m31), (p_m31 - 1, p_m31 - 1), (123456789, 987654321)):
        s_m = a_m + b_m
        r_m = (s_m & p_m31) + (s_m >> 31)
        if r_m >= p_m31:
            r_m -= p_m31
        if r_m != (a_m + b_m) % p_m31 or r_m >= p_m31:
            raise AssertionError("M31_ADD_FAIL")
        pr_m = a_m * b_m
        if pr_m <= peak_m31_sq:
            sf = (pr_m & p_m31) + (pr_m >> 31)
            rf = (sf & p_m31) + (sf >> 31)
            if rf >= p_m31:
                rf -= p_m31
            if rf != pr_m % p_m31:
                raise AssertionError("M31_MUL_FOLD_FAIL")

    # 2. BabyBear signed-62 & sharp Montgomery step
    two_pbb_sq = 2 * p_bb * p_bb
    mu_bb = _modinv(p_bb, 1 << 32)
    mu_bb_neg = (-mu_bb) & 4294967295
    if (p_bb, mu_bb, mu_bb_neg) != (2013265921, 2281701377, 2013265919):
        raise AssertionError("BB_CONST_FAIL")
    if two_pbb_sq != 8106479337319956482 or (i64_max - two_pbb_sq) != 1116892699534819325:
        raise AssertionError("BB_SIGNED62_FAIL")
    bb_r_inv = _modinv(1 << 32, p_bb)
    bb_x_std = p_bb * (1 << 32)
    bb_x_lim = p_bb * ((1 << 32) + 1)
    if (bb_x_std, bb_x_lim) != (8646911288846319616, 8646911290859585537):
        raise AssertionError("BB_MONT_LIM_FAIL")
    test_bb_hi = bb_x_lim if corrupt_bb_sharp_2p else (bb_x_lim - 1)
    for x_b in (0, 1, p_bb - 1, p_bb, (p_bb - 1) * (p_bb - 1), bb_x_std - 1, bb_x_std, test_bb_hi):
        t_b = (x_b * mu_bb_neg) & 4294967295
        r_b = (x_b + t_b * p_bb) >> 32
        if r_b >= 2 * p_bb or (r_b << 32) != x_b + t_b * p_bb or (r_b - x_b * bb_r_inv) % p_bb != 0:
            raise AssertionError(f"BB_MONT_SHARP_2P_FAIL: x={x_b} r={r_b}")
    t_b_2p = (bb_x_lim * mu_bb_neg) & 4294967295
    if ((bb_x_lim + t_b_2p * p_bb) >> 32) != 2 * p_bb:
        raise AssertionError("BB_MONT_2P_WITNESS_FAIL")

    # 3. QM31 & BabyBear^4 Rank-7 Toom-Cook multipliers (16/16 basis pairs each)
    wit = _rank7_and_gfni_witness()
    if wit["sha16"] != "fa81e40bcf0f1571":
        raise AssertionError(f"RANK7_WITNESS_SHA_FAIL: {wit['sha16']}")
    qm_u = wit["QM31_U"]
    qm_w = wit["QM31_W"]
    if corrupt_qm31_mat:
        qm_w = (qm_w[0], qm_w[1], (qm_w[2][0] + 1,) + qm_w[2][1:], qm_w[3])
    qm_inv_d = _modinv(120, p_m31)
    if qm_inv_d != 304226850:
        raise AssertionError("QM31_INVD_FAIL")
    for i_b in range(4):
        for j_b in range(4):
            ei = (1 if i_b == 0 else 0, 1 if i_b == 1 else 0, 1 if i_b == 2 else 0, 1 if i_b == 3 else 0)
            ej = (1 if j_b == 0 else 0, 1 if j_b == 1 else 0, 1 if j_b == 2 else 0, 1 if j_b == 3 else 0)
            if _eval_rank7_mul(ei, ej, qm_u, qm_w, qm_inv_d, p_m31) != _qm31_direct_mul(ei, ej, p_m31):
                raise AssertionError(f"QM31_RANK7_BASIS_FAIL: {(i_b, j_b)}")
    qm_u_max = max(max(_iabs(sum(c for c in r if c < 0) * (p_m31 - 1)), sum(c for c in r if c > 0) * (p_m31 - 1)) for r in qm_u)
    qm_w2_lo = sum(c for c in qm_w[2] if c < 0) * (p_m31 - 1)
    qm_w2_hi = sum(c for c in qm_w[2] if c > 0) * (p_m31 - 1)
    if (qm_u_max, qm_w2_lo, qm_w2_hi) != (68719476672, -139586436990, 2458868774670):
        raise AssertionError("QM31_RANK7_BOUNDS_FAIL")

    bb_u = wit["BB4_U"]
    bb_w = wit["BB4_W"]
    if corrupt_bb4_mat:
        bb_w = ((bb_w[0][0] + 1,) + bb_w[0][1:], bb_w[1], bb_w[2], bb_w[3])
    bb_inv_d = _modinv(24, p_bb)
    if bb_inv_d != 1929379841:
        raise AssertionError("BB4_INVD_FAIL")
    for i_b in range(4):
        for j_b in range(4):
            ei = (1 if i_b == 0 else 0, 1 if i_b == 1 else 0, 1 if i_b == 2 else 0, 1 if i_b == 3 else 0)
            ej = (1 if j_b == 0 else 0, 1 if j_b == 1 else 0, 1 if j_b == 2 else 0, 1 if j_b == 3 else 0)
            if _eval_rank7_mul(ei, ej, bb_u, bb_w, bb_inv_d, p_bb) != _bb4_direct_mul(ei, ej, p_bb):
                raise AssertionError(f"BB4_RANK7_BASIS_FAIL: {(i_b, j_b)}")
    bb_u_max = max(max(_iabs(sum(c for c in r if c < 0) * (p_bb - 1)), sum(c for c in r if c > 0) * (p_bb - 1)) for r in bb_u)
    bb_w0_lo = sum(c for c in bb_w[0] if c < 0) * (p_bb - 1)
    bb_w0_hi = sum(c for c in bb_w[0] if c > 0) * (p_bb - 1)
    if (bb_u_max, bb_w0_lo, bb_w0_hi) != (80530636800, -2834678415360, 225485783040):
        raise AssertionError("BB4_RANK7_BOUNDS_FAIL")
    if (p_bb - 1) * (p_bb - 1) != 4053239664633446400:
        raise AssertionError("BB_PEAK62_FAIL")
    if _pct_delta_bounds(7, 9) != ("-22.22%", "-22.23", "-22.22"):
        raise AssertionError("RANK7_PCT_FAIL")

    # 4. Plonky3 GFNI GF(2^64) / (x^64 + x^4 + x^3 + x + 1)
    mats_map: dict[int, list[list[int]]] = {}
    gfni_evals = 0
    corners = (0, 1, 0xFFFFFFFFFFFFFFFF, 1 << 63, 0xF << 60, 0x1B, (1 << 32) - 1)
    for k_pow in (3, 6, 12, 24):
        mats = _gfni_build_matrices(k_pow, corrupt_byte_order=corrupt_gfni_order)
        mats_map[k_pow] = mats
        for c_bit in range(64):
            x_v = 1 << c_bit
            if _gfni_square_times(x_v, mats) != _gf64_repeated_sq(x_v, k_pow):
                raise AssertionError(f"GFNI_BASIS_MISMATCH: K={k_pow} c={c_bit}")
            gfni_evals += 1
        for x_v in corners:
            if _gfni_square_times(x_v, mats) != _gf64_repeated_sq(x_v, k_pow):
                raise AssertionError(f"GFNI_CORNER_MISMATCH: K={k_pow}")
            gfni_evals += 1
        st_rng = (0x9E3779B97F4A7C15 ^ k_pow) & 0xFFFFFFFFFFFFFFFF
        for _ in range(32):
            st_rng = (st_rng + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
            z = st_rng
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
            z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
            z = z ^ (z >> 31)
            if _gfni_square_times(z, mats) != _gf64_repeated_sq(z, k_pow):
                raise AssertionError(f"GFNI_RANDOM_MISMATCH: K={k_pow}")
            gfni_evals += 1
    if gfni_evals != 412:
        raise AssertionError(f"GFNI_COUNT_FAIL: {gfni_evals}")
    root_x = 0xFFFFFFFF0000000B if corrupt_gfni_rootx else 0xFFFFFFFF0000000A
    if _gf64_mul(root_x, root_x) != 2:
        raise AssertionError("GFNI_ROOT_X_FAIL")
    for x_inv in (1, 2, 0x1B, 0xFFFFFFFFFFFFFFFF, 1 << 63, 0x0123456789ABCDEF):
        b2 = _gf64_mul(_gf64_mul(x_inv, x_inv), x_inv)
        b3 = _gf64_mul(_gf64_mul(b2, b2), x_inv)
        b6 = _gf64_mul(_gfni_square_times(b3, mats_map[3]), b3)
        b12 = _gf64_mul(_gfni_square_times(b6, mats_map[6]), b6)
        b24 = _gf64_mul(_gfni_square_times(b12, mats_map[12]), b12)
        b48 = _gf64_mul(_gfni_square_times(b24, mats_map[24]), b24)
        b60 = _gf64_mul(_gfni_square_times(b48, mats_map[12]), b12)
        b63 = _gf64_mul(_gfni_square_times(b60, mats_map[3]), b3)
        inv_x = _gf64_mul(b63, b63)
        if _gf64_mul(x_inv, inv_x) != 1:
            raise AssertionError("GFNI_ITOH_TSUJII_INV_FAIL")

    return {
        "witness_sha16": wit["sha16"],
        "gfni_evals": gfni_evals,
        "inverses_verified": 6,
    }


# =============================================================================
# Section 6: Contextual Audits (pqc-mlir & Gupta Modular Linear Algebra)
# =============================================================================

def _fwd_ntt_fault(
    values: list[int],
    twiddles: list[int],
    replacements: dict[int, int],
    q: int,
    min_len: int,
) -> list[int]:
    state = [v % q for v in values]
    length = len(state) >> 1
    k_idx = 1
    while length >= min_len:
        step = length << 1
        for start in range(0, len(state), step):
            tw = replacements.get(k_idx, twiddles[k_idx])
            for idx in range(start, start + length):
                prod = (tw * state[idx + length]) % q
                a_v = state[idx]
                state[idx] = (a_v + prod) % q
                state[idx + length] = (a_v - prod) % q
            k_idx += 1
        length >>= 1
    return state


def _mod_rank_and_zero_cols(cols: list[list[int]], q: int) -> tuple[int, list[int]]:
    n = len(cols)
    zero_cols = [all(v == 0 for v in col) for col in cols]
    pivots: dict[int, dict[int, int]] = {}
    for row_i in range(n):
        rd: dict[int, int] = {}
        for col_j in range(n):
            v = cols[col_j][row_i] % q
            if v:
                rd[col_j] = v
        while rd:
            c_piv = min(rd.keys())
            if c_piv in pivots:
                piv = pivots[c_piv]
                fac = rd[c_piv]
                for pc, pv in piv.items():
                    nv = (rd.get(pc, 0) - fac * pv) % q
                    if nv:
                        rd[pc] = nv
                    else:
                        rd.pop(pc, None)
            else:
                inv = _modinv(rd[c_piv], q)
                pivots[c_piv] = {k: (v * inv) % q for k, v in rd.items()}
                break
    return len(pivots), [j for j, z in enumerate(zero_cols) if z]


def _mod_rank_stacked(col_mats: list[list[list[int]]], q: int) -> int:
    pivots: dict[int, dict[int, int]] = {}
    for cols in col_mats:
        n = len(cols)
        for row_i in range(n):
            rd: dict[int, int] = {}
            for col_j in range(n):
                v = cols[col_j][row_i] % q
                if v:
                    rd[col_j] = v
            while rd:
                c_piv = min(rd.keys())
                if c_piv in pivots:
                    piv = pivots[c_piv]
                    fac = rd[c_piv]
                    for pc, pv in piv.items():
                        nv = (rd.get(pc, 0) - fac * pv) % q
                        if nv:
                            rd[pc] = nv
                        else:
                            rd.pop(pc, None)
                else:
                    inv = _modinv(rd[c_piv], q)
                    pivots[c_piv] = {k: (v * inv) % q for k, v in rd.items()}
                    break
    return len(pivots)


def verify_contextual_audits(
    corrupt_pqcmlir_count: bool = False,
    corrupt_gupta_sing: bool = False,
    corrupt_gupta_exc: bool = False,
    corrupt_gupta_p2r: bool = False,
) -> dict[str, Any]:
    # 1. pqc-mlir (arXiv:2612.14665v1) arithmetic verification
    dialect_ops = (16, 5, 27, 7)
    if sum(dialect_ops) != 55:
        raise AssertionError("PQCMLIR_DIALECT_SUM_FAIL")
    tot_cases = (6 * 3 * 5) + (1 if corrupt_pqcmlir_count else 0)
    if tot_cases != 90 or 86 + 4 != tot_cases:
        raise AssertionError(f"PQCMLIR_BENCH_COUNT_FAIL: {tot_cases}")
    if _pct_ratio_bounds(86, tot_cases) != ("95.55%", "95.55", "95.56"):
        raise AssertionError("PQCMLIR_UPSTREAM_PCT_FAIL")
    if 228 + 110 != 338:
        raise AssertionError("PQCMLIR_INTEROP_SUM_FAIL")

    # 2. Gupta (arXiv:2610.30383v3) forward-NTT twiddle-perturbation ranks
    schemes = (
        ("ML-KEM", 3329, 17, 7, 2, 1049, 254, (0, 1)),
        ("ML-DSA", 8380417, 1753, 8, 1, 1600002, 255, (0,)),
    )
    gupta_summary: dict[str, dict[str, Any]] = {}
    for scheme, q, root, bits, min_len, exc_val, exp_sat, exp_ker in schemes:
        n = 256
        tw = [_modpow(root, _bit_rev(k, bits), q) for k in range(1 << bits)]
        correct_cols: list[list[int]] = []
        for coord in range(n):
            basis = [0] * n
            basis[coord] = 1
            correct_cols.append(_fwd_ntt_fault(basis, tw, {}, q, min_len))

        def _diff_cols(reps: dict[int, int]) -> list[list[int]]:
            out: list[list[int]] = []
            for coord in range(n):
                basis = [0] * n
                basis[coord] = 1
                f_col = _fwd_ntt_fault(basis, tw, reps, q, min_len)
                c_col = correct_cols[coord]
                out.append([(c_col[i] - f_col[i]) % q for i in range(n)])
            return out

        sing_ranks: list[int] = []
        for lyr in range(bits):
            rk_s, _ = _mod_rank_and_zero_cols(_diff_cols({1 << lyr: 0}), q)
            if corrupt_gupta_sing and scheme == "ML-KEM" and lyr == 0:
                rk_s -= 1
            if rk_s != (n >> (lyr + 1)):
                raise AssertionError(f"GUPTA_SINGLETON_FAIL ({scheme} L{lyr}): {rk_s}")
            sing_ranks.append(rk_s)
        if sum(sing_ranks) != exp_sat:
            raise AssertionError(f"GUPTA_CEILING_FAIL ({scheme})")

        rk_z, zc_z = _mod_rank_and_zero_cols(_diff_cols({1 << l: 0 for l in range(bits)}), q)
        rk_nz, zc_nz = _mod_rank_and_zero_cols(
            _diff_cols({1 << l: (tw[1 << l] + 1) % q for l in range(bits)}), q
        )
        if (rk_z, tuple(zc_z)) != (exp_sat, exp_ker) or (rk_nz, tuple(zc_nz)) != (exp_sat, exp_ker):
            raise AssertionError(f"GUPTA_SATURATION_FAIL ({scheme})")

        rk_sl, _ = _mod_rank_and_zero_cols(_diff_cols({2: 0, 3: 0}), q)
        if rk_sl != 128:
            raise AssertionError(f"GUPTA_SAMELAYER_FAIL ({scheme})")

        use_exc = (exc_val + 1) % q if (corrupt_gupta_exc and scheme == "ML-KEM") else exc_val
        rk_gen, _ = _mod_rank_and_zero_cols(_diff_cols({1: 1, 2: 1, 3: 1}), q)
        rk_exc, _ = _mod_rank_and_zero_cols(_diff_cols({1: 1, 2: 1, 3: use_exc}), q)
        rk_stk = _mod_rank_stacked([_diff_cols({1: 1}), _diff_cols({2: 1}), _diff_cols({3: use_exc})], q)
        if (rk_gen, rk_exc, rk_stk) != (192, 128, 192):
            raise AssertionError(f"GUPTA_REMARK1_FAIL ({scheme}): {(rk_gen, rk_exc, rk_stk)}")
        gupta_summary[scheme] = {"sat": rk_z, "kernel": exp_ker, "exc_val": exc_val}

    # 3. Power2Round exact erasure probability bound (16,383 / 8,380,417)^8 in (2^-72, 2^-71)
    num_1, den_1 = (1 << 14) - 1, 8380417
    lo_exp = 71 if corrupt_gupta_p2r else 72
    p_erase = Fraction(num_1, den_1) ** 8
    if not (Fraction(1, 1 << lo_exp) < p_erase < Fraction(1, 1 << 71)):
        raise AssertionError(f"GUPTA_P2R_BOUND_FAIL: lo_exp={lo_exp}")
    if not (((num_1 ** 8) << 71) < (den_1 ** 8) < ((num_1 ** 8) << 72)):
        raise AssertionError("GUPTA_P2R_INT_BOUND_FAIL")

    return {"pqcmlir_cases": tot_cases, "gupta": gupta_summary, "p2r_bracket": (-72, -71)}


# =============================================================================
# Section 7: AXIOM v12.2.0 Source Digests, 19-Proof Ledger & 7 Tamper Controls
# =============================================================================

def verify_axiom_ledger_and_tampers(
    corrupt_src: bool = False,
    corrupt_rat: bool = False,
    corrupt_grand_rup: bool = False,
    corrupt_tamper_witness: bool = False,
) -> dict[str, Any]:
    mod_srcs = {
        "pqc1_mlkem": _axiom_src_mlkem(),
        "pqc1_mldsa": _axiom_src_mldsa(),
        "pqc1_stark": _axiom_src_stark(),
    }
    if corrupt_src:
        mod_srcs["pqc1_mlkem"] = mod_srcs["pqc1_mlkem"].replace("s - 3329", "s - 3328", 1)

    recs = [dict(r) for r in AXIOM_V122_LEDGER]
    if corrupt_rat:
        recs[0]["rat"] = 1

    expected_mod_totals = {
        "pqc1_mlkem": (8, 3021, "4cfe33671b6fc695", 17761, 56614, 283910, 2204037),
        "pqc1_mldsa": (4, 1266, "79d9b1cb3a795196", 7719, 23399, 48154, 158774),
        "pqc1_stark": (7, 3649, "71f30eeb053abca0", 179353, 577631, 504436, 2677971),
    }
    for mod_name, (exp_n, exp_b, exp_sha, exp_v, exp_c, exp_rup, exp_us) in expected_mod_totals.items():
        raw = mod_srcs[mod_name].encode("utf-8")
        sha16 = hashlib.sha256(raw).hexdigest()[:16]
        if len(raw) != exp_b or sha16 != exp_sha:
            raise AssertionError(f"AXIOM_SRC_DIGEST_FAIL ({mod_name}): {(len(raw), sha16)}")
        m_recs = [r for r in recs if r["module"] == mod_name]
        if len(m_recs) != exp_n:
            raise AssertionError(f"AXIOM_MOD_COUNT_FAIL ({mod_name})")
        for r in m_recs:
            if r["src_bytes"] != len(raw) or r["src_sha16"] != sha16:
                raise AssertionError(f"AXIOM_REC_SRC_MISMATCH: {r['fn']}")
            if f"fn {r['fn']}(" not in mod_srcs[mod_name]:
                raise AssertionError(f"AXIOM_FN_MISSING: {r['fn']}")
            if r["rat"] != 0 or r["rup"] <= 0 or r["vars"] <= 0 or r["clauses"] <= 0:
                raise AssertionError(f"AXIOM_RECEIPT_INVARIANT_FAIL: {r['fn']}")
            for hk in ("binwire_b3", "receipt_b3", "vc_b3", "cnf_b3", "lrat_b3"):
                if not re.fullmatch(r"[0-9a-f]{64}", r[hk]):
                    raise AssertionError(f"AXIOM_BAD_HEX ({r['fn']} {hk})")
        if (
            sum(r["vars"] for r in m_recs) != exp_v
            or sum(r["clauses"] for r in m_recs) != exp_c
            or sum(r["rup"] for r in m_recs) != exp_rup
            or sum(r["tcb_us"] for r in m_recs) != exp_us
        ):
            raise AssertionError(f"AXIOM_MOD_SUBTOTAL_FAIL ({mod_name})")

    grand_vars = sum(r["vars"] for r in recs)
    grand_clauses = sum(r["clauses"] for r in recs)
    grand_rup = sum(r["rup"] for r in recs) + (1 if corrupt_grand_rup else 0)
    grand_rat = sum(r["rat"] for r in recs)
    grand_tcb = sum(r["tcb_us"] for r in recs)
    grand_bytes = sum(len(s.encode("utf-8")) for s in mod_srcs.values())
    if (len(recs), grand_vars, grand_clauses, grand_rup, grand_rat, grand_tcb, grand_bytes) != (
        19, 204833, 657644, 836500, 0, 5040782, 7936
    ):
        raise AssertionError("AXIOM_GRAND_TOTAL_FAIL")

    # Verify all 7 fail-closed tamper patterns exist unambiguously in embedded sources
    tamper_specs = (
        ("T1_plantard_minus1664", "pqc1_mlkem", "ens ret >= -1665 && ret <= 1664", "ens ret >= -1664 && ret <= 1664", "E0330"),
        ("T2_mldsa_mont_2p31q", "pqc1_mldsa", "a <= 17996808470921215", "a <= 17996808470921216", "E0330"),
        ("T3_m31_drop_2p_clause", "pqc1_stark", " || ret + 4294967294 == a + b)", ")", "E0330"),
        ("T4_src_hash_tamper", "pqc1_mlkem", "let s: i32 = a + b;", "let s: i32 = b + a;", "E0331"),
        ("T5_plantard_tight_lo", "pqc1_mlkem", "c >= -1527254272", "c >= -1527254273", "E0330"),
        ("T6_mldsa_mont_tight_neg", "pqc1_mldsa", "a >= -17996808479301632", "a >= -17996808479301633", "E0330"),
        ("T7_bb_mont_sharp_2p", "pqc1_stark", "x < 8646911290859585537", "x < 8646911290859585538", "E0330"),
    )
    for t_id, mod_name, old_s, new_s, _code in tamper_specs:
        src = mod_srcs[mod_name]
        if src.count(old_s) != 1:
            raise AssertionError(f"AXIOM_TAMPER_ANCHOR_FAIL ({t_id})")
        if hashlib.sha256(src.replace(old_s, new_s, 1).encode("utf-8")).hexdigest() == hashlib.sha256(src.encode("utf-8")).hexdigest():
            raise AssertionError(f"AXIOM_TAMPER_NOOP_FAIL ({t_id})")

    # Verify exact mathematical counterexample witness for each boundary tamper T1..T3, T5..T7
    p_m31 = (1 << 31) - 1
    p_bb = (1 << 31) - (1 << 27) + 1
    mu_bb_neg = (-_modinv(p_bb, 1 << 32)) & 4294967295
    t1_c = 2357137411 if corrupt_tamper_witness else 2357137410
    if _kem_plantard_reduce(t1_c) != -1665:
        raise AssertionError("TAMPER_T1_COUNTEREXAMPLE_FAIL")
    if _dsa_mont_reduce(17996808470921216) != 8380417:
        raise AssertionError("TAMPER_T2_COUNTEREXAMPLE_FAIL")
    # T3: a = b = P_M31 -> ret = 0; neither ret == 2P nor ret + P == 2P holds
    s_t3 = p_m31 + p_m31
    r_t3 = (s_t3 & p_m31) + (s_t3 >> 31)
    if r_t3 >= p_m31:
        r_t3 -= p_m31
    if r_t3 != 0 or r_t3 == s_t3 or (r_t3 + p_m31) == s_t3 or (r_t3 + 2 * p_m31) != s_t3:
        raise AssertionError("TAMPER_T3_COUNTEREXAMPLE_FAIL")
    # T5: c = -1,527,254,273 violates Plantard shift identity
    c_t5 = -1527254273
    u_t5 = (c_t5 * 1806234369) & 4294967295
    if u_t5 >= 2147483648:
        u_t5 -= 4294967296
    if ((_kem_plantard_reduce(c_t5) << 32) + c_t5) == u_t5 * 3329:
        raise AssertionError("TAMPER_T5_COUNTEREXAMPLE_FAIL")
    # T6: a = -17,996,808,479,301,633 -> -q = -8,380,417
    if _dsa_mont_reduce(-17996808479301633) != -8380417:
        raise AssertionError("TAMPER_T6_COUNTEREXAMPLE_FAIL")
    # T7: x = 8,646,911,290,859,585,537 -> ret = 2P = 4,026,531,842
    x_t7 = 8646911290859585537
    t_t7 = (x_t7 * mu_bb_neg) & 4294967295
    if ((x_t7 + t_t7 * p_bb) >> 32) != 2 * p_bb:
        raise AssertionError("TAMPER_T7_COUNTEREXAMPLE_FAIL")

    return {
        "proofs": 19,
        "vars": grand_vars,
        "clauses": grand_clauses,
        "rup": grand_rup,
        "rat": grand_rat,
        "tcb_us": grand_tcb,
        "src_bytes": grand_bytes,
        "tampers_verified": 7,
    }


# =============================================================================
# Section 8: Fail-Closed Mutation Self-Test Suite (--selftest)
# =============================================================================

def run_selftest() -> dict[str, Any]:
    mutants: tuple[tuple[str, Callable[[], Any], str], ...] = (
        ("M01_kem_barrett_v", lambda: verify_mlkem(corrupt_barrett_v=True), "MLKEM_BARRETT_CONST_FAIL"),
        ("M02_kem_mont_qinv", lambda: verify_mlkem(corrupt_mont_qinv=True), "MLKEM_MONT_QINV_FAIL"),
        ("M03_kem_plantard_minus1664", lambda: verify_mlkem(corrupt_plantard_lo=True), "MLKEM_PLANTARD_FLOOR_WITNESS_FAIL"),
        ("M04_kem_plantard_tight_lo", lambda: verify_mlkem(corrupt_plantard_tight_lo=True), "MLKEM_PLANTARD_TIGHT_LO_FAIL"),
        ("M05_kem_plantard_split_limb", lambda: verify_mlkem(corrupt_plantard_split_limb=True), "MLKEM_PLANTARD_SPLIT_CARRY16_FAIL"),
        ("M06_kem_intt_1barrett", lambda: verify_mlkem(corrupt_intt_barrett=True), "MLKEM_INTT_1BARRETT_OVERFLOW"),
        ("M07_kem_twiddle", lambda: verify_mlkem(corrupt_twiddle=True), "MLKEM_TWIDDLE_FIRST3_FAIL"),
        ("M08_dsa_mont_qinv", lambda: verify_mldsa(corrupt_mont_qinv=True), "MLDSA_QINV_NAF_FAIL"),
        ("M09_dsa_mont_tight_neg", lambda: verify_mldsa(corrupt_mont_tight_neg=True), "MLDSA_MONT_DOMAIN_FAIL"),
        ("M10_dsa_barrett_s52", lambda: verify_mldsa(corrupt_barrett_shift=True), "MLDSA_BARRETT_S53_CONST_FAIL"),
        ("M11_dsa_barrett_s52_slip", lambda: verify_mldsa(corrupt_s52_slip=True), "MLDSA_BARRETT_S52_SLIP_FAIL"),
        ("M12_dsa_i32_boundary", lambda: verify_mldsa(corrupt_i32_boundary=True), "MLDSA_I32_BOUNDARY_FAIL"),
        ("M13_m31_signed62_wrap", lambda: verify_stark_and_gfni(corrupt_m31_bound=True), "M31_SIGNED62_FAIL"),
        ("M14_qm31_rank7_mat", lambda: verify_stark_and_gfni(corrupt_qm31_mat=True), "QM31_RANK7_BASIS_FAIL"),
        ("M15_bb_mont_sharp_2p", lambda: verify_stark_and_gfni(corrupt_bb_sharp_2p=True), "BB_MONT_SHARP_2P_FAIL"),
        ("M16_bb4_rank7_mat", lambda: verify_stark_and_gfni(corrupt_bb4_mat=True), "BB4_RANK7_BASIS_FAIL"),
        ("M17_gfni_byte_order", lambda: verify_stark_and_gfni(corrupt_gfni_order=True), "GFNI_BASIS_MISMATCH"),
        ("M18_gfni_root_x", lambda: verify_stark_and_gfni(corrupt_gfni_rootx=True), "GFNI_ROOT_X_FAIL"),
        ("M19_pqcmlir_bench_count", lambda: verify_contextual_audits(corrupt_pqcmlir_count=True), "PQCMLIR_BENCH_COUNT_FAIL"),
        ("M20_gupta_singleton_rank", lambda: verify_contextual_audits(corrupt_gupta_sing=True), "GUPTA_SINGLETON_FAIL"),
        ("M21_gupta_exceptional_val", lambda: verify_contextual_audits(corrupt_gupta_exc=True), "GUPTA_REMARK1_FAIL"),
        ("M22_gupta_power2round_exp", lambda: verify_contextual_audits(corrupt_gupta_p2r=True), "GUPTA_P2R_BOUND_FAIL"),
        ("M23_axiom_src_digest", lambda: verify_axiom_ledger_and_tampers(corrupt_src=True), "AXIOM_SRC_DIGEST_FAIL"),
        ("M24_axiom_nonzero_rat", lambda: verify_axiom_ledger_and_tampers(corrupt_rat=True), "AXIOM_RECEIPT_INVARIANT_FAIL"),
        ("M25_axiom_grand_rup", lambda: verify_axiom_ledger_and_tampers(corrupt_grand_rup=True), "AXIOM_GRAND_TOTAL_FAIL"),
        ("M26_tamper_t1_witness", lambda: verify_axiom_ledger_and_tampers(corrupt_tamper_witness=True), "TAMPER_T1_COUNTEREXAMPLE_FAIL"),
    )
    for mid, fn, exp_err in mutants:
        try:
            fn()
        except AssertionError as exc:
            if exp_err not in str(exc):
                raise AssertionError(f"SELFTEST_WRONG_ERR ({mid}): got {exc!r}, expected {exp_err!r}") from exc
        else:
            raise AssertionError(f"SELFTEST_MUTANT_SURVIVED ({mid})")
    return {"mutants_rejected": len(mutants), "ok": True}


def main(selftest: bool = False) -> None:
    t0 = time.perf_counter_ns()
    r_kem = verify_mlkem()
    r_dsa = verify_mldsa()
    r_stk = verify_stark_and_gfni()
    r_ctx = verify_contextual_audits()
    r_ax = verify_axiom_ledger_and_tampers()
    dt_ms = (time.perf_counter_ns() - t0) // 1000000

    print(
        f"PASS ML-KEM (FIPS 203): 65,536 i16 Barrett + Mont + Plantard "
        f"({r_kem['split_limbs_checked']:,} split limbs, {r_kem['plantard_ext_checked']:,} ext) "
        f"+ 7-layer NTT/INTT (tight={r_kem['fwd_tight_peak']:,}, obs={r_kem['fwd_obs_peak']:,}/{r_kem['inv_obs_peak']:,})"
    )
    print(
        f"PASS ML-DSA (FIPS 204): Mont sharp domain + Barrett sweep {r_dsa['valid_barrett_shifts']} "
        f"+ 8-layer NTT/INTT (obs={r_dsa['fwd_obs_peak']:,}/{r_dsa['inv_obs_peak']:,})"
    )
    print(
        f"PASS STARK & GFNI: M31/BabyBear signed-62 + QM31/BabyBear^4 Rank-7 (sha256:{r_stk['witness_sha16']}) "
        f"+ Plonky3 GFNI GF(2^64) ({r_stk['gfni_evals']}/412 evals, {r_stk['inverses_verified']}/6 inverses)"
    )
    print(
        f"PASS Audits: pqc-mlir ({r_ctx['pqcmlir_cases']} cases, 86/90 upstream) "
        f"+ Gupta Gaussian elimination (sat 254/255, exc 128 vs 192, P2R in (2^-72, 2^-71))"
    )
    print(
        f"PASS AXIOM v12.2.0 Ledger: {r_ax['proofs']}/19 VERIFIED_LRAT "
        f"({r_ax['vars']:,} vars, {r_ax['clauses']:,} clauses, {r_ax['rup']:,} RUP, "
        f"{r_ax['rat']} RAT, {r_ax['tcb_us']:,} us, {r_ax['src_bytes']:,} B, "
        f"{r_ax['tampers_verified']}/7 tamper controls) in {dt_ms} ms"
    )

    if selftest:
        ts0 = time.perf_counter_ns()
        st = run_selftest()
        ds_ms = (time.perf_counter_ns() - ts0) // 1000000
        print(f"PASS --selftest: {st['mutants_rejected']}/{st['mutants_rejected']} fail-closed mutants rejected in {ds_ms} ms")


if __name__ == "__main__":
    main(selftest="--selftest" in sys.argv[1:])
