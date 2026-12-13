#!/usr/bin/env python3
"""Standalone zero-dependency verifier for Paper 10:
"Breaking the 112-Vertex Barrier for Entanglement-Assisted Shannon Capacity,
Constructive Strongly Regular Separators, and a Genuinely Six-Dimensional
Non-Horn Matrix in int K_6^(2) \\ K_6^(1)" (Houssem Aguentil, Impius-Lab).

MIT License

Copyright (c) 2026 Houssem Aguentil (Impius-Lab)

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Requires only Python 3.12+ standard library (zero third-party packages, zero
AST floating-point literals).

Run:
    python3 -B -W error verify_paper10.py
    python3 -B -W error verify_paper10.py --selftest
"""
from __future__ import annotations

import argparse
import ast
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import math
from pathlib import Path
import re
import sys
import time
from typing import Any, Callable


# =============================================================================
# Section 1: Outward Decimal(135) Interval Engine & Calibration
# =============================================================================

def _add_lo(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.add(a, b)


def _add_hi(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.add(a, b)


def _div_lo(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.divide(a, b)


def _div_hi(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.divide(a, b)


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


def _frac_bounds(
    f: Fraction, prec: int = 135, swap_round: bool = False
) -> tuple[Decimal, Decimal]:
    if prec < 50:
        raise ValueError("PREC_TOO_SMALL")
    ff = Fraction(f)
    r_lo = ROUND_CEILING if swap_round else ROUND_FLOOR
    r_hi = ROUND_FLOOR if swap_round else ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = r_lo
        lo = Decimal(ff.numerator) / Decimal(ff.denominator)
        ctx.rounding = r_hi
        hi = Decimal(ff.numerator) / Decimal(ff.denominator)
    if lo > hi:
        raise AssertionError("OUTWARD_FRAC_INVERTED")
    return lo, hi


def _iv_add(
    a_l: Decimal, a_h: Decimal, b_l: Decimal, b_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        out_l = a_l + b_l
        ctx.rounding = ROUND_CEILING
        out_h = a_h + b_h
    if out_l > out_h:
        raise AssertionError("OUTWARD_ADD_INVERTED")
    return out_l, out_h


def _iv_sub(
    a_l: Decimal, a_h: Decimal, b_l: Decimal, b_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        out_l = a_l - b_h
        ctx.rounding = ROUND_CEILING
        out_h = a_h - b_l
    if out_l > out_h:
        raise AssertionError("OUTWARD_SUB_INVERTED")
    return out_l, out_h


def _iv_mul(
    a_l: Decimal, a_h: Decimal, b_l: Decimal, b_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        p0, p1, p2, p3 = a_l * b_l, a_l * b_h, a_h * b_l, a_h * b_h
        out_l = min(p0, p1, p2, p3)
        ctx.rounding = ROUND_CEILING
        q0, q1, q2, q3 = a_l * b_l, a_l * b_h, a_h * b_l, a_h * b_h
        out_h = max(q0, q1, q2, q3)
    if out_l > out_h:
        raise AssertionError("OUTWARD_MUL_INVERTED")
    return out_l, out_h


def _iv_div(
    a_l: Decimal, a_h: Decimal, b_l: Decimal, b_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    if b_l <= Decimal(0) and b_h >= Decimal(0):
        raise ValueError("OUTWARD_DIV_BY_ZERO")
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        inv_l = Decimal(1) / b_h
        ctx.rounding = ROUND_CEILING
        inv_h = Decimal(1) / b_l
    return _iv_mul(a_l, a_h, inv_l, inv_h, prec)


def _iv_scale_int(
    m: int, a_l: Decimal, a_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    dm = Decimal(m)
    return _iv_mul(dm, dm, a_l, a_h, prec)


def _iv_mag(a_l: Decimal, a_h: Decimal) -> tuple[Decimal, Decimal]:
    if a_l >= Decimal(0):
        return a_l, a_h
    if a_h <= Decimal(0):
        return a_h.copy_negate(), a_l.copy_negate()
    neg_l = a_l.copy_negate()
    return Decimal(0), (neg_l if neg_l > a_h else a_h)


def _sqrt_bounds(
    x_l: Decimal, x_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    if prec < 50:
        raise ValueError("PREC_TOO_SMALL")
    if x_l < Decimal(0) or x_l > x_h:
        raise ValueError("SQRT_DOMAIN_ERROR")
    if x_h == Decimal(0):
        return Decimal(0), Decimal(0)
    p10 = 10 ** (prec + 10)
    p10_2 = p10 * p10
    fl = Fraction(x_l)
    fh = Fraction(x_h)
    n_l = (fl.numerator * p10_2) // fl.denominator
    n_h = (fh.numerator * p10_2 + fh.denominator - 1) // fh.denominator
    s_l = math.isqrt(n_l)
    s_h = math.isqrt(n_h)
    if s_h * s_h < n_h:
        s_h += 1
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        out_l = Decimal(s_l) / Decimal(p10)
        ctx.rounding = ROUND_CEILING
        out_h = Decimal(s_h) / Decimal(p10)
    if out_l > out_h:
        raise AssertionError("OUTWARD_SQRT_INVERTED")
    return out_l, out_h


def _icbrt_floor(n: int) -> int:
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while (x + 1) * (x + 1) * (x + 1) <= n:
        x += 1
    while x * x * x > n:
        x -= 1
    return x


def _cbrt_bounds(
    x_l: Decimal, x_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    if prec < 50:
        raise ValueError("PREC_TOO_SMALL")
    if x_l < Decimal(0) or x_l > x_h:
        raise ValueError("CBRT_DOMAIN_ERROR")
    if x_h == Decimal(0):
        return Decimal(0), Decimal(0)
    p10 = 10 ** (prec + 10)
    p10_3 = p10 * p10 * p10
    fl = Fraction(x_l)
    fh = Fraction(x_h)
    n_l = (fl.numerator * p10_3) // fl.denominator
    n_h = (fh.numerator * p10_3 + fh.denominator - 1) // fh.denominator
    r_l = _icbrt_floor(n_l)
    r_h = _icbrt_floor(n_h)
    if r_h * r_h * r_h < n_h:
        r_h += 1
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        out_l = Decimal(r_l) / Decimal(p10)
        ctx.rounding = ROUND_CEILING
        out_h = Decimal(r_h) / Decimal(p10)
    if out_l > out_h:
        raise AssertionError("OUTWARD_CBRT_INVERTED")
    return out_l, out_h


def _ln_1_to_2_bounds(
    x_lo: Decimal, x_hi: Decimal, prec: int = 135, swap_round: bool = False
) -> tuple[Decimal, Decimal]:
    if prec < 50:
        raise ValueError("PREC_TOO_SMALL")
    xl = Decimal(x_lo)
    xh = Decimal(x_hi)
    if xl < Decimal(1) or xh > Decimal(2) or xl > xh:
        raise ValueError("LN_DOMAIN_ERROR")
    if xl == Decimal(1) and xh == Decimal(1):
        return Decimal(0), Decimal(0)
    r_lo = ROUND_CEILING if swap_round else ROUND_FLOOR
    r_hi = ROUND_FLOOR if swap_round else ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        num_lo = xl - Decimal(1)
        ctx.rounding = ROUND_CEILING
        den_hi = xl + Decimal(1)
        ctx.rounding = ROUND_FLOOR
        t_lo = num_lo / den_hi
        ctx.rounding = ROUND_CEILING
        num_hi = xh - Decimal(1)
        ctx.rounding = ROUND_FLOOR
        den_lo = xh + Decimal(1)
        ctx.rounding = ROUND_CEILING
        t_hi = num_hi / den_lo
        ctx.rounding = r_lo
        t_lo_sq = t_lo * t_lo
        term_lo = t_lo
        s_lo = t_lo
        for k in range(1, 155):
            term_lo = term_lo * t_lo_sq
            s_lo = s_lo + term_lo / Decimal(2 * k + 1)
        out_lo = Decimal(2) * s_lo
        ctx.rounding = r_hi
        t_hi_sq = t_hi * t_hi
        term_hi = t_hi
        s_hi = t_hi
        for k in range(1, 155):
            term_hi = term_hi * t_hi_sq
            s_hi = s_hi + term_hi / Decimal(2 * k + 1)
        ctx.rounding = ROUND_FLOOR
        one_minus = Decimal(1) - t_hi_sq
        tail_den_lo = Decimal(311) * one_minus
        ctx.rounding = r_hi
        tail_hi = (term_hi * t_hi_sq) / tail_den_lo
        out_hi = Decimal(2) * (s_hi + tail_hi)
    if out_lo > out_hi:
        raise AssertionError("OUTWARD_LN_INVERTED")
    return out_lo, out_hi


def _ln_pos_bounds(
    x_l: Decimal, x_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    if prec < 50:
        raise ValueError("PREC_TOO_SMALL")
    if x_l <= Decimal(0) or x_l > x_h:
        raise ValueError("LN_POS_DOMAIN_ERROR")
    ln2_l, ln2_h = _ln_1_to_2_bounds(Decimal(2), Decimal(2), prec)

    def _single(v: Decimal, is_hi: bool) -> Decimal:
        e2 = 0
        cur = v
        with localcontext() as ctx:
            ctx.prec = prec + 20
            while cur > Decimal(2):
                ctx.rounding = ROUND_CEILING if is_hi else ROUND_FLOOR
                cur = cur / Decimal(2)
                e2 += 1
            while cur < Decimal(1):
                ctx.rounding = ROUND_CEILING if is_hi else ROUND_FLOOR
                cur = cur * Decimal(2)
                e2 -= 1
        ll, lh = _ln_1_to_2_bounds(cur, cur, prec)
        with localcontext() as ctx:
            ctx.prec = prec
            if is_hi:
                ctx.rounding = ROUND_CEILING
                return lh + Decimal(e2) * (ln2_h if e2 >= 0 else ln2_l)
            ctx.rounding = ROUND_FLOOR
            return ll + Decimal(e2) * (ln2_l if e2 >= 0 else ln2_h)

    out_l = _single(x_l, False)
    out_h = _single(x_h, True)
    if out_l > out_h:
        raise AssertionError("OUTWARD_LN_POS_INVERTED")
    return out_l, out_h


def _exp_nonneg_bounds(
    x_l: Decimal, x_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    if prec < 50:
        raise ValueError("PREC_TOO_SMALL")
    if x_l < Decimal(0) or x_l > x_h:
        raise ValueError("EXP_DOMAIN_ERROR")
    if x_h == Decimal(0):
        return Decimal(1), Decimal(1)
    m = 0
    scale_i = 1
    with localcontext() as ctx:
        ctx.prec = prec + 20
        ctx.rounding = ROUND_FLOOR
        while x_h * Decimal(2) > Decimal(scale_i):
            m += 1
            scale_i *= 2
        ctx.rounding = ROUND_FLOOR
        ul = x_l / Decimal(scale_i)
        ctx.rounding = ROUND_CEILING
        uh = x_h / Decimal(scale_i)
        ctx.rounding = ROUND_FLOOR
        sl = Decimal(1)
        tl = Decimal(1)
        for k in range(1, 95):
            tl = (tl * ul) / Decimal(k)
            sl = sl + tl
        ctx.rounding = ROUND_CEILING
        sh = Decimal(1)
        th = Decimal(1)
        for k in range(1, 95):
            th = (th * uh) / Decimal(k)
            sh = sh + th
        rem_h = Decimal(2) * (th * uh) / Decimal(95)
        sh = sh + rem_h
        for _ in range(m):
            ctx.rounding = ROUND_FLOOR
            sl = sl * sl
            ctx.rounding = ROUND_CEILING
            sh = sh * sh
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        out_l = sl + Decimal(0)
        ctx.rounding = ROUND_CEILING
        out_h = sh + Decimal(0)
    if out_l > out_h:
        raise AssertionError("OUTWARD_EXP_INVERTED")
    return out_l, out_h


def _pow_ge1_bounds(
    a_l: Decimal, a_h: Decimal, p_l: Decimal, p_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    if a_l < Decimal(1) or p_l <= Decimal(0):
        raise ValueError("POW_GE1_DOMAIN_ERROR")
    ll, lh = _ln_pos_bounds(a_l, a_h, prec)
    zl, zh = _iv_mul(p_l, p_h, ll, lh, prec)
    return _exp_nonneg_bounds(zl, zh, prec)


def _atan_inv_int_bounds(
    m: int, terms: int = 110, prec: int = 135
) -> tuple[Decimal, Decimal]:
    if prec < 50 or m < 5:
        raise ValueError("ATAN_DOMAIN_ERROR")
    m2 = m * m
    with localcontext() as ctx:
        ctx.prec = prec + 20
        lo_acc = Decimal(0)
        hi_acc = Decimal(0)
        p_m = m
        for k in range(2 * terms + 1):
            den = Decimal((2 * k + 1) * p_m)
            if k % 2 == 0:
                ctx.rounding = ROUND_FLOOR
                t_l = Decimal(1) / den
                ctx.rounding = ROUND_CEILING
                t_h = Decimal(1) / den
                if k < 2 * terms:
                    ctx.rounding = ROUND_FLOOR
                    lo_acc = lo_acc + t_l
                ctx.rounding = ROUND_CEILING
                hi_acc = hi_acc + t_h
            else:
                ctx.rounding = ROUND_CEILING
                t_h = Decimal(1) / den
                ctx.rounding = ROUND_FLOOR
                t_l = Decimal(1) / den
                ctx.rounding = ROUND_FLOOR
                lo_acc = lo_acc - t_h
                ctx.rounding = ROUND_CEILING
                hi_acc = hi_acc - t_l
            p_m *= m2
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        out_l = lo_acc + Decimal(0)
        ctx.rounding = ROUND_CEILING
        out_h = hi_acc + Decimal(0)
    if out_l > out_h:
        raise AssertionError("OUTWARD_ATAN_INVERTED")
    return out_l, out_h


def _pi_bounds(prec: int = 135) -> tuple[Decimal, Decimal]:
    a5_l, a5_h = _atan_inv_int_bounds(5, 110, prec)
    a239_l, a239_h = _atan_inv_int_bounds(239, 45, prec)
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        out_l = Decimal(16) * a5_l - Decimal(4) * a239_h
        ctx.rounding = ROUND_CEILING
        out_h = Decimal(16) * a5_h - Decimal(4) * a239_l
    if not (out_l < out_h):
        raise AssertionError("OUTWARD_PI_INVERTED")
    return out_l, out_h


def _cos_0_to_pi_bounds(
    x_l: Decimal, x_h: Decimal, prec: int = 135
) -> tuple[Decimal, Decimal]:
    if prec < 50:
        raise ValueError("PREC_TOO_SMALL")

    def _cos_pt(x_v: Decimal, is_hi: bool) -> Decimal:
        x2_l, x2_h = _iv_mul(x_v, x_v, x_v, x_v, prec + 30)
        s_l = Decimal(1)
        s_h = Decimal(1)
        t_l = Decimal(1)
        t_h = Decimal(1)
        fact = 1
        last_h = Decimal(0)
        with localcontext() as ctx:
            ctx.prec = prec + 30
            for k in range(1, 65):
                fact *= (2 * k - 1) * (2 * k)
                t_l, t_h = _iv_mul(t_l, t_h, x2_l, x2_h, prec + 30)
                ctx.rounding = ROUND_FLOOR
                term_l = t_l / Decimal(fact)
                ctx.rounding = ROUND_CEILING
                term_h = t_h / Decimal(fact)
                last_h = term_h
                if k % 2 == 1:
                    ctx.rounding = ROUND_FLOOR
                    s_l = s_l - term_h
                    ctx.rounding = ROUND_CEILING
                    s_h = s_h - term_l
                else:
                    ctx.rounding = ROUND_FLOOR
                    s_l = s_l + term_l
                    ctx.rounding = ROUND_CEILING
                    s_h = s_h + term_h
            ctx.rounding = ROUND_FLOOR
            s_l = s_l - last_h
            ctx.rounding = ROUND_CEILING
            s_h = s_h + last_h
            ctx.prec = prec
            if is_hi:
                ctx.rounding = ROUND_CEILING
                return s_h + Decimal(0)
            ctx.rounding = ROUND_FLOOR
            return s_l + Decimal(0)

    out_l = _cos_pt(x_h, False)
    out_h = _cos_pt(x_l, True)
    if out_l > out_h:
        raise AssertionError("OUTWARD_COS_INVERTED")
    return out_l, out_h


def _cos_k_pi_over_n(
    k: int, n: int, pi_iv: tuple[Decimal, Decimal], prec: int = 135
) -> tuple[Decimal, Decimal]:
    k_mod = k % (2 * n)
    if k_mod > n:
        k_mod = 2 * n - k_mod
    if k_mod == 0:
        return Decimal(1), Decimal(1)
    if k_mod == n:
        return Decimal(-1), Decimal(-1)
    if 2 * k_mod == n:
        return Decimal(0), Decimal(0)
    fl, fh = _frac_bounds(Fraction(k_mod, n), prec)
    xl, xh = _iv_mul(fl, fh, pi_iv[0], pi_iv[1], prec)
    return _cos_0_to_pi_bounds(xl, xh, prec)


def verify_outward_calibration(
    swap_floor_ceil: bool = False,
    flip_denom_rounding: bool = False,
    corrupt_51d_denom: bool = False,
) -> dict[str, Any]:
    """Self-verify outward Decimal(135) enclosure across prec in {50, 80, 135}."""
    for pr in (50, 80, 135):
        lo_r, hi_r = _frac_bounds(Fraction(1, 3), pr, swap_round=swap_floor_ceil)
        if not (Fraction(lo_r) <= Fraction(1, 3) <= Fraction(hi_r)):
            raise AssertionError(f"OUTWARD_CAL_FRAC_FAIL: prec={pr}")
    ten50 = 10 ** 50
    x51_exact = Decimal("1." + "0" * 49 + "9")
    exact_q51 = Fraction(ten50, 2 * ten50 + 9)
    with localcontext() as ctx:
        ctx.prec = 50
        den_hi = _add_lo(ctx, x51_exact, Decimal(1)) if corrupt_51d_denom else _add_hi(ctx, x51_exact, Decimal(1))
        den_lo = _add_hi(ctx, x51_exact, Decimal(1)) if corrupt_51d_denom else _add_lo(ctx, x51_exact, Decimal(1))
        q51_lo = _div_lo(ctx, Decimal(1), den_hi)
        q51_hi = _div_hi(ctx, Decimal(1), den_lo)
    if not (q51_lo < q51_hi and Fraction(q51_lo) < exact_q51 < Fraction(q51_hi)):
        raise AssertionError("OUTWARD_CAL_51D_DENOM_FAIL")
    u_tiny = Fraction(1, 10 ** 40)
    x_tiny = Decimal("1." + "0" * 39 + "1")
    t_lo, t_hi = _ln_1_to_2_bounds(x_tiny, x_tiny, 135, swap_round=flip_denom_rounding)
    u2 = u_tiny * u_tiny
    u3 = u2 * u_tiny
    u4 = u3 * u_tiny
    u5 = u4 * u_tiny
    t_a = u_tiny - Fraction(u2, 2) + Fraction(u3, 3) - Fraction(u4, 4)
    t_b = t_a + Fraction(u5, 5)
    if not (Fraction(t_lo) <= t_a and t_b <= Fraction(t_hi)):
        raise AssertionError("OUTWARD_CAL_NEAR1_TAYLOR_FAIL")
    s33_l, s33_h = _sqrt_bounds(Decimal(33), Decimal(33), 135)
    if not (Fraction(s33_l) ** 2 < Fraction(33) < Fraction(s33_h) ** 2):
        raise AssertionError("OUTWARD_CAL_SQRT_FAIL")
    c2_l, c2_h = _cbrt_bounds(Decimal(2), Decimal(2), 135)
    if not (Fraction(c2_l) ** 3 < Fraction(2) < Fraction(c2_h) ** 3):
        raise AssertionError("OUTWARD_CAL_CBRT_FAIL")
    pi_iv = _pi_bounds(135)
    c3_l, c3_h = _cos_k_pi_over_n(1, 3, pi_iv, 135)
    if not (Fraction(c3_l) <= Fraction(1, 2) <= Fraction(c3_h)):
        raise AssertionError("OUTWARD_CAL_COS_FAIL")
    return {"precisions": [50, 80, 135], "ok": True}


# =============================================================================
# Section 2: Exact Rational Congruence PSD (SZ26 Lemma F.1) & Certificate Data
# =============================================================================

def psd_test_exact(mat: list[list[Fraction]]) -> tuple[bool, int]:
    """Exact rational PSD test via symmetric pivoting & Schur complement (SZ26 Lemma F.1)."""
    m = len(mat)
    a_mat = [[Fraction(mat[i][j]) for j in range(m)] for i in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            if a_mat[i][j] != a_mat[j][i]:
                return False, 0
    rank = 0
    for k in range(m):
        piv = -1
        for i in range(k, m):
            if a_mat[i][i] > 0:
                piv = i
                break
        if piv < 0:
            for i in range(k, m):
                for j in range(i, m):
                    if a_mat[i][j] != 0:
                        return False, rank
            return True, rank
        if piv != k:
            a_mat[k], a_mat[piv] = a_mat[piv], a_mat[k]
            for r in range(m):
                a_mat[r][k], a_mat[r][piv] = a_mat[r][piv], a_mat[r][k]
        rank += 1
        p = a_mat[k][k]
        for i in range(k + 1, m):
            aik = a_mat[i][k]
            if aik == 0:
                continue
            fac = Fraction(aik, p)
            for j in range(i, m):
                ajk = a_mat[j][k]
                if ajk != 0:
                    val = a_mat[i][j] - fac * ajk
                    a_mat[i][j] = val
                    a_mat[j][i] = val
    return True, rank


CO3_CLIQUES_28: tuple[tuple[int, int, int, int, int], ...] = (
    (79, 114, 122, 240, 271), (7, 65, 84, 181, 234), (4, 25, 58, 131, 151), (45, 143, 153, 200, 236),
    (3, 49, 81, 130, 241), (11, 60, 64, 158, 199), (35, 111, 166, 185, 244), (48, 121, 176, 194, 239),
    (18, 22, 93, 116, 257), (43, 150, 172, 184, 226), (12, 30, 39, 228, 235), (13, 55, 85, 182, 273),
    (77, 177, 198, 212, 224), (41, 105, 113, 216, 245), (28, 115, 124, 174, 259), (6, 27, 97, 146, 262),
    (37, 148, 169, 180, 227), (92, 125, 175, 250, 267), (19, 32, 90, 160, 223), (57, 104, 164, 205, 253),
    (63, 100, 144, 209, 265), (78, 137, 159, 225, 266), (50, 162, 171, 192, 221), (2, 36, 89, 132, 233),
    (71, 138, 168, 179, 269), (17, 69, 88, 190, 246), (33, 112, 128, 202, 249), (8, 23, 91, 110, 247),
)

SZ26_DUALS: dict[str, Any] = {
    "y_q": 24,
    "y_vals": (
        6361094, 666275, 901176, 7610948, 3965777, 4011, 8677, 3720085, 6370, 4013622,
        926526, 381668, 1883574, 245003, 1411, 146730, 274472, 519692, 32102, 189187,
        2068493, 7340, 3849261, 2069147, 56499, 3261735, 147649, 656490, 1339, 145063,
        1466840, 6172220, 6907807, 434175, 35471721,
    ),
    "yp_q": 12,
    "yp_vals": (
        99066851271, 2774502039, 1263828614, 2729316458, 141601340725, 26213726887, 3219747,
        1242258, 3270632, 23992309345, 944618, 1040251, 23836057320, 1407433,
        24447118707, 1207583154, 63156225, 62211041, 2222284556, 47093412, 59688,
        67259, 15584415, 24550, 7619594, 19357242, 1957893, 35204997,
        498032, 2889, 105523, 330382, 574447, 8682, 25619,
        9047577636, 33319446, 82058906, 29017216312, 8142740388, 799580, 1327748,
        9042426812, 835203, 10135339940, 31641444, 1779776, 429079804, 1190715,
        24001, 360580, 566794, 6400047, 24362, 115422, 16838687649,
        7781814, 28805121826, 14979236644, 4990894, 18724028714, 62082043, 370881391,
        182281, 5616228, 31880848867, 93993690866, 104728178167, 536610054, 1547784497286,
    ),
    "yT_q": 12,
    "yT_vals": (
        4242410, 4834178, 6444491, 10744262, 1905038, 3025580, 7599833, 1649575, 8148568, 12723968,
        2094, 1643, 350113, 1618, 629111, 1324642, 534, 64819, 163762, 24167,
        6652075, 4270490, 5286456, 12912, 2452684, 5587422, 19818, 3195, 800081, 203971,
        23438137, 4543098, 5484896, 4037520, 202459478,
    ),
}

COP_GRAMS: dict[str, Any] = {
    "M_star": {
        "grid": 1000,
        "common_den": 56610000,
        "Q_upper": (
            (1003, 1619, 648, -321, -342, -684, -3434, -1751, -2896, -2567, 771, 166, -4, -2694, -20, 3451, 1706, -644, -54, -1055, -5255, -5386, -4904, -5083, 1094, 791, 599, -6346, -214, 1003, -350, -150, -342, -1864, -3299, -2162, -2774, 433, 474, 387, -3362, -140, 649, 505, -299, 847, 986, -755, 1641, -85, -324, -196, 1657, 89, 6256, -314, 429, -437, 2116, 2379, -544, 72, 722, 2772, -126, 1003, 2695, 1053, 3154, 604, -690, 99, 102, 1094, -46, 12598, 5253, 8771, 6078, -2737, -410, 10, 7900, 27, 11682, 5050, 6642, -1086, -1783, -1757, 10555, 566, 21046, 10782, -2251, -186, 534, 9880, -87, 16003, -1783, -725, 229, 10274, 130, 913, -220, -383, -1121, 93, 648, 669, -2473, -200, 812, -1904, -223, 15659, 664, 66,),
            (776, 637, 653, -2771, 360, 602, 114, -2437, 481, 3847, -1486, 752, 10256, -1781, 3253,),
            (656, 232, -631, -2383, 114, 4517, -285, -154, 244, 611, 2280, -113, 8865, -381, 31,),
            (4240, 2052, 931, 351, 43, 4314, 224, 574, -73, 4642, 846, -267, 4136, 138, 33,),
            (881, 570, -1255, -3222, -261, 378, -795, -2102, -166, 1864, 4544, 551, 11857, 850, 1605,),
            (456, 518, -672, -2176, -88, 611, -903, -2557, -109, 4528, 3732, 275, 10730, 455, 25,),
            (1411, -713, -2132, -4370, -1411, 3895, 741, 3791, 2560, 3706, 5383, 2951, 18449, 5914, 10633,),
            (1995,),
            (971, 299, -1340, -1094, 605, 1293, -204, -1462, 10, 1937, 1503, -913, 5646, -779, 453,),
            (2701, 418, 655, -1415, -120, 566, 255, -2037, -142, 1262, -544, -100, 7471, 502, 38,),
            (1172, -589, -1199, -549, 273, 3257, 1086, 1289, -377, 1310, 811, -319, 7905, -207, 85,),
            (1817,),
            (2610, 193, 107, 480, -347, 1622, -3001, -4250, -1025, 8260, 5794, 2464, 13465, 2082, 810,),
            (1202,),
            (1609,),
            (2989,),
        ),
    },
    "M6_irred": {
        "grid": 1000,
        "common_den": 56610000,
        "Q_upper": (
            (1003, -104, -10, -236, 12, 54, -203, -19, 362, 37, -199, 153, -224, -63, -163, -222, -109, 84, 116, -160, -32, 2112, 772, 437, 948, 178, -778, -446, -634, -344, -2512, -3088, -333, -1545, -723, 217, 713, 79, -147, -1744, 13, 1003, 621, 1635, 638, -428, -375, -172, -651, -2054, -3462, -1842, -3000, -2325, -34, 779, 196, 65, -2702, -38, 1643, 1427, 727, -55, -165, -341, -563, -2289, -2236, -2664, -1816, -1085, -234, 263, 567, 588, -3250, -162, 3370, 1651, -334, -727, 135, -1025, -4120, -5310, -5339, -5113, -4781, -228, 1075, 739, 630, -6106, -212, 1003, -178, -388, -80, -341, -2086, -1830, -3388, -2056, -2562, -87, 405, 475, 454, -3332, -148, 2938, -68, 1714, 433, 1853, 1293, 121, 3125, 1354, -70, -600, -12, 203, 1726, -44, 808, 298, -357, 778, 1105, 1173, -842, 1579, -29, -138, -368, -260, 1917, 106, 6698, -228, 1300, 9, -671, 2375, 1987, -197, -551, -96, 433, 3243, -80, 1003, 1187, 2497, 1100, 3455, 606, -27, -654, 102, 104, 1007, -42, 12657, 6043, 5679, 8344, 9169, 913, -1745, -539, -90, 7629, 108, 12852, 5636, 9017, 5107, -340, -2750, -479, -113, 7800, 78, 12416, 4842, 5757, -75, -933, -1819, -1975, 10668, 601, 21136, 10464, 1227, -2483, -315, 187, 9740, -32, 16003, 1752, -1885, -755, -94, 10158, 151, 1388, 303, -202, -226, 918, 54, 1031, -258, -437, -1064, 102, 652, 688, -2583, -200, 816, -2228, -225, 16073, 711, 66,),
            (2222, -36, 368, 124, -1037, -21, 469, 501, -414, -1889, 209, 969, -239, -2574, 105, 508, 1340, -298, 9002, -687, 312,),
            (2485, 470, 135, 241, -1020, -20, 937, 579, 328, -2554, -49, 559, 169, -2227, -59, 2202, -769, 22, 9186, 224, 10,),
            (1465, 482, 352, 594, -1858, 403, 743, 687, 585, -2855, 428, 712, 176, -2793, 433, 3918, -1390, 1000, 11339, -1833, 2786,),
            (2420, 51, 580, -496, 752, 135, 710, -107, -846, -1347, 149, 3482, 8, 812, 56, 1148, 1158, -221, 7434, -56, 49,),
            (1283, -47, 274, 24, 151, -18, 764, 114, -743, -2662, 144, 4271, -149, 35, 169, 727, 2587, -142, 9387, -481, 35,),
            (1783, 1311, 1629, 760, 658, -28, 4439, 1962, 937, 611, 44, 4174, 1, 727, -110, 4470, 758, -246, 4610, 219, 43,),
            (2026,),
            (2412, -581, -411, 1086, 2345, 520, 664, 402, -1449, -2749, -577, 533, -919, -2330, -608, 3803, 5590, 1254, 13676, 2965, 768,),
            (1994, -281, -348, 305, 948, 550, 938, 715, -1319, -3591, -303, 585, -997, -2750, -213, 1867, 5060, 447, 13799, 1024, 1447,),
            (1929, -369, -269, 484, 1163, -46, 622, 689, -851, -2755, -70, 789, -1066, -3136, -89, 4440, 4087, 245, 12499, 344, 21,),
            (60,),
            (2783, -1489, 1710, 1648, 5015, 2386, 1792, -837, -2157, -5329, -1758, 4172, 568, 3798, 2571, 3103, 5336, 2979, 19086, 5970, 11321,),
            (5,),
            (917,),
            (2803,),
            (2457, 301, 87, 68, -301, -121, 910, 117, -649, -1373, 44, 303, 93, -1111, -65, 660, 410, -98, 5248, 162, 30,),
            (1764, 177, 362, -193, -423, 67, 956, 175, -1321, -1034, 563, 1554, -317, -1441, 279, 1917, 1669, -869, 5696, -876, 434,),
            (1705, 440, -53, -8, 25, 7, 2790, 416, 681, -1415, -120, 563, 315, -2079, -137, 1547, -645, -136, 7920, 485, 38,),
            (1095,),
            (1041, -177, 268, 235, 481, -74, 1040, -705, -1132, -491, 265, 3415, 1208, 1358, -410, 1305, 827, -324, 8313, -235, 88,),
            (5,),
            (517,),
            (1913,),
            (2097, 110, -1081, 1673, 3050, 510, 2617, 102, 249, 483, -279, 1679, -3069, -4447, -931, 9040, 5998, 2417, 13698, 1854, 717,),
            (1538,),
            (2,),
            (855,),
            (1056,),
            (2169,),
            (2818,),
        ),
    },
    "N6": {
        "eps_num": 1,
        "eps_den": 500,
        "grid": 1000,
        "common_den": 56610000,
        "dual_y_int": (
            29807, 30359, 37767, 54909, 13488, 19975, 32333, 12641, 21976, 24797,
            151, 634, 3037, 1213, 4180, 19858, 1167, 2210, 30094, 54431,
            598, 1, 3, 1, 1, 2854, 154, 1, 5009, 10188,
            167, 1, 899, 2174, 556, 53125, 32308, 26946, 6854, 11940,
            15114, 780, 11, 13796, 34114, 3965, 3, 2084, 10161, 4002,
            173709, 62966, 9628, 83928, 50078, 1000000,
        ),
        "Q_upper": (
            (1002, -364, -446, 622, 113, 81, 484, -315, 279, -170, 250, -410, -257, -60, -118, 255, -550, 133, 36, 646, -78, 1558, -276, -575, -472, -106, 322, 659, 77, 506, -258, -1434, -2453, -1461, -1206, -151, -136, -39, 81, -302, 42, 1002, -896, -230, -467, -164, 736, -114, 50, -461, 52, 628, 975, 431, -256, 506, -436, -84, -197, 42, 2620, -576, 739, 543, -769, 439, -242, 841, 744, -336, -2359, 120, 569, -790, 691, 542, -781, -52, 1401, -250, -726, -675, -257, -84, 49, 799, 1057, 1586, 193, -67, 257, -204, -184, 264, -6, 1002, -216, -908, -193, -538, 933, 688, 1646, 480, 834, 376, -303, 618, -300, 1491, -103, 3280, 638, 330, 219, 29, -228, -242, -2152, -808, 353, -610, -208, 775, -1254, -37, 2211, -356, 839, -270, -176, -1566, -766, -467, -286, 283, -727, 246, -831, 50, 982, -148, -600, -1518, -2011, -949, -768, -79, -266, 146, 253, -984, 62, 1002, -1646, -1512, -2630, -2681, -1676, -350, 62, -308, 580, -2559, 158, 12931, 8174, 7316, 4920, 7621, 994, 534, 132, -1929, 10802, -704, 13302, 9163, 6830, 7161, 754, 1242, -196, -1806, 8890, -572, 17504, 8590, 7321, 1149, 953, 195, -2277, 10593, -656, 14396, 4430, 532, 1004, -398, -2602, 9642, -513, 16002, 599, 631, 675, -1939, 7426, -450, 822, -734, 0, 323, 422, -156, 1104, -132, -671, 1094, 67, 633, -248, 545, -1, 1208, -3790, 107, 15970, -787, 64,),
            (1135, -927, 349, 562, -89, -237, 959, -605, -18, 66, 165, 628, -549, 227, -30, 1315, -518, -175, 6955, -45, 56,),
            (1323, -922, 175, 732, 114, -312, 1191, -867, -104, -663, -86, 1090, -654, 786, 324, 1519, -234, -197, 6198, 518, 304,),
            (415, -530, 407, -119, -754, 20, 867, -827, 452, 133, -54, 909, -622, 759, 63, 552, -1495, -42, 9416, -8, 10,),
            (1745, -630, -181, 239, -713, -60, 891, -521, -549, 51, 61, 752, -239, 653, -55, 2274, -604, -14, 5511, -534, 65,),
            (914, -599, 147, 223, -503, 62, 1095, -944, 411, 916, 261, 1203, -882, 360, -468, 890, -1495, 379, 9452, -613, 2713,),
            (207, -388, 379, -213, -108, 47, 905, -723, 218, 1371, -171, 794, -547, 447, 50, 705, -2366, 111, 13273, -894, 70,),
            (2,),
            (3747, 1688, 1881, 353, 4399, -586, 5498, 2770, 885, 4739, -355, 5691, 1173, 4981, -175, 2865, 2255, -47, 19007, -333, 112,),
            (4259, 2429, 1024, -1216, 5083, 104, 4721, 561, -1419, 4241, 397, 1256, -1091, 1359, 172, 1154, -1704, -206, 20502, 2049, 288,),
            (4708, 2230, 703, -1752, 5256, 1019, 2454, -72, -1096, 4845, 421, 955, -860, 1160, 240, 1526, -4653, -327, 19606, 447, 291,),
            (3010,),
            (2295, 739, 265, -595, 3082, -160, 1783, -513, -225, 3323, -242, 793, -686, 1246, 36, 969, -3416, 91, 16748, -720, 45,),
            (1730,),
            (1944,),
            (2,),
            (1099, -907, 284, 504, 472, -196, 981, -583, -235, 89, 123, 761, -399, 94, -13, 1437, -963, -78, 4614, -264, 46,),
            (1855, -912, -273, 150, 385, -445, 1137, -803, 232, 496, 83, 1438, -608, -321, 229, 1650, -737, -68, 4598, -352, 139,),
            (1174, -852, -224, 35, 461, 43, 1353, -617, 717, 181, -505, 947, -976, -21, 500, 1194, -980, -488, 5791, -285, 310,),
            (2,),
            (1105, 85, -490, 527, -722, -74, 2181, -411, 270, -338, -33, 1475, -1014, 28, 229, 988, -1589, -85, 8732, -415, 59,),
            (868,),
            (818,),
            (3,),
            (1052, 456, -205, -215, 3078, -315, 2460, 315, -552, 3428, -291, 1446, -1224, 2130, 21, 1223, -3267, 110, 15557, -1098, 107,),
            (2,),
            (2057,),
            (829,),
            (2,),
            (2,),
            (2,),
        ),
    },
}


# =============================================================================
# Section 3: Theorem 1.1 — Sub-112 Separators, Min-SRG Proof & 8-SRG Atlas
# =============================================================================

def verify_srg_masks(
    masks: list[int], v: int, k: int, lam: int, mu: int, name: str
) -> None:
    if len(masks) != v:
        raise AssertionError(f"SRG_VERIFY_SIZE_FAIL: {name}")
    for i in range(v):
        if ((masks[i] >> i) & 1) != 0:
            raise AssertionError(f"SRG_VERIFY_LOOP_FAIL: {name} v={i}")
        if masks[i].bit_count() != k:
            raise AssertionError(f"SRG_VERIFY_DEG_FAIL: {name} v={i}")
    for i in range(v):
        mi = masks[i]
        for j in range(i + 1, v):
            adj = (mi >> j) & 1
            if ((masks[j] >> i) & 1) != adj:
                raise AssertionError(f"SRG_VERIFY_SYM_FAIL: {name} ({i},{j})")
            cn = (mi & masks[j]).bit_count()
            target_cn = lam if adj else mu
            if cn != target_cn:
                raise AssertionError(f"SRG_VERIFY_A2_FAIL: {name} ({i},{j})")


def build_q53() -> list[int]:
    pts: list[tuple[int, ...]] = []
    for n in range(1, 729):
        x: list[int] = []
        t = n
        for _ in range(6):
            x.append(t % 3)
            t //= 3
        first = 0
        for c in x:
            if c != 0:
                first = c
                break
        if first != 1:
            continue
        if sum(c * c for c in x) % 3 == 0:
            pts.append(tuple(x))
    if len(pts) != 112:
        raise AssertionError(f"Q53_COUNT_FAIL: {len(pts)}")
    masks = [0] * 112
    for i in range(112):
        xi = pts[i]
        for j in range(i + 1, 112):
            xj = pts[j]
            if sum(xi[d] * xj[d] for d in range(6)) % 3 == 0:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
    return masks


def build_golay_family() -> dict[str, list[int]]:
    nqr11 = {0, 2, 6, 7, 8, 10}
    gen = [0] * 12
    gen[0] = (1 << 23) | ((1 << 11) - 1)
    for r in range(11):
        p_row = 1 << 11
        for c in range(11):
            if (c - r) % 11 in nqr11:
                p_row |= 1 << (10 - c)
        gen[r + 1] = (1 << (22 - r)) | p_row
    code = [0]
    for g in gen:
        code.extend([cw ^ g for cw in code])
    octads = [cw for cw in code if cw.bit_count() == 8]
    if len(octads) != 759:
        raise AssertionError("GOLAY_OCTADS_FAIL")
    heptads = [cw & ((1 << 23) - 1) for cw in octads if (cw >> 23) & 1]
    if len(heptads) != 253:
        raise AssertionError("GOLAY_HEPTADS_FAIL")
    witt = [0] * 253
    for i in range(253):
        hi = heptads[i]
        for j in range(i + 1, 253):
            if (hi & heptads[j]).bit_count() == 1:
                witt[i] |= 1 << j
                witt[j] |= 1 << i
    hexads = [h & ((1 << 22) - 1) for h in heptads if (h >> 22) & 1]
    b176_blocks = [h for h in heptads if not ((h >> 22) & 1)]
    if len(hexads) != 77 or len(b176_blocks) != 176:
        raise AssertionError("GOLAY_SPLIT_FAIL")
    b176 = [0] * 176
    for i in range(176):
        bi = b176_blocks[i]
        for j in range(i + 1, 176):
            if (bi & b176_blocks[j]).bit_count() == 1:
                b176[i] |= 1 << j
                b176[j] |= 1 << i
    hs = [0] * 100
    for p in range(22):
        hs[0] |= 1 << (1 + p)
        hs[1 + p] |= 1
    for i, h in enumerate(hexads):
        u = 23 + i
        for p in range(22):
            if (h >> p) & 1:
                hs[1 + p] |= 1 << u
                hs[u] |= 1 << (1 + p)
        for j in range(i + 1, 77):
            if (h & hexads[j]) == 0:
                v = 23 + j
                hs[u] |= 1 << v
                hs[v] |= 1 << u
    mcl = [0] * 275
    for p in range(22):
        for i, h in enumerate(hexads):
            if not ((h >> p) & 1):
                mcl[p] |= 1 << (22 + i)
                mcl[22 + i] |= 1 << p
        for i, b in enumerate(b176_blocks):
            if (b >> p) & 1:
                mcl[p] |= 1 << (99 + i)
                mcl[99 + i] |= 1 << p
    for i, h in enumerate(hexads):
        for j in range(i + 1, 77):
            if (h & hexads[j]) == 0:
                mcl[22 + i] |= 1 << (22 + j)
                mcl[22 + j] |= 1 << (22 + i)
        for j, b in enumerate(b176_blocks):
            if (h & b).bit_count() == 3:
                mcl[22 + i] |= 1 << (99 + j)
                mcl[99 + j] |= 1 << (22 + i)
    for i in range(176):
        mcl[99 + i] |= b176[i] << 99
    non_nb0 = [u for u in range(1, 275) if not ((mcl[0] >> u) & 1)]
    if len(non_nb0) != 162:
        raise AssertionError("SUB_MCL_SIZE_FAIL")
    sub_mcl = [0] * 162
    for i, u in enumerate(non_nb0):
        mu_m = mcl[u]
        for j in range(i + 1, 162):
            if (mu_m >> non_nb0[j]) & 1:
                sub_mcl[i] |= 1 << j
                sub_mcl[j] |= 1 << i
    s_mask = 0
    for clq in CO3_CLIQUES_28:
        for ia in range(5):
            va = clq[ia]
            if (s_mask >> va) & 1:
                raise AssertionError("CO3_CLIQUE_OVERLAP_FAIL")
            for ib in range(ia + 1, 5):
                if not ((mcl[va] >> clq[ib]) & 1):
                    raise AssertionError("CO3_NOT_A_5CLIQUE_FAIL")
        for va in clq:
            s_mask |= 1 << va
    if s_mask.bit_count() != 140:
        raise AssertionError("CO3_SWITCH_SET_SIZE_FAIL")
    co3 = [0] * 276
    all276 = (1 << 276) - 1
    comp_s = all276 ^ s_mask
    for i in range(275):
        m = mcl[i]
        if (s_mask >> i) & 1:
            m = (m & s_mask) | ((~m) & comp_s)
        else:
            m = (m & comp_s) | ((~m) & s_mask)
        m &= ~(1 << i)
        co3[i] = m
    co3[275] = s_mask
    return {
        "Witt_M23": witt, "B176": b176, "Higman-Sims": hs,
        "McLaughlin": mcl, "sub-McL": sub_mcl, "Co_3": co3,
    }


def build_hosi_175() -> list[int]:
    edges: list[tuple[int, int]] = []
    adj50 = [0] * 50

    def _add(u: int, v: int) -> None:
        a, b = (u, v) if u < v else (v, u)
        edges.append((a, b))
        adj50[a] |= 1 << b
        adj50[b] |= 1 << a

    for i in range(5):
        for k in range(5):
            _add(5 * i + k, 5 * i + (k + 1) % 5)
            _add(25 + 5 * i + k, 25 + 5 * i + (k + 2) % 5)
    for i in range(5):
        for j in range(5):
            for k in range(5):
                _add(5 * i + k, 25 + 5 * j + (i * j + k) % 5)
    if len(edges) != 175:
        raise AssertionError("HOSI_50_EDGE_COUNT_FAIL")
    verify_srg_masks(adj50, 50, 7, 0, 1, "HoSi_50")
    masks = [0] * 175
    for a in range(175):
        u1, v1 = edges[a]
        au, av = adj50[u1], adj50[v1]
        for b in range(a + 1, 175):
            u2, v2 = edges[b]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                continue
            cross = ((au >> u2) & 1) + ((au >> v2) & 1) + ((av >> u2) & 1) + ((av >> v2) & 1)
            if cross == 1:
                masks[a] |= 1 << b
                masks[b] |= 1 << a
    return masks


def build_bvls_243() -> list[int]:
    g0 = (1, 0, 1, 2, 2, 2, 1, 0, 0, 0, 0)
    gens = [g0[-s:] + g0[:-s] for s in range(5)]
    words: list[tuple[int, ...]] = [(0,) * 11]
    for g in gens:
        nxt: list[tuple[int, ...]] = []
        for w in words:
            nxt.append(w)
            nxt.append(tuple((w[i] + g[i]) % 3 for i in range(11)))
            nxt.append(tuple((w[i] + 2 * g[i]) % 3 for i in range(11)))
        words = nxt
    if len(words) != 243:
        raise AssertionError("BVLS_CODE_SIZE_FAIL")
    w_idx = {w: i for i, w in enumerate(words)}
    wt9 = [w for w in words if sum(1 for c in w if c != 0) == 9]
    wt6 = [w for w in words if sum(1 for c in w if c != 0) == 6]
    if len(wt9) != 110 or len(wt6) != 132:
        raise AssertionError("BVLS_WEIGHT_DIST_FAIL")
    masks = [0] * 243
    for i, u in enumerate(words):
        m = 0
        for d in wt9:
            v = tuple((u[t] + d[t]) % 3 for t in range(11))
            m |= 1 << w_idx[v]
        masks[i] = m
    return masks


def srg_o1_o2_bounds(
    v: int, k: int, r: int, s: int, g: int, prec: int = 135
) -> tuple[tuple[Decimal, Decimal], tuple[Decimal, Decimal]]:
    a1_l, a1_h = _frac_bounds(Fraction(k - r, r), prec)
    a2_l, a2_h = _frac_bounds(Fraction(r - s, r), prec)
    s1_l, s1_h = _sqrt_bounds(a1_l, a1_h, prec)
    s2_l, s2_h = _sqrt_bounds(a2_l, a2_h, prec)
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        num1_l = s1_l + Decimal(g) * s2_l
        o1_l = (num1_l * num1_l) / Decimal(v)
        ctx.rounding = ROUND_CEILING
        num1_h = s1_h + Decimal(g) * s2_h
        o1_h = (num1_h * num1_h) / Decimal(v)
    b1_l, b1_h = _frac_bounds(Fraction((k - r) ** 2, r * r), prec)
    b2_l, b2_h = _frac_bounds(Fraction((r - s) ** 2, r * r), prec)
    c1_l, c1_h = _cbrt_bounds(b1_l, b1_h, prec)
    c2_l, c2_h = _cbrt_bounds(b2_l, b2_h, prec)
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        num2_l = c1_l + Decimal(g) * c2_l
        o2_l = (num2_l * num2_l * num2_l) / Decimal(v * v)
        ctx.rounding = ROUND_CEILING
        num2_h = c1_h + Decimal(g) * c2_h
        o2_h = (num2_h * num2_h * num2_h) / Decimal(v * v)
    return (o1_l, o1_h), (o2_l, o2_h)


def srg_op_bounds(
    v: int, k: int, r: int, s: int, g: int, p_frac: Fraction, prec: int = 135
) -> tuple[Decimal, Decimal]:
    q_f = Fraction(p_frac, p_frac + 1)
    a1_l, a1_h = _frac_bounds(Fraction(k - r, r), prec)
    a2_l, a2_h = _frac_bounds(Fraction(r - s, r), prec)
    q_l, q_h = _frac_bounds(q_f, prec)
    p1_l, p1_h = _frac_bounds(p_frac + 1, prec)
    p_l, p_h = _frac_bounds(p_frac, prec)
    t1_l, t1_h = _pow_ge1_bounds(a1_l, a1_h, q_l, q_h, prec)
    t2_l, t2_h = _pow_ge1_bounds(a2_l, a2_h, q_l, q_h, prec)
    gt2_l, gt2_h = _iv_scale_int(g, t2_l, t2_h, prec)
    sm_l, sm_h = _iv_add(t1_l, t1_h, gt2_l, gt2_h, prec)
    num_l, num_h = _pow_ge1_bounds(sm_l, sm_h, p1_l, p1_h, prec)
    den_l, den_h = _pow_ge1_bounds(Decimal(v), Decimal(v), p_l, p_h, prec)
    return _iv_div(num_l, num_h, den_l, den_h, prec)


def srg_sep_exact_int(v: int, k: int, r: int, s: int, g: int) -> bool:
    rhs = Fraction(-v * v * s * r, k - s) - Fraction((k - r) + g * g * (r - s), 1)
    if rhs <= 0:
        return False
    return Fraction(4 * g * g * (k - r) * (r - s), 1) < rhs * rhs


def verify_thm1_sub112_and_srg_atlas(
    corrupt_srg: str = "",
    corrupt_v120: str = "",
    corrupt_h109: str = "",
) -> dict[str, Any]:
    q53 = build_q53()
    golay = build_golay_family()
    hosi175 = build_hosi_175()
    bvls243 = build_bvls_243()

    built_map: dict[str, list[int]] = {
        "Q^-(5,3)": q53, "sub-McL": golay["sub-McL"], "HoSi_175": hosi175,
        "B176": golay["B176"], "BvLS_243": bvls243, "Witt_M23": golay["Witt_M23"],
        "McLaughlin": golay["McLaughlin"], "Co_3": golay["Co_3"],
    }
    if corrupt_srg in built_map:
        built_map[corrupt_srg] = list(built_map[corrupt_srg])
        built_map[corrupt_srg][0] ^= 1 << 1
        built_map[corrupt_srg][1] ^= 1

    srg8_specs = (
        ("Q^-(5,3)", 112, 30, 2, 10, 2, -10, 90, 21),
        ("sub-McL", 162, 56, 10, 24, 2, -16, 140, 21),
        ("HoSi_175", 175, 72, 20, 36, 2, -18, 153, 21),
        ("B176", 176, 70, 18, 34, 2, -18, 154, 21),
        ("BvLS_243", 243, 110, 37, 60, 2, -25, 220, 22),
        ("Witt_M23", 253, 112, 36, 60, 2, -26, 230, 22),
        ("McLaughlin", 275, 112, 30, 56, 2, -28, 252, 22),
        ("Co_3", 276, 140, 58, 84, 2, -28, 252, 23),
    )
    srg8_rows: list[dict[str, Any]] = []
    mcl_cor11_iv6 = ("", "")
    for name, v, k, lam, mu, r, s, f, g in srg8_specs:
        verify_srg_masks(built_map[name], v, k, lam, mu, name)
        if not (r + s == lam - mu and r * s == mu - k and 1 + f + g == v and k + f * r + g * s == 0):
            raise AssertionError(f"SRG_EIG_ALGEBRA_FAIL: {name}")
        th = Fraction(-v * s, k - s)
        th_l, _ = _frac_bounds(th, 135)
        (o1_l, o1_h), (o2_l, o2_h) = srg_o1_o2_bounds(v, k, r, s, g, 135)
        if not (o1_h < th_l and srg_sep_exact_int(v, k, r, s, g)):
            raise AssertionError(f"SRG_SEP_FAIL: {name}")
        if name == "BvLS_243":
            bvls_num = (6 + 66) * (6 + 66) * 3
            if corrupt_srg == "bvls_exact32":
                bvls_num += 1
            if Fraction(bvls_num, 2 * 243) != Fraction(32, 1):
                raise AssertionError("BVLS243_EXACT32_FAIL")
            if not (Fraction(o1_l) <= Fraction(32, 1) <= Fraction(o1_h)):
                raise AssertionError("BVLS243_ENCLOSURE_FAIL")
        if name == "McLaughlin":
            s33_l, s33_h = _sqrt_bounds(Decimal(33), Decimal(33), 135)
            d4_l, d4_h = _iv_scale_int(4, s33_l, s33_h, 135)
            den_l, den_h = _iv_add(Decimal(133), Decimal(133), d4_l, d4_h, 135)
            om_l, om_h = _iv_div(Decimal(1375), Decimal(1375), den_l, den_h, 135)
            if not (om_l > Decimal(5)):
                raise AssertionError("MCL_COR11_FAIL")
            mcl_cor11_iv6 = (_fmt_dn(om_l, 6), _fmt_up(om_h, 6))
        srg8_rows.append({
            "name": name, "v": v, "k": k, "lam": lam, "mu": mu,
            "r": r, "s": s, "f": f, "g": g, "haemers_rk": g + 1,
            "theta": th,
            "o1_iv6": (_fmt_dn(o1_l, 6), _fmt_up(o1_h, 6)),
            "o2_iv6": (_fmt_dn(o2_l, 6), _fmt_up(o2_h, 6)),
        })

    hs_masks = list(golay["Higman-Sims"])
    if corrupt_srg == "Higman-Sims":
        hs_masks[0] ^= 1 << 1
        hs_masks[1] ^= 1
    verify_srg_masks(hs_masks, 100, 22, 0, 6, "Higman-Sims")
    (hs_o1_l, hs_o1_h), _ = srg_o1_o2_bounds(100, 22, 2, -8, 22, 135)
    hs_th_l, hs_th_h = _frac_bounds(Fraction(80, 3), 135)
    if not (hs_o1_l > hs_th_h):
        raise AssertionError("HS_CLOSEST_MISS_FAIL")
    hs_rat_l, hs_rat_h = _iv_div(hs_o1_l, hs_o1_h, hs_th_l, hs_th_h, 135)
    hs_d_l, hs_d_h = _iv_sub(hs_rat_l, hs_rat_h, Decimal(1), Decimal(1), 135)
    hs_p_l, hs_p_h = _iv_scale_int(100, hs_d_l, hs_d_h, 135)
    hs_miss_pct = (_fmt_dn(hs_p_l, 2), _fmt_up(hs_p_h, 2))
    if hs_miss_pct != ("2.79", "2.80"):
        raise AssertionError(f"HS_MISS_PCT_FAIL: {hs_miss_pct}")

    n_feas_120_int = 0
    n_feas_120_conf = 0
    sep_120: list[tuple[int, int, int, int]] = []
    sep_1000: list[tuple[int, int, int, int, int, int, int, int]] = []
    v_cap = 111 if corrupt_v120 == "drop_112" else 1000
    for v in range(5, v_cap + 1):
        for k in range(2, v - 1):
            rem = v - k - 1
            step = k // math.gcd(k, rem)
            for mu in range(step, k, step):
                lam = k - 1 - (mu * rem) // k
                if lam < 0 or lam >= k:
                    continue
                disc = (lam - mu) * (lam - mu) + 4 * (k - mu)
                sq = math.isqrt(disc)
                if sq * sq != disc:
                    if v <= 120 and (v - 1) % 2 == 0 and 2 * k + (v - 1) * (lam - mu) == 0:
                        n_feas_120_conf += 1
                    continue
                if (lam - mu + sq) % 2 != 0:
                    continue
                r = (lam - mu + sq) // 2
                s = (lam - mu - sq) // 2
                if r <= 0 or s >= 0:
                    continue
                if (-k - (v - 1) * s) % (r - s) != 0:
                    continue
                f = (-k - (v - 1) * s) // (r - s)
                g = (v - 1) - f
                if f <= 0 or g <= 0:
                    continue
                if (r + 1) * (k + r + 2 * r * s) > (k + r) * (s + 1) * (s + 1):
                    continue
                if (s + 1) * (k + s + 2 * r * s) > (k + s) * (r + 1) * (r + 1):
                    continue
                if v > f * (f + 3) // 2 or v > g * (g + 3) // 2:
                    continue
                if v <= 120:
                    n_feas_120_int += 1
                if srg_sep_exact_int(v, k, r, s, g):
                    if v <= 120:
                        sep_120.append((v, k, lam, mu))
                    sep_1000.append((v, k, lam, mu, r, s, f, g))
    if corrupt_v120 == "bad_count":
        n_feas_120_int += 1
    if n_feas_120_int != 176 or n_feas_120_conf != 25 or sep_120 != [(112, 30, 2, 10)]:
        raise AssertionError("V120_MIN_SRG_FAIL")
    sep_le319 = [t for t in sep_1000 if t[0] <= 319]
    sep_320_1000 = [t for t in sep_1000 if t[0] >= 320]
    exp_8 = [(r["v"], r["k"], r["lam"], r["mu"], r["r"], r["s"], r["f"], r["g"]) for r in srg8_rows]
    if len(sep_1000) != 60 or sep_le319 != exp_8 or len(sep_320_1000) != 52:
        raise AssertionError("V1000_CATALOG_FAIL")
    if not any(t[:4] == (324, 57, 0, 12) for t in sep_320_1000):
        raise AssertionError("MISSING_324_TUPLE")
    if not any(t[:4] == (325, 68, 3, 17) for t in sep_320_1000):
        raise AssertionError("MISSING_325_TUPLE")

    for i in range(112):
        mi = q53[i]
        for j in range(112):
            aij = (mi >> j) & 1
            lhs = 12 * (3 if i == j else (0 if aij else 1))
            a2_ij = 30 if i == j else (mi & q53[j]).bit_count()
            rhs = a2_ij - 4 * aij + (4 if i == j else 0) + 2
            if corrupt_h109 == "gram_id" and i == 0 and j == 0:
                rhs += 1
            if lhs != rhs:
                raise AssertionError("Q53_GRAM_IDENTITY_FAIL")

    (q53_o1_l, q53_o1_h), _ = srg_o1_o2_bounds(112, 30, 2, -10, 21, 135)
    del_specs = (
        ("H109_I3", 0, (0, 1, 2), Fraction(2973, 109)),
        ("H109_K2_K1", 1, (0, 1, 4), Fraction(8917, 327)),
        ("H109_P3", 2, (0, 1, 8), Fraction(8915, 327)),
        ("H109_K3", 3, (0, 5, 9), Fraction(2971, 109)),
    )
    h109_rows: list[dict[str, Any]] = []
    for hid, exp_ec, del_v, exp_lb in del_specs:
        a_v, b_v, c_v = del_v
        ec = ((q53[a_v] >> b_v) & 1) + ((q53[a_v] >> c_v) & 1) + ((q53[b_v] >> c_v) & 1)
        if ec != exp_ec:
            raise AssertionError(f"H109_EDGE_COUNT_FAIL: {hid}")
        rem_set = {a_v, b_v, c_v}
        keep = [u for u in range(112) if u not in rem_set]
        m109 = [
            [Fraction(3) if i == j else (Fraction(0) if ((q53[keep[i]] >> keep[j]) & 1) else Fraction(1)) for j in range(109)]
            for i in range(109)
        ]
        if corrupt_h109 == hid:
            m109[0][0] = Fraction(-1)
        ok_psd, rk_psd = psd_test_exact(m109)
        if not ok_psd or rk_psd != 22:
            raise AssertionError(f"H109_PSD_FAIL: {hid}")
        lb_f = Fraction(sum(m109[i][j] for i in range(109) for j in range(109)), 3 * 109)
        if lb_f != exp_lb:
            raise AssertionError(f"H109_LB_FAIL: {hid}")
        lb_l, lb_h = _frac_bounds(lb_f, 135)
        if not (q53_o1_h < lb_l):
            raise AssertionError(f"H109_SEPARATION_FAIL: {hid}")
        h109_rows.append({"id": hid, "lb": lb_f, "lb_iv6": (_fmt_dn(lb_l, 6), _fmt_up(lb_h, 6))})

    del4_v = (0, 1, 2, 3)
    for ia in range(4):
        for ib in range(ia + 1, 4):
            if (q53[del4_v[ia]] >> del4_v[ib]) & 1:
                raise AssertionError("H108_I4_NOT_IND")
    keep108 = [u for u in range(112) if u not in set(del4_v)]
    m108 = [
        [Fraction(3) if i == j else (Fraction(0) if ((q53[keep108[i]] >> keep108[j]) & 1) else Fraction(1)) for j in range(108)]
        for i in range(108)
    ]
    if corrupt_h109 == "H108_I4":
        m108[0][0] = Fraction(-1)
    ok_108, rk_108 = psd_test_exact(m108)
    if not ok_108 or rk_108 != 22:
        raise AssertionError("H108_PSD_FAIL")
    lb_108 = Fraction(sum(m108[i][j] for i in range(108) for j in range(108)), 3 * 108)
    if lb_108 != Fraction(730, 27):
        raise AssertionError("H108_LB_FAIL")
    b108_l, b108_h = _frac_bounds(lb_108, 135)
    if not (b108_h < q53_o1_l):
        raise AssertionError("V108_BARRIER_FAIL")

    return {
        "srg8_rows": srg8_rows,
        "hs_o1_iv6": (_fmt_dn(hs_o1_l, 6), _fmt_up(hs_o1_h, 6)),
        "hs_miss_pct": hs_miss_pct,
        "mcl_cor11_iv6": mcl_cor11_iv6,
        "v120_total": n_feas_120_int + n_feas_120_conf,
        "v1000_total": len(sep_1000),
        "h109_rows": h109_rows,
        "v108_iv6": (_fmt_dn(b108_l, 6), _fmt_up(b108_h, 6)),
    }


# =============================================================================
# Section 4: Theorems 1.2 & 1.3 — GQ/Polar/GH(2,8), Schatten O_p & Bench16
# =============================================================================

def _exact_mat_poly_zero(a_int: list[list[int]], coeffs: tuple[int, ...]) -> bool:
    n = len(a_int)
    p_cur = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    acc = [[coeffs[0] * p_cur[i][j] for j in range(n)] for i in range(n)]
    for c in coeffs[1:]:
        p_cur = [[sum(p_cur[i][t] * a_int[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        if c != 0:
            for i in range(n):
                for j in range(n):
                    acc[i][j] += c * p_cur[i][j]
    return all(acc[i][j] == 0 for i in range(n) for j in range(n))


def _alpha_exact_masks(masks: list[int]) -> int:
    n = len(masks)
    best = 0

    def _bt(cand: int, sz: int) -> None:
        nonlocal best
        if sz + cand.bit_count() <= best:
            return
        if cand == 0:
            if sz > best:
                best = sz
            return
        lb = cand & -cand
        v = lb.bit_length() - 1
        _bt(cand & ~lb & ~masks[v], sz + 1)
        _bt(cand & ~lb, sz)

    _bt((1 << n) - 1, 0)
    return best


def build_bench16_graphs() -> dict[str, tuple[int, list[int]]]:
    out: dict[str, tuple[int, list[int]]] = {}

    def _from_edges(n: int, edges: list[tuple[int, int]]) -> tuple[int, list[int]]:
        ms = [0] * n
        for u, v in edges:
            ms[u] |= 1 << v
            ms[v] |= 1 << u
        return n, ms

    out["Rook_K4xK4"] = _from_edges(
        16, [(4 * i + j, 4 * i2 + j2) for i in range(4) for j in range(4)
             for i2 in range(4) for j2 in range(4)
             if (4 * i + j < 4 * i2 + j2) and (i == i2 or j == j2)]
    )
    shrik_e: list[tuple[int, int]] = []
    for i in range(4):
        for j in range(4):
            u = 4 * i + j
            for di, dj in ((1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)):
                v = 4 * ((i + di) % 4) + ((j + dj) % 4)
                if u < v:
                    shrik_e.append((u, v))
    out["Shrikhande"] = _from_edges(16, shrik_e)
    pet_set = {
        (u, v) if u < v else (v, u)
        for u, v in ([(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
    }
    out["Petersen"] = _from_edges(10, sorted(pet_set))
    out["Petersen_bar"] = _from_edges(10, [(i, j) for i in range(10) for j in range(i + 1, 10) if (i, j) not in pet_set])
    chv_adj = (
        (1, 4, 6, 9), (0, 2, 5, 7), (1, 3, 6, 8), (2, 4, 7, 9),
        (0, 3, 5, 8), (1, 4, 10, 11), (0, 2, 10, 11), (1, 3, 8, 10),
        (2, 4, 7, 11), (0, 3, 10, 11), (5, 6, 7, 9), (5, 6, 8, 9),
    )
    out["Chvatal"] = _from_edges(12, sorted({(u, v) if u < v else (v, u) for u, nbs in enumerate(chv_adj) for v in nbs}))
    p7_e = sorted({(u, v) if u < v else (v, u) for u, v in ([(i, (i + 1) % 7) for i in range(7)] + [(7 + i, 7 + (i + 1) % 7) for i in range(7)] + [(i, 7 + i) for i in range(7)])})
    out["Prism_C7"] = _from_edges(14, p7_e)
    out["C7_bar"] = _from_edges(7, [(i, j) for i in range(7) for j in range(i + 1, 7) if (j - i) not in (1, 6)])
    out["C11_bar"] = _from_edges(11, [(i, j) for i in range(11) for j in range(i + 1, 11) if (j - i) not in (1, 10)])
    out["C11_1_3"] = _from_edges(11, [(i, j) for i in range(11) for j in range(i + 1, 11) if (j - i) % 11 in (1, 10, 3, 8)])
    qr13 = {(a * a) % 13 for a in range(1, 13)}
    out["Paley_13"] = _from_edges(13, [(i, j) for i in range(13) for j in range(i + 1, 13) if (j - i) % 13 in qr13])
    out["C13_1_5"] = _from_edges(13, [(i, j) for i in range(13) for j in range(i + 1, 13) if (j - i) % 13 in (1, 12, 5, 8)])
    ico_e = [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5), (1, 5),
        (1, 6), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (5, 10), (1, 10),
        (6, 7), (7, 8), (8, 9), (9, 10), (6, 10), (6, 11), (7, 11), (8, 11), (9, 11), (10, 11),
    ]
    out["Icosahedron"] = _from_edges(12, ico_e)
    gp62_e = sorted({(u, v) if u < v else (v, u) for u, v in ([(i, (i + 1) % 6) for i in range(6)] + [(i, i + 6) for i in range(6)] + [(6 + i, 6 + (i + 2) % 6) for i in range(6)])})
    out["GP_6_2"] = _from_edges(12, gp62_e)
    out["Clebsch"] = _from_edges(16, [(u, v) for u in range(16) for v in range(u + 1, 16) if (u ^ v).bit_count() in (1, 4)])
    pts27 = [tuple((m >> i) & 1 for i in range(6)) for m in range(1, 64) if (((m & 1) * ((m >> 1) & 1) + ((m >> 2) & 1) * ((m >> 3) & 1) + ((m >> 4) & 1) + ((m >> 4) & 1) * ((m >> 5) & 1) + ((m >> 5) & 1)) % 2 == 0)]
    sch_bar_e = [(i, j) for i in range(27) for j in range(i + 1, 27) if (pts27[i][0] * pts27[j][1] + pts27[i][1] * pts27[j][0] + pts27[i][2] * pts27[j][3] + pts27[i][3] * pts27[j][2] + pts27[i][4] * pts27[j][5] + pts27[i][5] * pts27[j][4]) % 2 == 0]
    sch_set = set(sch_bar_e)
    out["Schlafli_bar"] = _from_edges(27, sch_bar_e)
    out["Schlafli"] = _from_edges(27, [(i, j) for i in range(27) for j in range(i + 1, 27) if (i, j) not in sch_set])
    return out


def _vt_o1_o2_from_eigs(
    v: int,
    eigs_mult: list[tuple[tuple[Decimal, Decimal], int]],
    lam_star: tuple[Decimal, Decimal],
    skip_idx: int,
    prec: int = 135,
) -> tuple[tuple[Decimal, Decimal], tuple[Decimal, Decimal]]:
    s1_l, s1_h = Decimal(0), Decimal(0)
    s2_l, s2_h = Decimal(0), Decimal(0)
    for idx_e, ((el, eh), m) in enumerate(eigs_mult):
        if idx_e == skip_idx:
            continue
        ql, qh = _iv_div(el, eh, lam_star[0], lam_star[1], prec)
        fl, fh = _iv_sub(Decimal(1), Decimal(1), ql, qh, prec)
        al, ah = _iv_mag(fl, fh)
        r1_l, r1_h = _sqrt_bounds(al, ah, prec)
        a2_l, a2_h = _iv_mul(al, ah, al, ah, prec)
        r2_l, r2_h = _cbrt_bounds(a2_l, a2_h, prec)
        m1_l, m1_h = _iv_scale_int(m, r1_l, r1_h, prec)
        m2_l, m2_h = _iv_scale_int(m, r2_l, r2_h, prec)
        s1_l, s1_h = _iv_add(s1_l, s1_h, m1_l, m1_h, prec)
        s2_l, s2_h = _iv_add(s2_l, s2_h, m2_l, m2_h, prec)
    o1n_l, o1n_h = _iv_mul(s1_l, s1_h, s1_l, s1_h, prec)
    o1_iv = _iv_div(o1n_l, o1n_h, Decimal(v), Decimal(v), prec)
    o2sq_l, o2sq_h = _iv_mul(s2_l, s2_h, s2_l, s2_h, prec)
    o2n_l, o2n_h = _iv_mul(o2sq_l, o2sq_h, s2_l, s2_h, prec)
    o2_iv = _iv_div(o2n_l, o2n_h, Decimal(v * v), Decimal(v * v), prec)
    return o1_iv, o2_iv


def _nonvt_lagrange_o1_o2(
    a_int: list[list[int]],
    roots_q: list[tuple[Fraction, Fraction, int, int]],
    lam_star_idx: int,
    max_orbit_v: int,
    prec: int = 135,
) -> tuple[tuple[Decimal, Decimal], tuple[Decimal, Decimal]]:
    n = len(a_int)
    d = len(roots_q)
    p_cur = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    diags: list[list[int]] = [[p_cur[i][i] for i in range(n)]]
    for _ in range(1, d):
        p_cur = [[sum(p_cur[i][t] * a_int[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        diags.append([p_cur[i][i] for i in range(n)])
    r_ivs: list[tuple[Decimal, Decimal, int]] = []
    for a, b, rad, mult in roots_q:
        al, ah = _frac_bounds(a, prec)
        if b == 0 or rad == 1:
            r_ivs.append((al, ah, mult))
        else:
            bl, bh = _frac_bounds(b, prec)
            sdl, sdh = _sqrt_bounds(Decimal(rad), Decimal(rad), prec)
            ml, mh = _iv_mul(bl, bh, sdl, sdh, prec)
            sl, sh = _iv_add(al, ah, ml, mh, prec)
            r_ivs.append((sl, sh, mult))
    lam_l, lam_h, _ = r_ivs[lam_star_idx]
    d1_ivs = [(Decimal(0), Decimal(0)) for _ in range(n)]
    d2_ivs = [(Decimal(0), Decimal(0)) for _ in range(n)]
    tr1_l, tr1_h = Decimal(0), Decimal(0)
    tr2_l, tr2_h = Decimal(0), Decimal(0)
    for idx_r, (rl, rh, mult) in enumerate(r_ivs):
        coeffs: list[tuple[Decimal, Decimal]] = [(Decimal(1), Decimal(1))]
        denom = (Decimal(1), Decimal(1))
        for j, (rjl, rjh, _) in enumerate(r_ivs):
            if j == idx_r:
                continue
            dl, dh = _iv_sub(rl, rh, rjl, rjh, prec)
            denom = _iv_mul(denom[0], denom[1], dl, dh, prec)
            nxt = [(Decimal(0), Decimal(0)) for _ in range(len(coeffs) + 1)]
            for t, (cl, ch) in enumerate(coeffs):
                nxt[t + 1] = _iv_add(nxt[t + 1][0], nxt[t + 1][1], cl, ch, prec)
                pl, ph = _iv_mul(cl, ch, rjl, rjh, prec)
                nxt[t] = _iv_sub(nxt[t][0], nxt[t][1], pl, ph, prec)
            coeffs = nxt
        coeffs = [_iv_div(cl, ch, denom[0], denom[1], prec) for cl, ch in coeffs]
        pgg_all: list[tuple[Decimal, Decimal]] = []
        tr_pl, tr_ph = Decimal(0), Decimal(0)
        for g in range(n):
            pgg_l, pgg_h = Decimal(0), Decimal(0)
            for m_deg, (cl, ch) in enumerate(coeffs):
                dg_val = diags[m_deg][g]
                if dg_val != 0:
                    tl, th = _iv_scale_int(dg_val, cl, ch, prec)
                    pgg_l, pgg_h = _iv_add(pgg_l, pgg_h, tl, th, prec)
            pgg_all.append((pgg_l, pgg_h))
            tr_pl, tr_ph = _iv_add(tr_pl, tr_ph, pgg_l, pgg_h, prec)
        if not (tr_pl <= Decimal(mult) <= tr_ph):
            raise AssertionError("NONVT_PROJECTOR_TRACE_FAIL")
        if idx_r == lam_star_idx:
            continue
        ql, qh = _iv_div(rl, rh, lam_l, lam_h, prec)
        fl, fh = _iv_sub(Decimal(1), Decimal(1), ql, qh, prec)
        al, ah = _iv_mag(fl, fh)
        s1_l, s1_h = _sqrt_bounds(al, ah, prec)
        a2_l, a2_h = _iv_mul(al, ah, al, ah, prec)
        s2_l, s2_h = _cbrt_bounds(a2_l, a2_h, prec)
        m1_l, m1_h = _iv_scale_int(mult, s1_l, s1_h, prec)
        m2_l, m2_h = _iv_scale_int(mult, s2_l, s2_h, prec)
        tr1_l, tr1_h = _iv_add(tr1_l, tr1_h, m1_l, m1_h, prec)
        tr2_l, tr2_h = _iv_add(tr2_l, tr2_h, m2_l, m2_h, prec)
        for g in range(n):
            pgg_l, pgg_h = pgg_all[g]
            t1_l, t1_h = _iv_mul(s1_l, s1_h, pgg_l, pgg_h, prec)
            t2_l, t2_h = _iv_mul(s2_l, s2_h, pgg_l, pgg_h, prec)
            d1_ivs[g] = _iv_add(d1_ivs[g][0], d1_ivs[g][1], t1_l, t1_h, prec)
            d2_ivs[g] = _iv_add(d2_ivs[g][0], d2_ivs[g][1], t2_l, t2_h, prec)
    star_sig = tuple(diags[m_deg][max_orbit_v] for m_deg in range(d))
    max_d1_l, max_d1_h = d1_ivs[max_orbit_v]
    max_d2_l, max_d2_h = d2_ivs[max_orbit_v]
    for g in range(n):
        if tuple(diags[m_deg][g] for m_deg in range(d)) == star_sig:
            continue
        if not (d1_ivs[g][1] < max_d1_l and d2_ivs[g][1] < max_d2_l):
            raise AssertionError("NONVT_ORBIT_MAX_FAIL")
    o1_iv = _iv_mul(max_d1_l, max_d1_h, tr1_l, tr1_h, prec)
    d2sq_l, d2sq_h = _iv_mul(max_d2_l, max_d2_h, max_d2_l, max_d2_h, prec)
    o2_iv = _iv_mul(d2sq_l, d2sq_h, tr2_l, tr2_h, prec)
    return o1_iv, o2_iv


def verify_thm2_and_thm3_gq_op_bench16(
    corrupt_gq: str = "",
    corrupt_op: str = "",
    corrupt_bench: str = "",
) -> dict[str, Any]:
    gq_hits: list[tuple[int, int]] = []
    gq_feas = 0
    for s_gq in range(2, 61):
        for t_gq in range(2, s_gq * s_gq + 1):
            if (s_gq * t_gq * (s_gq + 1) * (t_gq + 1)) % (s_gq + t_gq) != 0:
                continue
            if (s_gq * s_gq * (s_gq * t_gq + 1)) % (s_gq + t_gq) != 0:
                continue
            gq_feas += 1
            v_gq = (s_gq + 1) * (s_gq * t_gq + 1)
            k_gq = s_gq * (t_gq + 1)
            g_mult = (s_gq * s_gq * (s_gq * t_gq + 1)) // (s_gq + t_gq)
            if srg_sep_exact_int(v_gq, k_gq, s_gq - 1, -(t_gq + 1), g_mult):
                gq_hits.append((s_gq, t_gq))
    if corrupt_gq == "gq_drop":
        gq_hits = gq_hits[:-1]
    if gq_feas != 2481 or gq_hits != [(q, q * q) for q in range(3, 61)]:
        raise AssertionError("GQ_CLASSIFICATION_FAIL")

    for q in range(2, 26):
        for s_b, t_b in ((q * q, q * q * q), (q * q, q), (q, q), (q - 1, q + 1)):
            if s_b < 2:
                continue
            v_b = (s_b + 1) * (s_b * t_b + 1)
            k_b = s_b * (t_b + 1)
            g_b = (s_b * s_b * (s_b * t_b + 1)) // (s_b + t_b)
            if srg_sep_exact_int(v_b, k_b, s_b - 1, -(t_b + 1), g_b):
                raise AssertionError("GQ_BARRIER_VIOLATED")

    polar_checked = 0
    polar_rank2_hits = 0
    for m_rk in (2, 3, 4):
        for q0 in (2, 3, 4, 5):
            fams = (("Q+", q0, 1), ("Q/W", q0, q0), ("Q-", q0, q0 * q0), ("H_odd", q0 * q0, q0), ("H_even", q0 * q0, q0 ** 3))
            for fname, q_p, qe in fams:
                q_m, q_m1, q_m2 = q_p ** m_rk, q_p ** (m_rk - 1), q_p ** (m_rk - 2)
                v_p = ((q_m - 1) * (q_m1 * qe + 1)) // (q_p - 1)
                k_p = (q_p * (q_m1 - 1) * (q_m2 * qe + 1)) // (q_p - 1)
                r_p, s_p = q_m1 - 1, -(q_m2 * qe + 1)
                g_p = ((q_p * q_p * (q_m1 - 1) // (q_p - 1)) * (q_m1 * qe + 1)) // (q_p + qe)
                sep_flag = srg_sep_exact_int(v_p, k_p, r_p, s_p, g_p)
                polar_checked += 1
                if m_rk == 2 and fname == "Q-" and q0 >= 3:
                    if not sep_flag:
                        raise AssertionError("POLAR_QMINUS_FAIL")
                    polar_rank2_hits += 1
                elif m_rk >= 3:
                    th_p = Fraction(-v_p * s_p, k_p - s_p)
                    lb_ratio = Fraction(Fraction(g_p * g_p * (r_p - s_p), v_p * r_p), th_p)
                    closed_rhs = Fraction((q_p ** (m_rk + 2)) * (q_m1 - 1), (q_p - 1) * (q_m - 1) * (q_p + qe))
                    univ_lb = Fraction((q_p ** (m_rk + 1)) * (q_m1 - 1), (q_p * q_p - 1) * (q_m - 1))
                    if corrupt_gq == "polar_m3" and m_rk == 3 and fname == "Q-" and q0 == 3:
                        closed_rhs += Fraction(1, 100)
                    if sep_flag or lb_ratio != closed_rhs or not (lb_ratio >= univ_lb > Fraction(1, 1)):
                        raise AssertionError("POLAR_HIGHRANK_BARRIER_FAIL")
                else:
                    if sep_flag:
                        raise AssertionError("POLAR_RANK2_UNEXPECTED")
    if polar_checked != 60 or polar_rank2_hits != 3:
        raise AssertionError("POLAR_SUMMARY_FAIL")

    # Non-SRG 3-class Generalized Hexagon GH(2, 8)
    ks_h = (1, 18, 288, 512)
    eigs_h = (18, 5, -3, -9)
    b_h, c_h, a_h = (18, 16, 16), (1, 1, 9), (0, 1, 1, 9)
    p_mat_h: list[list[Fraction]] = []
    for th_i in eigs_h:
        u0 = Fraction(1)
        u1 = Fraction(th_i, b_h[0])
        u2 = Fraction(th_i * u1 - c_h[0] * u0 - a_h[1] * u1, b_h[1])
        u3 = Fraction(th_i * u2 - c_h[1] * u1 - a_h[2] * u2, b_h[2])
        if th_i * u3 != c_h[2] * u2 + a_h[3] * u3:
            raise AssertionError("GH28_RECURRENCE_FAIL")
        p_mat_h.append([ks_h[0] * u0, ks_h[1] * u1, ks_h[2] * u2, ks_h[3] * u3])
    mults_h = [int(Fraction(819) / sum((p_mat_h[j][i] ** 2 / Fraction(ks_h[i]) for i in range(4)), Fraction(0))) for j in range(4)]
    if mults_h != [1, 324, 468, 26]:
        raise AssertionError("GH28_MULTS_FAIL")
    x2_max_h = min(Fraction(-ks_h[2]) / p_mat_h[j][2] for j in range(4) if p_mat_h[j][2] < 0)
    if Fraction(1) + x2_max_h != Fraction(49):
        raise AssertionError("GH28_THETA_FAIL")
    det_h = p_mat_h[1][1] * p_mat_h[2][3] - p_mat_h[1][3] * p_mat_h[2][1]
    y1_h = Fraction(-p_mat_h[2][3] + p_mat_h[1][3], det_h)
    y3_h = Fraction(-p_mat_h[1][1] + p_mat_h[2][1], det_h)
    if corrupt_gq == "gh28_y":
        y1_h = Fraction(0)
    if y1_h != Fraction(-1) or y3_h != Fraction(-1, 2):
        raise AssertionError("GH28_F_COEFF_FAIL")
    f_eigs_h = [Fraction(1) + y1_h * p_mat_h[i][1] + y3_h * p_mat_h[i][3] for i in range(4)]
    if f_eigs_h != [Fraction(-273), Fraction(0), Fraction(0), Fraction(42)]:
        raise AssertionError("GH28_F_EIGS_FAIL")
    s26_l, s26_h = _sqrt_bounds(Decimal(26), Decimal(26), 135)
    f43_l, f43_h = _frac_bounds(Fraction(4, 3), 135)
    gh_o_l, gh_o_h = _iv_add(Decimal(35), Decimal(35), *_iv_mul(f43_l, f43_h, s26_l, s26_h, 135), 135)
    if not (gh_o_h < Decimal(49)):
        raise AssertionError("GH28_SEP_FAIL")
    gh28_iv6 = (_fmt_dn(gh_o_l, 6), _fmt_up(gh_o_h, 6))

    # Generalized Schatten-p across all 8 constructed SRGs
    pstar_specs = (
        ("Q^-(5,3)", 112, 30, 2, -10, 21, 11357, 11358),
        ("sub-McL", 162, 56, 2, -16, 21, 18128, 18129),
        ("HoSi_175", 175, 72, 2, -18, 21, 14902, 14903),
        ("B176", 176, 70, 2, -18, 21, 16187, 16188),
        ("BvLS_243", 243, 110, 2, -25, 22, 19690, 19691),
        ("Witt_M23", 253, 112, 2, -26, 22, 21657, 21658),
        ("McLaughlin", 275, 112, 2, -28, 22, 27411, 27412),
        ("Co_3", 276, 140, 2, -28, 23, 17595, 17596),
    )
    pstar_rows: list[dict[str, Any]] = []
    mcl_o2_iv6 = ("", "")
    mcl_o1sq_iv6 = ("", "")
    witt_o2_iv6 = ("", "")
    for name, v, k, r, s, g, p_lo_n, p_hi_n in pstar_specs:
        th_l, th_h = _frac_bounds(Fraction(-v * s, k - s), 135)
        (o1_l, o1_h), (o2_l, o2_h) = srg_o1_o2_bounds(v, k, r, s, g, 135)
        use_p_lo = Fraction(p_lo_n + 2000, 10000) if corrupt_op == name else Fraction(p_lo_n, 10000)
        _, oh_lo = srg_op_bounds(v, k, r, s, g, use_p_lo, 135)
        ol_hi, _ = srg_op_bounds(v, k, r, s, g, Fraction(p_hi_n, 10000), 135)
        if not (oh_lo < th_l and ol_hi > th_h):
            raise AssertionError(f"OP_PSTAR_FAIL: {name}")
        if name == "McLaughlin":
            if corrupt_op == "mcl_o2":
                o2_h = Decimal(56)
            if not (o2_h < Decimal(55)):
                raise AssertionError("OP_MCL_O2_FAIL")
            mcl_o2_iv6 = (_fmt_dn(o2_l, 6), _fmt_up(o2_h, 6))
            sq_l, sq_h = _iv_mul(o1_l, o1_h, o1_l, o1_h, 135)
            mcl_o1sq_iv6 = (_fmt_dn(sq_l, 6), _fmt_up(sq_h, 6))
            rat_l, _ = _iv_div(sq_l, sq_h, o2_l, o2_h, 135)
            if not (rat_l > Decimal("22.5")):
                raise AssertionError("OP_MCL_SHARP_FAIL")
        if name == "Witt_M23":
            if not (o2_h < th_l):
                raise AssertionError("OP_WITT_O2_FAIL")
            witt_o2_iv6 = (_fmt_dn(o2_l, 6), _fmt_up(o2_h, 6))
        pstar_rows.append({
            "name": name,
            "o1_iv6": (_fmt_dn(o1_l, 6), _fmt_up(o1_h, 6)),
            "o2_iv6": (_fmt_dn(o2_l, 6), _fmt_up(o2_h, 6)),
            "pstar_iv4": (f"{p_lo_n // 10000}.{p_lo_n % 10000:04d}", f"{p_hi_n // 10000}.{p_hi_n % 10000:04d}"),
        })

    # 16-Graph Post-Petersen Benchmark
    b16 = build_bench16_graphs()
    pi_iv = _pi_bounds(135)

    def _to_adj_int(n_v: int, masks: list[int]) -> list[list[int]]:
        return [[1 if ((masks[i] >> j) & 1) else 0 for j in range(n_v)] for i in range(n_v)]

    def _poly_mul(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
        res = [0] * (len(p) + len(q) - 1)
        for ip, ap in enumerate(p):
            for jq, bq in enumerate(q):
                res[ip + jq] += ap * bq
        return tuple(res)

    bench_map: dict[str, dict[str, Any]] = {}
    clebsch_psd_o2_iv6 = ("", "")
    for gname, v, k, lam, mu, r, s, f, g, lam_st, exp_rk, exp_alp in (
        ("Rook_K4xK4", 16, 6, 2, 2, 2, -2, 6, 9, -2, 7, 4),
        ("Shrikhande", 16, 6, 2, 2, 2, -2, 6, 9, -2, 7, 4),
        ("Petersen_bar", 10, 6, 3, 4, 1, -2, 4, 5, -2, 5, 2),
        ("Petersen", 10, 3, 0, 1, 1, -2, 5, 4, -2, 5, 4),
        ("Clebsch", 16, 5, 0, 2, 1, -3, 10, 5, 1, 6, 5),
        ("Schlafli_bar", 27, 10, 1, 5, 1, -5, 20, 6, 1, 7, 6),
        ("Schlafli", 27, 16, 10, 8, 4, -2, 6, 20, -2, 7, 3),
    ):
        _, ms = b16[gname]
        verify_srg_masks(ms, v, k, lam, mu, gname)
        alp = _alpha_exact_masks(ms)
        if corrupt_bench == gname:
            alp += 1
        if alp != exp_alp:
            raise AssertionError(f"BENCH16_ALPHA_FAIL: {gname}")
        th_iv = _frac_bounds(Fraction(-v * s, k - s), 135)
        em = [((Decimal(k), Decimal(k)), 1), ((Decimal(r), Decimal(r)), f), ((Decimal(s), Decimal(s)), g)]
        if v - max(1, f, g) != exp_rk:
            raise AssertionError(f"BENCH16_RK_FAIL: {gname}")
        o1_iv, o2_iv = _vt_o1_o2_from_eigs(v, em, (Decimal(lam_st), Decimal(lam_st)), 1 if lam_st == r else 2, 135)
        if not (o1_iv[0] > th_iv[1]):
            raise AssertionError(f"BENCH16_NOSEP_FAIL: {gname}")
        if gname == "Clebsch":
            if not (Fraction(o1_iv[0]) <= Fraction(9) <= Fraction(o1_iv[1]) and Fraction(o2_iv[0]) <= Fraction(27, 2) <= Fraction(o2_iv[1])):
                raise AssertionError("CLEBSCH_EXACT_FAIL")
            cl_psd_o1, cl_psd_o2 = _vt_o1_o2_from_eigs(16, em, (Decimal(-3), Decimal(-3)), 2, 135)
            f56_l, f56_h = _frac_bounds(Fraction(5, 6), 135)
            exp_s_l, exp_s_h = _iv_scale_int(6, *_pow_ge1_bounds(Decimal(2), Decimal(2), f56_l, f56_h, 135), 135)
            if not (Decimal(6) < exp_s_l and exp_s_h < cl_psd_o2[0] and cl_psd_o2[1] < cl_psd_o1[0]):
                raise AssertionError("CLEBSCH_PSD_LIMIT_FAIL")
            clebsch_psd_o2_iv6 = (_fmt_dn(cl_psd_o2[0], 6), _fmt_up(cl_psd_o2[1], 6))
        bench_map[gname] = {"o1_iv6": (_fmt_dn(o1_iv[0], 6), _fmt_up(o1_iv[1], 6)), "o2_iv6": (_fmt_dn(o2_iv[0], 6), _fmt_up(o2_iv[1], 6))}

    # Paley_13
    _, ms_p13 = b16["Paley_13"]
    verify_srg_masks(ms_p13, 13, 6, 2, 3, "Paley_13")
    if _alpha_exact_masks(ms_p13) != 3:
        raise AssertionError("PALEY13_ALPHA_FAIL")
    s13_l, s13_h = _sqrt_bounds(Decimal(13), Decimal(13), 135)
    h1_l, h1_h = _frac_bounds(Fraction(1, 2), 135)
    p13_r = _iv_mul(h1_l, h1_h, *_iv_sub(s13_l, s13_h, Decimal(1), Decimal(1), 135), 135)
    p13_s = _iv_mul(h1_l, h1_h, *_iv_sub(Decimal(-1), Decimal(-1), s13_l, s13_h, 135), 135)
    p13_o1, p13_o2 = _vt_o1_o2_from_eigs(13, [((Decimal(6), Decimal(6)), 1), (p13_r, 6), (p13_s, 6)], p13_s, 2, 135)
    if not (p13_o1[0] > s13_h):
        raise AssertionError("PALEY13_NOSEP_FAIL")
    bench_map["Paley_13"] = {"o1_iv6": (_fmt_dn(p13_o1[0], 6), _fmt_up(p13_o1[1], 6)), "o2_iv6": (_fmt_dn(p13_o2[0], 6), _fmt_up(p13_o2[1], 6))}

    # Icosahedron
    _, ms_ic = b16["Icosahedron"]
    ico_a = _to_adj_int(12, ms_ic)
    if not _exact_mat_poly_zero(ico_a, (25, 20, -10, -4, 1)) or _alpha_exact_masks(ms_ic) != 3:
        raise AssertionError("ICO_FAIL")
    s5_l, s5_h = _sqrt_bounds(Decimal(5), Decimal(5), 135)
    ns5_l, ns5_h = s5_h.copy_negate(), s5_l.copy_negate()
    ico_th = _iv_scale_int(3, *_iv_sub(s5_l, s5_h, Decimal(1), Decimal(1), 135), 135)
    ico_thp = _iv_add(Decimal(1), Decimal(1), s5_l, s5_h, 135)
    if not (ico_thp[1] < ico_th[0]):
        raise AssertionError("ICO_SCHRIJVER_FAIL")
    ico_o1, ico_o2 = _vt_o1_o2_from_eigs(12, [((Decimal(5), Decimal(5)), 1), ((s5_l, s5_h), 3), ((Decimal(-1), Decimal(-1)), 5), ((ns5_l, ns5_h), 3)], (ns5_l, ns5_h), 3, 135)
    if not (ico_o1[0] > ico_th[1]):
        raise AssertionError("ICO_NOSEP_FAIL")
    bench_map["Icosahedron"] = {
        "o1_iv6": (_fmt_dn(ico_o1[0], 6), _fmt_up(ico_o1[1], 6)),
        "o2_iv6": (_fmt_dn(ico_o2[0], 6), _fmt_up(ico_o2[1], 6)),
        "th_iv6": (_fmt_dn(ico_th[0], 6), _fmt_up(ico_th[1], 6)),
        "thp_iv6": (_fmt_dn(ico_thp[0], 6), _fmt_up(ico_thp[1], 6)),
    }

    # 4 Circulants
    for cname, n_c, gens, j_mins, exp_alp in (
        ("C7_bar", 7, (2, 3, 4, 5), (1,), 2),
        ("C11_bar", 11, (2, 3, 4, 5, 6, 7, 8, 9), (1,), 2),
        ("C11_1_3", 11, (1, 3, 8, 10), (5,), 4),
        ("C13_1_5", 13, (1, 5, 8, 12), (4, 6), 4),
    ):
        _, ms_c = b16[cname]
        if _alpha_exact_masks(ms_c) != exp_alp:
            raise AssertionError(f"CIRC_ALPHA_FAIL: {cname}")
        em_c: list[tuple[tuple[Decimal, Decimal], int]] = []
        for j in range((n_c - 1) // 2 + 1):
            sl, sh = Decimal(0), Decimal(0)
            for gc in gens:
                cl, ch = _cos_k_pi_over_n(2 * j * gc, n_c, pi_iv, 135)
                sl, sh = _iv_add(sl, sh, cl, ch, 135)
            em_c.append(((sl, sh), 1 if j == 0 else 2))
        lam_min = em_c[j_mins[0]][0]
        thH_iv = _iv_div(*_iv_scale_int(-n_c, lam_min[0], lam_min[1], 135), *_iv_sub(Decimal(len(gens)), Decimal(len(gens)), lam_min[0], lam_min[1], 135), 135)
        em_nz = [em_c[jk] for jk in range(len(em_c)) if jk not in set(j_mins)]
        o1_c, o2_c = _vt_o1_o2_from_eigs(n_c, em_nz, lam_min, -1, 135)
        if not (o1_c[0] > thH_iv[1]):
            raise AssertionError(f"CIRC_NOSEP_FAIL: {cname}")
        bench_map[cname] = {
            "o1_iv6": (_fmt_dn(o1_c[0], 6), _fmt_up(o1_c[1], 6)),
            "o2_iv6": (_fmt_dn(o2_c[0], 6), _fmt_up(o2_c[1], 6)),
            "thH_iv6": (_fmt_dn(thH_iv[0], 6), _fmt_up(thH_iv[1], 6)),
        }

    # Prism_C7
    if _alpha_exact_masks(b16["Prism_C7"][1]) != 6:
        raise AssertionError("PRISM7_ALPHA_FAIL")
    em_p7: list[tuple[tuple[Decimal, Decimal], int]] = []
    for j in range(4):
        c2_l, c2_h = _iv_scale_int(2, *_cos_k_pi_over_n(2 * j, 7, pi_iv, 135), 135)
        mj = 1 if j == 0 else 2
        em_p7.append((_iv_add(c2_l, c2_h, Decimal(1), Decimal(1), 135), mj))
        em_p7.append((_iv_sub(c2_l, c2_h, Decimal(1), Decimal(1), 135), mj))
    lam_p7 = em_p7[7][0]
    thH_p7 = _iv_div(*_iv_scale_int(-14, lam_p7[0], lam_p7[1], 135), *_iv_sub(Decimal(3), Decimal(3), lam_p7[0], lam_p7[1], 135), 135)
    o1_p7, o2_p7 = _vt_o1_o2_from_eigs(14, em_p7, lam_p7, 7, 135)
    if not (o1_p7[0] > thH_p7[1]):
        raise AssertionError("PRISM7_NOSEP_FAIL")
    bench_map["Prism_C7"] = {
        "o1_iv6": (_fmt_dn(o1_p7[0], 6), _fmt_up(o1_p7[1], 6)),
        "o2_iv6": (_fmt_dn(o2_p7[0], 6), _fmt_up(o2_p7[1], 6)),
        "thH_iv6": (_fmt_dn(thH_p7[0], 6), _fmt_up(thH_p7[1], 6)),
    }

    # Chvatal & GP(6,2) via exact Lagrange spectral projectors
    p_chv: tuple[int, ...] = (0, 1)
    for fac in ((-4, 1), (-1, 1), (1, 1), (3, 1), (-4, 1, 1)):
        p_chv = _poly_mul(p_chv, fac)
    chv_adj = _to_adj_int(12, b16["Chvatal"][1])
    if not _exact_mat_poly_zero(chv_adj, p_chv) or _alpha_exact_masks(b16["Chvatal"][1]) != 4:
        raise AssertionError("CHVATAL_FAIL")
    chv_roots = [
        (Fraction(4), Fraction(0), 1, 1), (Fraction(-1, 2), Fraction(1, 2), 17, 1),
        (Fraction(1), Fraction(0), 1, 4), (Fraction(0), Fraction(0), 1, 2),
        (Fraction(-1), Fraction(0), 1, 1), (Fraction(-1, 2), Fraction(-1, 2), 17, 1),
        (Fraction(-3), Fraction(0), 1, 2),
    ]
    chv_o1, chv_o2 = _nonvt_lagrange_o1_o2(chv_adj, chv_roots, 6, 0, 135)
    if not (chv_o1[0] > _frac_bounds(Fraction(36, 7), 135)[1]):
        raise AssertionError("CHVATAL_NOSEP_FAIL")
    bench_map["Chvatal"] = {"o1_iv6": (_fmt_dn(chv_o1[0], 6), _fmt_up(chv_o1[1], 6)), "o2_iv6": (_fmt_dn(chv_o2[0], 6), _fmt_up(chv_o2[1], 6))}

    p_gp: tuple[int, ...] = (0, 1)
    for fac in ((-3, 1), (-1, 1), (2, 1), (-2, 0, 1), (-5, 0, 1)):
        p_gp = _poly_mul(p_gp, fac)
    gp_adj = _to_adj_int(12, b16["GP_6_2"][1])
    if not _exact_mat_poly_zero(gp_adj, p_gp) or _alpha_exact_masks(b16["GP_6_2"][1]) != 4:
        raise AssertionError("GP62_FAIL")
    gp_roots = [
        (Fraction(3), Fraction(0), 1, 1), (Fraction(0), Fraction(1), 5, 1),
        (Fraction(0), Fraction(1), 2, 2), (Fraction(1), Fraction(0), 1, 1),
        (Fraction(0), Fraction(0), 1, 2), (Fraction(0), Fraction(-1), 2, 2),
        (Fraction(-2), Fraction(0), 1, 2), (Fraction(0), Fraction(-1), 5, 1),
    ]
    gp_o1, gp_o2 = _nonvt_lagrange_o1_o2(gp_adj, gp_roots, 6, 0, 135)
    thH_gp = _iv_sub(*_iv_scale_int(9, s5_l, s5_h, 135), Decimal(15), Decimal(15), 135)
    if not (gp_o1[0] > thH_gp[1]):
        raise AssertionError("GP62_NOSEP_FAIL")
    bench_map["GP_6_2"] = {"o1_iv6": (_fmt_dn(gp_o1[0], 6), _fmt_up(gp_o1[1], 6)), "o2_iv6": (_fmt_dn(gp_o2[0], 6), _fmt_up(gp_o2[1], 6))}

    return {
        "gq_feas": gq_feas, "gq_hits": len(gq_hits), "polar_checked": polar_checked,
        "gh28_iv6": gh28_iv6, "mcl_o2_iv6": mcl_o2_iv6, "mcl_o1sq_iv6": mcl_o1sq_iv6,
        "witt_o2_iv6": witt_o2_iv6, "clebsch_psd_o2_iv6": clebsch_psd_o2_iv6,
        "pstar_rows": pstar_rows, "bench_map": bench_map,
    }


# =============================================================================
# Section 5: Theorem 1.4 — Exact COP_5 Audit & Open COP_6 Breakthrough
# =============================================================================

def _gen_monomials(n: int, deg: int) -> list[tuple[int, ...]]:
    res: list[tuple[int, ...]] = []

    def _rec(idx: int, rem: int, cur: list[int]) -> None:
        if idx == n - 1:
            res.append(tuple(cur + [rem]))
            return
        for k in range(rem + 1):
            _rec(idx + 1, rem - k, cur + [k])

    _rec(0, deg, [])
    return res


def _expand_poly_c(mat: list[list[Fraction]], r: int) -> dict[tuple[int, ...], Fraction]:
    n = len(mat)
    poly: dict[tuple[int, ...], Fraction] = {}
    for i in range(n):
        for j in range(n):
            v = mat[i][j]
            if v == 0:
                continue
            e = [0] * n
            e[i] += 2
            e[j] += 2
            t = tuple(e)
            poly[t] = poly.get(t, Fraction(0)) + v
    for _ in range(r):
        nxt: dict[tuple[int, ...], Fraction] = {}
        for et, cf in poly.items():
            if cf == 0:
                continue
            for i in range(n):
                ne = list(et)
                ne[i] += 2
                nt = tuple(ne)
                nxt[nt] = nxt.get(nt, Fraction(0)) + cf
        poly = nxt
    return poly


def _verify_dual_moment(
    mat: list[list[Fraction]], r: int, y_map: dict[tuple[int, ...], Fraction]
) -> tuple[int, int, Fraction]:
    n = len(mat)
    mons = _gen_monomials(n, r + 2)
    blocks: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for m in mons:
        blocks.setdefault(tuple(c % 2 for c in m), []).append(m)
    rk_tot = 0
    for par in sorted(blocks.keys()):
        bm = blocks[par]
        sz = len(bm)
        b_mat = [[y_map[tuple(bm[i][t] + bm[j][t] for t in range(n))] for j in range(sz)] for i in range(sz)]
        ok, rk = psd_test_exact(b_mat)
        if not ok:
            raise AssertionError(f"DUAL_MOMENT_NOT_PSD: n={n} r={r} par={par}")
        rk_tot += rk
    c_poly = _expand_poly_c(mat, r)
    pairing = sum((y_map[m] * c_poly.get(m, Fraction(0)) for m in y_map), Fraction(0))
    return rk_tot, len(mons), pairing


def _verify_repaired_sos_gram(
    mat: list[list[Fraction]],
    r: int,
    grid: int,
    q_upper: tuple[tuple[int, ...], ...],
    exp_common_den: int,
    corrupt_entry: bool = False,
) -> dict[str, int]:
    n = len(mat)
    c_target = _expand_poly_c(mat, r)
    mons = _gen_monomials(n, r + 2)
    blocks: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for m in mons:
        blocks.setdefault(tuple(c % 2 for c in m), []).append(m)
    block_list = [blocks[k] for k in sorted(blocks.keys())]
    if len(block_list) != len(q_upper):
        raise AssertionError("SOS_BLOCK_COUNT_FAIL")
    q_rat: list[list[list[Fraction]]] = []
    tot_ints = 0
    for bi, bm in enumerate(block_list):
        sz = len(bm)
        up = q_upper[bi]
        if len(up) != sz * (sz + 1) // 2:
            raise AssertionError("SOS_BLOCK_LEN_FAIL")
        tot_ints += len(up)
        b_mat = [[Fraction(0)] * sz for _ in range(sz)]
        pos = 0
        for i in range(sz):
            for j in range(i, sz):
                val = Fraction(up[pos], grid)
                b_mat[i][j] = val
                b_mat[j][i] = val
                pos += 1
        q_rat.append(b_mat)
    coll: dict[tuple[int, ...], list[tuple[int, int, int, int]]] = {}
    for bi, bm in enumerate(block_list):
        sz = len(bm)
        for i in range(sz):
            for j in range(i, sz):
                prod = tuple(bm[i][t] + bm[j][t] for t in range(n))
                coll.setdefault(prod, []).append((bi, i, j, 1 if i == j else 2))
    for prod, entries in coll.items():
        cur = sum((Fraction(w) * q_rat[bi][i][j] for (bi, i, j, w) in entries), Fraction(0))
        rem = c_target.get(prod, Fraction(0)) - cur
        if rem == 0:
            continue
        lam_d = sum(w * w for (_, _, _, w) in entries)
        step = Fraction(rem, lam_d)
        for bi, i, j, w in entries:
            delta = Fraction(w) * step
            q_rat[bi][i][j] += delta
            if i != j:
                q_rat[bi][j][i] += delta
    if corrupt_entry:
        q_rat[0][0][0] -= Fraction(100000, 1)
    for prod, entries in coll.items():
        got = sum((Fraction(w) * q_rat[bi][i][j] for (bi, i, j, w) in entries), Fraction(0))
        if got != c_target.get(prod, Fraction(0)):
            raise AssertionError("SOS_POLY_IDENTITY_FAIL")
    rk_tot = 0
    lcm_den = 1
    for b_mat in q_rat:
        ok, rk = psd_test_exact(b_mat)
        if not ok:
            raise AssertionError("SOS_GRAM_NOT_PSD")
        rk_tot += rk
        for row in b_mat:
            for v in row:
                lcm_den = math.lcm(lcm_den, v.denominator)
    if lcm_den != exp_common_den:
        raise AssertionError("SOS_COMMON_DEN_FAIL")
    return {"blocks": len(block_list), "upper_ints": tot_ints, "rk": rk_tot, "dim": len(mons), "common_den": lcm_den}


def _solve_linear_exact(a_mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    n = len(a_mat)
    m = [list(a_mat[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if m[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return None
        m[col], m[piv] = m[piv], m[col]
        p = m[col][col]
        for c in range(col, n + 1):
            m[col][c] = Fraction(m[col][c], p)
        for r in range(n):
            if r != col and m[r][col] != 0:
                fac = m[r][col]
                for c in range(col, n + 1):
                    m[r][c] -= fac * m[col][c]
    return [m[i][n] for i in range(n)]


def verify_thm4_cop5_and_cop6(
    corrupt_cop5: str = "",
    corrupt_cop6: str = "",
) -> dict[str, Any]:
    h5 = [[Fraction(1) if (i == j or (i - j) % 5 in (1, 4)) else Fraction(-1) for j in range(5)] for i in range(5)]

    def _scale_shift(base: list[list[Fraction]], diag: tuple[Fraction, ...], eps: Fraction) -> list[list[Fraction]]:
        n = len(base)
        return [[diag[i] * diag[j] * base[i][j] + eps for j in range(n)] for i in range(n)]

    def _lv_passes(d_vec: tuple[Fraction, ...]) -> bool:
        return all(d_vec[(i - 1) % 5] * d_vec[i] + d_vec[i] * d_vec[(i + 1) % 5] >= d_vec[(i - 1) % 5] * d_vec[(i + 1) % 5] for i in range(5))

    d_star = (Fraction(1, 4), Fraction(4), Fraction(1), Fraction(1), Fraction(1))
    d_prime = (Fraction(1, 16), Fraction(64), Fraction(1), Fraction(1), Fraction(1))
    d_dprime = (Fraction(1, 12), Fraction(48), Fraction(1), Fraction(1), Fraction(1))
    d_ctrl1 = (Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1))
    d_ctrl2 = (Fraction(1, 2), Fraction(1), Fraction(1), Fraction(1), Fraction(1))
    if _lv_passes(d_ctrl1 if corrupt_cop5 == "lv_screen" else d_star) or _lv_passes(d_prime) or _lv_passes(d_dprime):
        raise AssertionError("LV_SCREEN_NEG_FAIL")
    if not (_lv_passes(d_ctrl1) and _lv_passes(d_ctrl2)):
        raise AssertionError("LV_SCREEN_POS_FAIL")

    m0_star = _scale_shift(h5, d_star, Fraction(0))
    m_star = _scale_shift(h5, d_star, Fraction(1, 300))
    m_prime = _scale_shift(h5, d_prime, Fraction(1, 800))

    sos_mstar = _verify_repaired_sos_gram(
        m_star, 2, COP_GRAMS["M_star"]["grid"], COP_GRAMS["M_star"]["Q_upper"],
        COP_GRAMS["M_star"]["common_den"], corrupt_entry=(corrupt_cop5 == "mstar_sos"),
    )
    if sos_mstar["rk"] != 70 or sos_mstar["dim"] != 70:
        raise AssertionError("MSTAR_SOS_FAIL")

    e5_6 = sorted({tuple(2 * c for c in m) for m in _gen_monomials(5, 3)})
    y_map = {e5_6[i]: Fraction(SZ26_DUALS["y_vals"][i], SZ26_DUALS["y_q"]) for i in range(35)}
    if corrupt_cop5 == "mstar_dual":
        y_map[e5_6[0]] = Fraction(-1)
    rk_y, dim_y, pair_y = _verify_dual_moment(m_star, 1, y_map)
    if rk_y != 35 or dim_y != 35 or pair_y != Fraction(-18919, 28800):
        raise AssertionError("MSTAR_DUAL_FAIL")

    j5 = [[Fraction(1)] * 5 for _ in range(5)]
    c1_m0, c1_j5 = _expand_poly_c(m0_star, 1), _expand_poly_c(j5, 1)
    ym0 = sum((y_map[m] * c1_m0.get(m, Fraction(0)) for m in e5_6), Fraction(0))
    yj5 = sum((y_map[m] * c1_j5.get(m, Fraction(0)) for m in e5_6), Fraction(0))
    eps_star = Fraction(-ym0, yj5)
    if ym0 != Fraction(-9981109, 384) or yj5 != Fraction(23392633, 3) or eps_star != Fraction(9981109, 2994257024):
        raise AssertionError("EPS_STAR_FAIL")
    es_l, es_h = _frac_bounds(eps_star, 135)
    eps_star_iv6 = (_fmt_dn(es_l, 6), _fmt_up(es_h, 6))

    x_dicke5 = [[sum((y_map[tuple((2 if t == i else 0) + (2 if t == j else 0) + (2 if t == k else 0) for t in range(5))] for k in range(5)), Fraction(0)) for j in range(5)] for i in range(5)]
    ok_xd5, rk_xd5 = psd_test_exact(x_dicke5)
    if not ok_xd5 or rk_xd5 != 5 or min(x_dicke5[i][j] for i in range(5) for j in range(5)) != Fraction(3207) or sum((x_dicke5[i][j] * m_star[i][j] for i in range(5) for j in range(5)), Fraction(0)) != Fraction(-18919, 28800):
        raise AssertionError("DICKE5_FAIL")

    e5_8 = sorted({tuple(2 * c for c in m) for m in _gen_monomials(5, 4)})
    yp_map = {e5_8[i]: Fraction(SZ26_DUALS["yp_vals"][i], SZ26_DUALS["yp_q"]) for i in range(70)}
    if corrupt_cop5 == "mprime_dual":
        yp_map[e5_8[0]] = Fraction(-1)
    rk_yp, dim_yp, pair_yp = _verify_dual_moment(m_prime, 2, yp_map)
    if rk_yp != 70 or dim_yp != 70 or pair_yp != Fraction(-10139181, 25600):
        raise AssertionError("MPRIME_DUAL_FAIL")

    m_coef = _scale_shift(h5, (Fraction(1, 8), Fraction(8), Fraction(1), Fraction(1), Fraction(1)), Fraction(0))
    for rc in range(1, 9):
        cm_r, cj_r = _expand_poly_c(m_coef, rc), _expand_poly_c(j5, rc)
        max_r = max((Fraction(-cm_r.get(mt, Fraction(0)), cjv) for mt, cjv in cj_r.items() if cm_r.get(mt, Fraction(0)) < 0), default=Fraction(0))
        if corrupt_cop5 == "thm92" and rc == 5:
            max_r += Fraction(1, 100)
        if max_r != Fraction(16 - rc, rc + 2):
            raise AssertionError("THM92_FAIL")

    t5_910 = [[Fraction(1) if i == j else (Fraction(-9, 10) if (i - j) % 5 in (1, 4) else Fraction(31, 50)) for j in range(5)] for i in range(5)]
    m_t = _scale_shift(t5_910, (Fraction(1, 6), Fraction(6), Fraction(1), Fraction(1), Fraction(1)), Fraction(1, 1000))
    yt_map = {e5_6[i]: Fraction(SZ26_DUALS["yT_vals"][i], SZ26_DUALS["yT_q"]) for i in range(35)}
    rk_yt, dim_yt, pair_yt = _verify_dual_moment(m_t, 1, yt_map)
    if rk_yt != 35 or dim_yt != 35 or pair_yt != Fraction(-69223, 108000):
        raise AssertionError("MT_DUAL_FAIL")

    # Coordinate-duplication lift E^T M E
    idx_dup = (0, 1, 2, 3, 4, 4)
    m_dup_star = [[m_star[idx_dup[i]][idx_dup[j]] for j in range(6)] for i in range(6)]
    for r_lift in (1, 2, 3):
        c_dup_6 = _expand_poly_c(m_dup_star, r_lift)
        c_base_5 = _expand_poly_c(m_star, r_lift)
        c_sub_6: dict[tuple[int, ...], Fraction] = {}
        for mon5, cf5 in c_base_5.items():
            k5 = mon5[4] // 2
            for ak in range(k5 + 1):
                mon6 = (mon5[0], mon5[1], mon5[2], mon5[3], 2 * ak, 2 * (k5 - ak))
                c_sub_6[mon6] = c_sub_6.get(mon6, Fraction(0)) + cf5 * Fraction(math.comb(k5, ak))
        if corrupt_cop6 == "lift_dup" and r_lift == 2:
            c_sub_6[next(iter(c_sub_6))] += Fraction(1)
        if c_dup_6 != c_sub_6:
            raise AssertionError("COORD_DUP_LIFT_FAIL")
    e6_6 = sorted({tuple(2 * c for c in m) for m in _gen_monomials(6, 3)})
    y_dup_map = {mon: (y_map[mon[:5]] if mon[5] == 0 else Fraction(0)) for mon in e6_6}
    rk_ydup, dim_ydup, pair_ydup = _verify_dual_moment(m_dup_star, 1, y_dup_map)
    if rk_ydup != 35 or dim_ydup != 56 or pair_ydup != Fraction(-18919, 28800):
        raise AssertionError("COORD_DUP_DUAL_FAIL")

    # Refutation of naive positive diagonal bordering: diag(100 H_5, 1) not in K_6^(1)
    a0, a1, a2, b1, b2, u0, u1, u2, v0, w0 = (Fraction(v) for v in (617, 73, 377, 1, 118, 593, 29, 377, 857, 7971))
    diag_h5 = [[h5[i][j] if (i < 5 and j < 5) else (Fraction(1, 100) if i == 5 and j == 5 else Fraction(0)) for j in range(6)] for i in range(6)]
    y_cex_map: dict[tuple[int, ...], Fraction] = {}
    for mon in e6_6:
        nz = [(idx, exp // 2) for idx, exp in enumerate(mon) if exp > 0]
        if len(nz) == 1:
            y_cex_map[mon] = w0 if nz[0][0] == 5 else a0
        elif len(nz) == 2:
            (ic, pic), (jc, _) = nz
            if jc == 5:
                y_cex_map[mon] = u0 if pic == 2 else v0
            else:
                y_cex_map[mon] = a1 if min((jc - ic) % 5, (ic - jc) % 5) == 1 else a2
        else:
            ic, jc, kc = nz[0][0], nz[1][0], nz[2][0]
            if kc == 5:
                y_cex_map[mon] = u1 if min((jc - ic) % 5, (ic - jc) % 5) == 1 else u2
            else:
                trp = {ic, jc, kc}
                y_cex_map[mon] = b1 if any({t % 5, (t + 1) % 5, (t + 2) % 5} == trp for t in range(5)) else b2
    if corrupt_cop6 == "lift_cex":
        y_cex_map[e6_6[0]] = Fraction(-1)
    rk_cex, dim_cex, pair_cex = _verify_dual_moment(diag_h5, 1, y_cex_map)
    if rk_cex != 56 or dim_cex != 56 or pair_cex != Fraction(-1436, 25):
        raise AssertionError("DIAG_LIFT_CEX_FAIL")

    # Irreducible Horn-lift M_6
    m6_irred = [[m_star[i][j] if (i < 5 and j < 5) else (Fraction(301, 300) if i == 5 and j == 5 else Fraction(1, 300)) for j in range(6)] for i in range(6)]
    sos_m6 = _verify_repaired_sos_gram(
        m6_irred, 2, COP_GRAMS["M6_irred"]["grid"], COP_GRAMS["M6_irred"]["Q_upper"],
        COP_GRAMS["M6_irred"]["common_den"], corrupt_entry=(corrupt_cop6 == "m6_sos"),
    )
    if sos_m6["rk"] != 126 or sos_m6["dim"] != 126:
        raise AssertionError("M6_SOS_FAIL")

    def _dbl_fact(kv: int) -> int:
        res = 1
        while kv > 1:
            res *= kv
            kv -= 2
        return res

    y6_m6_map = {mon: (y_map[mon[:5]] if mon[5] == 0 else Fraction(0)) + Fraction(math.prod(_dbl_fact(c - 1) for c in mon), 10000) for mon in e6_6}
    if corrupt_cop6 == "m6_dual":
        y6_m6_map[e6_6[0]] = Fraction(-1)
    rk_ym6, dim_ym6, pair_ym6 = _verify_dual_moment(m6_irred, 1, y6_m6_map)
    if rk_ym6 != 56 or dim_ym6 != 56 or pair_ym6 != Fraction(-135239, 225000):
        raise AssertionError("M6_DUAL_FAIL")
    x_m6 = [[sum((y6_m6_map[tuple((2 if t == i else 0) + (2 if t == j else 0) + (2 if t == k else 0) for t in range(6))] for k in range(6)), Fraction(0)) for j in range(6)] for i in range(6)]
    ok_xm6, rk_xm6 = psd_test_exact(x_m6)
    if not ok_xm6 or rk_xm6 != 6 or min(x_m6[i][j] for i in range(6) for j in range(6)) != Fraction(1, 1000):
        raise AssertionError("M6_DICKE_FAIL")

    # Genuinely 6D non-Horn base T_6(4/5) & headline separator N_6
    t6_45 = [
        [Fraction(1) if i == j else (Fraction(-4, 5) if min((i - j) % 6, (j - i) % 6) == 1 else (Fraction(7, 25) if min((i - j) % 6, (j - i) % 6) == 2 else Fraction(44, 125))) for j in range(6)]
        for i in range(6)
    ]
    min_chl = Fraction(100)
    nonsing_faces, sing_faces, zero_triples = 0, 0, 0
    for mask in range(1, 64):
        idx = [i for i in range(6) if (mask >> i) & 1]
        kf = len(idx)
        kkt = [[t6_45[idx[ri]][idx[ci]] for ci in range(kf)] + [Fraction(-1)] for ri in range(kf)] + [[Fraction(1)] * kf + [Fraction(0)]]
        sol = _solve_linear_exact(kkt, [Fraction(0)] * kf + [Fraction(1)])
        if sol is None:
            sing_faces += 1
            ok_sf, rk_sf = psd_test_exact([[t6_45[i][j] for j in idx] for i in idx])
            if not ok_sf or rk_sf != 2 or kf != 4:
                raise AssertionError("T6_SING_FACE_FAIL")
            continue
        nonsing_faces += 1
        if all(sol[i] > 0 for i in range(kf)):
            val = sol[kf]
            if val < min_chl:
                min_chl = val
            if val == 0:
                if sorted(sol[:kf]) != [Fraction(5, 18), Fraction(5, 18), Fraction(4, 9)]:
                    raise AssertionError("T6_ZERO_TRIPLE_FAIL")
                zero_triples += 1
    if nonsing_faces != 57 or sing_faces != 6 or min_chl != 0 or zero_triples != 6:
        raise AssertionError("T6_CHL_63FACE_FAIL")

    x_t6_spn = [
        [Fraction(42) if i == j else (Fraction(30) if min((i - j) % 6, (j - i) % 6) == 1 else (Fraction(10) if min((i - j) % 6, (j - i) % 6) == 2 else Fraction(1))) for j in range(6)]
        for i in range(6)
    ]
    if corrupt_cop6 == "t6_spn_dual":
        x_t6_spn[0][0] = Fraction(-1)
    ok_xt6, rk_xt6 = psd_test_exact(x_t6_spn)
    pair_xt6 = sum((x_t6_spn[i][j] * t6_45[i][j] for i in range(6) for j in range(6)), Fraction(0))
    if not ok_xt6 or rk_xt6 != 6 or pair_xt6 != Fraction(-36, 125):
        raise AssertionError("T6_NOT_SPN6_FAIL")

    d6_n6 = (Fraction(1, 4), Fraction(4), Fraction(1), Fraction(1), Fraction(1), Fraction(1))
    eps_n6 = Fraction(COP_GRAMS["N6"]["eps_num"], COP_GRAMS["N6"]["eps_den"])
    n6_mat = _scale_shift(t6_45, d6_n6, eps_n6)
    for drop_j in range(6):
        ord5 = [(drop_j + 1 + t) % 6 for t in range(5)]
        sub5 = [[t6_45[ord5[i]][ord5[j]] for j in range(5)] for i in range(5)]
        n5_nonneg = [[Fraction(702, 625) if (i, j) in ((0, 4), (4, 0)) else Fraction(0) for j in range(5)] for i in range(5)]
        p5_psd = [[sub5[i][j] - n5_nonneg[i][j] for j in range(5)] for i in range(5)]
        if corrupt_cop6 == "t6_5x5_spn" and drop_j == 0:
            p5_psd[0][0] -= Fraction(1)
        ok_p5, rk_p5 = psd_test_exact(p5_psd)
        if not ok_p5 or rk_p5 != 2:
            raise AssertionError("T6_5X5_SPN5_FAIL")
        d_sub = [d6_n6[u] for u in ord5]
        p5_n6 = [[d_sub[i] * d_sub[j] * p5_psd[i][j] for j in range(5)] for i in range(5)]
        n5_n6 = [[d_sub[i] * d_sub[j] * n5_nonneg[i][j] + eps_n6 for j in range(5)] for i in range(5)]
        for i in range(5):
            for j in range(5):
                if p5_n6[i][j] + n5_n6[i][j] != n6_mat[ord5[i]][ord5[j]] or n5_n6[i][j] <= 0:
                    raise AssertionError("N6_5X5_SPN5_ID_FAIL")
        ok_pn6, rk_pn6 = psd_test_exact(p5_n6)
        if not ok_pn6 or rk_pn6 != 2:
            raise AssertionError("N6_5X5_PSD_FAIL")

    sos_n6 = _verify_repaired_sos_gram(
        n6_mat, 2, COP_GRAMS["N6"]["grid"], COP_GRAMS["N6"]["Q_upper"],
        COP_GRAMS["N6"]["common_den"], corrupt_entry=(corrupt_cop6 == "n6_sos"),
    )
    if sos_n6["rk"] != 126 or sos_n6["dim"] != 126:
        raise AssertionError("N6_SOS_FAIL")

    y_n6_ints = COP_GRAMS["N6"]["dual_y_int"]
    y_n6_map = {e6_6[i]: Fraction(y_n6_ints[i], 1) for i in range(56)}
    if corrupt_cop6 == "n6_dual":
        y_n6_map[e6_6[0]] = Fraction(-1)
    rk_yn6, dim_yn6, pair_yn6 = _verify_dual_moment(n6_mat, 1, y_n6_map)
    if rk_yn6 != 56 or dim_yn6 != 56 or pair_yn6 != Fraction(-866787, 2000):
        raise AssertionError("N6_DUAL_FAIL")

    x_n6 = [[sum((y_n6_map[tuple((2 if t == i else 0) + (2 if t == j else 0) + (2 if t == k else 0) for t in range(6))] for k in range(6)), Fraction(0)) for j in range(6)] for i in range(6)]
    ok_xn6, rk_xn6 = psd_test_exact(x_n6)
    min_xn6 = min(x_n6[i][j] for i in range(6) for j in range(6))
    tr_xn6 = sum((x_n6[i][j] * n6_mat[i][j] for i in range(6) for j in range(6)), Fraction(0))
    if not ok_xn6 or rk_xn6 != 6 or min_xn6 != Fraction(10) or tr_xn6 != Fraction(-866787, 2000):
        raise AssertionError("N6_DICKE_FAIL")

    r36 = [[Fraction(0)] * 36 for _ in range(36)]
    for id_ in range(6):
        r36[6 * id_ + id_][6 * id_ + id_] = x_n6[id_][id_]
    for id_ in range(6):
        for jd_ in range(id_ + 1, 6):
            vd = x_n6[id_][jd_]
            ad, bd = 6 * id_ + jd_, 6 * jd_ + id_
            r36[ad][ad] += vd
            r36[ad][bd] += vd
            r36[bd][ad] += vd
            r36[bd][bd] += vd
    if corrupt_cop6 == "dicke_36x36_pt":
        r36[0][0] = Fraction(-1)
    r36_pt = [[r36[6 * (ri // 6) + (ci % 6)][6 * (ci // 6) + (ri % 6)] for ci in range(36)] for ri in range(36)]
    ok_r36, rk_r36 = psd_test_exact(r36)
    ok_pt36, rk_pt36 = psd_test_exact(r36_pt)
    if not (ok_r36 and rk_r36 == 21 and ok_pt36 and rk_pt36 == 36):
        raise AssertionError("DICKE_36X36_PPT_FAIL")

    return {
        "eps_star_iv6": eps_star_iv6,
        "x_n6_int": [[int(v) for v in row] for row in x_n6],
        "tr_rho_n6": int(sum(v for row in x_n6 for v in row)),
        "sos_n6_den": sos_n6["common_den"],
        "pair_n6": pair_yn6,
    }


# =============================================================================
# Section 6: AST Zero-Float Hygiene & main.tex Parity Verification
# =============================================================================

def verify_script_zero_floats(source_text: str) -> None:
    """Certify zero AST float literals and zero third-party imports."""
    tree = ast.parse(source_text)
    allowed = set(sys.stdlib_module_names) | {"__future__"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"AST_FLOAT_LITERAL_FOUND: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("AST_FLOAT_CALL_FOUND")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in allowed:
                    raise AssertionError(f"THIRD_PARTY_IMPORT: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module is not None:
            if node.module.split(".")[0] not in allowed:
                raise AssertionError(f"THIRD_PARTY_IMPORT: {node.module}")


def verify_main_tex_parity(
    tex_text: str,
    r1: dict[str, Any],
    r2: dict[str, Any],
    r4: dict[str, Any],
) -> int:
    """Verify every headline constant, table interval, and Appendix witness in main.tex."""
    checks = 0

    def _must_contain(needle: str, label: str) -> None:
        nonlocal checks
        if needle not in tex_text:
            raise AssertionError(f"TEX_PARITY_MISSING_{label}: {needle!r}")
        checks += 1

    # Headline numbers & Theorem 1.1
    _must_contain("201", "V120_TOTAL")
    _must_contain("176", "V120_INT")
    _must_contain("25", "V120_CONF")
    _must_contain("60", "V1000_TOTAL")
    _must_contain("52", "V1000_HIGHER")
    _must_contain(f"[{r1['hs_o1_iv6'][0]}, {r1['hs_o1_iv6'][1]}]", "HS_O1")
    _must_contain(f"[{r1['hs_miss_pct'][0]}, {r1['hs_miss_pct'][1]}]", "HS_PCT")
    _must_contain(f"[{r1['mcl_cor11_iv6'][0]},\\, {r1['mcl_cor11_iv6'][1]}]", "MCL_COR11")
    _must_contain(f"[{r1['v108_iv6'][0]}, {r1['v108_iv6'][1]}]", "V108_BARRIER")
    for row in r1["srg8_rows"]:
        if row["name"] == "BvLS_243":
            _must_contain("32", "BVLS_EXACT32")
            _must_contain("[31.999999, 32.000001]", "BVLS_O1_TAB4")
        else:
            _must_contain(f"[{row['o1_iv6'][0]}, {row['o1_iv6'][1]}]", f"SRG8_O1_{row['name']}")
        _must_contain(f"[{row['o2_iv6'][0]}, {row['o2_iv6'][1]}]", f"SRG8_O2_{row['name']}")
    for hrow in r1["h109_rows"]:
        _must_contain(f"{hrow['lb'].numerator}/{hrow['lb'].denominator}", f"H109_FRAC_{hrow['id']}")
        _must_contain(f"[{hrow['lb_iv6'][0]}, {hrow['lb_iv6'][1]}]", f"H109_IV_{hrow['id']}")

    # Theorem 1.2 & Theorem 1.3 & Table 4 & Table 5
    _must_contain("2481", "GQ_FEAS")
    _must_contain("58/58", "GQ_HITS")
    _must_contain(f"[{r2['gh28_iv6'][0]}, {r2['gh28_iv6'][1]}]", "GH28_TAB3")
    _must_contain(f"[{r2['mcl_o2_iv6'][0]}, {r2['mcl_o2_iv6'][1]}]", "MCL_O2")
    _must_contain(f"[{r2['mcl_o1sq_iv6'][0]}, {r2['mcl_o1sq_iv6'][1]}]", "MCL_O1SQ")
    _must_contain(f"[{r2['witt_o2_iv6'][0]}, {r2['witt_o2_iv6'][1]}]", "WITT_O2")
    _must_contain(f"[{r2['clebsch_psd_o2_iv6'][0]}, {r2['clebsch_psd_o2_iv6'][1]}]", "CLEBSCH_PSD_O2")
    for pr in r2["pstar_rows"]:
        _must_contain(f"[{pr['pstar_iv4'][0]}, {pr['pstar_iv4'][1]}]", f"PSTAR_{pr['name']}")
    for gname, bdat in r2["bench_map"].items():
        if gname == "Clebsch":
            _must_contain("$9$ (exact)", "BENCH_CLEBSCH_O1")
            _must_contain("$27/2$ (exact)", "BENCH_CLEBSCH_O2")
        else:
            _must_contain(f"[{bdat['o1_iv6'][0]}, {bdat['o1_iv6'][1]}]", f"BENCH_O1_{gname}")
            _must_contain(f"[{bdat['o2_iv6'][0]}, {bdat['o2_iv6'][1]}]", f"BENCH_O2_{gname}")
    _must_contain(f"[{r2['bench_map']['Icosahedron']['th_iv6'][0]}, {r2['bench_map']['Icosahedron']['th_iv6'][1]}]", "ICO_THETA")
    _must_contain(f"[{r2['bench_map']['Icosahedron']['thp_iv6'][0]}, {r2['bench_map']['Icosahedron']['thp_iv6'][1]}]", "ICO_THETAP")

    # Theorem 1.4 & COP_5 / COP_6 & Appendices A-B
    _must_contain(f"[{r4['eps_star_iv6'][0]}, {r4['eps_star_iv6'][1]}]", "EPS_STAR")
    for token, lbl in (
        ("-18919/28800", "MSTAR_PAIR"),
        ("-10139181/25600", "MPRIME_PAIR"),
        ("-69223/108000", "MT_PAIR"),
        ("-1436/25", "DIAG_CEX_PAIR"),
        ("-135239/225000", "M6_PAIR"),
        ("-36/125", "T6_PAIR"),
        ("-866787/2000", "N6_PAIR"),
        ("9981109/2994257024", "EPS_STAR_FRAC"),
        ("56{,}610{,}000", "COMMON_DEN"),
        ("4{,}049{,}651", "TR_RHO_N6"),
    ):
        _must_contain(token, lbl)

    # Appendix A: all 28 Co_3 5-cliques exact match
    for ci, clq in enumerate(CO3_CLIQUES_28):
        clq_str = "(" + ", ".join(str(x) for x in clq) + ")"
        _must_contain(clq_str, f"CO3_CLIQUE_{ci:02d}")

    # Appendix B: all 56 y_{N_6} integers in exact row order & 6x6 Dicke matrix X_{N_6}
    y_ints = COP_GRAMS["N6"]["dual_y_int"]
    for row_i in range(7):
        row_tok = " & ".join(f"${y_ints[8 * row_i + c]}$" for c in range(8))
        _must_contain(row_tok, f"YN6_ROW_{row_i}")
    for ri, xrow in enumerate(r4["x_n6_int"]):
        xrow_tok = " & ".join(str(v) for v in xrow)
        _must_contain(xrow_tok, f"XN6_ROW_{ri}")
    _must_contain("(617, 73, 377, 1, 118, 593, 29, 377, 857, 7971)", "YCEX_ORBITS")

    return checks


# =============================================================================
# Section 7: Full Verification Pipeline & Fail-First Mutation Selftest
# =============================================================================

def run_full_verification(verbose: bool = True) -> dict[str, Any]:
    t0 = time.perf_counter()
    script_path = Path(__file__).resolve()
    verify_script_zero_floats(script_path.read_text(encoding="utf-8"))
    cal = verify_outward_calibration()
    r1 = verify_thm1_sub112_and_srg_atlas()
    r2 = verify_thm2_and_thm3_gq_op_bench16()
    r4 = verify_thm4_cop5_and_cop6()
    tex_path = script_path.parent / "main.tex"
    tex_checks: int | None = None
    if tex_path.is_file():
        tex_checks = verify_main_tex_parity(tex_path.read_text(encoding="utf-8"), r1, r2, r4)
    dt = time.perf_counter() - t0
    if verbose:
        print("=== Paper 10 Standalone Verification (100% Python 3.12 stdlib, 0 AST floats) ===")
        print(f"[PASS] Self AST zero-float & stdlib-only check: OK")
        print(f"[PASS] Outward Decimal(135) calibration (prec={cal['precisions']}): OK")
        print(
            f"[PASS] Theorem 1.1: {r1['v120_total']} v<=120 SRGs (min v=112), {r1['v1000_total']} v<=1000 sep, "
            f"8/8 sub-320 SRGs A^2-verified (BvLS_243 exact O<=32<45, Co_3 via 28 K_5s), "
            f"4/4 H_109 deletions exact PSD rk=22/109 > 27.186932, v=108 barrier 730/27"
        )
        print(
            f"[PASS] Theorem 1.2: GQ(s,t) iff (q,q^2) q>=3 ({r2['gq_hits']}/{r2['gq_feas']} pairs s<=60), "
            f"{r2['polar_checked']}/60 polar checks (0 m>=3 hits), GH(2,8) O<={r2['gh28_iv6']} < 49"
        )
        print(
            f"[PASS] Theorem 1.3: O_2(McLaughlin)<={r2['mcl_o2_iv6']}<55 (>22.5x sharper), "
            f"O_2(Witt_M23)<={r2['witt_o2_iv6']}<143/3, 8/8 p_*(G) brackets, 16/16 post-Petersen benchmark"
        )
        print(
            f"[PASS] Theorem 1.4: SZ26 COP_5 (M* 70/70+35/35, M' 70/70, M_T 35/35, eps*, Thm 9.2, Dicke 5x5) + "
            f"open COP_6 (E^T M E lift, diag(100 H_5,1) refuted -1436/25, M_6 126/126+56/56, "
            f"N_6 6/6 sub-5x5 in SPN_5 + 126/126 SOS den={r4['sos_n6_den']} + 56/56 int dual {r4['pair_n6']} + "
            f"36x36 PPT Dicke rk=21/36, PT rk=36/36)"
        )
        if tex_checks is not None:
            print(f"[PASS] main.tex parity audit ({tex_checks} exact constant/table/Appendix checks): OK")
        else:
            print("[SKIP] main.tex parity audit (standalone mode: main.tex not present beside script)")
        print(f"ALL CHECKS PASSED in {dt:.2f}s.")
    return {"r1": r1, "r2": r2, "r4": r4, "tex_checks": tex_checks}


def run_selftest() -> int:
    t0 = time.perf_counter()
    res = run_full_verification(verbose=False)
    r1, r2, r4 = res["r1"], res["r2"], res["r4"]
    script_path = Path(__file__).resolve()
    tex_path = script_path.parent / "main.tex"
    tex_txt = tex_path.read_text(encoding="utf-8") if tex_path.is_file() else ""

    mutants: list[tuple[str, Callable[[], Any]]] = [
        ("M01_outward_swap_floor_ceil", lambda: verify_outward_calibration(swap_floor_ceil=True)),
        ("M02_outward_flip_ln_round", lambda: verify_outward_calibration(flip_denom_rounding=True)),
        ("M03_outward_51d_denom", lambda: verify_outward_calibration(corrupt_51d_denom=True)),
        ("M04_ast_float_literal", lambda: verify_script_zero_floats("x = 1.5\n")),
        ("M05_ast_third_party_import", lambda: verify_script_zero_floats("import numpy\n")),
        ("M06_srg_q53_edge_flip", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_srg="Q^-(5,3)")),
        ("M07_srg_bvls_exact32", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_srg="bvls_exact32")),
        ("M08_srg_co3_edge_flip", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_srg="Co_3")),
        ("M09_srg_higman_sims_flip", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_srg="Higman-Sims")),
        ("M10_v120_drop_112", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_v120="drop_112")),
        ("M11_v120_bad_count", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_v120="bad_count")),
        ("M12_h109_gram_identity", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_h109="gram_id")),
        ("M13_h109_psd_neg_diag", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_h109="H109_I3")),
        ("M14_h108_barrier_psd", lambda: verify_thm1_sub112_and_srg_atlas(corrupt_h109="H108_I4")),
        ("M15_gq_drop_hit", lambda: verify_thm2_and_thm3_gq_op_bench16(corrupt_gq="gq_drop")),
        ("M16_polar_m3_formula", lambda: verify_thm2_and_thm3_gq_op_bench16(corrupt_gq="polar_m3")),
        ("M17_gh28_bad_y1", lambda: verify_thm2_and_thm3_gq_op_bench16(corrupt_gq="gh28_y")),
        ("M18_op_mcl_o2_fail", lambda: verify_thm2_and_thm3_gq_op_bench16(corrupt_op="mcl_o2")),
        ("M19_op_pstar_witt_shift", lambda: verify_thm2_and_thm3_gq_op_bench16(corrupt_op="Witt_M23")),
        ("M20_bench16_clebsch_alpha", lambda: verify_thm2_and_thm3_gq_op_bench16(corrupt_bench="Clebsch")),
        ("M21_cop5_lv_screen", lambda: verify_thm4_cop5_and_cop6(corrupt_cop5="lv_screen")),
        ("M22_cop5_mstar_sos_corrupt", lambda: verify_thm4_cop5_and_cop6(corrupt_cop5="mstar_sos")),
        ("M23_cop5_mstar_dual_corrupt", lambda: verify_thm4_cop5_and_cop6(corrupt_cop5="mstar_dual")),
        ("M24_cop5_mprime_dual_corrupt", lambda: verify_thm4_cop5_and_cop6(corrupt_cop5="mprime_dual")),
        ("M25_cop5_thm92_corrupt", lambda: verify_thm4_cop5_and_cop6(corrupt_cop5="thm92")),
        ("M26_cop6_coord_dup_lift", lambda: verify_thm4_cop5_and_cop6(corrupt_cop6="lift_dup")),
        ("M27_cop6_diag_lift_cex", lambda: verify_thm4_cop5_and_cop6(corrupt_cop6="lift_cex")),
        ("M28_cop6_m6_sos_corrupt", lambda: verify_thm4_cop5_and_cop6(corrupt_cop6="m6_sos")),
        ("M29_cop6_t6_spn_dual", lambda: verify_thm4_cop5_and_cop6(corrupt_cop6="t6_spn_dual")),
        ("M30_cop6_t6_5x5_spn5", lambda: verify_thm4_cop5_and_cop6(corrupt_cop6="t6_5x5_spn")),
        ("M31_cop6_n6_sos_corrupt", lambda: verify_thm4_cop5_and_cop6(corrupt_cop6="n6_sos")),
        ("M32_cop6_n6_dual_corrupt", lambda: verify_thm4_cop5_and_cop6(corrupt_cop6="n6_dual")),
        ("M33_cop6_dicke_36x36_pt", lambda: verify_thm4_cop5_and_cop6(corrupt_cop6="dicke_36x36_pt")),
    ]
    if tex_txt:
        mutants.extend([
            ("M34_tex_parity_mcl_o2", lambda: verify_main_tex_parity(tex_txt.replace("43.102485", "43.102486"), r1, r2, r4)),
            ("M35_tex_parity_n6_pair", lambda: verify_main_tex_parity(tex_txt.replace("-866787/2000", "-866789/2000"), r1, r2, r4)),
            ("M36_tex_parity_co3_clique", lambda: verify_main_tex_parity(tex_txt.replace("(79, 114, 122, 240, 271)", "(79, 114, 122, 240, 272)"), r1, r2, r4)),
            ("M37_tex_parity_yn6_entry", lambda: verify_main_tex_parity(tex_txt.replace("$1000000$", "$999999$"), r1, r2, r4)),
        ])

    killed = 0
    for name, fn in mutants:
        try:
            fn()
        except AssertionError:
            killed += 1
        else:
            raise AssertionError(f"SELFTEST_MUTANT_SURVIVED: {name}")
    dt = time.perf_counter() - t0
    print(f"=== Paper 10 --selftest: {killed}/{len(mutants)} fail-first mutants REJECTED in {dt:.2f}s ===")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Standalone exact verifier for Paper 10.")
    ap.add_argument("--selftest", action="store_true", help="Run fail-first mutation selftest suite.")
    args = ap.parse_args()
    if args.selftest:
        return run_selftest()
    run_full_verification(verbose=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
