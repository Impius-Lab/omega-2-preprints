#!/usr/bin/env python3
"""Standalone zero-dependency verifier for Paper 5:
"Polynomial-Space Exact Max-Cut in O*(1.9716^n) Time via Multi-Tip k-Clique"
(Houssem Aguentil, Impius-Lab).

Requires only Python 3.12+ standard library (zero third-party packages, zero floats).
Run:
    python3 verify_paper5.py
    python3 verify_paper5.py --selftest
"""
from __future__ import annotations

import argparse
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import itertools
import random
import sys
import time


def _pow_int(base: int, exp_n: int) -> int:
    assert exp_n >= 0
    res = 1
    b = base
    e = exp_n
    while e > 0:
        if e & 1:
            res *= b
        e >>= 1
        if e > 0:
            b *= b
    return res


def _dec_add_lo(ctx: object, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.add(a, b)


def _dec_add_hi(ctx: object, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.add(a, b)


def _dec_sub_lo(ctx: object, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.subtract(a, b)


def _dec_sub_hi(ctx: object, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.subtract(a, b)


def _dec_mul_lo(ctx: object, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.multiply(a, b)


def _dec_mul_hi(ctx: object, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.multiply(a, b)


def _dec_div_lo(ctx: object, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.divide(a, b)


def _dec_div_hi(ctx: object, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.divide(a, b)


def _iv_neg(a: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return (-a[1], -a[0])


def _iv_abs_ub(a: tuple[Decimal, Decimal]) -> Decimal:
    return max(abs(a[0]), abs(a[1]))


def _iv_add(ctx: object, a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return (_dec_add_lo(ctx, a[0], b[0]), _dec_add_hi(ctx, a[1], b[1]))


def _iv_sub(ctx: object, a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return (_dec_sub_lo(ctx, a[0], b[1]), _dec_sub_hi(ctx, a[1], b[0]))


def _iv_mul(ctx: object, a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    lo = min(
        _dec_mul_lo(ctx, a[0], b[0]),
        _dec_mul_lo(ctx, a[0], b[1]),
        _dec_mul_lo(ctx, a[1], b[0]),
        _dec_mul_lo(ctx, a[1], b[1]),
    )
    hi = max(
        _dec_mul_hi(ctx, a[0], b[0]),
        _dec_mul_hi(ctx, a[0], b[1]),
        _dec_mul_hi(ctx, a[1], b[0]),
        _dec_mul_hi(ctx, a[1], b[1]),
    )
    return (lo, hi)


def _iv_div_pos(ctx: object, a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    assert b[0] > Decimal(0)
    lo = min(
        _dec_div_lo(ctx, a[0], b[0]),
        _dec_div_lo(ctx, a[0], b[1]),
        _dec_div_lo(ctx, a[1], b[0]),
        _dec_div_lo(ctx, a[1], b[1]),
    )
    hi = max(
        _dec_div_hi(ctx, a[0], b[0]),
        _dec_div_hi(ctx, a[0], b[1]),
        _dec_div_hi(ctx, a[1], b[0]),
        _dec_div_hi(ctx, a[1], b[1]),
    )
    return (lo, hi)


def _frac_to_iv(ctx: object, f: Fraction) -> tuple[Decimal, Decimal]:
    return (_dec_div_lo(ctx, Decimal(f.numerator), Decimal(f.denominator)),
            _dec_div_hi(ctx, Decimal(f.numerator), Decimal(f.denominator)))


def _dec_ln_reduced_pt(ctx: object, y: Decimal, n_terms: int = 150) -> tuple[Decimal, Decimal]:
    """Outward interval for ln(y) on 1 <= y <= 2 via 2 * sum z^{2k+1}/(2k+1), z=(y-1)/(y+1)."""
    one = Decimal(1)
    if y == one:
        return (Decimal(0), Decimal(0))
    assert one < y <= Decimal(2)
    z_lo = _dec_div_lo(ctx, _dec_sub_lo(ctx, y, one), _dec_add_hi(ctx, y, one))
    z_hi = _dec_div_hi(ctx, _dec_sub_hi(ctx, y, one), _dec_add_lo(ctx, y, one))
    z2_lo = _dec_mul_lo(ctx, z_lo, z_lo)
    z2_hi = _dec_mul_hi(ctx, z_hi, z_hi)
    s_lo = Decimal(0)
    s_hi = Decimal(0)
    p_lo = z_lo
    p_hi = z_hi
    for k in range(n_terms):
        d = Decimal(2 * k + 1)
        s_lo = _dec_add_lo(ctx, s_lo, _dec_div_lo(ctx, p_lo, d))
        s_hi = _dec_add_hi(ctx, s_hi, _dec_div_hi(ctx, p_hi, d))
        p_lo = _dec_mul_lo(ctx, p_lo, z2_lo)
        p_hi = _dec_mul_hi(ctx, p_hi, z2_hi)
    denom_tail = _dec_mul_lo(ctx, Decimal(2 * n_terms + 1), _dec_sub_lo(ctx, one, z2_hi))
    rem_hi = _dec_div_hi(ctx, p_hi, denom_tail)
    s_hi = _dec_add_hi(ctx, s_hi, rem_hi)
    return (_dec_mul_lo(ctx, Decimal(2), s_lo), _dec_mul_hi(ctx, Decimal(2), s_hi))


def _dec_ln_pt(ctx: object, x: Decimal, n_terms: int = 150) -> tuple[Decimal, Decimal]:
    assert x > Decimal(0)
    one = Decimal(1)
    two = Decimal(2)
    if x < one:
        inv_lo = _dec_div_lo(ctx, one, x)
        inv_hi = _dec_div_hi(ctx, one, x)
        l_lo = _dec_ln_pt(ctx, inv_lo, n_terms=n_terms)[0]
        l_hi = _dec_ln_pt(ctx, inv_hi, n_terms=n_terms)[1]
        return (-l_hi, -l_lo)
    k = 0
    y_lo = x
    y_hi = x
    while y_hi > two:
        y_lo = _dec_div_lo(ctx, y_lo, two)
        y_hi = _dec_div_hi(ctx, y_hi, two)
        k += 1
    if y_lo < one:
        y_lo = one
    base_lo = _dec_ln_reduced_pt(ctx, y_lo, n_terms=n_terms)[0]
    base_hi = _dec_ln_reduced_pt(ctx, y_hi, n_terms=n_terms)[1]
    if k == 0:
        return (base_lo, base_hi)
    ln2 = _dec_ln_reduced_pt(ctx, two, n_terms=n_terms)
    return _iv_add(ctx, (base_lo, base_hi), _iv_mul(ctx, (Decimal(k), Decimal(k)), ln2))


def _dec_ln_iv(ctx: object, x_iv: tuple[Decimal, Decimal], n_terms: int = 150) -> tuple[Decimal, Decimal]:
    assert x_iv[0] > Decimal(0)
    return (_dec_ln_pt(ctx, x_iv[0], n_terms=n_terms)[0],
            _dec_ln_pt(ctx, x_iv[1], n_terms=n_terms)[1])


def _dec_log2_iv(ctx: object, x_iv: tuple[Decimal, Decimal], n_terms: int = 150) -> tuple[Decimal, Decimal]:
    ln2 = _dec_ln_reduced_pt(ctx, Decimal(2), n_terms=n_terms)
    return _iv_div_pos(ctx, _dec_ln_iv(ctx, x_iv, n_terms=n_terms), ln2)


def _dec_exp_unit_iv(ctx: object, y_iv: tuple[Decimal, Decimal], n_terms: int = 110) -> tuple[Decimal, Decimal]:
    """Outward interval for exp(y) on 0 <= y <= 1."""
    assert y_iv[0] >= Decimal(0) and y_iv[1] <= Decimal(1)

    def exp_pt(y: Decimal) -> tuple[Decimal, Decimal]:
        s_lo = Decimal(1)
        s_hi = Decimal(1)
        p_lo = Decimal(1)
        p_hi = Decimal(1)
        fact = 1
        for k in range(1, n_terms):
            fact *= k
            p_lo = _dec_mul_lo(ctx, p_lo, y)
            p_hi = _dec_mul_hi(ctx, p_hi, y)
            d = Decimal(fact)
            s_lo = _dec_add_lo(ctx, s_lo, _dec_div_lo(ctx, p_lo, d))
            s_hi = _dec_add_hi(ctx, s_hi, _dec_div_hi(ctx, p_hi, d))
        fact *= n_terms
        p_hi = _dec_mul_hi(ctx, p_hi, y)
        rem_hi = _dec_div_hi(ctx, _dec_mul_hi(ctx, Decimal(2), p_hi), Decimal(fact))
        return (s_lo, _dec_add_hi(ctx, s_hi, rem_hi))

    return (exp_pt(y_iv[0])[0], exp_pt(y_iv[1])[1])


def _dec_pow2_unit_iv(ctx: object, e_iv: tuple[Decimal, Decimal], n_terms: int = 110) -> tuple[Decimal, Decimal]:
    assert Decimal(0) <= e_iv[0] <= e_iv[1] <= Decimal(1)
    ln2 = _dec_ln_reduced_pt(ctx, Decimal(2), n_terms=150)
    return _dec_exp_unit_iv(ctx, _iv_mul(ctx, e_iv, ln2), n_terms=n_terms)


def _dec_pow2_pt(ctx: object, z: Decimal, n_terms: int = 110) -> tuple[Decimal, Decimal]:
    ln2 = _dec_ln_reduced_pt(ctx, Decimal(2), n_terms=150)
    if z < Decimal(0):
        pos = _dec_pow2_pt(ctx, -z, n_terms=n_terms)
        return _iv_div_pos(ctx, (Decimal(1), Decimal(1)), pos)
    k = int(z)
    frac = _dec_sub_lo(ctx, z, Decimal(k))
    frac_hi = _dec_sub_hi(ctx, z, Decimal(k))
    base = _dec_exp_unit_iv(ctx, _iv_mul(ctx, (frac, frac_hi), ln2), n_terms=n_terms)
    scale = Decimal(1 << k)
    return (_dec_mul_lo(ctx, base[0], scale), _dec_mul_hi(ctx, base[1], scale))


def _dec_log2_1p_pow2_iv(ctx: object, z_iv: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    def pt(z: Decimal) -> tuple[Decimal, Decimal]:
        one = Decimal(1)
        if z >= Decimal(0):
            p = _dec_pow2_pt(ctx, -z)
            return _iv_add(ctx, (z, z), _dec_log2_iv(ctx, _iv_add(ctx, (one, one), p)))
        p = _dec_pow2_pt(ctx, z)
        return _dec_log2_iv(ctx, _iv_add(ctx, (one, one), p))

    return (pt(z_iv[0])[0], pt(z_iv[1])[1])


def _dec_H2_iv(ctx: object, p_iv: tuple[Decimal, Decimal], n_terms: int = 150) -> tuple[Decimal, Decimal]:
    one = Decimal(1)
    half = Decimal("0.5")
    assert Decimal(0) < p_iv[0] <= p_iv[1] < one

    def h_pt(p: Decimal) -> tuple[Decimal, Decimal]:
        omp = ( _dec_sub_lo(ctx, one, p), _dec_sub_hi(ctx, one, p) )
        t1 = _iv_mul(ctx, (p, p), _dec_log2_iv(ctx, (p, p), n_terms=n_terms))
        t2 = _iv_mul(ctx, omp, _dec_log2_iv(ctx, omp, n_terms=n_terms))
        return _iv_neg(_iv_add(ctx, t1, t2))

    if p_iv[1] <= half:
        return (h_pt(p_iv[0])[0], h_pt(p_iv[1])[1])
    if p_iv[0] >= half:
        return (h_pt(p_iv[1])[0], h_pt(p_iv[0])[1])
    return (min(h_pt(p_iv[0])[0], h_pt(p_iv[1])[0]), one)


def _fmt_floor(x: Decimal, places: int = 6) -> str:
    step = Decimal(1).scaleb(-places)
    with localcontext() as c:
        c.prec = 150
        c.rounding = ROUND_FLOOR
        return str(x.quantize(step))


def _fmt_ceil(x: Decimal, places: int = 6) -> str:
    step = Decimal(1).scaleb(-places)
    with localcontext() as c:
        c.prec = 150
        c.rounding = ROUND_CEILING
        return str(x.quantize(step))


FENCHEL_CASES = (
    ("k6_opt", 6, 2, 1, 1, 1405, (
        ("L1", 0, 0, 5001779992880028479886, 5001779992880028479886),
        ("L2", 711241385875268494, 0, 5000491133843080813120, 5000491133843080813120),
        ("R1", 10000000000000000000000, 0, 3334915737004509850463, 3334915737004509850463),
        ("R2", 4490644948893795344741, 0, 535321467878773411079, 371714612664105994918),
    ), ("5.960020", "5.960021", "1.990783", "1.990784")),
    ("k7_opt", 7, 2, 2, 1, 1405, (
        ("L1", 10000000000000000000000, 0, 3334915737004509850463, 3334915737004509850463),
        ("L2", 711241385875268494, 0, 5000491133843080813120, 5000491133843080813120),
        ("R1", 10000000000000000000000, 0, 3334915737004509850463, 3334915737004509850463),
        ("R2", 4490644948893795344741, 0, 535321467878773411079, 371714612664105994918),
    ), ("6.960020", "6.960021", "1.992097", "1.992098")),
    ("k8_opt", 8, 3, 1, 1, 676, (
        ("L1", 0, 0, 5003700962250185048113, 5003700962250185048113),
        ("L2", 1064714648936478721320, 0, 3334847559924814708903, 3334847559924814708903),
        ("R1", 10000000000000000000000, 0, 3336623889437314906219, 3336623889437314906219),
        ("R2", 4481777855978818691356, 0, 732977732349111641750, 511933170847189494063),
    ), ("7.913654", "7.913655", "1.985093", "1.985094")),
    ("k9_opt", 9, 3, 2, 1, 676, (
        ("L1", 10000000000000000000000, 0, 3336623889437314906219, 3336623889437314906219),
        ("L2", 1064714648936478721320, 0, 3334847559924814708903, 3334847559924814708903),
        ("R1", 10000000000000000000000, 0, 3336623889437314906219, 3336623889437314906219),
        ("R2", 4481777855978818691356, 0, 732977732349111641750, 511933170847189494063),
    ), ("8.913654", "8.913655", "1.986744", "1.986745")),
    ("k10_opt", 10, 4, 1, 1, 500, (
        ("L1", 0, 0, 5005005005005005005005, 5005005005005005005005),
        ("L2", 1768369777769870561664, 0, 2502415306700255896122, 2502415306700255896122),
        ("R1", 10000000000000000000000, 0, 3337783711615487316422, 3337783711615487316422),
        ("R2", 4478539923595681487285, 0, 832174537519317992129, 582974202016894859604),
    ), ("9.866145", "9.866146", "1.981529", "1.981530")),
    ("k12_opt", 12, 5, 1, 1, 812, (
        ("L1", 0, 0, 5003080714725816389402, 5003080714725816389402),
        ("L2", 2069336984668006883041, 0, 2001471225449522108476, 2001471225449522108476),
        ("R1", 10000000000000000000000, 0, 3336072308956450287592, 3336072308956450287592),
        ("R2", 4218992511398195035829, 0, 812791432157650270398, 559457167514971849802),
    ), ("11.819429", "11.819430", "1.979248", "1.979249")),
    ("k20_opt", 20, 8, 3, 1, 335, (
        ("L1", 10000000000000000000000, 0, 3339980059820538384845, 3339980059820538384845),
        ("L2", 3343225894105877787522, 0, 1254496806771288521527, 1254496806771288521527),
        ("R1", 10000000000000000000000, 0, 3339980059820538384845, 3339980059820538384845),
        ("R2", 4475722154121925062139, 0, 981741916915152905486, 691003441950530594046),
    ), ("19.673439", "19.673440", "1.977492", "1.977493")),
    ("k50_opt", 50, 21, 5, 3, 298, (
        ("L1", 10000000000000000000000, 0, 3340807174887892376682, 3340807174887892376682),
        ("L2", 3141853233693450674515, 0, 1433625683464314220876, 1433625683464314220876),
        ("R1", 10000000000000000000000, 0, 3340807174887892376682, 3340807174887892376682),
        ("R2", 4430150600489768822330, 0, 1056511339698344900108, 743284290530298839342),
    ), ("49.043311", "49.043312", "1.973650", "1.973651")),
    ("k100_opt", 100, 43, 10, 4, 733, (
        ("L1", 10000000000000000000000, 0, 3336367774237596722804, 3336367774237596722804),
        ("L2", 3449885008945328552230, 0, 932109032575060435405, 932109032575060435405),
        ("R1", 10000000000000000000000, 0, 3336367774237596722804, 3336367774237596722804),
        ("R2", 4061911698772490737261, 0, 938680593076008536094, 642304603215988705908),
    ), ("98.011929", "98.011930", "1.972628", "1.972629")),
    ("k1000_opt", 1000, 429, 98, 44, 439, (
        ("L1", 10000000000000000000000, 0, 3338403041825095057034, 3338403041825095057034),
        ("L2", 3561302597097367725145, 0, 1029003402816404818029, 1029003402816404818029),
        ("R1", 10000000000000000000000, 0, 3338403041825095057034, 3338403041825095057034),
        ("R2", 4227201561175249975718, 0, 1024233177583936546194, 710465025042330800991),
    ), ("979.373377", "979.373378", "1.971608", "1.971609")),
    ("k1000_r1_fail", 1000, 442, 115, 1, 3005, (
        ("L1", 10000000000000000000000, 0, 3334073005658493287474, 3334073005658493287474),
        ("L2", 7581039647561371677795, 0, 23039102100650625213, 23039102100650625213),
        ("R1", 10000000000000000000000, 0, 3334073005658493287474, 3334073005658493287474),
        ("R2", 3610239591130348288400, 0, 795867883357985517588, 526062903382607475119),
    ), ("999.880970", "999.880971", "1.999834", "1.999835")),
)


def eval_fenchel_cert(
    ctx: object,
    m: int,
    p: int,
    r: int,
    q: int,
    pair_specs: tuple[tuple[str, int, int, int, int], ...],
    drop_fac_l: bool = False,
) -> dict[str, object]:
    k = 2 * m + p + r
    one_iv = (Decimal(1), Decimal(1))
    dm_iv = (Decimal(m), Decimal(m))
    dm1_iv = (Decimal(m - 1), Decimal(m - 1))
    dk_iv = (Decimal(k), Decimal(k))
    dkmr_iv = (Decimal(k - r), Decimal(k - r))
    dkmp_iv = (Decimal(k - p), Decimal(k - p))
    scale_int = _pow_int(10, 22)

    lq = _dec_log2_iv(ctx, (Decimal(q), Decimal(q)))
    l1mq = _dec_log2_iv(ctx, _frac_to_iv(ctx, Fraction(q - 1, q)))
    l21mq = _iv_add(ctx, one_iv, l1mq)
    neg_l1mq = _iv_neg(l1mq)
    neg_l21mq = _iv_neg(l21mq)
    neg_lq = _iv_neg(lq)

    f_coeffs = {
        "L": (_iv_mul(ctx, dm1_iv, neg_l1mq), neg_l1mq, _iv_add(ctx, _iv_mul(ctx, dkmr_iv, lq), _iv_mul(ctx, dm_iv, l1mq))),
        "R": (_iv_mul(ctx, dm1_iv, _iv_sub(ctx, one_iv, l1mq)), neg_l1mq, _iv_sub(ctx, _iv_add(ctx, _iv_mul(ctx, dk_iv, lq), _iv_mul(ctx, dm_iv, l1mq)), dm1_iv)),
    }
    d_coeffs = {
        "1": (_iv_mul(ctx, dm1_iv, neg_l21mq), neg_l21mq, _iv_add(ctx, _iv_mul(ctx, dkmp_iv, lq), _iv_mul(ctx, dm_iv, l21mq))),
        "2": (_iv_mul(ctx, dm1_iv, neg_lq), neg_lq, _iv_mul(ctx, dk_iv, lq)),
    }
    primal_los: list[Decimal] = []
    dual_his: list[Decimal] = []
    max_gap = Decimal(0)
    for tag, th_i, mu_i, u_i, v_i in pair_specs:
        if drop_fac_l and tag[0] == "L":
            continue
        fu, fv, f0 = f_coeffs[tag[0]]
        du, dv, d0 = d_coeffs[tag[1]]
        assert 0 <= th_i <= scale_int and mu_i >= 0 and 0 < v_i <= u_i < scale_int
        th_iv = _frac_to_iv(ctx, Fraction(th_i, scale_int))
        omth_iv = _frac_to_iv(ctx, Fraction(scale_int - th_i, scale_int))
        mu_iv = _frac_to_iv(ctx, Fraction(mu_i, scale_int))
        u_iv = _frac_to_iv(ctx, Fraction(u_i, scale_int))
        v_iv = _frac_to_iv(ctx, Fraction(v_i, scale_int))

        c0 = _iv_add(ctx, _iv_mul(ctx, omth_iv, f0), _iv_mul(ctx, th_iv, d0))
        cu = _iv_add(ctx, _iv_add(ctx, _iv_mul(ctx, omth_iv, fu), _iv_mul(ctx, th_iv, du)), mu_iv)
        cv = _iv_sub(ctx, _iv_add(ctx, _iv_mul(ctx, omth_iv, fv), _iv_mul(ctx, th_iv, dv)), mu_iv)
        t_u = _iv_mul(ctx, dm1_iv, _dec_log2_1p_pow2_iv(ctx, _iv_div_pos(ctx, cu, dm1_iv)))
        t_v = _dec_log2_1p_pow2_iv(ctx, cv)
        dual_iv = _iv_div_pos(ctx, _iv_add(ctx, c0, _iv_add(ctx, t_u, t_v)), lq)

        h_uv = _iv_add(ctx, _iv_mul(ctx, dm1_iv, _dec_H2_iv(ctx, u_iv)), _dec_H2_iv(ctx, v_iv))
        f_val = _iv_add(ctx, _iv_add(ctx, _iv_mul(ctx, fu, u_iv), _iv_mul(ctx, fv, v_iv)), f0)
        d_val = _iv_add(ctx, _iv_add(ctx, _iv_mul(ctx, du, u_iv), _iv_mul(ctx, dv, v_iv)), d0)
        min_fd = (min(f_val[0], d_val[0]), min(f_val[1], d_val[1]))
        primal_iv = _iv_div_pos(ctx, _iv_add(ctx, h_uv, min_fd), lq)

        assert primal_iv[0] <= dual_iv[1]
        gap = _dec_sub_hi(ctx, dual_iv[1], primal_iv[0])
        if gap > max_gap:
            max_gap = gap
        primal_los.append(primal_iv[0])
        dual_his.append(dual_iv[1])

    e_iv = (max(primal_los), max(dual_his))
    ek_over_k = _iv_div_pos(ctx, e_iv, dk_iv)
    mc_base = _dec_pow2_unit_iv(ctx, ek_over_k)
    return {"E": e_iv, "E_over_k": ek_over_k, "mc_base": mc_base, "max_gap": max_gap}


def eval_zd_limit(ctx: object, d: int, q: int, n_terms: int = 150) -> dict[str, object]:
    assert d in (2, 3, 5) and q >= 3
    one_iv = (Decimal(1), Decimal(1))
    dd_iv = (Decimal(d), Decimal(d))
    dm1_iv = (Decimal(d - 1), Decimal(d - 1))
    lq = _dec_log2_iv(ctx, (Decimal(q), Decimal(q)), n_terms=n_terms)
    ld = one_iv if d == 2 else _dec_log2_iv(ctx, dd_iv, n_terms=n_terms)
    ldm1 = (Decimal(0), Decimal(0)) if d == 2 else _dec_log2_iv(ctx, dm1_iv, n_terms=n_terms)
    if d == 2:
        l_corr = _dec_log2_iv(ctx, _frac_to_iv(ctx, Fraction(q - 1, q)), n_terms=n_terms)
        c_d1_arg = _frac_to_iv(ctx, Fraction(3 * q - 2, q))
    else:
        q_dm1 = _pow_int(q, d - 1)
        l_corr = _dec_log2_iv(ctx, _frac_to_iv(ctx, Fraction(q_dm1 + d - 1, q_dm1)), n_terms=n_terms)
        c_d1_arg = (Decimal(2 * d - 1), Decimal(2 * d - 1))
    slope_r = _iv_sub(ctx, ld, l_corr)
    u_star = _iv_div_pos(ctx, slope_r, _iv_add(ctx, slope_r, lq))
    om_u = _iv_sub(ctx, one_iv, u_star)
    hp_u = _dec_log2_iv(ctx, _iv_div_pos(ctx, om_u, u_star), n_terms=n_terms)
    assert _iv_add(ctx, _iv_add(ctx, hp_u, ldm1), slope_r)[0] > Decimal(0)
    assert _iv_sub(ctx, _iv_add(ctx, hp_u, ldm1), lq)[1] < Decimal(0)
    g_star = _iv_sub(ctx, _iv_add(ctx, _dec_H2_iv(ctx, u_star, n_terms=n_terms), _iv_mul(ctx, u_star, ldm1)), _iv_mul(ctx, u_star, lq))
    assert g_star[1] < Decimal(0)
    alpha_star = _iv_div_pos(ctx, _iv_sub(ctx, _dec_log2_iv(ctx, c_d1_arg, n_terms=n_terms), g_star), lq)
    beta_star = _iv_div_pos(ctx, _iv_mul(ctx, om_u, ld), lq)
    denom = _iv_mul(ctx, _iv_add(ctx, _iv_add(ctx, dd_iv, alpha_star), beta_star), lq)
    lim_iv = _iv_add(ctx, one_iv, _iv_div_pos(ctx, g_star, denom))
    mc_iv = _dec_pow2_unit_iv(ctx, lim_iv, n_terms=110 if n_terms >= 100 else 50)
    if d == 2:
        u_d1 = _frac_to_iv(ctx, Fraction(q, 3 * q - 2))
        om_ud1 = _iv_sub(ctx, one_iv, u_d1)
        d_d1 = _iv_add(ctx, _iv_neg(_iv_mul(ctx, alpha_star, lq)), _iv_mul(ctx, om_ud1, _iv_add(ctx, one_iv, l_corr)))
        d_fl = _iv_add(ctx, _iv_neg(_iv_mul(ctx, beta_star, lq)), _iv_mul(ctx, om_ud1, l_corr))
        d_fr = _iv_neg(_iv_mul(ctx, om_ud1, slope_r))
        val_d1 = _iv_add(ctx, _dec_H2_iv(ctx, u_d1, n_terms=n_terms), d_d1)
    else:
        u_d1 = _frac_to_iv(ctx, Fraction(d - 1, 2 * d - 1))
        om_ud1 = _iv_sub(ctx, one_iv, u_d1)
        d_d1 = _iv_add(ctx, _iv_neg(_iv_mul(ctx, alpha_star, lq)), _iv_mul(ctx, om_ud1, ld))
        d_fl = _iv_add(ctx, _iv_neg(_iv_mul(ctx, beta_star, lq)), _iv_mul(ctx, om_ud1, l_corr))
        d_fr = _iv_neg(_iv_mul(ctx, om_ud1, slope_r))
        val_d1 = _iv_add(ctx, _iv_add(ctx, _dec_H2_iv(ctx, u_d1, n_terms=n_terms), _iv_mul(ctx, u_d1, ldm1)), d_d1)
    assert d_d1[1] < d_fl[0] and d_fl[1] < d_fr[0]
    eq_err = _iv_abs_ub(_iv_sub(ctx, val_d1, g_star))
    return {"lim": lim_iv, "mc_base": mc_iv, "alpha": alpha_star, "beta": beta_star, "u_star": u_star, "g_star": g_star, "eq_err": eq_err}


def certify_q422_global_bnb(corrupt: bool = False) -> tuple[bool, int]:
    with localcontext() as qctx:
        qctx.prec = 24
        qctx.rounding = ROUND_FLOOR
        nt = 16
        ln2_q = _dec_ln_reduced_pt(qctx, Decimal(2), n_terms=nt)
        one_q = (Decimal(1), Decimal(1))
        two_q = (Decimal(2), Decimal(2))
        half_q = Decimal("0.5")
        if corrupt:
            # False claim: q = 420 is globally optimal (must fail because q = 422 beats 420).
            lim422_hi = eval_zd_limit(qctx, 2, 420, n_terms=nt)["lim"][1]  # type: ignore[index]
            stack = [(421, 1 << 24), (3, 419)]
        else:
            lim422_hi = eval_zd_limit(qctx, 2, 422, n_terms=nt)["lim"][1]  # type: ignore[index]
            stack = [(423, 1 << 24), (3, 421)]
        ln_cache: dict[int, tuple[Decimal, Decimal]] = {}
        boxes = 0
        while stack:
            ql, qr = stack.pop()
            if ql not in ln_cache:
                ln_cache[ql] = _dec_ln_pt(qctx, Decimal(ql), n_terms=nt)
            if qr not in ln_cache:
                ln_cache[qr] = _dec_ln_pt(qctx, Decimal(qr), n_terms=nt)
            lq = _iv_div_pos(qctx, (ln_cache[ql][0], ln_cache[qr][1]), ln2_q)
            om_invq = (_frac_to_iv(qctx, Fraction(ql - 1, ql))[0], _frac_to_iv(qctx, Fraction(qr - 1, qr))[1])
            l_corr = _iv_div_pos(qctx, _dec_ln_iv(qctx, om_invq, n_terms=nt), ln2_q)
            slope_r = _iv_sub(qctx, one_q, l_corr)
            u_lo = _iv_div_pos(qctx, (slope_r[0], slope_r[0]), _iv_add(qctx, (slope_r[0], slope_r[0]), (lq[1], lq[1])))[0]
            u_hi = _iv_div_pos(qctx, (slope_r[1], slope_r[1]), _iv_add(qctx, (slope_r[1], slope_r[1]), (lq[0], lq[0])))[1]
            if u_hi <= half_q:
                hp_ulo = _iv_div_pos(qctx, _dec_ln_iv(qctx, _iv_div_pos(qctx, _iv_sub(qctx, one_q, (u_lo, u_lo)), (u_lo, u_lo)), n_terms=nt), ln2_q)
                if hp_ulo[1] < lq[0]:
                    h_uhi = _dec_H2_iv(qctx, (u_hi, u_hi), n_terms=nt)
                    h_ulo = _dec_H2_iv(qctx, (u_lo, u_lo), n_terms=nt)
                    g_iv = (_iv_sub(qctx, h_uhi, _iv_mul(qctx, (u_hi, u_hi), (lq[1], lq[1])))[0],
                            _iv_sub(qctx, h_ulo, _iv_mul(qctx, (u_lo, u_lo), (lq[0], lq[0])))[1])
                else:
                    g_iv = _iv_sub(qctx, _dec_H2_iv(qctx, (u_lo, u_hi), n_terms=nt), _iv_mul(qctx, (u_lo, u_hi), lq))
            else:
                g_iv = _iv_sub(qctx, _dec_H2_iv(qctx, (u_lo, u_hi), n_terms=nt), _iv_mul(qctx, (u_lo, u_hi), lq))
            if g_iv[0] >= Decimal(0):
                lb = Decimal(1)
            elif g_iv[1] >= Decimal(0):
                lb = Decimal(0)
            else:
                c_d1 = (_frac_to_iv(qctx, Fraction(3 * ql - 2, ql))[0], _frac_to_iv(qctx, Fraction(3 * qr - 2, qr))[1])
                lc_d1 = _iv_div_pos(qctx, _dec_ln_iv(qctx, c_d1, n_terms=nt), ln2_q)
                s_iv = _iv_add(qctx, _iv_add(qctx, _iv_mul(qctx, two_q, lq), lc_d1), _iv_sub(qctx, one_q, (u_lo, u_hi)))
                lb = _iv_div_pos(qctx, (s_iv[0], s_iv[0]), _iv_sub(qctx, (s_iv[0], s_iv[0]), (g_iv[0], g_iv[0])))[0]
            if lb > lim422_hi:
                boxes += 1
            elif ql == qr or boxes > 800:
                return False, boxes
            else:
                mid = (ql + qr) // 2
                stack.append((mid + 1, qr))
                stack.append((ql, mid))
        return True, boxes


def verify_multilinear_int(m: int, p: int, r: int, q: int, t: int, seed: int, corrupt_sign: bool = False) -> tuple[bool, int, int]:
    rng = random.Random(seed)
    n = _pow_int(q, t)
    mat_a = [[rng.randint(-1, 2) for _ in range(n)] for _ in range(n)]

    def to_digits(v: int) -> tuple[int, ...]:
        ds = []
        for _ in range(t):
            ds.append(v % q)
            v //= q
        return tuple(ds)

    def from_digits(ds: list[int]) -> int:
        v = 0
        for x in reversed(ds):
            v = v * q + x
        return v

    digs = [to_digits(v) for v in range(n)]
    z_true = 0
    for a in itertools.product(range(n), repeat=m):
        for c in itertools.product(range(n), repeat=m):
            vs = a + c
            w_int = 1
            for i in range(2 * m):
                for j in range(i + 1, 2 * m):
                    w_int *= mat_a[vs[i]][vs[j]]
            if w_int == 0:
                continue
            for e in itertools.product(range(n), repeat=p):
                w_e = w_int
                for i in range(p):
                    for j in range(i + 1, p):
                        w_e *= mat_a[e[i]][e[j]]
                for j in range(m):
                    for i in range(p):
                        w_e *= mat_a[a[j]][e[i]] * mat_a[c[j]][e[i]]
                if w_e == 0:
                    continue
                for f in itertools.product(range(n), repeat=r):
                    w_f = w_e
                    for i in range(r):
                        for j in range(i + 1, r):
                            w_f *= mat_a[f[i]][f[j]]
                    for i in range(p):
                        for j in range(r):
                            w_f *= mat_a[e[i]][f[j]]
                    for j in range(m):
                        for i in range(r):
                            w_f *= mat_a[a[j]][f[i]] * mat_a[c[j]][f[i]]
                    z_true += w_f

    ell = m * t
    n_sub = 1 << ell
    z_fac_tot = 0
    z_dir_tot = 0
    all_eq = True
    for mask in range(n_sub):
        s_set = {idx for idx in range(ell) if (mask >> idx) & 1}
        gh_per_i = [
            [(g, h) for g in range(q) for h in range(q)] if idx in s_set
            else [(g, h) for g in range(q) for h in range(g + 1, q)]
            for idx in range(ell)
        ]
        non_s = [idx for idx in range(ell) if idx not in s_set]
        zs_fac = 0
        for e in itertools.product(range(n), repeat=p):
            w_ee = 1
            for i in range(p):
                for j in range(i + 1, p):
                    w_ee *= mat_a[e[i]][e[j]]
            if w_ee == 0:
                continue
            for gh in itertools.product(*gh_per_i):
                l_val = 0
                for bits in range(1 << len(non_s)):
                    s_d = [gh[idx][0] for idx in range(ell)]
                    w_d = [gh[idx][1] for idx in range(ell)]
                    sgn = 1
                    for bi, idx in enumerate(non_s):
                        if (bits >> bi) & 1:
                            s_d[idx], w_d[idx] = w_d[idx], s_d[idx]
                            sgn = -sgn
                    a = tuple(from_digits(s_d[j * t : (j + 1) * t]) for j in range(m))
                    c = tuple(from_digits(w_d[j * t : (j + 1) * t]) for j in range(m))
                    vs = a + c
                    wu = sgn
                    for i in range(2 * m):
                        for j in range(i + 1, 2 * m):
                            wu *= mat_a[vs[i]][vs[j]]
                    for j in range(m):
                        for i in range(p):
                            wu *= mat_a[a[j]][e[i]]
                    l_val += wu
                if l_val == 0:
                    continue
                r_val = 0
                for f in itertools.product(range(n), repeat=r):
                    w_ef = w_ee
                    for i in range(r):
                        for j in range(i + 1, r):
                            w_ef *= mat_a[f[i]][f[j]]
                    for i in range(p):
                        for j in range(r):
                            w_ef *= mat_a[e[i]][f[j]]
                    if w_ef == 0:
                        continue
                    prod_r = w_ef
                    for j in range(m):
                        non_sj = [off for off in range(t) if (j * t + off) not in s_set]
                        rj = 0
                        for bits in range(1 << len(non_sj)):
                            ap_d = [gh[j * t + off][1] if (j * t + off) in s_set else gh[j * t + off][0] for off in range(t)]
                            cp_d = [gh[j * t + off][0] if (j * t + off) in s_set else gh[j * t + off][1] for off in range(t)]
                            sgn = 1
                            for bi, off in enumerate(non_sj):
                                if (bits >> bi) & 1:
                                    ap_d[off], cp_d[off] = cp_d[off], ap_d[off]
                                    sgn = 1 if corrupt_sign else -sgn
                            ap = from_digits(ap_d)
                            cp = from_digits(cp_d)
                            wp = sgn
                            for i in range(r):
                                wp *= mat_a[ap][f[i]] * mat_a[cp][f[i]]
                            for i in range(p):
                                wp *= mat_a[cp][e[i]]
                            rj += wp
                        prod_r *= rj
                        if prod_r == 0:
                            break
                    r_val += prod_r
                zs_fac += l_val * r_val
        z_fac_tot += zs_fac

        zs_dir = 0
        for a in itertools.product(range(n), repeat=m):
            s_d = [d for v in a for d in digs[v]]
            for cp in itertools.product(range(n), repeat=m):
                wp_d = [d for v in cp for d in digs[v]]
                if any(s_d[idx] != wp_d[idx] for idx in s_set):
                    continue
                choices_per_i = []
                for idx in range(ell):
                    if idx in s_set:
                        choices_per_i.append([(x, x, 1) for x in range(q)])
                    elif s_d[idx] == wp_d[idx]:
                        choices_per_i.append([(x, x, -1) for x in range(q) if x != s_d[idx]])
                    else:
                        choices_per_i.append([(wp_d[idx], s_d[idx], 1)])
                for f in itertools.product(range(n), repeat=r):
                    sum1 = 0
                    for ch in itertools.product(*choices_per_i):
                        w_d = [x[0] for x in ch]
                        sp_d = [x[1] for x in ch]
                        ks_val = 1
                        for x in ch:
                            ks_val *= x[2]
                        c = tuple(from_digits(w_d[j * t : (j + 1) * t]) for j in range(m))
                        ap = tuple(from_digits(sp_d[j * t : (j + 1) * t]) for j in range(m))
                        vs = a + c
                        w1 = ks_val
                        for i in range(2 * m):
                            for j in range(i + 1, 2 * m):
                                w1 *= mat_a[vs[i]][vs[j]]
                        for j in range(m):
                            for i in range(r):
                                w1 *= mat_a[ap[j]][f[i]]
                        sum1 += w1
                    if sum1 == 0:
                        continue
                    w_ff = 1
                    for i in range(r):
                        for j in range(i + 1, r):
                            w_ff *= mat_a[f[i]][f[j]]
                    for j in range(m):
                        for i in range(r):
                            w_ff *= mat_a[cp[j]][f[i]]
                    sum2 = 0
                    for e in itertools.product(range(n), repeat=p):
                        w2 = w_ff
                        for i in range(p):
                            for j in range(i + 1, p):
                                w2 *= mat_a[e[i]][e[j]]
                        for i in range(p):
                            for j in range(r):
                                w2 *= mat_a[e[i]][f[j]]
                        for j in range(m):
                            for i in range(p):
                                w2 *= mat_a[a[j]][e[i]] * mat_a[cp[j]][e[i]]
                        sum2 += w2
                    zs_dir += sum1 * sum2
        z_dir_tot += zs_dir
        if zs_fac != zs_dir:
            all_eq = False
    return (all_eq and z_fac_tot == z_true and z_dir_tot == z_true), z_true, n_sub


def verify_z3_k8(q: int, seed: int, corrupt_mult: bool = False) -> tuple[bool, int]:
    rng = random.Random(seed)
    mat_a = [[rng.randint(-1, 2) for _ in range(q)] for _ in range(q)]
    z_true = 0
    for tup in itertools.product(range(q), repeat=8):
        w = 1
        for i in range(8):
            for j in range(i + 1, 8):
                w *= mat_a[tup[i]][tup[j]]
        z_true += w
    orbs = []
    seen = set()
    for x in itertools.product(range(q), repeat=3):
        if x in seen:
            continue
        sh1 = (x[1], x[2], x[0])
        sh2 = (x[2], x[0], x[1])
        orb = [x] if x == sh1 else [x, sh1, sh2]
        for y in orb:
            seen.add(y)
        orbs.append((orb, (1 if corrupt_mult else 3) if len(orb) == 1 else 1))
    z_fac = 0
    z_dir = 0
    ok = True
    for choice in itertools.product((0, 1, 2), repeat=2):
        sgn = -1 if (sum(1 for ci in choice if ci != 0) & 1) else 1
        blk_dom = [orbs if choice[j] == 0 else [([xp], 1) for xp in itertools.product(range(q), repeat=3)] for j in range(2)]
        zf = 0
        for e in range(q):
            for orb_tup in itertools.product(*blk_dom):
                mult = sgn
                ul, pl = [], []
                for j in range(2):
                    orb, wt = orb_tup[j]
                    mult *= wt
                    if choice[j] == 0:
                        ul.append(orb)
                        pl.append(orb)
                    elif choice[j] == 1:
                        xp = orb[0]
                        ul.append([(xp[1], xp[2], xp[0])])
                        pl.append([xp])
                    else:
                        xp = orb[0]
                        ul.append([(xp[2], xp[0], xp[1])])
                        pl.append([xp])
                lv = 0
                for u0 in ul[0]:
                    for u1 in ul[1]:
                        vs = u0 + u1
                        wu = 1
                        for i in range(6):
                            for j in range(i + 1, 6):
                                wu *= mat_a[vs[i]][vs[j]]
                        lv += wu * mat_a[vs[0]][e] * mat_a[vs[1]][e] * mat_a[vs[3]][e] * mat_a[vs[4]][e]
                rv = 0
                for f in range(q):
                    r0 = sum(mat_a[xp[0]][f] * mat_a[xp[1]][f] * mat_a[xp[2]][f] * mat_a[xp[2]][e] for xp in pl[0])
                    r1 = sum(mat_a[xp[0]][f] * mat_a[xp[1]][f] * mat_a[xp[2]][f] * mat_a[xp[2]][e] for xp in pl[1])
                    rv += mat_a[e][f] * r0 * r1
                zf += mult * lv * rv
        zd = 0
        for a0, b0, a1, b1, cp0, cp1, f in itertools.product(range(q), repeat=7):
            fixed = ((a0, b0, cp0), (a1, b1, cp1))
            ch_j = []
            valid = True
            for j in range(2):
                aj, bj, cpj = fixed[j]
                if choice[j] == 0:
                    lst = [(cpj, aj, bj)]
                    if bj == cpj:
                        lst.extend((xv, xv, aj) for xv in range(q))
                    if aj == cpj:
                        lst.extend((xv, bj, xv) for xv in range(q))
                    ch_j.append(lst)
                elif choice[j] == 1:
                    if bj != cpj:
                        valid = False
                        break
                    ch_j.append([(xv, xv, aj) for xv in range(q)])
                else:
                    if aj != cpj:
                        valid = False
                        break
                    ch_j.append([(xv, bj, xv) for xv in range(q)])
            if not valid:
                continue
            s1 = 0
            for c0, ap0, bp0 in ch_j[0]:
                for c1, ap1, bp1 in ch_j[1]:
                    vs = (a0, b0, c0, a1, b1, c1)
                    w1 = sgn
                    for i in range(6):
                        for j in range(i + 1, 6):
                            w1 *= mat_a[vs[i]][vs[j]]
                    s1 += w1 * mat_a[ap0][f] * mat_a[bp0][f] * mat_a[ap1][f] * mat_a[bp1][f]
            s2 = sum(
                mat_a[e][f] * mat_a[a0][e] * mat_a[b0][e] * mat_a[cp0][e] * mat_a[a1][e] * mat_a[b1][e] * mat_a[cp1][e] * mat_a[cp0][f] * mat_a[cp1][f]
                for e in range(q)
            )
            zd += s1 * s2
        if zf != zd:
            ok = False
        z_fac += zf
        z_dir += zd
    return (ok and z_fac == z_true and z_dir == z_true), z_true


def run_all() -> None:
    t0 = time.perf_counter()
    with localcontext() as ctx:
        ctx.prec = 135
        ctx.rounding = ROUND_FLOOR

        # 1. Certify all finite-k Fenchel primal-dual certificates (Table 1)
        for name, k, m, p, r, q, specs, exp in FENCHEL_CASES:
            res = eval_fenchel_cert(ctx, m, p, r, q, specs)
            e_iv = res["E"]  # type: ignore[assignment]
            b_iv = res["mc_base"]  # type: ignore[assignment]
            gap = res["max_gap"]  # type: ignore[assignment]
            assert gap < Decimal("1e-18"), (name, gap)
            assert _fmt_floor(e_iv[0], 6) == exp[0] and _fmt_ceil(e_iv[1], 6) == exp[1], (name, e_iv, exp)
            assert _fmt_floor(b_iv[0], 6) == exp[2] and _fmt_ceil(b_iv[1], 6) == exp[3], (name, b_iv, exp)
            if name == "k8_opt":
                assert b_iv[1] < Decimal("1.99")
        print(f"[PASS] 11/11 finite-k Fenchel primal-dual bounds certified (all gaps < 1e-18; k=8 base < 1.985094 < 1.99).")

        # 2. Certify closed-form asymptotic limits (d=2, 3, 5) & global q*=422 uniqueness
        z2 = eval_zd_limit(ctx, 2, 422)
        z3 = eval_zd_limit(ctx, 3, 1319)
        z5 = eval_zd_limit(ctx, 5, 4083)
        assert _fmt_floor(z2["lim"][0], 8) == "0.97931066" and _fmt_ceil(z2["lim"][1], 8) == "0.97931067"
        assert _fmt_floor(z2["mc_base"][0], 6) == "1.971523" and _fmt_ceil(z2["mc_base"][1], 6) == "1.971524"
        assert _fmt_floor(z2["alpha"][0], 6) == "0.229736" and _fmt_ceil(z2["alpha"][1], 6) == "0.229737"
        assert _fmt_floor(z2["beta"][0], 6) == "0.102832" and _fmt_ceil(z2["beta"][1], 6) == "0.102833"
        assert z2["eq_err"] < Decimal("1e-120")
        assert _fmt_floor(z3["lim"][0], 8) == "0.98089907" and _fmt_ceil(z3["lim"][1], 8) == "0.98089908"
        assert _fmt_floor(z3["mc_base"][0], 6) == "1.973695" and _fmt_ceil(z3["mc_base"][1], 6) == "1.973696"
        assert _fmt_floor(z5["lim"][0], 8) == "0.98514502" and _fmt_ceil(z5["lim"][1], 8) == "0.98514503"
        assert _fmt_floor(z5["mc_base"][0], 6) == "1.979512" and _fmt_ceil(z5["mc_base"][1], 6) == "1.979513"
        assert z2["mc_base"][1] < z3["mc_base"][0] and z3["mc_base"][1] < z5["mc_base"][0]

        # Tail bound for q >= 2^24
        q_tail = 1 << 24
        d_tail = _iv_neg(_dec_log2_iv(ctx, _frac_to_iv(ctx, Fraction(q_tail - 1, q_tail))))
        num_t = _iv_add(ctx, (Decimal(1), Decimal(1)), d_tail)
        den_t = _iv_mul(ctx, (Decimal(2), Decimal(2)), _iv_add(ctx, num_t, (Decimal(24), Decimal(24))))
        tail_ub = _iv_div_pos(ctx, num_t, den_t)[1]
        sav422_lo = _dec_sub_lo(ctx, Decimal(1), z2["lim"][1])
        assert tail_ub < Decimal("0.020001") and tail_ub < sav422_lo

    bnb_ok, boxes = certify_q422_global_bnb()
    assert bnb_ok and boxes > 0
    print(f"[PASS] Closed-form Z_2/Z_3/Z_5 limits & global q*=422 uniqueness certified ({boxes} BnB boxes + q>=2^24 tail).")

    # 3. Concrete exact integer multilinear identities (56/56 subsets + 9/9 Z_3 choices)
    total_sub = 0
    for m, p, r, q, t, seed, exp_z in [
        (2, 1, 1, 2, 2, 101, 75570),
        (2, 2, 1, 2, 2, 102, 49930983),
        (3, 1, 1, 2, 1, 103, 266306616),
        (3, 1, 1, 3, 1, 105, 31),
        (3, 2, 1, 2, 1, 104, 68719476737),
    ]:
        ok, zv, nsub = verify_multilinear_int(m, p, r, q, t, seed)
        assert ok and zv == exp_z, (m, p, r, q, t, ok, zv)
        total_sub += nsub
    assert total_sub == 56
    ok_z3, z3_v = verify_z3_k8(2, 303)
    assert ok_z3 and z3_v == 2
    print("[PASS] Exact integer identities Z_true == Z_factored == Z_direct verified (56/56 subsets + 9/9 Z_3 choices).")

    # 4. Exact k=5 algebraic cancellation identities
    for q in (2, 3, 5, 16, 256):
        for t in (1, 2, 3, 4):
            for s in range(t + 1):
                c = t - s
                assert _pow_int(q, 2 * s) * _pow_int(q * (q - 1) // 2, c) * _pow_int(2, c) == _pow_int(q, 2 * s) * _pow_int(q * (q - 1), c)
                if q >= 3:
                    assert _pow_int(q * (q - 1) * (q - 2) // 6, c) * _pow_int(6, c) == _pow_int(q * (q - 1) * (q - 2), c)
                    assert _pow_int((q * q * q - q) // 3, c) * _pow_int(3, c) == _pow_int(q * q * q - q, c)
    print(f"[PASS] Exact k=5 cancellation obstructions verified (elapsed {time.perf_counter() - t0:.2f}s).")


def run_selftest() -> None:
    run_all()
    # Fail-first adversarial mutation checks
    ok_sign, _, _ = verify_multilinear_int(2, 1, 1, 2, 2, 101, corrupt_sign=True)
    assert not ok_sign, "corrupt_sign mutant survived"
    ok_z3, _ = verify_z3_k8(2, 303, corrupt_mult=True)
    assert not ok_z3, "corrupt_mult Z_3 mutant survived"
    ok_bnb, _ = certify_q422_global_bnb(corrupt=True)
    assert not ok_bnb, "corrupt q*=422 BnB mutant survived"
    with localcontext() as ctx:
        ctx.prec = 135
        ctx.rounding = ROUND_FLOOR
        name, k, m, p, r, q, specs, exp = FENCHEL_CASES[-1]  # k1000_r1_fail
        res_bad = eval_fenchel_cert(ctx, m, p, r, q, specs, drop_fac_l=True)
        assert res_bad["E"][1] < Decimal("990"), "drop_fac_l mutant did not change k1000_r1_fail"
    print("[SELFTEST PASS] 4/4 fail-first adversarial mutants caught.")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        run_selftest()
    else:
        run_all()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
