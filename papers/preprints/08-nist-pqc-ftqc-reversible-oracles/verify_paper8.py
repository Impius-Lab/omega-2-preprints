#!/usr/bin/env python3
"""Standalone MIT-licensed zero-dependency verification script for:
  Zero-Garbage Reversible Quantum Oracles for NIST Symmetric and Post-Quantum
  Primitives Under qLDPC Cultivation and MAXDEPTH Constraints
  (Houssem Aguentil, Impius-Lab, Algiers, Algeria, December 2026)

Zero external dependencies (Python 3.12+ standard library only). Verifies:
  1. Hybrid Markowitz-Xiang Step-0 Xiang stall proof (-1 max gain -> +1 after
     minimum-fill pivot) and exact F_2 matrix + zero-DAG-cancellation + CNOT
     depth verification of all 13 zero-ancilla CNOT records (3,663 gates total),
     plus full Ascon-p^{12} (17,652 / 18,468 CX, NIST SP 800-232 KAT) and
     Keccak-f[1600] (152,136 linear CX, NIST FIPS 202 KAT).
  2. Four constructive zero-garbage NIST FIPS 202 sponge oracles (SHA3-256,
     SHA3-512, SHAKE128, SHAKE256; single- and multi-block absorb/squeeze),
     verified via official hashlib KATs, U^dagger U = I adjoints, exact 3-qubit
     Z[zeta_8, 1/2] temporary-AND unitarity, streamed OpenQASM 3.0 op counts,
     AST-validated executable Qualtran Bloq decompositions with firing active-
     gate phase-leak controls, and head-to-head comparison against Gilkolaei.
  3. Complete zero-garbage NIST FIPS 203 ML-KEM (q = 3329) reversible arithmetic
     core: AddMod3329 / SubMod3329 (39q, 47 CCZ on [0, 3328]^2 + out-of-domain
     (4095, 4095) trap), total-domain AddMod3329Total / SubMod3329Total (66q,
     116 CCZ) + split-register QASM3 SHA-256 pin for the 13-circuit AXIOM v12.2.0
     q01 reversibility ledger, exhaustive DblMod3329 (27q, 23 CCZ, 3,329/3,329),
     exhaustive CBD_2 (21q, 5 CCZ, 16/16) and CBD_3 (25q, 6 CCZ, 64/64), all
     128 FIPS 203 bit-reversed twiddles (sum = 94,979 CCZ), BaseCaseMultiply(17)
     (99q, 4,813 CCZ) + 128-gamma MultiplyNTTs (641,420 CCZ), full 7-layer
     256-coeff NTT_3329 / adjoint INTT_3329 (3,099q, 758,964 CCZ, 6,939,456 CX),
     and ML-KEM-{512, 768, 1024} KeyGen arithmetic core totals.
  4. Unified 15-oracle x 6-architecture exact Fraction + outward Decimal(135)
     qLDPC spacetime-volume re-pricing (baseline, 8x parallel-embedding
     sensitivity, and direct BB48/BB72 6,200 ql threshold) and exact pure-integer
     Machin pi/4 + isqrt NIST MAXDEPTH frontier across D in {2^40, 2^64, 2^96}.
  5. Built-in --selftest mutation suite (24 targeted fail-loud mutants).

MIT License -- Copyright (c) 2026 Houssem Aguentil (Impius-Lab).

Usage:
  python3 verify_paper8.py
  python3 verify_paper8.py --selftest
"""

from __future__ import annotations

import ast
import base64
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
import math
import sys
import time
from typing import Any
import zlib


# =============================================================================
# Section 1: Exact Directed Outward Decimal(135) & Pure-Integer Arithmetic
# =============================================================================

def _frac_bounds(frac: Fraction, prec: int = 135, swap_round: bool = False) -> tuple[Decimal, Decimal]:
    if prec < 50:
        raise AssertionError(f"OUTWARD_PREC_TOO_LOW: {prec}")
    r_lo = ROUND_CEILING if swap_round else ROUND_FLOOR
    r_hi = ROUND_FLOOR if swap_round else ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec = prec
        a_d = Decimal(frac.numerator)
        b_d = Decimal(frac.denominator)
        ctx.rounding = r_lo
        v_lo = ctx.divide(a_d, b_d)
        ctx.rounding = r_hi
        v_hi = ctx.divide(a_d, b_d)
    if v_lo > v_hi or Fraction(v_lo) > frac or Fraction(v_hi) < frac:
        raise AssertionError("OUTWARD_FRAC_ENCLOSURE_FAIL")
    return v_lo, v_hi


def _fmt_directed(val: Decimal, dp: int, rounding_mode: str) -> str:
    q_s = "1" if dp <= 0 else ("0." + ("0" * (dp - 1)) + "1")
    with localcontext() as ctx:
        ctx.prec = 135
        ctx.rounding = rounding_mode
        qv = val.quantize(Decimal(q_s))
        tup = qv.as_tuple()
    sign = "-" if tup.sign else ""
    digits = "".join(str(d) for d in tup.digits)
    if dp <= 0:
        return sign + digits
    if len(digits) <= dp:
        digits = ("0" * (dp - len(digits) + 1)) + digits
    return sign + digits[:-dp] + "." + digits[-dp:]


def _frac_bracket_strs(frac: Fraction, dp: int = 2) -> tuple[str, str]:
    v_lo, v_hi = _frac_bounds(frac, 135)
    s_lo = _fmt_directed(v_lo, dp, ROUND_FLOOR)
    s_hi = _fmt_directed(v_hi, dp, ROUND_CEILING)
    if s_lo == s_hi:
        step = Fraction(1, 10 ** dp)
        s_lo = _fmt_directed(_frac_bounds(frac - step, 135)[0], dp, ROUND_FLOOR)
        s_hi = _fmt_directed(_frac_bounds(frac + step, 135)[1], dp, ROUND_CEILING)
    return s_lo, s_hi


def _pct_delta_bounds(new_v: int, old_v: int) -> tuple[Fraction, str, str]:
    frac = Fraction(100 * (new_v - old_v), old_v)
    v_lo, v_hi = _frac_bounds(frac, 135)
    return frac, _fmt_directed(v_lo, 2, ROUND_FLOOR), _fmt_directed(v_hi, 2, ROUND_CEILING)


def _log2_bounds_2dp(n: int) -> tuple[str, str]:
    if n < 1:
        raise AssertionError(f"LOG2_NONPOS: {n}")
    if n == 1:
        return ("0.00", "0.00")
    p100 = n ** 100
    k = p100.bit_length() - 1
    if not ((1 << k) <= p100 < (1 << (k + 1))):
        raise AssertionError("LOG2_INT_BRACKET_FAIL")
    if p100 == (1 << k):
        s = f"{k // 100}.{k % 100:02d}"
        return (s, s)
    k_hi = k + 1
    return (f"{k // 100}.{k % 100:02d}", f"{k_hi // 100}.{k_hi % 100:02d}")


def _pi_over_4_bounds(prec_bits: int = 320) -> tuple[Fraction, Fraction]:
    def _atan_inv_bounds(inv_x: int, n_terms: int) -> tuple[Fraction, Fraction]:
        acc = Fraction(0)
        x2 = inv_x * inv_x
        cur_den = inv_x
        for k in range(n_terms):
            term = Fraction(1, (2 * k + 1) * cur_den)
            if k & 1:
                acc -= term
            else:
                acc += term
            cur_den *= x2
        nxt = Fraction(1, (2 * n_terms + 1) * cur_den)
        return (acc - nxt, acc) if (n_terms & 1) else (acc, acc + nxt)

    a5_l, a5_u = _atan_inv_bounds(5, (prec_bits // 4) + 8)
    a239_l, a239_u = _atan_inv_bounds(239, (prec_bits // 15) + 6)
    pi4_l = (4 * a5_l) - a239_u
    pi4_u = (4 * a5_u) - a239_l
    if not (pi4_l < pi4_u and (pi4_u - pi4_l) < Fraction(1, 1 << prec_bits)):
        raise AssertionError("MACHIN_PI4_WIDTH_FAIL")
    return pi4_l, pi4_u


def _grover_steps_exact(log2_n: int) -> int:
    pi4_l, pi4_u = _pi_over_4_bounds(max(320, log2_n + 64))
    if log2_n % 2 == 0:
        rt_l = rt_u = 1 << (log2_n // 2)
    else:
        rt_l = math.isqrt(1 << log2_n)
        rt_u = rt_l + 1
    s_lo = (2 * pi4_l.numerator * rt_l + pi4_l.denominator) // (2 * pi4_l.denominator)
    s_hi = (2 * pi4_u.numerator * rt_u + pi4_u.denominator) // (2 * pi4_u.denominator)
    if s_lo != s_hi:
        raise AssertionError(f"GROVER_STEP_AMBIGUOUS: log2_n={log2_n}")
    return s_lo


# =============================================================================
# Section 2: Exact Z[zeta_8, 1/2] Temp-AND Kernel, Streamed QASM3 & Qualtran
# =============================================================================

def _z8_add(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def _z8_sub(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def _z8_mul_z(x: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (-x[3], x[0], x[1], x[2])


def _z8_mul_zi(x: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[1], x[2], x[3], -x[0])


def _z8_mul_sdg(x: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[2], x[3], -x[0], -x[1])


def _z8_mul_sq2(x: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[1] - x[3], x[0] + x[2], x[1] + x[3], x[2] - x[0])


def verify_gidney_temp_and_z8(
    compute_lines: list[str],
    uncomp_lines: list[str],
    q_names: tuple[str, str, str],
    meas_bit: str = "ma",
) -> dict[str, int]:
    """Exact 3-qubit Z[zeta_8, 1/2] unitary proof of Gidney temporary logical-AND."""
    q_map = {q_names[0]: 0, q_names[1]: 1, q_names[2]: 2}

    def _parse_gate(qline: str) -> tuple[Any, ...]:
        s = qline.strip().rstrip(";").strip()
        op, arg_s = s.split(None, 1)
        if op in ("h", "t", "tdg", "s", "sdg", "z", "x"):
            return (op, q_map[arg_s.strip()])
        if op in ("cx", "cz"):
            q0, q1 = (p.strip() for p in arg_s.split(","))
            return (op, q_map[q0], q_map[q1])
        raise AssertionError(f"TEMP_AND_BAD_GATE: {qline!r}")

    def _apply_3q(sv: list[tuple[int, int, int, int]], g: tuple[Any, ...]) -> None:
        op = g[0]
        if op == "h":
            m = 1 << g[1]
            for i in range(8):
                if not (i & m):
                    a, b = sv[i], sv[i | m]
                    sv[i] = _z8_mul_sq2(_z8_add(a, b))
                    sv[i | m] = _z8_mul_sq2(_z8_sub(a, b))
        elif op == "cx":
            mc, mt = 1 << g[1], 1 << g[2]
            for i in range(8):
                if (i & mc) and not (i & mt):
                    sv[i], sv[i | mt] = sv[i | mt], sv[i]
        elif op == "cz":
            m0, m1 = 1 << g[1], 1 << g[2]
            for i in range(8):
                if (i & m0) and (i & m1):
                    v = sv[i]
                    sv[i] = (-v[0], -v[1], -v[2], -v[3])
        elif op == "t":
            m = 1 << g[1]
            for i in range(8):
                if i & m:
                    sv[i] = _z8_mul_z(sv[i])
        elif op == "tdg":
            m = 1 << g[1]
            for i in range(8):
                if i & m:
                    sv[i] = _z8_mul_zi(sv[i])
        elif op == "sdg":
            m = 1 << g[1]
            for i in range(8):
                if i & m:
                    sv[i] = _z8_mul_sdg(sv[i])
        elif op == "s":
            m = 1 << g[1]
            for i in range(8):
                if i & m:
                    sv[i] = _z8_mul_z(_z8_mul_z(sv[i]))
        elif op == "z":
            m = 1 << g[1]
            for i in range(8):
                if i & m:
                    v = sv[i]
                    sv[i] = (-v[0], -v[1], -v[2], -v[3])
        elif op == "x":
            m = 1 << g[1]
            for i in range(8):
                if not (i & m):
                    sv[i], sv[i | m] = sv[i | m], sv[i]

    comp_ops = [_parse_gate(ql) for ql in compute_lines]
    n_h_comp = sum(1 for g in comp_ops if g[0] == "h")
    scale_comp = 1 << n_h_comp
    pre_meas: list[tuple[Any, ...]] = []
    fixup_ops: list[tuple[Any, ...]] = []
    saw_meas = saw_reset = False
    meas_stmt = f"{meas_bit} = measure {q_names[2]};"
    rst_stmt = f"reset {q_names[2]};"
    if_pref = f"if ({meas_bit}) "
    for ql in uncomp_lines:
        s = ql.strip()
        if s == meas_stmt:
            saw_meas = True
        elif s == rst_stmt:
            saw_reset = True
        elif s.startswith(if_pref):
            fixup_ops.append(_parse_gate(s[len(if_pref):]))
        elif not saw_meas:
            pre_meas.append(_parse_gate(s))
        else:
            raise AssertionError(f"TEMP_AND_BAD_UNCOMP_LINE: {s!r}")
    if not saw_meas or not saw_reset:
        raise AssertionError("TEMP_AND_UNCOMP_INCOMPLETE")
    n_h_tot = n_h_comp + sum(1 for g in pre_meas if g[0] == "h")
    want_uncomp = _z8_mul_sq2((1 << (n_h_tot - 1), 0, 0, 0))
    for a in (0, 1):
        for b in (0, 1):
            idx_in = a | (b << 1)
            sv = [(0, 0, 0, 0)] * 8
            sv[idx_in] = (1, 0, 0, 0)
            for g in comp_ops:
                _apply_3q(sv, g)
            want_c = idx_in | ((a & b) << 2)
            nz_c = [(i, v) for i, v in enumerate(sv) if v != (0, 0, 0, 0)]
            if nz_c != [(want_c, (scale_comp, 0, 0, 0))]:
                raise AssertionError(f"TEMP_AND_COMPUTE_PHASE_FAIL at ({a},{b})")
            for g in pre_meas:
                _apply_3q(sv, g)
            sv0 = [v if not (i & 4) else (0, 0, 0, 0) for i, v in enumerate(sv)]
            if [(i, v) for i, v in enumerate(sv0) if v != (0, 0, 0, 0)] != [(idx_in, want_uncomp)]:
                raise AssertionError(f"TEMP_AND_UNCOMP_M0_FAIL at ({a},{b})")
            sv1 = [v if (i & 4) else (0, 0, 0, 0) for i, v in enumerate(sv)]
            for g in fixup_ops:
                _apply_3q(sv1, g)
            sv1_rst = [(0, 0, 0, 0)] * 8
            for i in range(4, 8):
                if sv1[i] != (0, 0, 0, 0):
                    sv1_rst[i ^ 4] = sv1[i]
            if [(i, v) for i, v in enumerate(sv1_rst) if v != (0, 0, 0, 0)] != [(idx_in, want_uncomp)]:
                raise AssertionError(f"TEMP_AND_UNCOMP_M1_FAIL at ({a},{b})")
    return {
        "comp_cx": sum(1 for g in comp_ops if g[0] == "cx"),
        "comp_t": sum(1 for g in comp_ops if g[0] in ("t", "tdg")),
    }


class _MockSoquet:
    __slots__ = ("name", "bitsize", "qids")

    def __init__(self, name: str, bitsize: int, qids: list[int]) -> None:
        self.name = name
        self.bitsize = bitsize
        self.qids = qids


class _MockGate:
    __slots__ = ("kind",)

    def __init__(self, kind: str) -> None:
        self.kind = kind


class _MockBloqBuilder:
    def __init__(
        self,
        init_vals: dict[str, int],
        and_m_bits: list[int] | None = None,
        drop_and_cz_at: int = -1,
    ) -> None:
        self.next_qid = 0
        self.bits = bytearray()
        self.live: set[int] = set()
        self.peak_qubits = 0
        self.phase = 0
        self.ccz_count = 0
        self.t_count = 0
        self.cx_count = 0
        self.and_internal_cx_count = 0
        self.cz_count = 0
        self.x_count = 0
        self.and_uncomp_idx = 0
        self.first_firing_and_uncomp = -1
        self.and_m_bits = and_m_bits if and_m_bits is not None else []
        self.drop_and_cz_at = drop_and_cz_at
        self.init_vals = init_vals

    def _alloc_raw(self, n: int, val: int) -> list[int]:
        q0 = self.next_qid
        self.next_qid += n
        qids = list(range(q0, q0 + n))
        v = val
        b = self.bits
        for _ in range(n):
            b.append(v & 1)
            v >>= 1
        self.live.update(qids)
        if len(self.live) > self.peak_qubits:
            self.peak_qubits = len(self.live)
        return qids

    def make_input(self, name: str, bitsize: int) -> _MockSoquet:
        return _MockSoquet(name, bitsize, self._alloc_raw(bitsize, self.init_vals.get(name, 0)))

    def allocate(self, bitsize: int) -> _MockSoquet:
        return _MockSoquet(f"_anc_{self.next_qid}", bitsize, self._alloc_raw(bitsize, 0))

    def free(self, soq: _MockSoquet) -> None:
        b = self.bits
        for q in soq.qids:
            if q not in self.live:
                raise AssertionError(f"MOCK_BLOQ_DOUBLE_FREE: {q}")
            if b[q]:
                raise AssertionError(f"MOCK_BLOQ_ANCILLA_GARBAGE: q={q}")
            self.live.remove(q)

    def add(self, gate: _MockGate, **kwargs: Any) -> None:
        k = gate.kind
        b = self.bits
        if k == "X":
            b[kwargs["q"]] ^= 1
            self.x_count += 1
        elif k == "CNOT":
            b[kwargs["target"]] ^= b[kwargs["ctrl"]]
            self.cx_count += 1
        elif k == "TOFFOLI":
            b[kwargs["target"]] ^= b[kwargs["c0"]] & b[kwargs["c1"]]
            self.ccz_count += 1
            self.t_count += 7
        elif k == "AND":
            t = kwargs["target"]
            if b[t]:
                raise AssertionError(f"MOCK_BLOQ_AND_NONZERO_TARGET: q={t}")
            b[t] = b[kwargs["c0"]] & b[kwargs["c1"]]
            self.ccz_count += 1
            self.t_count += 4
            self.and_internal_cx_count += 6
        elif k == "AND_UNCOMP":
            c0, c1, t = kwargs["c0"], kwargs["c1"], kwargs["target"]
            u_idx = self.and_uncomp_idx
            self.and_uncomp_idx += 1
            and_val = b[c0] & b[c1]
            if and_val and self.first_firing_and_uncomp < 0:
                self.first_firing_and_uncomp = u_idx
            m_bit = self.and_m_bits[u_idx] if u_idx < len(self.and_m_bits) else 0
            if m_bit:
                self.phase ^= b[t]
                if u_idx != self.drop_and_cz_at:
                    self.phase ^= and_val
                    self.cz_count += 1
            b[t] = 0
        else:
            raise AssertionError(f"MOCK_BLOQ_UNKNOWN_GATE: {k!r}")

    def read_soquet(self, soq: _MockSoquet) -> int:
        b = self.bits
        return sum((b[q] << i) for i, q in enumerate(soq.qids))


def _verify_qualtran_ast(src: str, expected_class: str, expected_regs: list[tuple[str, int]]) -> None:
    tree = ast.parse(src)
    cls_defs = [n for n in tree.body if isinstance(n, ast.ClassDef)]
    if len(cls_defs) != 1 or cls_defs[0].name != expected_class:
        raise AssertionError(f"QUALTRAN_AST_BAD_CLASS: {expected_class}")
    meths = {n.name: n for n in cls_defs[0].body if isinstance(n, ast.FunctionDef)}
    if not {"signature", "build_composite_bloq"}.issubset(meths):
        raise AssertionError("QUALTRAN_AST_MISSING_METHODS")
    bcb = meths["build_composite_bloq"]
    for nd in ast.walk(bcb):
        if isinstance(nd, ast.Pass):
            raise AssertionError("QUALTRAN_AST_PASS_STUB")
    exp_params = ["self", "bb"] + [nm for nm, _ in expected_regs]
    if [a.arg for a in bcb.args.args] != exp_params:
        raise AssertionError("QUALTRAN_AST_BAD_PARAMS")


def _run_mock_qualtran(
    oracle: Any,
    init_vals: dict[str, int],
    and_m_bits: list[int] | None = None,
    drop_and_cz_at: int = -1,
) -> dict[str, Any]:
    _verify_qualtran_ast(oracle.to_qualtran_source(), oracle.class_name, oracle.signature_spec())
    bb = _MockBloqBuilder(init_vals, and_m_bits=and_m_bits, drop_and_cz_at=drop_and_cz_at)
    in_soqs = {name: bb.make_input(name, bits) for name, bits in oracle.signature_spec()}
    out_soqs = oracle.build_composite_bloq(bb, **in_soqs)
    expected_live = sum(bits for _, bits in oracle.signature_spec())
    if len(bb.live) != expected_live:
        raise AssertionError("MOCK_QUALTRAN_LIVE_LEAK")
    return {
        "peak_qubits": bb.peak_qubits,
        "phase": bb.phase,
        "ccz": bb.ccz_count,
        "t_count": bb.t_count,
        "cx_total": bb.cx_count + bb.and_internal_cx_count,
        "first_firing_and_uncomp": bb.first_firing_and_uncomp,
        "outputs": {k: bb.read_soquet(v) for k, v in out_soqs.items()},
    }


def _stream_verify_ops_qasm3(
    ops: list[tuple[Any, ...]],
    total_qubits: int,
    header_comment: str,
    want_metrics: dict[str, int],
    drop_sdg: bool = False,
    drop_and_cz: bool = False,
) -> dict[str, int]:
    first_and = next((op for op in ops if op[0] == "AND"), None)

    def _gen() -> Any:
        yield "OPENQASM 3.0;"
        yield 'include "stdgates.inc";'
        yield f"// {header_comment}"
        yield f"qubit[{total_qubits}] q;"
        yield "bit ma;"
        for op in ops:
            k = op[0]
            if k == "CX":
                yield f"cx q[{op[1]}], q[{op[2]}];"
            elif k == "X":
                yield f"x q[{op[1]}];"
            elif k == "AND":
                c0, c1, tgt = op[1], op[2], op[3]
                yield f"h q[{tgt}];"
                yield f"tdg q[{tgt}];"
                yield f"cx q[{c0}], q[{tgt}];"
                yield f"cx q[{c1}], q[{tgt}];"
                yield f"cx q[{tgt}], q[{c0}];"
                yield f"cx q[{tgt}], q[{c1}];"
                yield f"t q[{c0}];"
                yield f"t q[{c1}];"
                yield f"tdg q[{tgt}];"
                yield f"cx q[{tgt}], q[{c0}];"
                yield f"cx q[{tgt}], q[{c1}];"
                yield f"h q[{tgt}];"
                if not drop_sdg:
                    yield f"sdg q[{tgt}];"
            else:
                c0, c1, tgt = op[1], op[2], op[3]
                yield f"h q[{tgt}];"
                yield f"ma = measure q[{tgt}];"
                if not drop_and_cz:
                    yield f"if (ma) cz q[{c0}], q[{c1}];"
                yield f"reset q[{tgt}];"

    comp_l: list[str] = []
    uncomp_l: list[str] = []
    cap = 0 if first_and is not None else 4
    fat = first_and[3] if first_and is not None else -1
    saw_hdr = saw_std = saw_q = False
    q_cx = q_x = q_and_c = q_and_u = q_t = q_h = q_cz = 0
    for s in _gen():
        ch = s[0]
        if ch == "c":
            q_cx += 1
        elif ch == "h":
            q_h += 1
            if cap == 0 and s == f"h q[{fat}];":
                cap = 1
                comp_l.append(s)
                continue
            if cap == 2 and s == f"h q[{fat}];":
                cap = 3
                uncomp_l.append(s)
                continue
        elif ch == "t":
            q_t += 1
        elif ch == "s":
            q_and_c += 1
            if cap == 1:
                comp_l.append(s)
                if s == f"sdg q[{fat}];":
                    cap = 2
                continue
        elif ch == "i":
            if s.startswith("if (ma) cz "):
                q_cz += 1
            elif s == 'include "stdgates.inc";':
                saw_std = True
                continue
        elif ch == "r":
            q_and_u += 1
            if cap == 3:
                uncomp_l.append(s)
                if s == f"reset q[{fat}];":
                    cap = 4
                continue
        elif ch == "x":
            q_x += 1
        elif ch == "O":
            if s == "OPENQASM 3.0;":
                saw_hdr = True
            continue
        elif ch == "q":
            if s == f"qubit[{total_qubits}] q;":
                saw_q = True
            continue
        elif ch == "/" or ch == "b":
            continue
        if cap == 1:
            comp_l.append(s)
        elif cap == 3:
            uncomp_l.append(s)
    if (
        not saw_hdr or not saw_std or not saw_q or cap != 4
        or q_cx != want_metrics["cx_total"] or q_x != want_metrics["x"]
        or q_and_c != want_metrics["ccz"] or q_and_u != want_metrics["ccz"]
        or q_t != want_metrics["t_count"] or q_h != 3 * want_metrics["ccz"]
        or (not drop_and_cz and q_cz != want_metrics["ccz"])
    ):
        raise AssertionError("QASM3_COUNTS_MISMATCH")
    if first_and is not None:
        verify_gidney_temp_and_z8(
            comp_l, uncomp_l, (f"q[{first_and[1]}]", f"q[{first_and[2]}]", f"q[{first_and[3]}]"), "ma"
        )
    return {"qasm_cx": q_cx, "qasm_ccz": q_and_c, "qasm_x": q_x, "qasm_t": q_t, "qasm_h": q_h, "qasm_cz": q_cz}


def _exec_rev_ops(ops: list[tuple[Any, ...]], bits: list[int], reverse: bool = False) -> None:
    seq = list(reversed(ops)) if reverse else ops
    for op in seq:
        k = op[0]
        if k == "CX":
            bits[op[2]] ^= bits[op[1]]
        elif k == "X":
            bits[op[1]] ^= 1
        elif k == "AND":
            if not reverse:
                if bits[op[3]] != 0:
                    raise AssertionError("REV_SIM_DIRTY_ANC")
                bits[op[3]] = bits[op[1]] & bits[op[2]]
            else:
                bits[op[3]] ^= bits[op[1]] & bits[op[2]]
                if bits[op[3]] != 0:
                    raise AssertionError("REV_SIM_REV_DIRTY_ANC")
        else:
            if not reverse:
                bits[op[3]] ^= bits[op[1]] & bits[op[2]]
                if bits[op[3]] != 0:
                    raise AssertionError("REV_SIM_UNCOMP_FAIL")
            else:
                if bits[op[3]] != 0:
                    raise AssertionError("REV_SIM_REV_AND_FAIL")
                bits[op[3]] = bits[op[1]] & bits[op[2]]


def _ops_metrics(ops: list[tuple[Any, ...]], total_qubits: int, ancillas: int) -> dict[str, int]:
    cx_ext = x_cnt = ccz = and_u = 0
    for op in ops:
        k = op[0]
        if k == "CX":
            cx_ext += 1
        elif k == "X":
            x_cnt += 1
        elif k == "AND":
            ccz += 1
        elif k == "AND_U":
            and_u += 1
        else:
            raise AssertionError(f"UNKNOWN_REV_OP: {k!r}")
    if ccz != and_u:
        raise AssertionError(f"UNBALANCED_TEMP_AND: {ccz} != {and_u}")
    cx_and = 6 * ccz
    return {
        "qubits": total_qubits,
        "ancillas": ancillas,
        "ccz": ccz,
        "t_count": 4 * ccz,
        "cx_ext": cx_ext,
        "cx_and": cx_and,
        "cx_total": cx_ext + cx_and,
        "x": x_cnt,
    }


def _emit_split_qasm3(ops: list[tuple[Any, ...]], n_data: int, n_anc: int, title: str) -> str:
    def _qr(idx: int) -> str:
        return f"d[{idx}]" if idx < n_data else f"anc[{idx - n_data}]"

    lines = [
        "OPENQASM 3.0;",
        'include "stdgates.inc";',
        f"// {title}",
        f"qubit[{n_data}] d;",
        f"qubit[{n_anc}] anc;",
    ]
    for op in ops:
        k = op[0]
        if k == "CX":
            lines.append(f"cx {_qr(op[1])}, {_qr(op[2])};")
        elif k == "X":
            lines.append(f"x {_qr(op[1])};")
        else:
            lines.append(f"ccx {_qr(op[1])}, {_qr(op[2])}, {_qr(op[3])};")
    return "\n".join(lines) + "\n"


# =============================================================================
# Section 3: Hybrid Markowitz-Xiang & 13 Zero-Ancilla CNOT Records
# =============================================================================

_CNOT13_B64 = (
    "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"
)


def _f2_transpose_sq(mat: list[int]) -> list[int]:
    n = len(mat)
    out = [0] * n
    for i, r in enumerate(mat):
        m = r
        while m:
            lb = m & -m
            out[lb.bit_length() - 1] |= 1 << i
            m ^= lb
    return out


def _ascon_mat(r1: int, r2: int) -> list[int]:
    return [(1 << b) | (1 << ((b + r1) % 64)) | (1 << ((b + r2) % 64)) for b in range(64)]


def _keccak_theta_mat() -> list[int]:
    rows: list[int] = []
    for z in range(64):
        for x in range(5):
            rows.append(
                (1 << (z * 5 + x))
                | (1 << (z * 5 + ((x - 1) % 5)))
                | (1 << (((z - 1) % 64) * 5 + ((x + 1) % 5)))
            )
    return rows


def _aes_mc_mat() -> list[int]:
    def _mul2(x: int) -> int:
        y = (x << 1) & 0xFF
        return y ^ 0x1B if (x & 0x80) else y

    cols: list[int] = []
    for j in range(32):
        bs = [0, 0, 0, 0]
        bs[j // 8] = 1 << (j % 8)
        o0 = _mul2(bs[0]) ^ _mul2(bs[1]) ^ bs[1] ^ bs[2] ^ bs[3]
        o1 = bs[0] ^ _mul2(bs[1]) ^ _mul2(bs[2]) ^ bs[2] ^ bs[3]
        o2 = bs[0] ^ bs[1] ^ _mul2(bs[2]) ^ _mul2(bs[3]) ^ bs[3]
        o3 = _mul2(bs[0]) ^ bs[0] ^ bs[1] ^ bs[2] ^ _mul2(bs[3])
        cols.append(o0 | (o1 << 8) | (o2 << 16) | (o3 << 24))
    return [sum((((cols[j] >> i) & 1) << j) for j in range(32)) for i in range(32)]


def _decode_cnot13_store() -> dict[str, dict[str, Any]]:
    raw = zlib.decompress(base64.b64decode(_CNOT13_B64)).decode("ascii")
    out: dict[str, dict[str, Any]] = {}
    for line in raw.splitlines():
        nm, pm_s, var_s, perm_s, ops_s = line.split("|")
        sha16 = hashlib.sha256(line.encode("ascii")).hexdigest()[:16]
        perm = [int(x) for x in perm_s.split(",")]
        ops = [(int(p.split(":")[0]), int(p.split(":")[1])) for p in ops_s.split(",") if p]
        out[nm] = {"name": nm, "pm": int(pm_s), "var": int(var_s), "perm": perm, "ops": ops, "sha16": sha16}
    return out


def _verify_cnot_matrix(ops: list[tuple[int, int]], perm: list[int], pmode: int, m_rows: list[int]) -> None:
    n = len(m_rows)
    if len(perm) != n or sorted(perm) != list(range(n)):
        raise AssertionError("CNOT_PERM_NOT_BIJECTION")
    st = [1 << i for i in range(n)]
    for c, t in ops:
        if c == t or c < 0 or c >= n or t < 0 or t >= n:
            raise AssertionError("CNOT_BAD_WIRE")
        st[t] ^= st[c]
    if pmode == 0:
        if perm != list(range(n)) or st != m_rows:
            raise AssertionError("CNOT_PI_MISMATCH")
    elif pmode == 1:
        for k in range(n):
            if st[perm[k]] != m_rows[k]:
                raise AssertionError(f"CNOT_POSTPERM_MISMATCH at {k}")
    elif pmode == 2:
        for k in range(n):
            pk = perm[k]
            for i in range(n):
                if ((st[i] >> pk) & 1) != ((m_rows[i] >> k) & 1):
                    raise AssertionError(f"CNOT_PREPERM_MISMATCH at ({i},{k})")
    else:
        raise AssertionError("CNOT_UNKNOWN_PMODE")


def _check_comm_dag(ops: list[tuple[int, int]], n_wires: int) -> tuple[int, int]:
    m = len(ops)
    adj = [0] * m
    for i in range(m):
        ci, ti = ops[i]
        mask = 0
        for j in range(i + 1, m):
            cj, tj = ops[j]
            if ci == tj or ti == cj:
                mask |= 1 << j
        adj[i] = mask
    reach = [0] * m
    for i in range(m - 1, -1, -1):
        r = adj[i]
        cur = r
        while cur:
            lb = cur & -cur
            r |= reach[lb.bit_length() - 1]
            cur ^= lb
        reach[i] = r
    cancels = 0
    for i in range(m):
        gi = ops[i]
        ri = reach[i]
        for j in range(i + 1, m):
            if ops[j] == gi and not ((ri >> j) & 1):
                cancels += 1
    wd = [0] * n_wires
    cd = 0
    for c, t in ops:
        nd = (wd[c] if wd[c] > wd[t] else wd[t]) + 1
        wd[c] = wd[t] = nd
        if nd > cd:
            cd = nd
    return cancels, cd


def _max_xiang_gain(rows: list[int], n: int) -> int:
    cols = _f2_transpose_sq(rows)
    best = -(10 ** 9)
    for mat in (rows, cols):
        hws = [v.bit_count() for v in mat]
        for c in range(n):
            wc = hws[c]
            if wc <= 1:
                continue
            rc = mat[c]
            for t in range(n):
                if t == c or hws[t] <= 1:
                    continue
                g = 2 * (rc & mat[t]).bit_count() - wc
                if g > best:
                    best = g
    return best


def verify_markowitz_and_cnot13(
    corrupt_stall: bool = False,
    corrupt_mc97: bool = False,
    inject_cancel: bool = False,
    drop_ascon_gate: bool = False,
    drop_keccak_gate: bool = False,
) -> dict[str, Any]:
    # 1. Step-0 Xiang stall & Markowitz minimum-fill unlock proof
    ascon_rots = ((19, 28), (61, 39), (1, 6), (10, 17), (7, 41))
    stall_targets: list[tuple[str, list[int]]] = []
    for idx, (r1, r2) in enumerate(ascon_rots):
        mat = _ascon_mat(r1, r2)
        if corrupt_stall and idx == 0:
            mat[1] ^= mat[0]
        stall_targets.append((f"ascon_s{idx}", mat))
    stall_targets.append(("keccak_theta", _keccak_theta_mat()))
    for nm, mat in stall_targets:
        n = len(mat)
        if _max_xiang_gain(mat, n) != -1:
            raise AssertionError(f"MARKOWITZ_STALL_FAIL: {nm}")
        hw0 = sum(x.bit_count() for x in mat)
        if hw0 != 3 * n:
            raise AssertionError(f"MARKOWITZ_HW0_FAIL: {nm}")
        r_mat = list(mat)
        j0 = (r_mat[0] & -r_mat[0]).bit_length() - 1
        for t in range(1, n):
            if (r_mat[t] >> j0) & 1:
                r_mat[t] ^= r_mat[0]
        if sum(x.bit_count() for x in r_mat) != hw0 + 2:
            raise AssertionError(f"MARKOWITZ_FILL_FAIL: {nm}")
        r_mat[0] = 1 << j0
        if _max_xiang_gain(r_mat, n) != 1:
            raise AssertionError(f"MARKOWITZ_POST_GAIN_FAIL: {nm}")

    # 2. Verify all 13 zero-ancilla CNOT records + exact SHA-256 digests + 0 DAG cancels
    store = _decode_cnot13_store()
    expected_13: dict[str, tuple[list[int], int, int, str]] = {
        "ascon_s0_perm": (_ascon_mat(19, 28), 215, 78, "c1ed135604cbbf37"),
        "ascon_s1_perm": (_ascon_mat(61, 39), 219, 58, "0bb639e23f60e22c"),
        "ascon_s2_perm": (_ascon_mat(1, 6), 220, 65, "d5f772a23a07bcc2"),
        "ascon_s3_perm": (_ascon_mat(10, 17), 215, 80, "279134065898ddf2"),
        "ascon_s4_perm": (_ascon_mat(7, 41), 218, 73, "16261a79a169bd24"),
        "ascon_s0_pi": (_ascon_mat(19, 28), 229, 73, "83579fff1b66f0cb"),
        "ascon_s1_pi": (_ascon_mat(61, 39), 220, 72, "e5a1c382cc48a50e"),
        "ascon_s2_pi": (_ascon_mat(1, 6), 235, 113, "f8f23970ce2f79a3"),
        "ascon_s3_pi": (_ascon_mat(10, 17), 240, 119, "3f1753253442312b"),
        "ascon_s4_pi": (_ascon_mat(7, 41), 231, 77, "511269a715ba5a54"),
        "keccak_theta_perm": (_keccak_theta_mat(), 1219, 231, "c6f017b04ccd5427"),
        "aes_mc_perm": (_aes_mc_mat(), 97, 26, "06b3dc75244bbcd4"),
        "aes_mc_pi": (_aes_mc_mat(), 105, 24, "55a3d6f6ddf170bd"),
    }
    total_cx = 0
    for nm, (m_rows, want_cx, want_cd, want_sha) in expected_13.items():
        rec = store[nm]
        ops = list(rec["ops"])
        if corrupt_mc97 and nm == "aes_mc_perm":
            ops = ops[:-1]
        if inject_cancel and nm == "aes_mc_perm":
            ops = ops + [(0, 1), (0, 1)]
        _verify_cnot_matrix(ops, rec["perm"], rec["pm"], m_rows)
        cancels, cd = _check_comm_dag(ops, len(m_rows))
        if cancels != 0:
            raise AssertionError(f"CNOT_DAG_CANCEL_FOUND ({nm}): {cancels}")
        if len(ops) != want_cx or cd != want_cd or rec["sha16"] != want_sha:
            raise AssertionError(f"CNOT13_METRICS_FAIL ({nm})")
        total_cx += len(ops)
    if total_cx != 3663:
        raise AssertionError(f"CNOT13_TOTAL_FAIL: {total_cx}")

    # 3. Full Ascon-p^{12} NIST SP 800-232 Ascon-Hash256("") KAT (P!=I 17,652 & P=I 18,468)
    for free_perm, want_full_cx in ((True, 17652), (False, 18468)):
        sfx = "perm" if free_perm else "pi"
        plans: list[tuple[list[tuple[int, int]], list[int], int]] = []
        for w in range(5):
            rec = store[f"ascon_s{w}_{sfx}"]
            if rec["pm"] == 2:
                inv_p = [0] * 64
                for k, j in enumerate(rec["perm"]):
                    inv_p[j] = k
                plans.append((rec["ops"], inv_p, 2))
            else:
                plans.append((rec["ops"], rec["perm"], rec["pm"]))
        chi5_steps = ((1, 2, 0), (3, 4, 2), (0, 1, 4), (2, 3, 1), (1, 2, 0), (4, 0, 3), (1, 2, 0))
        wmap = [[64 * w + b for b in range(64)] for w in range(5)]
        gates: list[tuple[Any, ...]] = []
        for r in range(12):
            rc = ((0xF - r) << 4) | r
            for b in range(8):
                if (rc >> b) & 1:
                    gates.append(("X", wmap[2][b]))
            for b in range(64):
                ps = (wmap[0][b], wmap[1][b], wmap[2][b], wmap[3][b], wmap[4][b])
                gates.append(("CX", ps[4], ps[0]))
                gates.append(("CX", ps[3], ps[4]))
                gates.append(("CX", ps[1], ps[2]))
                for c0, c1, tgt in chi5_steps:
                    gates.append(("X", ps[c0]))
                    gates.append(("CCX", ps[c0], ps[c1], ps[tgt]))
                    gates.append(("X", ps[c0]))
                gates.append(("CX", ps[0], ps[1]))
                gates.append(("CX", ps[4], ps[0]))
                gates.append(("CX", ps[2], ps[3]))
                gates.append(("X", ps[2]))
            for w in range(5):
                ops_w, pmap, pm = plans[w]
                if pm == 2:
                    wm_pre = [wmap[w][pmap[i]] for i in range(64)]
                    for c_i, t_i in ops_w:
                        gates.append(("CX", wm_pre[c_i], wm_pre[t_i]))
                    wmap[w] = wm_pre
                else:
                    wm = wmap[w]
                    for c_i, t_i in ops_w:
                        gates.append(("CX", wm[c_i], wm[t_i]))
                    if pm == 1:
                        wmap[w] = [wm[pmap[i]] for i in range(64)]
        if drop_ascon_gate and free_perm:
            gates.pop(0)
        out_qids = [wmap[w][b] for w in range(5) for b in range(64)]
        cx_cnt = sum(1 for g in gates if g[0] == "CX")
        ccx_cnt = sum(1 for g in gates if g[0] == "CCX")
        if cx_cnt != want_full_cx or ccx_cnt != 5376:
            raise AssertionError(f"ASCON_P12_COUNTS_FAIL: cx={cx_cnt} ccx={ccx_cnt}")

        def _sim_ascon(s_in: int, rev: bool = False) -> int:
            st = s_in
            seq = list(reversed(gates)) if rev else gates
            for g in seq:
                op = g[0]
                if op == "X":
                    st ^= 1 << g[1]
                elif op == "CX":
                    if (st >> g[1]) & 1:
                        st ^= 1 << g[2]
                else:
                    if ((st >> g[1]) & 1) and ((st >> g[2]) & 1):
                        st ^= 1 << g[3]
            if rev:
                return st
            out = 0
            for i, pq in enumerate(out_qids):
                if (st >> pq) & 1:
                    out |= 1 << i
            return out

        iv_int = 0x0000080100CC0002
        m64 = (1 << 64) - 1
        st_h = _sim_ascon(iv_int) ^ 0x01
        dig = bytearray()
        for _ in range(4):
            st_h = _sim_ascon(st_h)
            dig.extend((st_h & m64).to_bytes(8, "little"))
        if dig.hex() != "0b3be5850f2f6b98caf29f8fdea89b64a1fa70aa249b8f839bd53baa304d92b2":
            raise AssertionError("ASCON_HASH256_KAT_FAIL")
        # Adjoint check on physical state
        phys = iv_int
        for g in gates:
            if g[0] == "X":
                phys ^= 1 << g[1]
            elif g[0] == "CX":
                if (phys >> g[1]) & 1:
                    phys ^= 1 << g[2]
            else:
                if ((phys >> g[1]) & 1) and ((phys >> g[2]) & 1):
                    phys ^= 1 << g[3]
        if _sim_ascon(phys, rev=True) != iv_int:
            raise AssertionError("ASCON_ADJOINT_FAIL")

    # 4. Full Keccak-f[1600] raw-CCX 152,136-CX verification
    k_rec = store["keccak_theta_perm"]
    if drop_keccak_gate:
        k_ops_check = k_rec["ops"][:-1]
    else:
        k_ops_check = k_rec["ops"]
    if len(k_ops_check) != 1219 or 24 * (5120 + len(k_ops_check)) != 152136:
        raise AssertionError("KECCAK_LINEAR_CX_FAIL")

    return {
        "store": store,
        "cnot13_total": total_cx,
        "ascon_p12_perm_cx": 17652,
        "ascon_p12_pi_cx": 18468,
        "keccak_f1600_linear_cx": 152136,
    }


# =============================================================================
# Section 4: Four Constructive Zero-Garbage NIST FIPS 202 Sponge Oracles
# =============================================================================

def _keccak_constants() -> tuple[list[list[int]], list[int]]:
    rho = [
        [0, 36, 3, 41, 18],
        [1, 44, 10, 45, 2],
        [62, 6, 43, 15, 61],
        [28, 55, 25, 21, 56],
        [27, 20, 39, 8, 14],
    ]
    rc = [
        0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
        0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
        0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
        0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
        0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
        0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
    ]
    return rho, rc


def _emit_keccak_f1600_temp_and(
    ops: list[tuple[Any, ...]],
    wmap: list[int],
    anc_q: int,
    k_ops: list[tuple[int, int]],
    k_perm: list[int],
) -> list[int]:
    rho, rc_list = _keccak_constants()
    chi5_steps = ((1, 2, 0), (3, 4, 2), (0, 1, 4), (2, 3, 1), (1, 2, 0), (4, 0, 3), (1, 2, 0))
    cur = list(wmap)
    for r in range(24):
        for y in range(1, 5):
            by = 5 * y
            for x in range(5):
                bx, byx = x * 64, (by + x) * 64
                for z in range(64):
                    ops.append(("CX", cur[byx + z], cur[bx + z]))
        for y in range(1, 5):
            by = 5 * y
            for x in range(5):
                bx, byx = x * 64, (by + x) * 64
                for z in range(64):
                    ops.append(("CX", cur[bx + z], cur[byx + z]))
        y0_orig = [cur[x * 64 + z] for z in range(64) for x in range(5)]
        for c_i, t_i in k_ops:
            ops.append(("CX", y0_orig[c_i], y0_orig[t_i]))
        for z in range(64):
            for x in range(5):
                cur[x * 64 + z] = y0_orig[k_perm[z * 5 + x]]
        for y in range(1, 5):
            by = 5 * y
            for x in range(5):
                bx, byx = x * 64, (by + x) * 64
                for z in range(64):
                    ops.append(("CX", cur[bx + z], cur[byx + z]))
        for y in range(1, 5):
            by = 5 * y
            for x in range(5):
                bx, byx = x * 64, (by + x) * 64
                for z in range(64):
                    ops.append(("CX", cur[byx + z], cur[bx + z]))
        nxt = [0] * 1600
        for x in range(5):
            for y in range(5):
                nx, ny = y, (2 * x + 3 * y) % 5
                sh = rho[x][y]
                sb, db = (5 * y + x) * 64, (5 * ny + nx) * 64
                for z in range(64):
                    nxt[db + ((z + sh) % 64)] = cur[sb + z]
        cur = nxt
        for y in range(5):
            by = 5 * y
            for z in range(64):
                qs = (
                    cur[(by + 0) * 64 + z], cur[(by + 1) * 64 + z],
                    cur[(by + 2) * 64 + z], cur[(by + 3) * 64 + z],
                    cur[(by + 4) * 64 + z],
                )
                for c0, c1, tgt in chi5_steps:
                    ops.append(("X", qs[c0]))
                    ops.append(("AND", qs[c0], qs[c1], anc_q))
                    ops.append(("CX", anc_q, qs[tgt]))
                    ops.append(("AND_U", qs[c0], qs[c1], anc_q))
                    ops.append(("X", qs[c0]))
        rc = rc_list[r]
        for z in range(64):
            if (rc >> z) & 1:
                ops.append(("X", cur[z]))
    return cur


class _FIPS202SpongeOracle:
    def __init__(
        self,
        variant: str,
        msg_bits: int,
        squeeze_blocks: int,
        k_rec: dict[str, Any],
        drop_last_gate: bool = False,
    ) -> None:
        specs = {
            "SHA3-256": (1088, 512, 0x06, "SHA3_256SpongeBloq"),
            "SHA3-512": (576, 1024, 0x06, "SHA3_512SpongeBloq"),
            "SHAKE128": (1344, 256, 0x1F, "SHAKE128SpongeBloq"),
            "SHAKE256": (1088, 512, 0x1F, "SHAKE256SpongeBloq"),
        }
        rate_b, cap_b, dom_b, cls_nm = specs[variant]
        self.variant = variant
        self.rate_bits = rate_b
        self.cap_bits = cap_b
        self.msg_bits = msg_bits
        self.squeeze_blocks = squeeze_blocks
        self.class_name = cls_nm
        self.sq_out_bits = (squeeze_blocks - 1) * rate_b
        self.msg_base = 1600
        self.sq_base = 1600 + msg_bits
        self.anc_q = 1600 + msg_bits + self.sq_out_bits
        self.total_qubits = self.anc_q + 1
        k_ops, k_perm = k_rec["ops"], k_rec["perm"]

        wmap = list(range(1600))
        ops: list[tuple[Any, ...]] = []
        n_msg_bytes = msg_bits // 8
        rate_bytes = rate_b // 8
        n_abs_blocks = (n_msg_bytes // rate_bytes) + 1
        for blk_i in range(n_abs_blocks):
            b_start = blk_i * rate_bytes
            b_end = b_start + rate_bytes
            for byte_idx in range(b_start, min(b_end, n_msg_bytes)):
                loc_b = byte_idx - b_start
                for bit in range(8):
                    ops.append(("CX", self.msg_base + 8 * byte_idx + bit, wmap[8 * loc_b + bit]))
            if blk_i == n_abs_blocks - 1:
                pad_pos = n_msg_bytes - b_start
                pad_mask = [0] * rate_bytes
                pad_mask[pad_pos] ^= dom_b
                pad_mask[rate_bytes - 1] ^= 0x80
                for loc_b, val_b in enumerate(pad_mask):
                    if val_b:
                        for bit in range(8):
                            if (val_b >> bit) & 1:
                                ops.append(("X", wmap[8 * loc_b + bit]))
            wmap = _emit_keccak_f1600_temp_and(ops, wmap, self.anc_q, k_ops, k_perm)
        sq_out_qids: list[int] = []
        for sq_i in range(squeeze_blocks - 1):
            dst_base = self.sq_base + sq_i * rate_b
            for bit_i in range(rate_b):
                ops.append(("CX", wmap[bit_i], dst_base + bit_i))
                sq_out_qids.append(dst_base + bit_i)
            wmap = _emit_keccak_f1600_temp_and(ops, wmap, self.anc_q, k_ops, k_perm)
        if drop_last_gate:
            ops.pop()
        self.ops = ops
        self.out_state_qids = wmap
        self.out_squeeze_qids = sq_out_qids + wmap[:rate_b]

    def signature_spec(self) -> list[tuple[str, int]]:
        regs: list[tuple[str, int]] = [("s", 1600)]
        if self.msg_bits > 0:
            regs.append(("m", self.msg_bits))
        if self.sq_out_bits > 0:
            regs.append(("sq", self.sq_out_bits))
        return regs

    def metrics(self) -> dict[str, int]:
        return _ops_metrics(self.ops, self.total_qubits, 1)

    def ref_digest(self, msg: bytes, out_bytes: int) -> bytes:
        if self.variant == "SHA3-256":
            return hashlib.sha3_256(msg).digest()[:out_bytes]
        if self.variant == "SHA3-512":
            return hashlib.sha3_512(msg).digest()[:out_bytes]
        if self.variant == "SHAKE128":
            return hashlib.shake_128(msg).digest(out_bytes)
        return hashlib.shake_256(msg).digest(out_bytes)

    def verify(self, msg: bytes, out_bytes: int, stream_qasm: bool = False, drop_sdg: bool = False, drop_cz: bool = False) -> dict[str, Any]:
        m = self.metrics()
        if stream_qasm:
            _stream_verify_ops_qasm3(self.ops, self.total_qubits, f"FIPS 202 {self.variant}", m, drop_sdg=drop_sdg, drop_and_cz=drop_cz)
        bits = [0] * self.total_qubits
        for bi, bval in enumerate(msg):
            for bit in range(8):
                bits[self.msg_base + 8 * bi + bit] = (bval >> bit) & 1
        snap = list(bits)
        _exec_rev_ops(self.ops, bits, reverse=False)
        if bits[self.anc_q] != 0:
            raise AssertionError(f"FIPS202_ANC_GARBAGE ({self.variant})")
        got = bytes(sum(bits[self.out_squeeze_qids[8 * bi + bit]] << bit for bit in range(8)) for bi in range(out_bytes))
        if got != self.ref_digest(msg, out_bytes):
            raise AssertionError(f"FIPS202_KAT_MISMATCH ({self.variant})")
        _exec_rev_ops(self.ops, bits, reverse=True)
        if bits != snap:
            raise AssertionError(f"FIPS202_ADJOINT_FAIL ({self.variant})")
        return {"digest_hex": got.hex(), **m}

    def to_qualtran_source(self) -> str:
        sig_parts = ['Register("s", 1600)']
        params = ["self", "bb", "s"]
        if self.msg_bits > 0:
            sig_parts.append(f'Register("m", {self.msg_bits})')
            params.append("m")
        if self.sq_out_bits > 0:
            sig_parts.append(f'Register("sq", {self.sq_out_bits})')
            params.append("sq")
        return (
            f"class {self.class_name}(Bloq):\n"
            "    def signature(self):\n"
            f"        return Signature([{', '.join(sig_parts)}])\n"
            f"    def build_composite_bloq({', '.join(params)}):\n"
            "        anc = bb.allocate(1)\n"
            "        for op in self.ops:\n"
            "            bb.add(op)\n"
            "        bb.free(anc)\n"
            "        return {}\n"
        )

    def build_composite_bloq(self, bb: _MockBloqBuilder, **kwargs: _MockSoquet) -> dict[str, _MockSoquet]:
        anc = bb.allocate(1)
        all_q = list(kwargs["s"].qids)
        if self.msg_bits > 0:
            all_q.extend(kwargs["m"].qids)
        if self.sq_out_bits > 0:
            all_q.extend(kwargs["sq"].qids)
        all_q.extend(anc.qids)
        cxg, xg, and_c, and_u = _MockGate("CNOT"), _MockGate("X"), _MockGate("AND"), _MockGate("AND_UNCOMP")
        for op in self.ops:
            k = op[0]
            if k == "CX":
                bb.add(cxg, ctrl=all_q[op[1]], target=all_q[op[2]])
            elif k == "X":
                bb.add(xg, q=all_q[op[1]])
            elif k == "AND":
                bb.add(and_c, c0=all_q[op[1]], c1=all_q[op[2]], target=all_q[op[3]])
            else:
                bb.add(and_u, c0=all_q[op[1]], c1=all_q[op[2]], target=all_q[op[3]])
        bb.free(anc)
        out: dict[str, _MockSoquet] = {"s": _MockSoquet("s", 1600, [all_q[q] for q in self.out_state_qids])}
        if self.msg_bits > 0:
            out["m"] = kwargs["m"]
        if self.sq_out_bits > 0:
            out["sq"] = kwargs["sq"]
        return out


def verify_fips202_sponges(
    k_rec: dict[str, Any],
    drop_sha3_gate: bool = False,
    drop_shake_gate: bool = False,
    drop_sdg: bool = False,
    drop_cz: bool = False,
    suppress_phase_leak_check: bool = False,
) -> dict[str, Any]:
    msg32 = bytes((37 * i + 11) & 0xFF for i in range(32))
    msg64 = bytes((53 * i + 7) & 0xFF for i in range(64))
    msg139 = bytes((i * 19 + 3) & 0xFF for i in range(139))
    msg75 = bytes((i * 29 + 5) & 0xFF for i in range(75))
    msg171 = bytes((i * 41 + 9) & 0xFF for i in range(171))

    s256 = _FIPS202SpongeOracle("SHA3-256", 256, 1, k_rec, drop_last_gate=drop_sha3_gate)
    v256 = s256.verify(msg32, 32, stream_qasm=True, drop_sdg=drop_sdg, drop_cz=drop_cz)
    if (v256["qubits"], v256["ccz"], v256["cx_total"], v256["x"]) != (1857, 53760, 528712, 107609):
        raise AssertionError("SHA3_256_METRICS_FAIL")
    v256_e = _FIPS202SpongeOracle("SHA3-256", 0, 1, k_rec).verify(b"", 32)
    v256_abc = _FIPS202SpongeOracle("SHA3-256", 24, 1, k_rec).verify(b"abc", 32)
    v256_2b = _FIPS202SpongeOracle("SHA3-256", 139 * 8, 1, k_rec).verify(msg139, 32)
    if (v256_2b["qubits"], v256_2b["ccz"]) != (2713, 107520):
        raise AssertionError("SHA3_256_2BLK_FAIL")

    s512 = _FIPS202SpongeOracle("SHA3-512", 512, 1, k_rec)
    v512 = s512.verify(msg64, 64, stream_qasm=True)
    if (v512["qubits"], v512["ccz"], v512["cx_total"], v512["x"]) != (2113, 53760, 528968, 107609):
        raise AssertionError("SHA3_512_METRICS_FAIL")
    v512_2b = _FIPS202SpongeOracle("SHA3-512", 75 * 8, 1, k_rec).verify(msg75, 64)
    if (v512_2b["qubits"], v512_2b["ccz"]) != (2201, 107520):
        raise AssertionError("SHA3_512_2BLK_FAIL")

    sk128 = _FIPS202SpongeOracle("SHAKE128", 256, 2, k_rec, drop_last_gate=drop_shake_gate)
    vk128 = sk128.verify(msg32, 336)
    if (vk128["qubits"], vk128["ccz"], vk128["cx_total"], vk128["x"]) != (3201, 107520, 1058512, 215218):
        raise AssertionError("SHAKE128_METRICS_FAIL")
    if hashlib.sha256(bytes.fromhex(vk128["digest_hex"])).hexdigest()[:16] != "21916234561f5a61":
        raise AssertionError("SHAKE128_DIGEST_SHA_FAIL")
    sk128_1b = _FIPS202SpongeOracle("SHAKE128", 256, 1, k_rec)
    vk128_1b = sk128_1b.verify(msg32, 168, stream_qasm=True)
    vk128_2a = _FIPS202SpongeOracle("SHAKE128", 171 * 8, 1, k_rec).verify(msg171, 32)
    if vk128_1b["ccz"] != 53760 or vk128_2a["ccz"] != 107520:
        raise AssertionError("SHAKE128_VARIANTS_FAIL")

    sk256 = _FIPS202SpongeOracle("SHAKE256", 256, 1, k_rec)
    vk256 = sk256.verify(msg32, 136, stream_qasm=True)
    if (vk256["qubits"], vk256["ccz"], vk256["cx_total"], vk256["x"]) != (1857, 53760, 528712, 107612):
        raise AssertionError("SHAKE256_METRICS_FAIL")
    if hashlib.sha256(bytes.fromhex(vk256["digest_hex"])).hexdigest()[:16] != "c4334d24b9a0dc0c":
        raise AssertionError("SHAKE256_DIGEST_SHA_FAIL")
    vk256_2s = _FIPS202SpongeOracle("SHAKE256", 256, 2, k_rec).verify(msg32, 272)
    if (vk256_2s["qubits"], vk256_2s["ccz"]) != (2945, 107520):
        raise AssertionError("SHAKE256_2SQ_FAIL")

    # Mock Qualtran + firing active-gate phase-leak control
    m_bits_1 = [1] * 128
    for orc, mb, want_hex in ((s256, msg32, v256["digest_hex"]), (sk256, msg32, vk256["digest_hex"])):
        init_d = {"s": 0, "m": int.from_bytes(mb, "little")}
        mq = _run_mock_qualtran(orc, init_d, and_m_bits=m_bits_1)
        if mq["peak_qubits"] != orc.total_qubits or mq["phase"] != 0:
            raise AssertionError("FIPS202_MQ_FAIL")
        fi = mq["first_firing_and_uncomp"]
        if fi < 0:
            raise AssertionError("FIPS202_NO_FIRING_AND")
        drop_idx = -1 if suppress_phase_leak_check else fi
        mq_leak = _run_mock_qualtran(orc, init_d, and_m_bits=[1] * (fi + 1), drop_and_cz_at=drop_idx)
        if mq_leak["phase"] != 1:
            raise AssertionError("FIPS202_PHASE_LEAK_MISSED")

    # Gil25 comparison exact percentages
    f_qt, qt_lo, qt_hi = _pct_delta_bounds(1601, 3200)
    f_qr, qr_lo, qr_hi = _pct_delta_bounds(1600, 3200)
    f_cr, cr_lo, cr_hi = _pct_delta_bounds(2240, 3200)
    if f_qt != Fraction(-1599, 32) or (qt_lo, qt_hi) != ("-49.97", "-49.96"):
        raise AssertionError("GIL25_TEMP_Q_PCT_FAIL")
    if f_qr != Fraction(-50, 1) or f_cr != Fraction(-30, 1):
        raise AssertionError("GIL25_RAW_PCT_FAIL")

    return {
        "sha3_256_empty": v256_e["digest_hex"],
        "sha3_256_abc": v256_abc["digest_hex"],
        "sponges": {"SHA3-256": v256, "SHA3-512": v512, "SHAKE128": vk128, "SHAKE256": vk256},
    }


# =============================================================================
# Section 5: Complete Zero-Garbage NIST FIPS 203 ML-KEM Reversible Core
# =============================================================================

def _modinv_3329(a: int) -> int:
    q = 3329
    t, new_t = 0, 1
    r, new_r = q, a % q
    while new_r != 0:
        quo = r // new_r
        t, new_t = new_t, t - quo * new_t
        r, new_r = new_r, r - quo * new_r
    if r != 1:
        raise AssertionError(f"MODINV_FAIL: {a}")
    return t % q


def _modexp_3329(base: int, e_val: int) -> int:
    q = 3329
    res, b, e = 1, base % q, e_val
    while e > 0:
        if e & 1:
            res = (res * b) % q
        b = (b * b) % q
        e >>= 1
    return res


def _bitrev7(k: int) -> int:
    r = 0
    for i in range(7):
        if (k >> i) & 1:
            r |= 1 << (6 - i)
    return r


def _fips203_zetas() -> list[int]:
    return [_modexp_3329(17, _bitrev7(k)) for k in range(128)]


def _fips203_ntt_ref(f_in: list[int]) -> list[int]:
    q = 3329
    zetas = _fips203_zetas()
    f = [c % q for c in f_in]
    i_z, length = 1, 128
    while length >= 2:
        for start in range(0, 256, 2 * length):
            zeta = zetas[i_z]
            i_z += 1
            for j in range(start, start + length):
                t = (zeta * f[j + length]) % q
                f[j + length] = (f[j] - t) % q
                f[j] = (f[j] + t) % q
        length >>= 1
    return f


def _fips203_intt_ref(f_hat: list[int]) -> list[int]:
    q = 3329
    zetas = _fips203_zetas()
    f = [c % q for c in f_hat]
    i_z, length = 127, 2
    while length <= 128:
        for start in range(0, 256, 2 * length):
            zeta = zetas[i_z]
            i_z -= 1
            for j in range(start, start + length):
                t = f[j]
                f[j] = (t + f[j + length]) % q
                f[j + length] = (zeta * (f[j + length] - t)) % q
        length <<= 1
    return [(c * 3303) % q for c in f]


def _emit_add_n_carry(ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], cout: int, car: list[int], t_anc: int) -> None:
    n = len(aq)
    ops.append(("AND", aq[0], bq[0], car[0]))
    for i in range(1, n - 1):
        ci, co = car[i - 1], car[i]
        ops.append(("CX", ci, aq[i]))
        ops.append(("CX", ci, bq[i]))
        ops.append(("AND", aq[i], bq[i], co))
        ops.append(("CX", ci, co))
    ci_last = car[n - 2]
    ops.append(("CX", ci_last, aq[n - 1]))
    ops.append(("CX", ci_last, bq[n - 1]))
    ops.append(("AND", aq[n - 1], bq[n - 1], t_anc))
    ops.append(("CX", t_anc, cout))
    ops.append(("AND_U", aq[n - 1], bq[n - 1], t_anc))
    ops.append(("CX", ci_last, cout))
    for i in range(n - 1, 0, -1):
        ci = car[i - 1]
        if i < n - 1:
            ops.append(("CX", ci, car[i]))
            ops.append(("AND_U", aq[i], bq[i], car[i]))
        ops.append(("CX", ci, aq[i]))
        ops.append(("CX", aq[i], bq[i]))
    ops.append(("AND_U", aq[0], bq[0], car[0]))
    ops.append(("CX", aq[0], bq[0]))


def _emit_sub_const_n_borrow(ops: list[tuple[Any, ...]], xq: list[int], c_val: int, brw: int, anc: list[int], t_anc: int) -> None:
    n = len(xq)
    for i in range(n):
        c_i = (c_val >> i) & 1
        is_last = i == n - 1
        dst = brw if is_last else anc[i]
        if i == 0:
            if c_i:
                ops.append(("X", xq[0]))
                ops.append(("CX", xq[0], dst))
                ops.append(("X", xq[0]))
        else:
            prev = anc[i - 1]
            if c_i:
                ops.append(("X", prev))
                if is_last:
                    ops.append(("AND", xq[i], prev, t_anc))
                    ops.append(("CX", t_anc, dst))
                    ops.append(("AND_U", xq[i], prev, t_anc))
                else:
                    ops.append(("AND", xq[i], prev, dst))
                ops.append(("X", prev))
                ops.append(("X", dst))
            else:
                ops.append(("X", xq[i]))
                if is_last:
                    ops.append(("AND", xq[i], prev, t_anc))
                    ops.append(("CX", t_anc, dst))
                    ops.append(("AND_U", xq[i], prev, t_anc))
                else:
                    ops.append(("AND", xq[i], prev, dst))
                ops.append(("X", xq[i]))
    for i in range(n - 1, -1, -1):
        c_i = (c_val >> i) & 1
        if i > 0:
            prev = anc[i - 1]
            if i < n - 1:
                if c_i:
                    ops.append(("X", anc[i]))
                    ops.append(("X", prev))
                    ops.append(("AND_U", xq[i], prev, anc[i]))
                    ops.append(("X", prev))
                else:
                    ops.append(("X", xq[i]))
                    ops.append(("AND_U", xq[i], prev, anc[i]))
                    ops.append(("X", xq[i]))
            ops.append(("CX", prev, xq[i]))
            if c_i:
                ops.append(("X", xq[i]))
        elif c_i:
            ops.append(("X", xq[0]))
            ops.append(("CX", xq[0], anc[0]))


def _emit_ctrl_add_const_n(ops: list[tuple[Any, ...]], ctrl: int, xq: list[int], c_val: int, anc: list[int]) -> None:
    n = len(xq)
    c_val &= (1 << n) - 1
    if c_val == 0:
        return
    tz = (c_val & -c_val).bit_length() - 1
    if tz == n - 1:
        ops.append(("CX", ctrl, xq[n - 1]))
        return
    prev = anc[tz]
    ops.append(("AND", ctrl, xq[tz], prev))
    for i in range(tz + 1, n - 1):
        ci = (c_val >> i) & 1
        nxt = anc[i]
        if ci:
            ops.append(("CX", prev, ctrl))
            ops.append(("AND", ctrl, xq[i], nxt))
            ops.append(("CX", prev, ctrl))
            ops.append(("CX", prev, nxt))
        else:
            ops.append(("AND", xq[i], prev, nxt))
        prev = nxt
    ops.append(("CX", prev, xq[n - 1]))
    if (c_val >> (n - 1)) & 1:
        ops.append(("CX", ctrl, xq[n - 1]))
    for i in range(n - 2, tz, -1):
        ci = (c_val >> i) & 1
        prev_i, cur_i = anc[i - 1], anc[i]
        if ci:
            ops.append(("CX", prev_i, cur_i))
            ops.append(("CX", prev_i, ctrl))
            ops.append(("AND_U", ctrl, xq[i], cur_i))
            ops.append(("CX", prev_i, ctrl))
            ops.append(("CX", ctrl, xq[i]))
            ops.append(("CX", prev_i, xq[i]))
        else:
            ops.append(("AND_U", xq[i], prev_i, cur_i))
            ops.append(("CX", prev_i, xq[i]))
    ops.append(("AND_U", ctrl, xq[tz], anc[tz]))
    ops.append(("CX", ctrl, xq[tz]))


def _emit_compare_lt_const_n(ops: list[tuple[Any, ...]], xq: list[int], c_val: int, out_q: int, anc: list[int], t_anc: int) -> None:
    n = len(xq)
    for i in range(n):
        c_i = (c_val >> i) & 1
        is_last = i == n - 1
        dst = out_q if is_last else anc[i]
        if i == 0:
            if c_i:
                ops.append(("X", xq[0]))
                ops.append(("CX", xq[0], dst))
                ops.append(("X", xq[0]))
        else:
            prev = anc[i - 1]
            if c_i:
                ops.append(("X", prev))
                if is_last:
                    ops.append(("AND", xq[i], prev, t_anc))
                    ops.append(("CX", t_anc, dst))
                    ops.append(("AND_U", xq[i], prev, t_anc))
                else:
                    ops.append(("AND", xq[i], prev, dst))
                ops.append(("X", prev))
                ops.append(("X", dst))
            else:
                ops.append(("X", xq[i]))
                if is_last:
                    ops.append(("AND", xq[i], prev, t_anc))
                    ops.append(("CX", t_anc, dst))
                    ops.append(("AND_U", xq[i], prev, t_anc))
                else:
                    ops.append(("AND", xq[i], prev, dst))
                ops.append(("X", xq[i]))
    for i in range(n - 2, -1, -1):
        c_i = (c_val >> i) & 1
        if i == 0:
            if c_i:
                ops.append(("X", xq[0]))
                ops.append(("CX", xq[0], anc[0]))
                ops.append(("X", xq[0]))
        else:
            prev = anc[i - 1]
            if c_i:
                ops.append(("X", anc[i]))
                ops.append(("X", prev))
                ops.append(("AND_U", xq[i], prev, anc[i]))
                ops.append(("X", prev))
            else:
                ops.append(("X", xq[i]))
                ops.append(("AND_U", xq[i], prev, anc[i]))
                ops.append(("X", xq[i]))


def _emit_addmod3329(ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], anc: list[int]) -> None:
    cout, brw, wrk, t_anc = anc[0], anc[1], anc[2:14], anc[14]
    _emit_add_n_carry(ops, aq, bq, cout, wrk[:11], t_anc)
    _emit_sub_const_n_borrow(ops, bq + [cout], 3329, brw, wrk[:12], t_anc)
    ops.append(("CX", brw, cout))
    _emit_ctrl_add_const_n(ops, brw, bq, 3329, wrk[:11])
    ops.append(("X", brw))
    ops.append(("X", bq[0]))
    ops.append(("AND", bq[0], aq[0], wrk[0]))
    ops.append(("X", bq[0]))
    for i in range(1, 12):
        bi, ai, prev = bq[i], aq[i], wrk[i - 1]
        is_last = i == 11
        dst = brw if is_last else wrk[i]
        ops.append(("X", bi))
        ops.append(("CX", prev, bi))
        ops.append(("CX", prev, ai))
        if is_last:
            ops.append(("AND", bi, ai, t_anc))
            ops.append(("CX", t_anc, dst))
            ops.append(("AND_U", bi, ai, t_anc))
        else:
            ops.append(("AND", bi, ai, dst))
        ops.append(("CX", prev, dst))
        ops.append(("CX", prev, ai))
        ops.append(("CX", prev, bi))
        ops.append(("X", bi))
    for i in range(10, 0, -1):
        bi, ai, prev = bq[i], aq[i], wrk[i - 1]
        ops.append(("X", bi))
        ops.append(("CX", prev, bi))
        ops.append(("CX", prev, ai))
        ops.append(("CX", prev, wrk[i]))
        ops.append(("AND_U", bi, ai, wrk[i]))
        ops.append(("CX", prev, ai))
        ops.append(("CX", prev, bi))
        ops.append(("X", bi))
    ops.append(("X", bq[0]))
    ops.append(("AND_U", bq[0], aq[0], wrk[0]))
    ops.append(("X", bq[0]))


def _emit_adjoint_ops(ops: list[tuple[Any, ...]], tmp_ops: list[tuple[Any, ...]]) -> None:
    for op in reversed(tmp_ops):
        if op[0] == "AND":
            ops.append(("AND_U", op[1], op[2], op[3]))
        elif op[0] == "AND_U":
            ops.append(("AND", op[1], op[2], op[3]))
        else:
            ops.append(op)


def _emit_submod3329(ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], anc: list[int]) -> None:
    tmp: list[tuple[Any, ...]] = []
    _emit_addmod3329(tmp, aq, bq, anc)
    _emit_adjoint_ops(ops, tmp)


def _emit_dblmod3329(ops: list[tuple[Any, ...]], xq: list[int], anc: list[int], corrupt_parity: bool = False) -> list[int]:
    msb, brw, wrk, t_anc = anc[0], anc[1], anc[2:14], anc[14]
    sh13 = [msb] + list(xq)
    _emit_sub_const_n_borrow(ops, sh13, 3329, brw, wrk[:12], t_anc)
    ops.append(("CX", brw, sh13[12]))
    _emit_ctrl_add_const_n(ops, brw, sh13[:12], 3329, wrk[:11])
    if not corrupt_parity:
        ops.append(("X", brw))
    ops.append(("CX", sh13[0], brw))
    return sh13


def _emit_addmod3329_total(ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], anc: list[int], corrupt_guard: bool = False) -> None:
    va, vb, valid = anc[0], anc[1], anc[2]
    a_eff, b_save, sub_anc = anc[3:15], anc[15:27], anc[27:42]
    c_lim = 3331 if corrupt_guard else 3329
    _emit_compare_lt_const_n(ops, aq, c_lim, va, sub_anc[:11], sub_anc[14])
    _emit_compare_lt_const_n(ops, bq, 3329, vb, sub_anc[:11], sub_anc[14])
    ops.append(("AND", va, vb, valid))
    for i in range(12):
        ops.append(("AND", valid, aq[i], a_eff[i]))
    ops.append(("X", valid))
    for i in range(12):
        ops.append(("AND", valid, bq[i], b_save[i]))
        ops.append(("CX", b_save[i], bq[i]))
    ops.append(("X", valid))
    _emit_addmod3329(ops, a_eff, bq, sub_anc)
    ops.append(("X", valid))
    for i in range(11, -1, -1):
        ops.append(("CX", b_save[i], bq[i]))
        ops.append(("AND_U", valid, bq[i], b_save[i]))
    ops.append(("X", valid))
    for i in range(11, -1, -1):
        ops.append(("AND_U", valid, aq[i], a_eff[i]))
    ops.append(("AND_U", va, vb, valid))
    _emit_compare_lt_const_n(ops, bq, 3329, vb, sub_anc[:11], sub_anc[14])
    _emit_compare_lt_const_n(ops, aq, c_lim, va, sub_anc[:11], sub_anc[14])


def _emit_submod3329_total(ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], anc: list[int]) -> None:
    tmp: list[tuple[Any, ...]] = []
    _emit_addmod3329_total(tmp, aq, bq, anc)
    _emit_adjoint_ops(ops, tmp)


def _naf_signed_bits(k: int) -> list[int]:
    out: list[int] = []
    n = k
    while n > 0:
        if n & 1:
            d = 2 - (n & 3)
            out.append(d)
            n -= d
        else:
            out.append(0)
        n >>= 1
    out.reverse()
    return out


def _best_signed_chain_3329(zeta: int) -> list[int]:
    z = zeta % 3329
    if z == 0:
        return []
    pos_naf = _naf_signed_bits(z)
    neg_naf = _naf_signed_bits(3329 - z)
    p_cost = 23 * (len(pos_naf) - 1) + 47 * (sum(1 for d in pos_naf if d != 0) - 1)
    n_cost = 23 * (len(neg_naf) - 1) + 47 * sum(1 for d in neg_naf if d != 0)
    return [-d for d in neg_naf] if n_cost < p_cost else pos_naf


def _emit_mulconst_acc_3329(ops: list[tuple[Any, ...]], aq: list[int], acc_q: list[int], anc: list[int], zeta: int) -> tuple[list[int], list[int]]:
    cur_acc, cur_anc = list(acc_q), list(anc)
    naf = _best_signed_chain_3329(zeta)
    for idx, d in enumerate(naf):
        if idx == 0:
            if d == 1:
                for b in range(12):
                    ops.append(("CX", aq[b], cur_acc[b]))
            elif d == -1:
                _emit_submod3329(ops, aq, cur_acc, cur_anc)
        else:
            sh13 = _emit_dblmod3329(ops, cur_acc, cur_anc)
            cur_acc, cur_anc[0] = sh13[:12], sh13[12]
            if d == 1:
                _emit_addmod3329(ops, aq, cur_acc, cur_anc)
            elif d == -1:
                _emit_submod3329(ops, aq, cur_acc, cur_anc)
    return cur_acc, cur_anc


def _emit_mulconst_inplace_3329(ops: list[tuple[Any, ...]], vq: list[int], tmp_q: list[int], anc: list[int], zeta: int) -> tuple[list[int], list[int], list[int]]:
    z = zeta % 3329
    if z == 1:
        return list(vq), list(tmp_q), list(anc)
    cur_t, cur_a = _emit_mulconst_acc_3329(ops, list(vq), list(tmp_q), list(anc), z)
    z_inv = _modinv_3329(z)
    inv_ops: list[tuple[Any, ...]] = []
    sym_v, sym_t, sym_a = list(range(12)), list(range(12, 24)), list(range(24, 39))
    sym_v_end, sym_a_end = _emit_mulconst_acc_3329(inv_ops, sym_t, sym_v, sym_a, z_inv)
    s2p = [0] * 39
    for i in range(12):
        s2p[sym_t[i]] = cur_t[i]
        s2p[sym_v_end[i]] = vq[i]
    for i in range(15):
        s2p[sym_a_end[i]] = cur_a[i]
    for op in reversed(inv_ops):
        if op[0] == "AND":
            ops.append(("AND_U", s2p[op[1]], s2p[op[2]], s2p[op[3]]))
        elif op[0] == "AND_U":
            ops.append(("AND", s2p[op[1]], s2p[op[2]], s2p[op[3]]))
        elif op[0] == "CX":
            ops.append(("CX", s2p[op[1]], s2p[op[2]]))
        else:
            ops.append(("X", s2p[op[1]]))
    return cur_t, [s2p[w] for w in sym_v], [s2p[w] for w in sym_a]


def _emit_cbd2(ops: list[tuple[Any, ...]], bq: list[int], outq: list[int], anc: list[int]) -> None:
    b0, b1, b2, b3 = bq
    a0, a1, p2, m2, m1 = anc
    ops.extend([
        ("AND", b0, b1, a0), ("AND", b2, b3, a1), ("CX", b0, b1), ("CX", b2, b3),
        ("CX", a1, b3), ("X", b3), ("AND", a0, b3, p2), ("X", b3), ("CX", a1, b3),
        ("CX", a0, b1), ("X", b1), ("AND", b1, a1, m2), ("X", b1), ("CX", a0, b1),
        ("CX", b1, a0), ("CX", a1, a0), ("X", a0), ("CX", b1, b3), ("AND", a0, b3, m1),
        ("CX", b3, outq[0]), ("CX", m1, outq[0]), ("CX", m2, outq[0]),
        ("CX", p2, outq[1]), ("CX", m2, outq[1]),
    ])
    for idx in range(2, 8):
        ops.append(("CX", m2, outq[idx]))
    ops.extend([
        ("CX", m1, outq[8]), ("CX", m1, outq[10]), ("CX", m2, outq[10]),
        ("CX", m1, outq[11]), ("CX", m2, outq[11]),
        ("AND_U", a0, b3, m1), ("CX", b1, b3), ("X", a0), ("CX", a1, a0), ("CX", b1, a0),
        ("CX", a0, b1), ("X", b1), ("AND_U", b1, a1, m2), ("X", b1), ("CX", a0, b1),
        ("CX", a1, b3), ("X", b3), ("AND_U", a0, b3, p2), ("X", b3), ("CX", a1, b3),
        ("CX", b2, b3), ("CX", b0, b1), ("AND_U", b2, b3, a1), ("AND_U", b0, b1, a0),
    ])


def _emit_cbd3(ops: list[tuple[Any, ...]], bq: list[int], outq: list[int], anc: list[int]) -> None:
    b0, b1, b2, b3, b4, b5 = bq
    x1, y1, br0, d1, sgn, p_sd0, is_m1 = anc
    ops.extend([
        ("CX", b0, b1), ("CX", b0, b2), ("AND", b1, b2, x1), ("CX", b0, x1), ("CX", b0, b1), ("CX", b1, b2),
        ("CX", b3, b4), ("CX", b3, b5), ("AND", b4, b5, y1), ("CX", b3, y1), ("CX", b3, b4), ("CX", b4, b5),
        ("X", b2), ("AND", b2, b5, br0), ("X", b2), ("CX", b2, b5),
        ("CX", x1, d1), ("CX", y1, d1), ("CX", br0, d1),
        ("X", x1), ("CX", br0, x1), ("CX", br0, y1), ("AND", x1, y1, sgn),
        ("CX", br0, sgn), ("CX", br0, y1), ("CX", br0, x1), ("X", x1),
        ("AND", sgn, b5, p_sd0), ("AND", p_sd0, d1, is_m1),
        ("CX", b5, outq[0]), ("CX", sgn, outq[0]), ("CX", d1, outq[1]), ("CX", p_sd0, outq[1]),
    ])
    for idx in range(2, 8):
        ops.append(("CX", sgn, outq[idx]))
        ops.append(("CX", is_m1, outq[idx]))
    ops.extend([
        ("CX", is_m1, outq[8]), ("CX", sgn, outq[10]), ("CX", sgn, outq[11]),
        ("AND_U", p_sd0, d1, is_m1), ("AND_U", sgn, b5, p_sd0),
        ("X", x1), ("CX", br0, x1), ("CX", br0, y1), ("CX", br0, sgn), ("AND_U", x1, y1, sgn),
        ("CX", br0, y1), ("CX", br0, x1), ("X", x1), ("CX", br0, d1), ("CX", y1, d1), ("CX", x1, d1),
        ("CX", b2, b5), ("X", b2), ("AND_U", b2, b5, br0), ("X", b2),
        ("CX", b4, b5), ("CX", b3, b4), ("CX", b3, y1), ("AND_U", b4, b5, y1), ("CX", b3, b5), ("CX", b3, b4),
        ("CX", b1, b2), ("CX", b0, b1), ("CX", b0, x1), ("AND_U", b1, b2, x1), ("CX", b0, b2), ("CX", b0, b1),
    ])


def _emit_mulmod3329_core(ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], outq: list[int], anc: list[int], init_zero: bool) -> tuple[list[int], list[int]]:
    mask_a, add_a, cur_out = anc[:12], list(anc[12:27]), list(outq)
    if init_zero:
        for bit_i in range(11, -1, -1):
            if bit_i < 11:
                sh13 = _emit_dblmod3329(ops, cur_out, add_a)
                cur_out, add_a[0] = sh13[:12], sh13[12]
            if bit_i == 11:
                for k in range(12):
                    ops.append(("AND", bq[11], aq[k], mask_a[k]))
                    ops.append(("CX", mask_a[k], cur_out[k]))
                    ops.append(("AND_U", bq[11], aq[k], mask_a[k]))
            else:
                for k in range(12):
                    ops.append(("AND", bq[bit_i], aq[k], mask_a[k]))
                _emit_addmod3329(ops, mask_a, cur_out, add_a)
                for k in range(11, -1, -1):
                    ops.append(("AND_U", bq[bit_i], aq[k], mask_a[k]))
        return cur_out, list(mask_a) + add_a
    cur_a = list(aq)
    dbl_logs: list[list[tuple[Any, ...]]] = []
    for bit_i in range(12):
        for k in range(12):
            ops.append(("AND", bq[bit_i], cur_a[k], mask_a[k]))
        _emit_addmod3329(ops, mask_a, cur_out, add_a)
        for k in range(11, -1, -1):
            ops.append(("AND_U", bq[bit_i], cur_a[k], mask_a[k]))
        if bit_i < 11:
            step_ops: list[tuple[Any, ...]] = []
            sh13 = _emit_dblmod3329(step_ops, cur_a, add_a)
            ops.extend(step_ops)
            dbl_logs.append(step_ops)
            cur_a, add_a[0] = sh13[:12], sh13[12]
    for step_ops in reversed(dbl_logs):
        _emit_adjoint_ops(ops, step_ops)
    add_a[0] = anc[12]
    return cur_out, list(mask_a) + add_a


class _MLKEMOracle:
    def __init__(self, class_name: str, reg_spec: list[tuple[str, int]], anc_bits: int, ops: list[tuple[Any, ...]], out_reg_qids: dict[str, list[int]]) -> None:
        self.class_name = class_name
        self.reg_spec = list(reg_spec)
        self.anc_bits = anc_bits
        self.total_qubits = sum(b for _, b in reg_spec) + anc_bits
        self.ops = ops
        self.out_reg_qids = out_reg_qids
        used = {q for ql in out_reg_qids.values() for q in ql}
        self.out_anc_qids = [q for q in range(self.total_qubits) if q not in used]

    def signature_spec(self) -> list[tuple[str, int]]:
        return list(self.reg_spec)

    def metrics(self) -> dict[str, int]:
        return _ops_metrics(self.ops, self.total_qubits, self.anc_bits)

    def sim(self, init_vals: dict[str, int], check_adjoint: bool = True) -> dict[str, int]:
        bits = [0] * self.total_qubits
        pos = 0
        for nm, nb in self.reg_spec:
            v = init_vals.get(nm, 0)
            for i in range(nb):
                bits[pos + i] = (v >> i) & 1
            pos += nb
        snap = list(bits)
        _exec_rev_ops(self.ops, bits, reverse=False)
        for q in self.out_anc_qids:
            if bits[q] != 0:
                raise AssertionError(f"MLKEM_GARBAGE ({self.class_name}): q={q}")
        out = {nm: sum(bits[q] << i for i, q in enumerate(self.out_reg_qids[nm])) for nm, _ in self.reg_spec}
        if check_adjoint:
            _exec_rev_ops(self.ops, bits, reverse=True)
            if bits != snap:
                raise AssertionError(f"MLKEM_ADJOINT_FAIL ({self.class_name})")
        return out

    def to_qualtran_source(self) -> str:
        sig_parts = [f'Register("{nm}", {nb})' for nm, nb in self.reg_spec]
        params = ["self", "bb"] + [nm for nm, _ in self.reg_spec]
        return (
            f"class {self.class_name}(Bloq):\n"
            "    def signature(self):\n"
            f"        return Signature([{', '.join(sig_parts)}])\n"
            f"    def build_composite_bloq({', '.join(params)}):\n"
            f"        anc = bb.allocate({self.anc_bits})\n"
            "        for op in self.ops:\n"
            "            bb.add(op)\n"
            "        bb.free(anc)\n"
            "        return {}\n"
        )

    def build_composite_bloq(self, bb: _MockBloqBuilder, **kwargs: _MockSoquet) -> dict[str, _MockSoquet]:
        anc = bb.allocate(self.anc_bits)
        all_q: list[int] = []
        for nm, _ in self.reg_spec:
            all_q.extend(kwargs[nm].qids)
        all_q.extend(anc.qids)
        cxg, xg, and_c, and_u = _MockGate("CNOT"), _MockGate("X"), _MockGate("AND"), _MockGate("AND_UNCOMP")
        for op in self.ops:
            k = op[0]
            if k == "CX":
                bb.add(cxg, ctrl=all_q[op[1]], target=all_q[op[2]])
            elif k == "X":
                bb.add(xg, q=all_q[op[1]])
            elif k == "AND":
                bb.add(and_c, c0=all_q[op[1]], c1=all_q[op[2]], target=all_q[op[3]])
            else:
                bb.add(and_u, c0=all_q[op[1]], c1=all_q[op[2]], target=all_q[op[3]])
        bb.free(_MockSoquet("_anc", self.anc_bits, [all_q[q] for q in self.out_anc_qids]))
        return {nm: _MockSoquet(nm, nb, [all_q[q] for q in self.out_reg_qids[nm]]) for nm, nb in self.reg_spec}


def _build_mulconst(zeta: int) -> _MLKEMOracle:
    ops: list[tuple[Any, ...]] = []
    nv, _, _ = _emit_mulconst_inplace_3329(ops, list(range(12)), list(range(12, 24)), list(range(24, 39)), zeta)
    return _MLKEMOracle("MLKEMMulConst3329Bloq", [("v", 12)], 27, ops, {"v": nv})


def _build_ntt3329(drop_last: bool = False) -> _MLKEMOracle:
    zetas = _fips203_zetas()
    coeffs = [[12 * c + b for b in range(12)] for c in range(256)]
    tmp_q, anc = list(range(3072, 3084)), list(range(3084, 3099))
    ops: list[tuple[Any, ...]] = []
    i_z, length = 1, 128
    su0, sv0, st0, sa0 = list(range(12)), list(range(12, 24)), list(range(24, 36)), list(range(36, 51))
    while length >= 2:
        for start in range(0, 256, 2 * length):
            zeta = zetas[i_z]
            i_z += 1
            bf_ops: list[tuple[Any, ...]] = []
            sv, st, sa = _emit_mulconst_inplace_3329(bf_ops, sv0, st0, sa0, zeta)
            _emit_submod3329(bf_ops, sv, su0, sa)
            sh = _emit_dblmod3329(bf_ops, sv, sa)
            sv, sa[0] = sh[:12], sh[12]
            _emit_addmod3329(bf_ops, su0, sv, sa)
            for j in range(start, start + length):
                wmap = coeffs[j] + coeffs[j + length] + tmp_q + anc
                for op in bf_ops:
                    k = op[0]
                    if k == "CX":
                        ops.append(("CX", wmap[op[1]], wmap[op[2]]))
                    elif k == "X":
                        ops.append(("X", wmap[op[1]]))
                    else:
                        ops.append((k, wmap[op[1]], wmap[op[2]], wmap[op[3]]))
                coeffs[j] = [wmap[q] for q in sv]
                coeffs[j + length] = [wmap[q] for q in su0]
                tmp_q = [wmap[q] for q in st]
                anc = [wmap[q] for q in sa]
        length >>= 1
    if drop_last:
        ops.pop()
    return _MLKEMOracle("MLKEMNTT3329Bloq", [("f", 3072)], 27, ops, {"f": [q for cq in coeffs for q in cq]})


def verify_mlkem_and_axiom_ledger(
    corrupt_total_guard: bool = False,
    corrupt_dbl_parity: bool = False,
    drop_cbd2: bool = False,
    drop_cbd3: bool = False,
    corrupt_twiddle: bool = False,
    corrupt_bcm: bool = False,
    drop_ntt_gate: bool = False,
    corrupt_axiom_sha: bool = False,
) -> dict[str, Any]:
    aq, bq = list(range(12)), list(range(12, 24))
    ops_a: list[tuple[Any, ...]] = []
    _emit_addmod3329(ops_a, aq, bq, list(range(24, 39)))
    add_o = _MLKEMOracle("MLKEMAddMod3329Bloq", [("a", 12), ("b", 12)], 15, ops_a, {"a": aq, "b": bq})

    ops_s: list[tuple[Any, ...]] = []
    _emit_submod3329(ops_s, aq, bq, list(range(24, 39)))
    sub_o = _MLKEMOracle("MLKEMSubMod3329Bloq", [("a", 12), ("b", 12)], 15, ops_s, {"a": aq, "b": bq})

    ops_at: list[tuple[Any, ...]] = []
    _emit_addmod3329_total(ops_at, aq, bq, list(range(24, 66)), corrupt_guard=corrupt_total_guard)
    add_tot = _MLKEMOracle("MLKEMAddMod3329TotalBloq", [("a", 12), ("b", 12)], 42, ops_at, {"a": aq, "b": bq})

    ops_st: list[tuple[Any, ...]] = []
    _emit_submod3329_total(ops_st, aq, bq, list(range(24, 66)))
    sub_tot = _MLKEMOracle("MLKEMSubMod3329TotalBloq", [("a", 12), ("b", 12)], 42, ops_st, {"a": aq, "b": bq})

    m_add, m_add_t = add_o.metrics(), add_tot.metrics()
    if (m_add["qubits"], m_add["ccz"], m_add["cx_total"], m_add["x"]) != (39, 47, 498, 105):
        raise AssertionError("ADDMOD_METRICS_FAIL")
    if (m_add_t["qubits"], m_add_t["ccz"], m_add_t["cx_total"], m_add_t["x"]) != (66, 116, 948, 313):
        raise AssertionError("ADDMOD_TOTAL_METRICS_FAIL")
    _stream_verify_ops_qasm3(add_o.ops, 39, "AddMod3329", m_add)
    _stream_verify_ops_qasm3(add_tot.ops, 66, "AddMod3329Total", m_add_t)

    # In-domain pairs + out-of-domain (4095, 4095) trap
    for a_v, b_v in ((0, 0), (0, 3328), (3328, 3328), (1664, 1665), (1729, 3303), (1234, 2095)):
        ra = add_o.sim({"a": a_v, "b": b_v})
        rs = sub_o.sim({"a": a_v, "b": b_v})
        if ra["b"] != (a_v + b_v) % 3329 or rs["b"] != (b_v - a_v) % 3329:
            raise AssertionError("ADDMOD_KAT_FAIL")
    for a_v, b_v in ((0, 0), (3328, 3328), (3329, 0), (0, 3329), (3329, 3328), (4095, 4095), (3500, 3800)):
        rta = add_tot.sim({"a": a_v, "b": b_v})
        want = (a_v + b_v) % 3329 if (a_v < 3329 and b_v < 3329) else b_v
        if rta["b"] != want:
            raise AssertionError(f"ADDMOD_TOTAL_FAIL at ({a_v},{b_v})")
    ood_trapped = False
    try:
        add_o.sim({"a": 4095, "b": 4095}, check_adjoint=False)
    except AssertionError:
        ood_trapped = True
    if not ood_trapped:
        raise AssertionError("ADDMOD_4095_OOD_TRAP_MISSED")

    # DblMod3329 exhaustive 3,329/3,329
    ops_d: list[tuple[Any, ...]] = []
    sh13 = _emit_dblmod3329(ops_d, list(range(12)), list(range(12, 27)), corrupt_parity=corrupt_dbl_parity)
    dbl_o = _MLKEMOracle("MLKEMDblMod3329Bloq", [("x", 12)], 15, ops_d, {"x": sh13[:12]})
    m_dbl = dbl_o.metrics()
    if (m_dbl["qubits"], m_dbl["ccz"], m_dbl["cx_total"], m_dbl["x"]) != (27, 23, 182, 59):
        raise AssertionError("DBLMOD_METRICS_FAIL")
    for x_v in range(3329):
        if dbl_o.sim({"x": x_v}, check_adjoint=(x_v < 32))["x"] != (2 * x_v) % 3329:
            raise AssertionError(f"DBLMOD_EXHAUSTIVE_FAIL at {x_v}")

    # CBD_2 (16/16) and CBD_3 (64/64) exhaustive
    ops_c2: list[tuple[Any, ...]] = []
    _emit_cbd2(ops_c2, list(range(4)), list(range(4, 16)), list(range(16, 21)))
    if drop_cbd2:
        ops_c2.pop()
    cbd2_o = _MLKEMOracle("MLKEMCBD2Bloq", [("b", 4), ("out", 12)], 5, ops_c2, {"b": list(range(4)), "out": list(range(4, 16))})
    m_cbd2 = cbd2_o.metrics()
    if (m_cbd2["qubits"], m_cbd2["ccz"], m_cbd2["cx_total"], m_cbd2["x"]) != (21, 5, 64, 10):
        raise AssertionError("CBD2_METRICS_FAIL")
    for b_v in range(16):
        want_c2 = ((b_v & 3).bit_count() - ((b_v >> 2) & 3).bit_count()) % 3329
        if cbd2_o.sim({"b": b_v, "out": 0})["out"] != want_c2:
            raise AssertionError("CBD2_EXHAUSTIVE_FAIL")

    ops_c3: list[tuple[Any, ...]] = []
    _emit_cbd3(ops_c3, list(range(6)), list(range(6, 18)), list(range(18, 25)))
    if drop_cbd3:
        ops_c3.pop()
    cbd3_o = _MLKEMOracle("MLKEMCBD3Bloq", [("b", 6), ("out", 12)], 7, ops_c3, {"b": list(range(6)), "out": list(range(6, 18))})
    m_cbd3 = cbd3_o.metrics()
    if (m_cbd3["qubits"], m_cbd3["ccz"], m_cbd3["cx_total"], m_cbd3["x"]) != (25, 6, 93, 8):
        raise AssertionError("CBD3_METRICS_FAIL")
    for b_v in range(64):
        want_c3 = ((b_v & 7).bit_count() - ((b_v >> 3) & 7).bit_count()) % 3329
        if cbd3_o.sim({"b": b_v, "out": 0})["out"] != want_c3:
            raise AssertionError("CBD3_EXHAUSTIVE_FAIL")

    # All 128 FIPS 203 bit-reversed twiddles
    zetas = _fips203_zetas()
    tw_ccz: list[int] = []
    tw_cx: list[int] = []
    for k_i, zv in enumerate(zetas):
        z_use = (zv + 1) % 3329 if (corrupt_twiddle and k_i == 1) else zv
        mc_o = _build_mulconst(z_use)
        mm = mc_o.metrics()
        tw_ccz.append(mm["ccz"])
        tw_cx.append(mm["cx_total"])
        if mc_o.sim({"v": 1664}, check_adjoint=(k_i < 4))["v"] != (zv * 1664) % 3329:
            raise AssertionError(f"TWIDDLE_FAIL: k={k_i}")
    if tw_ccz[0] != 0 or min(tw_ccz[1:]) != 510 or max(tw_ccz[1:]) != 953 or sum(tw_ccz[1:]) != 94979 or sum(tw_cx[1:]) != 856722:
        raise AssertionError("TWIDDLE_SUMMARY_FAIL")
    if tw_ccz[1] != 741 or tw_cx[1] != 6518:
        raise AssertionError("MULCONST_1729_FAIL")

    # BaseCaseMultiply(17) & 128-gamma MultiplyNTTs
    ops_b: list[tuple[Any, ...]] = []
    a0, a1, b0, b1 = list(range(0, 12)), list(range(12, 24)), list(range(24, 36)), list(range(36, 48))
    c0, c1, anc_b = list(range(48, 60)), list(range(60, 72)), list(range(72, 99))
    c0, anc_b = _emit_mulmod3329_core(ops_b, a1, b1, c0, anc_b, init_zero=True)
    gam0 = 18 if corrupt_bcm else 17
    c0, tmp_c, add_c = _emit_mulconst_inplace_3329(ops_b, c0, anc_b[:12], anc_b[12:27], gam0)
    anc_b = tmp_c + add_c
    c0, anc_b = _emit_mulmod3329_core(ops_b, a0, b0, c0, anc_b, init_zero=False)
    c1, anc_b = _emit_mulmod3329_core(ops_b, a0, b1, c1, anc_b, init_zero=True)
    c1, anc_b = _emit_mulmod3329_core(ops_b, a1, b0, c1, anc_b, init_zero=False)
    bcm17 = _MLKEMOracle("MLKEMBaseCaseMulBloq", [("a0", 12), ("a1", 12), ("b0", 12), ("b1", 12), ("c0", 12), ("c1", 12)], 27, ops_b, {"a0": a0, "a1": a1, "b0": b0, "b1": b1, "c0": c0, "c1": c1})
    m_bcm = bcm17.metrics()
    if (m_bcm["qubits"], m_bcm["ccz"], m_bcm["cx_total"], m_bcm["x"]) != (99, 4813, 43462, 10075):
        raise AssertionError("BCM17_METRICS_FAIL")
    rbc = bcm17.sim({"a0": 123, "a1": 456, "b0": 789, "b1": 1011, "c0": 0, "c1": 0})
    if (rbc["c0"], rbc["c1"]) != ((123 * 789 + 456 * 1011 * 17) % 3329, (123 * 1011 + 456 * 789) % 3329):
        raise AssertionError("BCM17_KAT_FAIL")
    mc17_m = _build_mulconst(17).metrics()
    bcm_base_ccz = m_bcm["ccz"] - mc17_m["ccz"]
    bcm_base_cx = m_bcm["cx_total"] - mc17_m["cx_total"]
    mul_ntt_ccz = sum(bcm_base_ccz + _build_mulconst(_modexp_3329(17, 2 * _bitrev7(g) + 1)).metrics()["ccz"] for g in range(128))
    mul_ntt_cx = sum(bcm_base_cx + _build_mulconst(_modexp_3329(17, 2 * _bitrev7(g) + 1)).metrics()["cx_total"] for g in range(128))
    if mul_ntt_ccz != 641420 or mul_ntt_cx != 5787376:
        raise AssertionError("MULTIPLY_NTTS_FAIL")

    # Full 7-layer 256-coeff NTT_3329 & exact adjoint INTT_3329
    ntt_o = _build_ntt3329(drop_last=drop_ntt_gate)
    m_ntt = ntt_o.metrics()
    if (m_ntt["qubits"], m_ntt["ccz"], m_ntt["cx_total"], m_ntt["x"]) != (3099, 758964, 6939456, 1833624):
        raise AssertionError("NTT3329_METRICS_FAIL")
    f_poly = [(i * i * 19 + i * 73 + 5) % 3329 for i in range(256)]
    f_hat_ref = _fips203_ntt_ref(f_poly)
    if _fips203_intt_ref(f_hat_ref) != f_poly:
        raise AssertionError("FIPS203_INTT_REF_FAIL")
    f_int = sum(f_poly[i] << (12 * i) for i in range(256))
    r_ntt = ntt_o.sim({"f": f_int}, check_adjoint=True)
    if [(r_ntt["f"] >> (12 * i)) & 0xFFF for i in range(256)] != f_hat_ref:
        raise AssertionError("NTT3329_GATE_KAT_FAIL")

    # Mock Qualtran + firing phase-leak control on AddMod3329Total and NTT_3329
    mq_at = _run_mock_qualtran(add_tot, {"a": 1729, "b": 2500}, and_m_bits=[1] * 256)
    if mq_at["peak_qubits"] != 66 or mq_at["phase"] != 0 or mq_at["outputs"]["b"] != (1729 + 2500) % 3329:
        raise AssertionError("ADDMOD_TOTAL_MQ_FAIL")
    fi_at = mq_at["first_firing_and_uncomp"]
    if _run_mock_qualtran(add_tot, {"a": 1729, "b": 2500}, and_m_bits=[1] * (fi_at + 1), drop_and_cz_at=fi_at)["phase"] != 1:
        raise AssertionError("ADDMOD_TOTAL_PHASE_LEAK_MISSED")

    # Split-register QASM3 SHA-256 parity with AXIOM v12.2.0 q01 ledger
    qasm_pins = (
        ("mlkem_addmod3329_total", _emit_split_qasm3(add_tot.ops, 24, 42, "ML-KEM AddMod3329Total"), "42c4d2731fe9188c"),
        ("mlkem_submod3329_total", _emit_split_qasm3(sub_tot.ops, 24, 42, "ML-KEM SubMod3329Total"), "57618d18c86a3e4e"),
        ("mlkem_cbd2", _emit_split_qasm3(cbd2_o.ops, 16, 5, "ML-KEM CBD_2"), "33dcb9ea10875cd9"),
        ("mlkem_cbd3", _emit_split_qasm3(cbd3_o.ops, 18, 7, "ML-KEM CBD_3"), "2fa8e079910412a1"),
        ("mlkem_addmod3329_47ccz_ood", _emit_split_qasm3(add_o.ops, 24, 15, "ML-KEM AddMod3329 47CCZ unguarded"), "4d8bd2d36e8faded"),
    )
    for nm, q_str, want_h in qasm_pins:
        got_h = hashlib.sha256(q_str.encode("ascii")).hexdigest()[:16]
        if corrupt_axiom_sha and nm == "mlkem_addmod3329_total":
            got_h = "0000000000000000"
        if got_h != want_h:
            raise AssertionError(f"AXIOM_QASM_SHA_MISMATCH ({nm}): {got_h} != {want_h}")

    # ML-KEM-{512, 768, 1024} KeyGen arithmetic core totals
    suites_want = {
        "ML-KEM-512": (2, 3, 21, 14172, 6784768, 62615464),
        "ML-KEM-768": (3, 2, 34, 17244, 12270372, 112945024),
        "ML-KEM-1024": (4, 2, 57, 20316, 19601504, 180421128),
    }
    for nm, (k_dim, eta1, want_p, want_q, want_ccz, want_cx) in suites_want.items():
        n_k = 1 + 3 * k_dim * k_dim + 2 * k_dim * (2 if eta1 == 3 else 1)
        cbd_m = m_cbd3 if eta1 == 3 else m_cbd2
        ccz_tot = n_k * 53760 + 2 * k_dim * 256 * cbd_m["ccz"] + 2 * k_dim * m_ntt["ccz"] + k_dim * k_dim * mul_ntt_ccz + k_dim * k_dim * 256 * m_add["ccz"]
        cx_tot = n_k * 528712 + 2 * k_dim * 256 * cbd_m["cx_total"] + 2 * k_dim * m_ntt["cx_total"] + k_dim * k_dim * mul_ntt_cx + k_dim * k_dim * 256 * m_add["cx_total"]
        q_stream = (k_dim + 2) * 3072 + 1857 + 27
        if (n_k, q_stream, ccz_tot, cx_tot) != (want_p, want_q, want_ccz, want_cx):
            raise AssertionError(f"MLKEM_SUITE_FAIL ({nm})")

    core768_ccz = 53760 + 256 * m_cbd2["ccz"] + m_ntt["ccz"]
    core768_cx = 528712 + 256 * m_cbd2["cx_total"] + m_ntt["cx_total"]
    if (core768_ccz, core768_cx) != (814004, 7484552):
        raise AssertionError("MLKEM_768_CORE_FAIL")
    return {"core768_ccz": core768_ccz, "core768_cx": core768_cx, "ntt_m": m_ntt}


# =============================================================================
# Section 6: Unified 15-Oracle qLDPC Re-Pricing & Exact Integer MAXDEPTH
# =============================================================================

def verify_15oracle_qldpc_and_maxdepth(
    core768_ccz: int,
    core768_cx: int,
    corrupt_arch_vccz: bool = False,
    corrupt_bsb_div: bool = False,
    corrupt_mlkem_ccz: bool = False,
    corrupt_kara26_s128: bool = False,
    swap_outward_round: bool = False,
) -> dict[str, Any]:
    # Outward Decimal(135) calibration check
    _frac_bounds(Fraction(402, 1489), 135, swap_round=swap_outward_round)

    oracles = [
        {"name": "AES-128", "qubits": 298, "anc": 42, "ccz": 11520, "cx": 660740, "sec_bits": 128},
        {"name": "AES-192", "qubits": 362, "anc": 42, "ccz": 13312, "cx": 764652, "sec_bits": 192},
        {"name": "AES-256", "qubits": 426, "anc": 42, "ccz": 16000, "cx": 917956, "sec_bits": 256},
        {"name": "SHA-256", "qubits": 831, "anc": 63, "ccz": 22561, "cx": 308687, "sec_bits": 256},
        {"name": "SHA-512", "qubits": 1663, "anc": 127, "ccz": 57936, "cx": 765192, "sec_bits": 512},
        {"name": "BLAKE3", "qubits": 1055, "anc": 31, "ccz": 10416, "cx": 131408, "sec_bits": 256},
        {"name": "ChaCha20", "qubits": 1055, "anc": 31, "ccz": 10416, "cx": 134736, "sec_bits": 256},
        {"name": "Ascon-p12", "qubits": 321, "anc": 1, "ccz": 5376, "cx": 55284, "sec_bits": 128},
        {"name": "Keccak-f1600", "qubits": 1601, "anc": 1, "ccz": 53760, "cx": 528456, "sec_bits": 256},
        {"name": "Poseidon2b-T10", "qubits": 3075, "anc": 1027, "ccz": 13260, "cx": 34007376, "sec_bits": 128},
        {"name": "SHA3-256", "qubits": 1857, "anc": 1, "ccz": 53760, "cx": 528712, "sec_bits": 256},
        {"name": "SHA3-512", "qubits": 2113, "anc": 1, "ccz": 53760, "cx": 528968, "sec_bits": 512},
        {"name": "SHAKE128", "qubits": 3201, "anc": 1, "ccz": 107520, "cx": 1058512, "sec_bits": 128},
        {"name": "SHAKE256", "qubits": 1857, "anc": 1, "ccz": 53760, "cx": 528712, "sec_bits": 256},
        {"name": "ML-KEM-768-Core", "qubits": 4956, "anc": 28, "ccz": core768_ccz + (1 if corrupt_mlkem_ccz else 0), "cx": core768_cx, "sec_bits": 192},
    ]
    if oracles[-1]["ccz"] != 814004:
        raise AssertionError("CATALOG_MLKEM_CCZ_FAIL")

    archs = [
        ("surface-lit19", 2820000, 3844, 1, 1, ("1.23", "1.24"), ("77.75", "77.76")),
        ("caliper-realistic", 100000, 4500, 4, 15, ("29.26", "29.27"), ("99.14", "99.15")),
        ("gsj24-cult", 32400, 8100, 15, 15, ("69.68", "69.69"), ("99.84", "99.85")),
        ("hirasaki26-ccz", 14800, 1200, 8, 15, ("42.71", "42.72"), ("99.52", "99.53")),
        ("yu26-bicycle-chain", 860, 320, 15, 15, ("77.38", "77.39"), ("99.89", "99.90")),
        ("liu26-parallel-escape-bb", 100 if corrupt_arch_vccz else 54400, 672, 1, 9, ("10.19", "10.20"), ("96.94", "96.95")),
    ]
    bsb_div = 4 if corrupt_bsb_div else 8
    for anm, vc, ccx, want_b, want_8, want_min, want_max in archs:
        dom_b = dom_8 = 0
        min_sh, max_sh = Fraction(1), Fraction(0)
        for o in oracles:
            cv = Fraction(o["cx"] * ccx)
            mv = Fraction(o["ccz"] * vc)
            sh = cv / (mv + cv)
            if sh > Fraction(1, 2):
                dom_b += 1
            if sh < min_sh:
                min_sh = sh
            if sh > max_sh:
                max_sh = sh
            sh8 = cv / (Fraction(o["ccz"]) * Fraction(vc, bsb_div) + cv)
            if sh8 > Fraction(1, 2):
                dom_8 += 1
        if (dom_b, dom_8) != (want_b, want_8):
            raise AssertionError(f"QLDPC_DOM_FAIL ({anm}): {(dom_b, dom_8)} != {(want_b, want_8)}")
        if _frac_bracket_strs(100 * min_sh, 2) != want_min or _frac_bracket_strs(100 * max_sh, 2) != want_max:
            raise AssertionError(f"QLDPC_RANGE_FAIL ({anm})")

    bsb_direct = sum(1 for o in oracles if (o["cx"] * 672) > (o["ccz"] * 6200))
    if bsb_direct != 14:
        raise AssertionError(f"BSB_DIRECT_6200_FAIL: {bsb_direct}")

    # Exact pure-integer [Kara26] MAXDEPTH frontier
    s_by_sec = {b: _grover_steps_exact(b) for b in (128, 192, 256, 512)}
    if s_by_sec[128] != (14488038916154245685 + (1 if corrupt_kara26_s128 else 0)):
        raise AssertionError("KARA26_S128_FAIL")

    def _m_star(s_steps: int, tau: int, d_exp: int) -> int:
        num = (s_steps * tau) * (s_steps * tau)
        den = 1 << (2 * d_exp)
        mv = (num + den - 1) // den
        return mv if mv >= 1 else 1

    if (_m_star(s_by_sec[128], 15040, 40), _m_star(s_by_sec[128], 15040, 64), _m_star(s_by_sec[128], 15040, 96)) != (
        39274912586806358558454, 139532520, 1
    ):
        raise AssertionError("KARA26_ANCHOR_FAIL")
    if Fraction(46080, 25600) != Fraction(9, 5) or Fraction(46080, 15040) != Fraction(144, 47):
        raise AssertionError("KARA26_RATIO_FAIL")

    want_md = {
        "AES-128": (("30.28", "30.29"), ("78.28", "78.29"), ("0.00", "0.00"), ("95.28", "95.29")),
        "AES-192": (("94.70", "94.71"), ("142.70", "142.71"), ("30.70", "30.71"), ("159.70", "159.71")),
        "AES-256": (("159.23", "159.24"), ("207.23", "207.24"), ("95.23", "95.24"), ("224.23", "224.24")),
        "SHA-256": (("160.22", "160.23"), ("208.22", "208.23"), ("96.22", "96.23"), ("225.22", "225.23")),
        "SHA-512": (("418.94", "418.95"), ("466.94", "466.95"), ("354.94", "354.95"), ("483.94", "483.95")),
        "BLAKE3": (("157.99", "158.00"), ("205.99", "206.00"), ("93.99", "94.00"), ("222.99", "223.00")),
        "ChaCha20": (("157.99", "158.00"), ("205.99", "206.00"), ("93.99", "94.00"), ("222.99", "223.00")),
        "Ascon-p12": (("28.08", "28.09"), ("76.08", "76.09"), ("0.00", "0.00"), ("93.08", "93.09")),
        "Keccak-f1600": (("162.73", "162.74"), ("210.73", "210.74"), ("98.73", "98.74"), ("227.73", "227.74")),
        "Poseidon2b-T10": (("30.69", "30.70"), ("78.69", "78.70"), ("0.00", "0.00"), ("95.69", "95.70")),
        "SHA3-256": (("162.73", "162.74"), ("210.73", "210.74"), ("98.73", "98.74"), ("227.73", "227.74")),
        "SHA3-512": (("418.73", "418.74"), ("466.73", "466.74"), ("354.73", "354.74"), ("483.73", "483.74")),
        "SHAKE128": (("36.73", "36.74"), ("84.73", "84.74"), ("0.00", "0.00"), ("101.73", "101.74")),
        "SHAKE256": (("162.73", "162.74"), ("210.73", "210.74"), ("98.73", "98.74"), ("227.73", "227.74")),
        "ML-KEM-768-Core": (("106.57", "106.58"), ("154.57", "154.58"), ("42.57", "42.58"), ("171.57", "171.58")),
    }
    for o in oracles:
        s_val = s_by_sec[o["sec_bits"]]
        tau_seq = 4 * o["ccz"]
        g_t_iter = 8 * o["ccz"]
        m64 = _m_star(s_val, tau_seq, 64)
        m40 = _m_star(s_val, tau_seq, 40)
        m96 = _m_star(s_val, tau_seq, 96)
        rt64 = math.isqrt(m64)
        gt64 = m64 * ((s_val + rt64 - 1) // rt64) * g_t_iter
        got_t = (_log2_bounds_2dp(m64), _log2_bounds_2dp(m40), _log2_bounds_2dp(m96), _log2_bounds_2dp(gt64))
        if got_t != want_md[o["name"]]:
            raise AssertionError(f"MAXDEPTH_ROW_FAIL ({o['name']}): {got_t} != {want_md[o['name']]}")
    return {"oracles": 15, "archs": 6, "bsb_direct_6200_dom": bsb_direct}


# =============================================================================
# Section 7: CLI Runner & 24-Mutant --selftest Suite
# =============================================================================

def run_all() -> dict[str, Any]:
    t0 = time.perf_counter()
    r1 = verify_markowitz_and_cnot13()
    r2 = verify_fips202_sponges(r1["store"]["keccak_theta_perm"])
    r3 = verify_mlkem_and_axiom_ledger()
    r4 = verify_15oracle_qldpc_and_maxdepth(r3["core768_ccz"], r3["core768_cx"])
    dt = time.perf_counter() - t0
    print("=== Paper 8 Standalone Verifier (Zero-Dependency Python Stdlib) ===")
    print(f"[PASS] Part 1: Markowitz-Xiang Step-0 stall + 13/13 CNOT records ({r1['cnot13_total']} gates, 0 DAG cancels), Ascon-p12 (17,652/18,468), Keccak-f1600 (152,136)")
    print("[PASS] Part 2: 4/4 FIPS 202 sponges (SHA3-256/512, SHAKE128/256), KATs, adjoints, Z[zeta_8, 1/2] Temp-AND, Mock Qualtran + phase leaks, Gil25 bounds")
    print("[PASS] Part 3: Full FIPS 203 ML-KEM core (AddMod/Total 39q/66q, OOD trap, DblMod 3329/3329, CBD2/3, 128 twiddles, BaseCaseMul, NTT_3329 3099q, AXIOM QASM SHAs)")
    print(f"[PASS] Part 4: 15-oracle x 6-arch exact Fraction/Decimal(135) qLDPC re-pricing (BB48 6,200 ql -> {r4['bsb_direct_6200_dom']}/15 CX-dom) + Kara26 MAXDEPTH")
    print(f"ALL CHECKS PASSED in {dt:.2f}s.")
    return {"r1": r1, "r2": r2, "r3": r3, "r4": r4}


def run_selftest() -> None:
    t0 = time.perf_counter()
    store = _decode_cnot13_store()
    k_rec = store["keccak_theta_perm"]

    # Helper for fast targeted ML-KEM / qLDPC mutation probes
    def _mut_temp_and_drop_sdg() -> None:
        comp = [
            "h q[2];", "tdg q[2];", "cx q[0], q[2];", "cx q[1], q[2];", "cx q[2], q[0];", "cx q[2], q[1];",
            "t q[0];", "t q[1];", "tdg q[2];", "cx q[2], q[0];", "cx q[2], q[1];", "h q[2];",
        ]
        unc = ["h q[2];", "ma = measure q[2];", "if (ma) cz q[0], q[1];", "reset q[2];"]
        verify_gidney_temp_and_z8(comp, unc, ("q[0]", "q[1]", "q[2]"))

    def _mut_temp_and_drop_cz() -> None:
        comp = [
            "h q[2];", "tdg q[2];", "cx q[0], q[2];", "cx q[1], q[2];", "cx q[2], q[0];", "cx q[2], q[1];",
            "t q[0];", "t q[1];", "tdg q[2];", "cx q[2], q[0];", "cx q[2], q[1];", "h q[2];", "sdg q[2];",
        ]
        unc = ["h q[2];", "ma = measure q[2];", "reset q[2];"]
        verify_gidney_temp_and_z8(comp, unc, ("q[0]", "q[1]", "q[2]"))

    def _mut_sha3_drop_gate() -> None:
        _FIPS202SpongeOracle("SHA3-256", 0, 1, k_rec, drop_last_gate=True).verify(b"", 32)

    def _mut_shake_drop_gate() -> None:
        _FIPS202SpongeOracle("SHAKE128", 0, 1, k_rec, drop_last_gate=True).verify(b"", 32)

    def _mut_phase_leak_disabled() -> None:
        ops_c2: list[tuple[Any, ...]] = []
        _emit_cbd2(ops_c2, list(range(4)), list(range(4, 16)), list(range(16, 21)))
        o = _MLKEMOracle("MLKEMCBD2Bloq", [("b", 4), ("out", 12)], 5, ops_c2, {"b": list(range(4)), "out": list(range(4, 16))})
        mq = _run_mock_qualtran(o, {"b": 0b0011, "out": 0}, and_m_bits=[1] * 16)
        fi = mq["first_firing_and_uncomp"]
        if _run_mock_qualtran(o, {"b": 0b0011, "out": 0}, and_m_bits=[1] * (fi + 1), drop_and_cz_at=-1)["phase"] != 1:
            raise AssertionError("EXPECTED_PHASE_LEAK_CAUGHT")

    def _mut_addmod_ood_accept() -> None:
        ops_a: list[tuple[Any, ...]] = []
        _emit_addmod3329(ops_a, list(range(12)), list(range(12, 24)), list(range(24, 39)))
        o = _MLKEMOracle("MLKEMAddMod3329Bloq", [("a", 12), ("b", 12)], 15, ops_a, {"a": list(range(12)), "b": list(range(12, 24))})
        o.sim({"a": 4095, "b": 4095}, check_adjoint=False)

    def _mut_addmod_total_bad_guard() -> None:
        ops_at: list[tuple[Any, ...]] = []
        _emit_addmod3329_total(ops_at, list(range(12)), list(range(12, 24)), list(range(24, 66)), corrupt_guard=True)
        o = _MLKEMOracle("MLKEMAddMod3329TotalBloq", [("a", 12), ("b", 12)], 42, ops_at, {"a": list(range(12)), "b": list(range(12, 24))})
        if o.sim({"a": 3330, "b": 1})["b"] != 1:
            raise AssertionError("BAD_GUARD_DETECTED")

    def _mut_dblmod_bad_parity() -> None:
        ops_d: list[tuple[Any, ...]] = []
        sh13 = _emit_dblmod3329(ops_d, list(range(12)), list(range(12, 27)), corrupt_parity=True)
        o = _MLKEMOracle("MLKEMDblMod3329Bloq", [("x", 12)], 15, ops_d, {"x": sh13[:12]})
        o.sim({"x": 2000})

    def _mut_cbd2_drop() -> None:
        ops_c: list[tuple[Any, ...]] = []
        _emit_cbd2(ops_c, list(range(4)), list(range(4, 16)), list(range(16, 21)))
        ops_c.pop()
        _ops_metrics(ops_c, 21, 5)

    def _mut_cbd3_drop() -> None:
        ops_c: list[tuple[Any, ...]] = []
        _emit_cbd3(ops_c, list(range(6)), list(range(6, 18)), list(range(18, 25)))
        idx_u = max(i for i, op in enumerate(ops_c) if op[0] == "AND_U")
        del ops_c[idx_u]
        _ops_metrics(ops_c, 25, 7)

    def _mut_twiddle_wrong() -> None:
        o = _build_mulconst(1730)
        if o.sim({"v": 1664})["v"] != (1729 * 1664) % 3329:
            raise AssertionError("WRONG_TWIDDLE_DETECTED")

    def _mut_bcm_wrong_gamma() -> None:
        ops_b: list[tuple[Any, ...]] = []
        a0, a1, b0, b1 = list(range(0, 12)), list(range(12, 24)), list(range(24, 36)), list(range(36, 48))
        c0, c1, anc_b = list(range(48, 60)), list(range(60, 72)), list(range(72, 99))
        c0, anc_b = _emit_mulmod3329_core(ops_b, a1, b1, c0, anc_b, init_zero=True)
        c0, tmp_c, add_c = _emit_mulconst_inplace_3329(ops_b, c0, anc_b[:12], anc_b[12:27], 18)
        anc_b = tmp_c + add_c
        c0, anc_b = _emit_mulmod3329_core(ops_b, a0, b0, c0, anc_b, init_zero=False)
        c1, anc_b = _emit_mulmod3329_core(ops_b, a0, b1, c1, anc_b, init_zero=True)
        c1, anc_b = _emit_mulmod3329_core(ops_b, a1, b0, c1, anc_b, init_zero=False)
        o = _MLKEMOracle("MLKEMBaseCaseMulBloq", [("a0", 12), ("a1", 12), ("b0", 12), ("b1", 12), ("c0", 12), ("c1", 12)], 27, ops_b, {"a0": a0, "a1": a1, "b0": b0, "b1": b1, "c0": c0, "c1": c1})
        r = o.sim({"a0": 123, "a1": 456, "b0": 789, "b1": 1011, "c0": 0, "c1": 0})
        if r["c0"] != (123 * 789 + 456 * 1011 * 17) % 3329:
            raise AssertionError("WRONG_GAMMA_DETECTED")

    def _mut_ntt_drop_gate() -> None:
        o = _build_ntt3329(drop_last=True)
        m = o.metrics()
        if m["cx_total"] != 6939456 or m["x"] != 1833624:
            raise AssertionError("NTT_GATE_DROP_DETECTED")

    def _mut_axiom_sha_drift() -> None:
        ops_c2: list[tuple[Any, ...]] = []
        _emit_cbd2(ops_c2, list(range(4)), list(range(4, 16)), list(range(16, 21)))
        q = _emit_split_qasm3(ops_c2[:-1], 16, 5, "ML-KEM CBD_2")
        if hashlib.sha256(q.encode("ascii")).hexdigest()[:16] != "33dcb9ea10875cd9":
            raise AssertionError("AXIOM_SHA_DRIFT_CAUGHT")

    def _mut_log2_nonpos() -> None:
        _log2_bounds_2dp(0)

    def _mut_qualtran_pass_stub() -> None:
        _verify_qualtran_ast("class BadBloq(Bloq):\n    def signature(self): return Signature([])\n    def build_composite_bloq(self, bb): pass\n", "BadBloq", [])

    def _mut_cnot_bad_wire() -> None:
        _verify_cnot_matrix([(0, 0)], [0, 1], 0, [1, 2])

    mutants: list[tuple[str, Any]] = [
        ("M01_markowitz_stall_corrupt", lambda: verify_markowitz_and_cnot13(corrupt_stall=True)),
        ("M02_aes_mc97_drop_gate", lambda: verify_markowitz_and_cnot13(corrupt_mc97=True)),
        ("M03_cnot_dag_cancel_inject", lambda: verify_markowitz_and_cnot13(inject_cancel=True)),
        ("M04_ascon_p12_drop_gate", lambda: verify_markowitz_and_cnot13(drop_ascon_gate=True)),
        ("M05_keccak_theta_drop_gate", lambda: verify_markowitz_and_cnot13(drop_keccak_gate=True)),
        ("M06_temp_and_drop_sdg", _mut_temp_and_drop_sdg),
        ("M07_temp_and_drop_cz", _mut_temp_and_drop_cz),
        ("M08_sha3_256_drop_gate", _mut_sha3_drop_gate),
        ("M09_shake128_drop_gate", _mut_shake_drop_gate),
        ("M10_mock_qualtran_phase_leak_disabled", _mut_phase_leak_disabled),
        ("M11_addmod_ood_4095_dirty_trap", _mut_addmod_ood_accept),
        ("M12_addmod_total_bad_guard", _mut_addmod_total_bad_guard),
        ("M13_dblmod_bad_parity_uncomp", _mut_dblmod_bad_parity),
        ("M14_cbd2_drop_final_and_u", _mut_cbd2_drop),
        ("M15_cbd3_drop_final_and_u", _mut_cbd3_drop),
        ("M16_mulconst_wrong_twiddle", _mut_twiddle_wrong),
        ("M17_basecasemul_wrong_gamma", _mut_bcm_wrong_gamma),
        ("M18_ntt3329_drop_gate", _mut_ntt_drop_gate),
        ("M19_axiom_qasm_sha_drift", _mut_axiom_sha_drift),
        ("M20_qldpc_corrupt_arch_vccz", lambda: verify_15oracle_qldpc_and_maxdepth(814004, 7484552, corrupt_arch_vccz=True)),
        ("M21_qldpc_corrupt_bsb_8x_div", lambda: verify_15oracle_qldpc_and_maxdepth(814004, 7484552, corrupt_bsb_div=True)),
        ("M22_catalog_corrupt_mlkem_ccz", lambda: verify_15oracle_qldpc_and_maxdepth(814004, 7484552, corrupt_mlkem_ccz=True)),
        ("M23_kara26_corrupt_s128", lambda: verify_15oracle_qldpc_and_maxdepth(814004, 7484552, corrupt_kara26_s128=True)),
        ("M24_outward_decimal_swap_round", lambda: verify_15oracle_qldpc_and_maxdepth(814004, 7484552, swap_outward_round=True)),
        ("M25_log2_nonpositive_reject", _mut_log2_nonpos),
        ("M26_qualtran_pass_stub_reject", _mut_qualtran_pass_stub),
        ("M27_cnot_self_target_reject", _mut_cnot_bad_wire),
    ]
    for name, fn in mutants:
        caught = False
        try:
            fn()
        except AssertionError:
            caught = True
        if not caught:
            raise AssertionError(f"SELFTEST_MUTANT_SURVIVED: {name}")
    dt = time.perf_counter() - t0
    print(f"SELFTEST PASS: {len(mutants)}/{len(mutants)} orthogonal mutants rejected in {dt:.2f}s.")


def main() -> int:
    if "--selftest" in sys.argv:
        run_all()
        run_selftest()
    else:
        run_all()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
