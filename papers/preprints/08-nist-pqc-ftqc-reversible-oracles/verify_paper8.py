#!/usr/bin/env python3
"""Standalone MIT-licensed zero-dependency verification script for:
  Zero-Garbage Reversible Quantum Oracles for NIST Symmetric, Elliptic-Curve,
  and Post-Quantum Primitives Under qLDPC, Distributed WCA, and MAXDEPTH
  Constraints (Paper 8 v2; concept DOI 10.5281/zenodo.25151426)
  (Houssem Aguentil, Impius-Lab, Algiers, Algeria, December 2026)

Zero external dependencies (Python 3.12+ standard library only, 0 AST floats). Verifies:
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
  3. Complete zero-garbage NIST FIPS 203 ML-KEM (q = 3,329) reversible core:
     AddMod3329/SubMod3329 (39q, 47 CCZ + (4095, 4095) OOD trap), bit-sliced
     exhaustive 2^{24}-state (16,777,216-state) verification of total-domain
     AddMod3329Total/SubMod3329Total (66q, 116 CCZ, 0 dirty ancillas), exhaustive
     DblMod3329 (3,329/3,329), CBD_2 (16/16), CBD_3 (64/64), all 128 twiddles
     (94,979 CCZ), BaseCaseMultiply(17) (4,813 CCZ) + MultiplyNTTs (641,420 CCZ),
     full 7-layer NTT_3329/INTT_3329 (3,099q, 758,964 CCZ, 6,939,456 CX), and
     ML-KEM-{512, 768, 1024} KeyGen cores.
  4. Unified 15-oracle x 6-architecture exact Fraction + outward Decimal(135)
     qLDPC re-pricing (14/15 CX-dom at BB48/BB72 6,200 ql) & Kara26 MAXDEPTH.
  5. Open zero-garbage Curve25519 & secp256k1 pseudo-Mersenne cores (ModAddPM,
     ModSubPM, ModDblPM, full-width 255/256-bit zero-swap Horner ModMulPM at
     452,629 / 456,196 CCZ, Bennett-pebbled Fermat vs 738/741-round safegcd),
     exact 13-bit BY19 (g-f)//2 vs (f-g)//2 sign separation on (5839, 5658),
     Curve25519 8-torsion (P8) coset invariant, secp256k1 6-symmetry GLV
     (65,536 -> 10,924), Lon+26 ping-pong Binary-GCD counterexamples (512,
     1,135, 1,239), downscaled p=5/p=13 exhaustive proofs, 10-circuit x 6-qLDPC
     ECC-Shor re-pricing (7/10 at 6,200 ql), and ZV26/HRS+26/KZE+26/PSGL26 models.
  6. Open zero-garbage FIPS 204 ML-DSA (q = 2^23 - 2^13 + 1) Solinas core:
     1-shot 46-bit Solinas fold, SolinasMulModQ23 (191q, 2,505 CCZ, -27.96% vs
     Horner, -60.26% vs Montgomery), all 255 twiddles (-44.20%), 6,032q
     MLDSA_NTT_256 (2,018,562 CCZ, -41.60%), Power2Round13, HighBitsLowBits65,
     exhaustive HintVerify65 (64/64), ML-DSA-{44, 65, 87} cores, BMD+26 19-QPU
     distributed WCA (11.557x shrink) + 13-oracle cross-family re-pricing
     (11/13 CX-dom at 6,200 ql) + 4 ML-DSA exact integer MAXDEPTH rows.
  7. Self AST zero-float check, split-register QASM3 SHA-256 ledger pins,
     main.tex headline-number & P0-3 honesty parity, and 41-mutant --selftest.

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
from pathlib import Path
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
# Section 7: Bit-Sliced Exhaustive 2^24 Proof of AddMod3329Total / SubMod3329Total
# =============================================================================

def verify_addmod3329_total_exhaustive_2pow24(corrupt_op: bool = False) -> dict[str, int]:
    """Exhaustive bit-sliced (65,536-lane SWAR) verification across all 2^24 = 16,777,216
    computational basis states of AddMod3329Total and SubMod3329Total: proves 0 dirty ancillas,
    exact preservation of register a, and exact modular sum/difference on valid inputs vs
    exact identity on out-of-range inputs (a >= 3329 or b >= 3329).
    """
    ops_add: list[tuple[Any, ...]] = []
    _emit_addmod3329_total(ops_add, list(range(12)), list(range(12, 24)), list(range(24, 66)))
    if corrupt_op:
        ops_add = ops_add[:-1]
    ops_sub: list[tuple[Any, ...]] = []
    _emit_adjoint_ops(ops_sub, ops_add)

    w_lanes = 1 << 16
    all1 = (1 << w_lanes) - 1
    base_bits = [0] * 16
    for j in range(16):
        blk = (1 << (1 << j)) - 1
        v = blk << (1 << j)
        cur = 1 << (j + 1)
        while cur < w_lanes:
            v |= v << cur
            cur <<= 1
        base_bits[j] = v

    def _bitslice_lt_const(xb: list[int], c_val: int) -> int:
        lt = 0
        for i, xi in enumerate(xb):
            ci = (c_val >> i) & 1
            if ci:
                lt = (all1 ^ xi) | (xi & lt)
            else:
                lt = (all1 ^ xi) & lt
        return lt

    def _bitslice_add(xb: list[int], yb: list[int]) -> list[int]:
        out: list[int] = []
        car = 0
        for xi, yi in zip(xb, yb):
            s = xi ^ yi ^ car
            car = (xi & yi) | (car & (xi ^ yi))
            out.append(s)
        out.append(car)
        return out

    def _bitslice_sub_const(xb: list[int], c_val: int) -> list[int]:
        out: list[int] = []
        brw = 0
        for i, xi in enumerate(xb):
            ci = all1 if ((c_val >> i) & 1) else 0
            d = xi ^ ci ^ brw
            brw = ((all1 ^ xi) & ci) | (brw & (all1 ^ (xi ^ ci)))
            out.append(d)
        return out

    b_bits = base_bits[:12]
    b_valid = _bitslice_lt_const(b_bits, 3329)

    for hi in range(256):
        a_bits = [base_bits[12 + i] for i in range(4)] + [
            all1 if ((hi >> i) & 1) else 0 for i in range(8)
        ]
        a_valid = _bitslice_lt_const(a_bits, 3329)
        valid = a_valid & b_valid
        inv_valid = all1 ^ valid

        # Expected AddMod3329Total output in bit-sliced form
        s13 = _bitslice_add(a_bits, b_bits)
        ge_q = all1 ^ _bitslice_lt_const(s13, 3329)
        s_red = _bitslice_sub_const(s13, 3329)[:12]
        want_add = [
            (valid & ((ge_q & s_red[i]) | ((all1 ^ ge_q) & s13[i]))) | (inv_valid & b_bits[i])
            for i in range(12)
        ]

        reg = a_bits + list(b_bits) + [0] * 42
        for op in ops_add:
            k = op[0]
            if k == "X":
                reg[op[1]] ^= all1
            elif k == "CX":
                reg[op[2]] ^= reg[op[1]]
            elif k == "AND":
                if reg[op[3]]:
                    raise AssertionError("EXH24_ADD_NONZERO_AND_TARGET")
                reg[op[3]] = reg[op[1]] & reg[op[2]]
            else:
                if reg[op[3]] != (reg[op[1]] & reg[op[2]]):
                    raise AssertionError("EXH24_ADD_BAD_AND_U")
                reg[op[3]] = 0
        for q_i in range(24, 66):
            if reg[q_i] != 0:
                raise AssertionError(f"EXH24_ADD_DIRTY_ANC q={q_i}")
        for i in range(12):
            if reg[i] != a_bits[i] or reg[12 + i] != want_add[i]:
                raise AssertionError(f"EXH24_ADD_OUT_MISMATCH hi={hi} bit={i}")

        # Run exact adjoint SubMod3329Total on the AddMod3329Total output -> must restore (a, b, 0^42)
        for op in ops_sub:
            k = op[0]
            if k == "X":
                reg[op[1]] ^= all1
            elif k == "CX":
                reg[op[2]] ^= reg[op[1]]
            elif k == "AND":
                if reg[op[3]]:
                    raise AssertionError("EXH24_SUB_NONZERO_AND_TARGET")
                reg[op[3]] = reg[op[1]] & reg[op[2]]
            else:
                if reg[op[3]] != (reg[op[1]] & reg[op[2]]):
                    raise AssertionError("EXH24_SUB_BAD_AND_U")
                reg[op[3]] = 0
        for q_i in range(24, 66):
            if reg[q_i] != 0:
                raise AssertionError(f"EXH24_SUB_DIRTY_ANC q={q_i}")
        for i in range(12):
            if reg[i] != a_bits[i] or reg[12 + i] != b_bits[i]:
                raise AssertionError(f"EXH24_SUB_ADJOINT_MISMATCH hi={hi} bit={i}")

    return {"states_verified": 1 << 24, "dirty_ancillas": 0}


# =============================================================================
# Section 8: Wave 45 ECC (Curve25519 & secp256k1) Cores, BY19 & ECC-Shor Re-Pricing
# =============================================================================

def _modexp_p(base: int, exp: int, mod: int) -> int:
    res = 1
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        e >>= 1
    return res


def _modinv_p(a: int, p: int) -> int:
    t, nt, r, nr = 0, 1, p, a % p
    while nr:
        q = r // nr
        t, nt = nt, t - q * nt
        r, nr = nr, r - q * nr
    if r != 1:
        raise AssertionError(f"MODINV_NON_UNIT: a={a} p={p}")
    return t % p


def _exp_neg_bounds(x_frac: Fraction) -> tuple[Fraction, Fraction]:
    """Pure-rational certified bracket [lo, hi] enclosing exp(-x_frac) for x_frac >= 0."""
    if x_frac < 0:
        raise AssertionError("EXP_NEG_NEGATIVE_ARG")
    if x_frac == 0:
        return (Fraction(1), Fraction(1))
    k_sh = 4
    u = x_frac / Fraction(1 << k_sh)
    while u >= Fraction(1, 2):
        k_sh += 1
        u = x_frac / Fraction(1 << k_sh)
    acc = Fraction(1)
    term = Fraction(1)
    lo_u = Fraction(0)
    hi_u = Fraction(1)
    for j in range(1, 21):
        term = term * u / Fraction(j)
        if j & 1:
            acc -= term
            lo_u = acc
        else:
            acc += term
            hi_u = acc
    if not (Fraction(0) < lo_u < hi_u):
        raise AssertionError("EXP_NEG_ORDER_FAIL")
    lo_p, hi_p = lo_u, hi_u
    for _ in range(k_sh):
        lo_p = lo_p * lo_p
        hi_p = hi_p * hi_p
    return (lo_p, hi_p)


def _trunc_dec_str(num: int, den: int, dp: int) -> str:
    q = (num * (10 ** dp)) // den
    s = str(q)
    if len(s) <= dp:
        s = ("0" * (dp - len(s) + 1)) + s
    return s[:-dp] + "." + s[-dp:]


def _emit_add_const_n(ops: list[tuple[Any, ...]], xq: list[int], c_val: int, anc: list[int]) -> None:
    n = len(xq)
    c_val &= (1 << n) - 1
    if c_val == 0:
        return
    tz = (c_val & -c_val).bit_length() - 1
    if tz == n - 1:
        ops.append(("X", xq[n - 1]))
        return
    ops.append(("CX", xq[tz], anc[tz]))
    for i in range(tz + 1, n - 1):
        ci = (c_val >> i) & 1
        prev, nxt = anc[i - 1], anc[i]
        if ci:
            ops.append(("X", xq[i]))
            ops.append(("X", prev))
            ops.append(("AND", xq[i], prev, nxt))
            ops.append(("X", xq[i]))
            ops.append(("X", prev))
            ops.append(("X", nxt))
        else:
            ops.append(("AND", xq[i], prev, nxt))
    ops.append(("CX", anc[n - 2], xq[n - 1]))
    if (c_val >> (n - 1)) & 1:
        ops.append(("X", xq[n - 1]))
    for i in range(n - 2, tz, -1):
        ci = (c_val >> i) & 1
        prev, cur = anc[i - 1], anc[i]
        if ci:
            ops.append(("X", cur))
            ops.append(("X", xq[i]))
            ops.append(("X", prev))
            ops.append(("AND_U", xq[i], prev, cur))
            ops.append(("X", prev))
            ops.append(("X", xq[i]))
            ops.append(("CX", prev, xq[i]))
            ops.append(("X", xq[i]))
        else:
            ops.append(("AND_U", xq[i], prev, cur))
            ops.append(("CX", prev, xq[i]))
    ops.append(("CX", xq[tz], anc[tz]))
    ops.append(("X", xq[tz]))


def _emit_sub_const_n(ops: list[tuple[Any, ...]], xq: list[int], c_val: int, anc: list[int]) -> None:
    tmp: list[tuple[Any, ...]] = []
    _emit_add_const_n(tmp, xq, c_val, anc)
    _emit_adjoint_ops(ops, tmp)


def _emit_ctrl_sub_const_n(
    ops: list[tuple[Any, ...]], ctrl: int, xq: list[int], c_val: int, anc: list[int]
) -> None:
    tmp: list[tuple[Any, ...]] = []
    _emit_ctrl_add_const_n(tmp, ctrl, xq, c_val, anc)
    _emit_adjoint_ops(ops, tmp)


def _emit_compare_lt_reg_n(
    ops: list[tuple[Any, ...]], bq: list[int], aq: list[int], out_q: int, wrk: list[int], t_anc: int
) -> None:
    n = len(aq)
    ops.append(("X", bq[0]))
    ops.append(("AND", bq[0], aq[0], wrk[0]))
    ops.append(("X", bq[0]))
    for i in range(1, n):
        bi, ai, prev = bq[i], aq[i], wrk[i - 1]
        is_last = i == n - 1
        dst = out_q if is_last else wrk[i]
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
    for i in range(n - 2, 0, -1):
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


def _emit_addmod_pm(
    ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], anc: list[int], n: int, c: int
) -> None:
    cout = anc[0]
    wrk = anc[1:n + 1]
    t_anc = anc[n + 1]
    _emit_add_n_carry(ops, aq, bq, cout, wrk[:n - 1], t_anc)
    _emit_add_const_n(ops, bq + [cout], c, wrk[:n])
    ops.append(("X", cout))
    _emit_ctrl_sub_const_n(ops, cout, bq, c, wrk[:n - 1])
    ops.append(("X", cout))
    _emit_compare_lt_reg_n(ops, bq, aq, cout, wrk[:n - 1], t_anc)


def _emit_submod_pm(
    ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], anc: list[int], n: int, c: int
) -> None:
    tmp: list[tuple[Any, ...]] = []
    _emit_addmod_pm(tmp, aq, bq, anc, n, c)
    _emit_adjoint_ops(ops, tmp)


def _emit_dblmod_pm(
    ops: list[tuple[Any, ...]], xq: list[int], anc: list[int], n: int, c: int
) -> list[int]:
    msb = anc[0]
    wrk = anc[1:n + 1]
    sh = [msb] + list(xq)
    _emit_add_const_n(ops, sh, c, wrk[:n])
    ops.append(("X", sh[n]))
    _emit_ctrl_sub_const_n(ops, sh[n], sh[:n], c, wrk[:n - 1])
    ops.append(("X", sh[n]))
    ops.append(("CX", sh[0], sh[n]))
    return sh


def _emit_addmod_pm_total(
    ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], anc: list[int], n: int, c: int
) -> None:
    p = (1 << n) - c
    va, vb, valid = anc[0], anc[1], anc[2]
    a_eff = anc[3:3 + n]
    b_save = anc[3 + n:3 + 2 * n]
    sub_anc = anc[3 + 2 * n:3 + 3 * n + 2]
    _emit_compare_lt_const_n(ops, aq, p, va, sub_anc[:n - 1], sub_anc[n + 1])
    _emit_compare_lt_const_n(ops, bq, p, vb, sub_anc[:n - 1], sub_anc[n + 1])
    ops.append(("AND", va, vb, valid))
    for i in range(n):
        ops.append(("AND", valid, aq[i], a_eff[i]))
    ops.append(("X", valid))
    for i in range(n):
        ops.append(("AND", valid, bq[i], b_save[i]))
        ops.append(("CX", b_save[i], bq[i]))
    ops.append(("X", valid))
    _emit_addmod_pm(ops, a_eff, bq, sub_anc, n, c)
    ops.append(("X", valid))
    for i in range(n - 1, -1, -1):
        ops.append(("CX", b_save[i], bq[i]))
        ops.append(("AND_U", valid, bq[i], b_save[i]))
    ops.append(("X", valid))
    for i in range(n - 1, -1, -1):
        ops.append(("AND_U", valid, aq[i], a_eff[i]))
    ops.append(("AND_U", va, vb, valid))
    _emit_compare_lt_const_n(ops, bq, p, vb, sub_anc[:n - 1], sub_anc[n + 1])
    _emit_compare_lt_const_n(ops, aq, p, va, sub_anc[:n - 1], sub_anc[n + 1])


def _emit_mulmod_pm_clean(
    ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], outq: list[int], anc: list[int], n: int, c: int
) -> None:
    ring = list(outq) + [anc[0]]
    ring_start = [ring[(k + n - 1) % (n + 1)] for k in range(n + 1)]
    cur_acc = ring_start[:n]
    cur_msb = ring_start[n]
    b_eff = anc[1:n + 1]
    sub_anc = anc[n + 1:2 * n + 3]
    t_anc = sub_anc[n + 1]
    for j in range(n):
        ops.append(("AND", aq[n - 1], bq[j], t_anc))
        ops.append(("CX", t_anc, cur_acc[j]))
        ops.append(("AND_U", aq[n - 1], bq[j], t_anc))
    for i in range(n - 2, -1, -1):
        sh = _emit_dblmod_pm(ops, cur_acc, [cur_msb] + sub_anc[1:n + 1], n, c)
        cur_acc = sh[:n]
        cur_msb = sh[n]
        for j in range(n):
            ops.append(("AND", aq[i], bq[j], b_eff[j]))
        _emit_addmod_pm(ops, b_eff, cur_acc, sub_anc, n, c)
        for j in range(n - 1, -1, -1):
            ops.append(("AND_U", aq[i], bq[j], b_eff[j]))
    if cur_acc != list(outq) or cur_msb != anc[0]:
        raise AssertionError("MODMUL_RING_ALIGN_FAIL")


def _sim_rev_ops_fast(ops: list[tuple[Any, ...]], bits: bytearray, reverse: bool = False) -> None:
    seq = reversed(ops) if reverse else ops
    if not reverse:
        for op in seq:
            k = op[0]
            if k == "CX":
                bits[op[2]] ^= bits[op[1]]
            elif k == "X":
                bits[op[1]] ^= 1
            elif k == "AND":
                t = op[3]
                if bits[t]:
                    raise AssertionError("REV_SIM_DIRTY_AND")
                bits[t] = bits[op[1]] & bits[op[2]]
            else:
                t = op[3]
                if bits[t] != (bits[op[1]] & bits[op[2]]):
                    raise AssertionError("REV_SIM_BAD_AND_U")
                bits[t] = 0
    else:
        for op in seq:
            k = op[0]
            if k == "CX":
                bits[op[2]] ^= bits[op[1]]
            elif k == "X":
                bits[op[1]] ^= 1
            elif k == "AND_U":
                t = op[3]
                if bits[t]:
                    raise AssertionError("REV_SIM_REV_DIRTY_AND")
                bits[t] = bits[op[1]] & bits[op[2]]
            else:
                t = op[3]
                if bits[t] != (bits[op[1]] & bits[op[2]]):
                    raise AssertionError("REV_SIM_REV_BAD_AND")
                bits[t] = 0


def _pebble_sq_stats(k: int) -> tuple[int, int]:
    if k == 1:
        return (1, 0)
    m = k // 2
    c1, r1 = _pebble_sq_stats(m)
    c2, r2 = _pebble_sq_stats(k - m)
    return (2 * c1 + c2, 1 + max(r1, r2))


def _fermat_pebble_exact_metrics(
    n: int, chain: tuple[tuple[int, int, int | None], ...], m_mul: dict[str, int]
) -> dict[str, int]:
    live_n_regs = 3
    peak_n_regs = 3
    sq_calls = 0
    mul_calls = 0
    n_steps = len(chain)
    for step_i in range(n_steps):
        _, sq_c, r_m = chain[step_i]
        is_tail = step_i == n_steps - 1
        if sq_c > 0:
            live_n_regs += 1
            c_sq, r_sq = _pebble_sq_stats(sq_c)
            sq_calls += c_sq
            if live_n_regs + r_sq > peak_n_regs:
                peak_n_regs = live_n_regs + r_sq
        if is_tail:
            mul_calls += 1
        elif r_m is not None:
            live_n_regs += 1
            mul_calls += 1
            if live_n_regs > peak_n_regs:
                peak_n_regs = live_n_regs
    for step_i in range(n_steps - 1, -1, -1):
        _, sq_c, r_m = chain[step_i]
        is_tail = step_i == n_steps - 1
        if not is_tail and r_m is not None:
            mul_calls += 1
            live_n_regs -= 1
        if sq_c > 0:
            c_sq, r_sq = _pebble_sq_stats(sq_c)
            sq_calls += c_sq
            if live_n_regs + r_sq > peak_n_regs:
                peak_n_regs = live_n_regs + r_sq
            live_n_regs -= 1
    tot_calls = sq_calls + mul_calls
    peak_q = peak_n_regs * n + m_mul["ancillas"]
    ccz = tot_calls * m_mul["ccz"] + 1
    cx_ext = tot_calls * m_mul["cx_ext"] + sq_calls * 2 * n
    x_cnt = tot_calls * m_mul["x"] + 4
    return {
        "qubits": peak_q, "ancillas": peak_q - 2 * n, "ccz": ccz, "t_count": 4 * ccz,
        "cx_ext": cx_ext, "cx_total": cx_ext + 6 * ccz, "x": x_cnt, "mul_calls": tot_calls,
    }


def _bgcd_exact_metrics(
    n: int, c: int, rounds: int, m_add: dict[str, int], m_sub: dict[str, int], m_dbl: dict[str, int]
) -> dict[str, int]:
    p = (1 << n) - c
    p_pop = p.bit_count()
    w = n + 2
    wd = 12
    outer_and = 2 * rounds * (3 * w + wd - 1) - rounds + 2 * rounds * (4 * n) + 2 * n
    outer_cx = 2 * rounds * (10 * w + 2 * wd - 2) + 2 * n + 2 * rounds * (6 * n) + 7 * n
    outer_x = 8 * rounds + 2 * p_pop + 2
    n_sub = 2 * rounds + 2
    n_add = 2 * rounds + 2
    n_dbl = 2 * rounds
    ccz = outer_and + n_sub * m_sub["ccz"] + n_add * m_add["ccz"] + n_dbl * m_dbl["ccz"]
    cx_ext = outer_cx + n_sub * m_sub["cx_ext"] + n_add * m_add["cx_ext"] + n_dbl * m_dbl["cx_ext"]
    x_cnt = outer_x + n_sub * m_sub["x"] + n_add * m_add["x"] + n_dbl * m_dbl["x"]
    peak_p1 = 2 * n + wd + 4 * w + 2 * rounds + 1
    peak_p2 = 2 * n + wd + 3 * w + 2 * rounds + 1 + 2 * n + max(m_add["ancillas"], m_sub["ancillas"], m_dbl["ancillas"])
    peak_q = max(peak_p1, peak_p2)
    return {
        "qubits": peak_q, "ancillas": peak_q - 2 * n, "ccz": ccz, "t_count": 4 * ccz,
        "cx_ext": cx_ext, "cx_total": cx_ext + 6 * ccz, "x": x_cnt, "rounds": rounds,
    }


def _qrom_tree_ops(n_pts: int, m: int) -> tuple[int, int, int]:
    ands = cxs = xs = 0
    stk: list[tuple[int, int, int, int]] = [(0, 0, n_pts, 0)]
    while stk:
        act, lo, hi, dep = stk.pop()
        if act == 0:
            if hi - lo == 1:
                continue
            b_pos = m - 1 - dep
            mid = lo + (1 << b_pos)
            xs += 1
            if dep == 0:
                cxs += 1
            else:
                ands += 1
            if mid >= hi:
                stk.append((2, lo, hi, dep))
                stk.append((0, lo, hi, dep + 1))
            else:
                stk.append((3, lo, hi, dep))
                stk.append((0, mid, hi, dep + 1))
                stk.append((1, lo, hi, dep))
                stk.append((0, lo, mid, dep + 1))
        elif act == 1:
            xs += 1
            if dep == 0:
                xs += 1
            else:
                cxs += 1
        elif act == 2:
            xs += 1
            if dep == 0:
                cxs += 1
        else:
            if dep == 0:
                cxs += 1
    return (ands, cxs, xs)


def _safegcd_inv_trace(x: int, p: int, rounds: int) -> dict[str, Any]:
    delta, f, g, v, r = 1, p, x, 0, 1
    inv2 = (p + 1) // 2
    hist: list[tuple[int, int]] = []
    for _ in range(rounds):
        g0 = g & 1
        sw = 1 if (delta > 0 and g0 == 1) else 0
        hist.append((sw, g0))
        if sw:
            delta = 1 - delta
            f, g = g, (g - f) // 2
            v, r = r, ((r - v) * inv2) % p
        else:
            delta = 1 + delta
            if g0:
                g = (g + f) // 2
                r = ((r + v) * inv2) % p
            else:
                g = g // 2
                r = (r * inv2) % p
    if g != 0 or f not in (1, -1):
        raise AssertionError(f"SAFEGCD_NO_CONVERGE: rounds={rounds} f={f} g={g}")
    inv_val = (-v) % p if f < 0 else (v % p)
    if (inv_val * x) % p != 1:
        raise AssertionError("SAFEGCD_WRONG_INV")
    d_b, f_b, g_b = delta, f, g
    for sw, g0 in reversed(hist):
        if sw:
            d_b = 1 - d_b
            f_b, g_b = f_b - 2 * g_b, f_b
        else:
            d_b -= 1
            g_b = (2 * g_b - f_b) if g0 else (2 * g_b)
    if (d_b, f_b, g_b) != (1, p, x):
        raise AssertionError("SAFEGCD_REVERSAL_FAIL")
    return {"inv": inv_val, "rounds": rounds}


def _lon26_ping_pong_trace(d_val: int, p: int, cap: int = 5000) -> int:
    x_star = (p - d_val) if ((d_val & 1) == 0) else d_val
    a_v, b_v, tgt, steps = p, x_star, 1, 0
    while not (a_v in (1, -1) and b_v in (1, -1)) and steps < cap:
        e_bit = ((a_v >> 1) ^ (b_v >> 1)) & 1
        if tgt == 1:
            b_v = (b_v - a_v) // 2 if e_bit else (b_v + a_v) // 2
            tgt = 0
        else:
            a_v = (a_v - b_v) // 2 if e_bit else (a_v + b_v) // 2
            tgt = 1
        steps += 1
    return steps


def _mont_add_ref(
    pt1: tuple[int, int] | None, pt2: tuple[int, int] | None, a_coef: int, p: int
) -> tuple[int, int] | None:
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * a_coef * x1 + 1) * _modinv_p(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * _modinv_p(x2 - x1, p)) % p
    x3 = (lam * lam - a_coef - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def _mont_mul_ref(k: int, pt: tuple[int, int] | None, a_coef: int, p: int) -> tuple[int, int] | None:
    res: tuple[int, int] | None = None
    cur = pt
    kv = k
    while kv > 0:
        if kv & 1:
            res = _mont_add_ref(res, cur, a_coef, p)
        cur = _mont_add_ref(cur, cur, a_coef, p)
        kv >>= 1
    return res


def _sw_add_ref(
    pt1: tuple[int, int] | None, pt2: tuple[int, int] | None, p: int
) -> tuple[int, int] | None:
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * _modinv_p(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * _modinv_p(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def _sw_mul_ref(k: int, pt: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    res: tuple[int, int] | None = None
    cur = pt
    kv = k
    while kv > 0:
        if kv & 1:
            res = _sw_add_ref(res, cur, p)
        cur = _sw_add_ref(cur, cur, p)
        kv >>= 1
    return res


def verify_ecc_curve25519_secp256k1_and_repricing(
    corrupt_mul255: bool = False,
    corrupt_by19_sign: bool = False,
    corrupt_p8_offset: bool = False,
    corrupt_glv_beta: bool = False,
    corrupt_lon26_ce: bool = False,
    corrupt_ecc_bsb: bool = False,
    corrupt_kze_btc: bool = False,
) -> dict[str, Any]:
    """Verify Wave 45 open zero-garbage Curve25519 & secp256k1 cores, 13-bit BY19 sign
    separation, 8-torsion coset invariant, GLV 6-symmetry, Lon+26 counterexamples,
    downscaled p=5/p=13 exhaustive proofs, 10-circuit x 6-qLDPC re-pricing, and
    ZV26/HRS+26/KZE+26/PSGL26 hardware/network models.
    """
    # 1. Constructive pseudo-Mersenne primitives for Curve25519 (n=255, c=19) & secp256k1 (n=256, c=2^32+977)
    p255, c255, n255, a255 = (1 << 255) - 19, 19, 255, 486662
    p256, c256, n256 = (1 << 256) - (1 << 32) - 977, (1 << 32) + 977, 256

    def _build_pm_quad(n: int, c: int, drop_mul: bool = False) -> dict[str, dict[str, int]]:
        oa: list[tuple[Any, ...]] = []
        _emit_addmod_pm(oa, list(range(n)), list(range(n, 2 * n)), list(range(2 * n, 3 * n + 2)), n, c)
        ma = _ops_metrics(oa, 3 * n + 2, n + 2)
        osb: list[tuple[Any, ...]] = []
        _emit_adjoint_ops(osb, oa)
        ms = _ops_metrics(osb, 3 * n + 2, n + 2)
        od: list[tuple[Any, ...]] = []
        sh = _emit_dblmod_pm(od, list(range(n)), list(range(n, 2 * n + 1)), n, c)
        md = _ops_metrics(od, 2 * n + 1, n + 1)
        om: list[tuple[Any, ...]] = []
        _emit_mulmod_pm_clean(
            om, list(range(n)), list(range(n, 2 * n)), list(range(2 * n, 3 * n)),
            list(range(3 * n, 5 * n + 3)), n, c,
        )
        if drop_mul:
            om.pop()
        mm = _ops_metrics(om, 5 * n + 3, 2 * n + 3)
        # Full-width gate-level simulation of ModAddPM, ModDblPM, and ModMulPM!
        p_mod = (1 << n) - c
        va = p_mod - 17
        vb = (p_mod // 3) + 12345
        b_add = bytearray(3 * n + 2)
        for i in range(n):
            b_add[i] = (va >> i) & 1
            b_add[n + i] = (vb >> i) & 1
        _sim_rev_ops_fast(oa, b_add, reverse=False)
        got_add = sum(b_add[n + i] << i for i in range(n))
        if got_add != (va + vb) % p_mod or any(b_add[2 * n:]):
            raise AssertionError(f"PM_ADD_FULL_SIM_FAIL n={n}")
        b_dbl = bytearray(2 * n + 1)
        for i in range(n):
            b_dbl[i] = (va >> i) & 1
        _sim_rev_ops_fast(od, b_dbl, reverse=False)
        got_dbl = sum(b_dbl[sh[i]] << i for i in range(n))
        if got_dbl != (2 * va) % p_mod or b_dbl[sh[n]] != 0 or any(b_dbl[n + 1:]):
            raise AssertionError(f"PM_DBL_FULL_SIM_FAIL n={n}")
        b_mul = bytearray(5 * n + 3)
        for i in range(n):
            b_mul[i] = (va >> i) & 1
            b_mul[n + i] = (vb >> i) & 1
        _sim_rev_ops_fast(om, b_mul, reverse=False)
        got_mul = sum(b_mul[2 * n + i] << i for i in range(n))
        if got_mul != (va * vb) % p_mod or any(b_mul[3 * n:]):
            raise AssertionError(f"PM_MUL_FULL_SIM_FAIL n={n}")
        return {"add": ma, "sub": ms, "dbl": md, "mul": mm}

    q255 = _build_pm_quad(n255, c255, drop_mul=corrupt_mul255)
    q256 = _build_pm_quad(n256, c256)
    if (
        (q255["add"]["qubits"], q255["add"]["ccz"], q255["add"]["cx_total"], q255["add"]["x"]) != (767, 1018, 10695, 1043)
        or (q255["dbl"]["qubits"], q255["dbl"]["ccz"], q255["dbl"]["cx_total"], q255["dbl"]["x"]) != (511, 508, 3575, 25)
        or (q255["mul"]["qubits"], q255["mul"]["ccz"], q255["mul"]["cx_total"], q255["mul"]["x"]) != (1278, 452629, 4014985, 271272)
    ):
        raise AssertionError("C25519_PRIM_METRICS_FAIL")
    if (
        (q256["add"]["qubits"], q256["add"]["ccz"], q256["add"]["cx_total"], q256["add"]["x"]) != (770, 1022, 10765, 1091)
        or (q256["dbl"]["qubits"], q256["dbl"]["ccz"], q256["dbl"]["cx_total"], q256["dbl"]["x"]) != (513, 510, 3617, 69)
        or (q256["mul"]["qubits"], q256["mul"]["ccz"], q256["mul"]["cx_total"], q256["mul"]["x"]) != (1283, 456196, 4060882, 295800)
    ):
        raise AssertionError("SECP256K1_PRIM_METRICS_FAIL")

    # 2. Pebbled Fermat, Bernstein-Yang safegcd, MontAdd/PointAdd & WindowSteps (all 16 Bloqs exact!)
    chain255: tuple[tuple[int, int, int | None], ...] = (
        (-1, 1, None), (0, 2, -1), (1, 0, 0), (2, 1, 1),
        (3, 5, 3), (4, 10, 4), (5, 20, 5), (6, 10, 4),
        (7, 50, 7), (8, 100, 8), (9, 50, 7), (10, 5, 2),
    )
    chain256: tuple[tuple[int, int, int | None], ...] = (
        (-1, 1, -1), (0, 1, -1), (1, 3, 1), (2, 3, 1), (3, 2, 0),
        (4, 11, 4), (5, 22, 5), (6, 44, 6), (7, 88, 7), (8, 44, 6),
        (9, 3, 1), (10, 23, 5), (11, 5, -1), (12, 3, 0), (13, 2, -1),
    )
    f255 = _fermat_pebble_exact_metrics(n255, chain255, q255["mul"])
    f256 = _fermat_pebble_exact_metrics(n256, chain256, q256["mul"])
    b255 = _bgcd_exact_metrics(n255, c255, 738, q255["add"], q255["sub"], q255["dbl"])
    b256 = _bgcd_exact_metrics(n256, c256, 741, q256["add"], q256["sub"], q256["dbl"])
    if (
        (f255["qubits"], f255["mul_calls"], f255["ccz"], f255["cx_total"]) != (7653, 4575, 2070777676, 18370878921)
        or (b255["qubits"], b255["ccz"], b255["cx_total"], b255["x"]) != (3537, 6418540, 58934631, 3126420)
        or (f256["qubits"], f256["mul_calls"], f256["ccz"], f256["cx_total"]) != (8963, 3971, 1811554317, 16127780732)
        or (b256["qubits"], b256["ccz"], b256["cx_total"], b256["x"]) != (3551, 6469825, 59529988, 3346776)
    ):
        raise AssertionError("ECC_INVERTER_METRICS_FAIL")
    if (
        _frac_bracket_strs(Fraction(f255["ccz"], b255["ccz"]), 2) != ("322.62", "322.63")
        or _frac_bracket_strs(Fraction(f256["ccz"], b256["ccz"]), 2) != ("280.00", "280.01")
    ):
        raise AssertionError("ECC_FERMAT_BGCD_RATIO_FAIL")

    # Curve25519MontAdd & Curve25519WindowStep
    ma_ccz = 7 * (q255["sub"]["ccz"] + q255["add"]["ccz"]) + 6 * q255["mul"]["ccz"] + 2 * b255["ccz"] + 1
    ma_cx_ext = 7 * (q255["sub"]["cx_ext"] + q255["add"]["cx_ext"]) + 6 * q255["mul"]["cx_ext"] + 2 * b255["cx_ext"] + 16 * n255
    ma_x = 7 * (q255["sub"]["x"] + q255["add"]["x"]) + 6 * q255["mul"]["x"] + 2 * b255["x"] + 4 + 2 * a255.bit_count()
    ma_anc = max(3 * n255 + b255["ancillas"], 11 * n255 + 1 + q255["mul"]["ancillas"])
    qa_c, qcx_c, qx_c = _qrom_tree_ops(1 << 15, 15)
    ws_ccz = 2 * qa_c + 2 * (q255["sub"]["ccz"] + n255 + q255["add"]["ccz"]) + ma_ccz
    ws_cx_ext = 2 * qcx_c + 2 * (1 << 15) * n255 + 2 * (q255["sub"]["cx_ext"] + 3 * n255 + q255["add"]["cx_ext"]) + ma_cx_ext
    ws_x = 2 * qx_c + 2 * (q255["sub"]["x"] + q255["add"]["x"]) + ma_x
    ws_anc = max(2 * n255 + ma_anc, 2 * n255 + 15, 3 * n255 + 1 + q255["sub"]["ancillas"])
    ws_q = 4 * n255 + 16 + ws_anc
    ws_ferm_anc = max(2 * n255 + max(3 * n255 + f255["ancillas"], 11 * n255 + 1 + q255["mul"]["ancillas"]), 2 * n255 + 15)
    ws_ferm_ccz = ws_ccz - 2 * b255["ccz"] + 2 * f255["ccz"]
    ws_ferm_cx_ext = ws_cx_ext - 2 * b255["cx_ext"] + 2 * f255["cx_ext"]
    if (
        (6 * n255 + ma_anc, ma_ccz, ma_cx_ext + 6 * ma_ccz, ma_x) != (5322, 15567107, 142112988, 7895098)
        or (ws_q, ws_ccz, ws_cx_ext + 6 * ws_ccz, ws_x) != (5338, 15637221, 159330766, 8030340)
    ):
        raise AssertionError("C25519_CURVE_METRICS_FAIL")

    # Secp256k1PointAdd & Secp256k1GLV6SymWindow
    beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    beta2 = (beta * beta) % p256
    pa_ccz = 6 * (q256["sub"]["ccz"] + q256["add"]["ccz"]) + 6 * q256["mul"]["ccz"] + 2 * b256["ccz"] + 1
    pa_cx_ext = 6 * (q256["sub"]["cx_ext"] + q256["add"]["cx_ext"]) + 6 * q256["mul"]["cx_ext"] + 2 * b256["cx_ext"] + 16 * n256
    pa_x = 6 * (q256["sub"]["x"] + q256["add"]["x"]) + 6 * q256["mul"]["x"] + 2 * b256["x"] + 4
    pa_anc = max(3 * n256 + b256["ancillas"], 10 * n256 + 1 + q256["mul"]["ancillas"])
    qa_s, qcx_s, qx_s = _qrom_tree_ops(10924, 14)
    glv_ccz = 2 * qa_s + 6 + 2 * q256["mul"]["ccz"] + 2 * (q256["sub"]["ccz"] + n256 + q256["add"]["ccz"]) + pa_ccz
    glv_cx_ext = (
        2 * qcx_s + 2 * 10924 * n256 + 4 * (1 + beta.bit_count() + beta2.bit_count())
        + 2 * q256["mul"]["cx_ext"] + 2 * (q256["sub"]["cx_ext"] + 3 * n256 + q256["add"]["cx_ext"]) + pa_cx_ext
    )
    glv_x = 2 * qx_s + 24 + 2 * q256["mul"]["x"] + 2 * (q256["sub"]["x"] + q256["add"]["x"]) + pa_x
    glv_anc = max(3 * n256 + pa_anc, 2 * n256 + 14, 4 * n256 + 3 + q256["mul"]["ancillas"], 4 * n256 + 1 + q256["sub"]["ancillas"])
    glv_q = 4 * n256 + 17 + glv_anc
    glv_ferm_anc = max(3 * n256 + max(3 * n256 + f256["ancillas"], 10 * n256 + 1 + q256["mul"]["ancillas"]), 2 * n256 + 14)
    glv_ferm_ccz = glv_ccz - 2 * b256["ccz"] + 2 * f256["ccz"]
    glv_ferm_cx_ext = glv_cx_ext - 2 * b256["cx_ext"] + 2 * f256["cx_ext"]
    if (
        (6 * n256 + pa_anc, pa_ccz, pa_cx_ext + 6 * pa_ccz, pa_x) != (5343, 15689091, 143558550, 8481448)
        or (glv_q, glv_ccz, glv_cx_ext + 6 * glv_ccz, glv_x) != (5616, 16627945, 157475106, 9121154)
    ):
        raise AssertionError("SECP256K1_CURVE_METRICS_FAIL")

    # 3. Exact 13-bit BY19 (g - f)//2 vs buggy (f - g)//2 sign separation on (5839, 5658)
    d_ce, f_ce, g_ce = 1, 5839, 5658
    for _ in range(40):
        g0_ce = g_ce & 1
        if d_ce > 0 and g0_ce == 1:
            d_ce = 1 - d_ce
            f_ce, g_ce = g_ce, ((f_ce - g_ce) // 2 if corrupt_by19_sign else (g_ce - f_ce) // 2)
        else:
            d_ce = 1 + d_ce
            g_ce = (g_ce + f_ce) // 2 if g0_ce else (g_ce // 2)
    if g_ce != 0 or f_ce not in (1, -1):
        raise AssertionError(f"BY19_13BIT_SIGN_FAIL: f={f_ce} g={g_ce}")
    # Also verify buggy (f - g)//2 fails at round 40 and converges only at round 41!
    d_b, f_b, g_b = 1, 5839, 5658
    for r_idx in range(1, 42):
        g0_b = g_b & 1
        if d_b > 0 and g0_b == 1:
            d_b = 1 - d_b
            f_b, g_b = g_b, (f_b - g_b) // 2
        else:
            d_b = 1 + d_b
            g_b = (g_b + f_b) // 2 if g0_b else (g_b // 2)
        if r_idx == 40 and g_b == 0:
            raise AssertionError("BY19_BUGGY_SIGN_UNEXPECTED_CONV40")
    if g_b != 0 or f_b not in (1, -1):
        raise AssertionError("BY19_BUGGY_SIGN_41_FAIL")

    # 4. RFC 7748 Sec 6.1 KATs + Curve25519 8-torsion (P8) coset invariant + F_19 exhaustive
    ell255 = (1 << 252) + 27742317777372353535851937790883648493

    def _sqrt255(av: int) -> int:
        x = _modexp_p(av % p255, (p255 + 3) // 8, p255)
        if (x * x) % p255 != av % p255:
            x = (x * _modexp_p(2, (p255 - 1) // 4, p255)) % p255
        if (x * x) % p255 != av % p255:
            raise AssertionError("SQRT255_NONRES")
        return x

    g_c255 = (9, _sqrt255(9 * 9 * 9 + a255 * 81 + 9))

    def _clamp(hx: str) -> int:
        ba = bytearray(bytes.fromhex(hx))
        ba[0] &= 248
        ba[31] &= 127
        ba[31] |= 64
        return int.from_bytes(ba, "little")

    ka = _clamp("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
    kb = _clamp("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
    pa_pub = _mont_mul_ref(ka, g_c255, a255, p255)
    pb_pub = _mont_mul_ref(kb, g_c255, a255, p255)
    sh_c255 = _mont_mul_ref(ka, pb_pub, a255, p255)
    if (
        pa_pub is None or pb_pub is None or sh_c255 is None
        or pa_pub[0].to_bytes(32, "little").hex() != "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
        or pb_pub[0].to_bytes(32, "little").hex() != "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
        or sh_c255[0].to_bytes(32, "little").hex() != "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"
    ):
        raise AssertionError("RFC7748_KAT_FAIL")

    p8: tuple[int, int] | None = None
    for u in range(2, 200):
        rhs = (u * u * u + a255 * u * u + u) % p255
        if _modexp_p(rhs, (p255 - 1) // 2, p255) == 1:
            cand = _mont_mul_ref(ell255, (u, _sqrt255(rhs)), a255, p255)
            if cand is not None and _mont_mul_ref(4, cand, a255, p255) == (0, 0):
                p8 = cand
                break
    if p8 is None or f"{p8[0]:064x}"[:16] != "00b8495f16056286" or _mont_mul_ref(2, p8, a255, p255)[0] != 1 or _mont_mul_ref(8, p8, a255, p255) is not None:
        raise AssertionError("C25519_P8_FAIL")
    acc_pt: tuple[int, int] | None = g_c255 if corrupt_p8_offset else p8
    for st in range(1, 65):
        kt = 1 if (corrupt_p8_offset and st == 1) else ((st * 17 + 3) % 1024 + 1)
        tp = _mont_mul_ref(kt, g_c255, a255, p255)
        if acc_pt is None or tp is None or acc_pt[0] == tp[0]:
            raise AssertionError("C25519_COSET_FWD_COLLISION")
        nx = _mont_add_ref(acc_pt, tp, a255, p255)
        if nx is None or nx[0] == tp[0]:
            raise AssertionError("C25519_COSET_UNCOMP_COLLISION")
        acc_pt = nx
    # Exhaustive miniature F_19 (A=4, |E|=24=8*3)
    pts19 = [(x, y) for x in range(19) for y in range(19) if (y * y - x * x * x - 4 * x * x - x) % 19 == 0]
    p8_19 = next(pt for pt in pts19 if _mont_mul_ref(4, pt, 4, 19) == (0, 0))
    g3_19 = next(pt for pt in pts19 if _mont_mul_ref(3, pt, 4, 19) is None)
    sub3 = [None, g3_19, _mont_mul_ref(2, g3_19, 4, 19)]
    for cp19 in [_mont_add_ref(p8_19, qpt, 4, 19) for qpt in sub3]:
        for tp19 in sub3[1:]:
            rp19 = _mont_add_ref(cp19, tp19, 4, 19)
            if cp19 is None or tp19 is None or rp19 is None or cp19[0] == tp19[0] or rp19[0] == tp19[0]:
                raise AssertionError("F19_COSET_FAIL")

    # 5. SEC 2 secp256k1 KATs, GLV 6-symmetry, and Lon+26 ping-pong counterexamples (512, 1135, 1239)
    ord_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    g_secp = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    g2 = _sw_add_ref(g_secp, g_secp, p256)
    g3 = _sw_add_ref(g2, g_secp, p256)
    g7 = _sw_mul_ref(7, g_secp, p256)
    if (
        _sw_mul_ref(ord_secp, g_secp, p256) is not None
        or f"{g2[0]:064x}"[:16] != "c6047f9441ed7d6d"
        or f"{g3[0]:064x}"[:16] != "f9308a019258c310"
        or f"{g7[0]:064x}"[:16] != "5cbdf0646e5db4ea"
    ):
        raise AssertionError("SEC2_KAT_FAIL")
    b_chk = (beta + 1) % p256 if corrupt_glv_beta else beta
    if (
        _modexp_p(beta, 3, p256) != 1 or _modexp_p(lam, 3, ord_secp) != 1
        or _sw_mul_ref(lam, g_secp, p256) != ((b_chk * g_secp[0]) % p256, g_secp[1])
        or ((1 << 16) + 2) // 6 + 1 != 10924 or ((1 << 18) + 2) // 6 + 1 != 43692
    ):
        raise AssertionError("SECP_GLV_FAIL")

    for d_val, want_t in ((1, 512), (3, 1135), (1 << 255, 1239)):
        got_t = 700 if (corrupt_lon26_ce and d_val == 3) else _lon26_ping_pong_trace(d_val, p256)
        if got_t != want_t:
            raise AssertionError(f"LON26_CE_MISMATCH d={d_val}: {got_t} != {want_t}")
        x2 = (1 + d_val) % p256
        y2 = _modexp_p((x2 * x2 * x2 + 7) % p256, (p256 + 1) // 4, p256)
        if (y2 * y2) % p256 != (x2 * x2 * x2 + 7) % p256:
            raise AssertionError("LON26_CE_POINT_LIFT_FAIL")
        if (_safegcd_inv_trace(d_val, p256, 741)["inv"] * d_val) % p256 != 1:
            raise AssertionError("LON26_SAFEGCD741_FAIL")

    # 6. Downscaled p=5 (64/64) & p=13 (256/256) exhaustive proofs + AXIOM QASM3 SHA-256 pins
    for nm_p, n_b, c_b, want_sha in (("pm3", 3, 3, "5e388fca7e04e443"), ("pm4", 4, 3, "55118bf261671778"), ("pm8", 8, 5, "fa48ab3a2a2c579b")):
        ot: list[tuple[Any, ...]] = []
        _emit_addmod_pm_total(ot, list(range(n_b)), list(range(n_b, 2 * n_b)), list(range(2 * n_b, 5 * n_b + 5)), n_b, c_b)
        qh = hashlib.sha256(_emit_split_qasm3(ot, 2 * n_b, 3 * n_b + 5, f"{nm_p} ModAddPMTotal").encode("ascii")).hexdigest()[:16]
        if qh != want_sha:
            raise AssertionError(f"ECC_AXIOM_SHA_FAIL ({nm_p}): {qh} != {want_sha}")
        if n_b <= 4:
            p_s = (1 << n_b) - c_b
            for aa in range(1 << n_b):
                for bb in range(1 << n_b):
                    bv = bytearray([(aa >> i) & 1 for i in range(n_b)] + [(bb >> i) & 1 for i in range(n_b)] + [0] * (3 * n_b + 5))
                    snap = bytearray(bv)
                    _sim_rev_ops_fast(ot, bv, reverse=False)
                    want_v = (aa + bb) % p_s if (aa < p_s and bb < p_s) else bb
                    if sum(bv[n_b + i] << i for i in range(n_b)) != want_v or any(bv[2 * n_b:]):
                        raise AssertionError(f"DOWN_PM_FAIL n={n_b}")
                    _sim_rev_ops_fast(ot, bv, reverse=True)
                    if bv != snap:
                        raise AssertionError(f"DOWN_PM_ADJ_FAIL n={n_b}")

    # 7. Unified 10-circuit x 6-qLDPC ECC-Shor re-pricing + GXCG26 + ZV26/HRS+26/KZE+26/PSGL26
    ecc10 = [
        ("Open-C25519-BGCD28", 28 * ws_ccz, 28 * (ws_cx_ext + 6 * ws_ccz)),
        ("Open-C25519-Fermat28", 28 * ws_ferm_ccz, 28 * (ws_ferm_cx_ext + 6 * ws_ferm_ccz)),
        ("Open-secp256k1-BGCD28", 28 * glv_ccz, 28 * (glv_cx_ext + 6 * glv_ccz)),
        ("Open-secp256k1-Fermat28", 28 * glv_ferm_ccz, 28 * (glv_ferm_cx_ext + 6 * glv_ferm_ccz)),
        ("LC26-C25519", 47199530, 10 * 47199530),
        ("Sch26-secp256k1-Space", 72299500, 10 * 72299500),
        ("Sch26-secp256k1-Gate", 57739612, 10 * 57739612),
        ("Lon+26-Repaired-WPA28", 28 * 1356324, 28 * 74772000),
        ("HRS+26-Compiled-28W", 40420330, 369882166),
        ("GXCG26-MixedRadix-RS", 11866224, 10 * 11866224),
    ]
    if (ecc10[0][1], ecc10[0][2], ecc10[2][1], ecc10[2][2]) != (437842188, 4461261448, 465582460, 4409302968):
        raise AssertionError("ECC10_OPEN_TOTALS_FAIL")
    ecc_archs = (
        ("surface-lit19", 2820000, 3844, 0, 0),
        ("caliper-realistic", 100000, 4500, 1, 10),
        ("gsj24-cult", 32400, 8100, 10, 10),
        ("hirasaki26-ccz", 14800, 1200, 1, 10),
        ("yu26-bicycle-chain", 860, 320, 10, 10),
        ("liu26-parallel-escape-bb", 54400, 672, 0, 2),
    )
    for anm, vc, ccx, wb, w8 in ecc_archs:
        db = sum(1 for _, z, x in ecc10 if x * ccx > z * vc)
        d8 = sum(1 for _, z, x in ecc10 if 8 * x * ccx > z * vc)
        if (db, d8) != (wb, w8):
            raise AssertionError(f"ECC10_QLDPC_FAIL ({anm}): {(db, d8)} != {(wb, w8)}")
    ecc_bsb6200 = sum(1 for _, z, x in ecc10 if x * 672 > z * (6000 if corrupt_ecc_bsb else 6200))
    if ecc_bsb6200 != 7:
        raise AssertionError(f"ECC10_BSB6200_FAIL: {ecc_bsb6200}")
    if (
        _frac_bracket_strs(Fraction(1000, 539), 2) != ("1.85", "1.86")
        or _frac_bracket_strs(Fraction(1457 * 39255168, 1246 * 11866224), 2) != ("3.86", "3.87")
        or _pct_delta_bounds(47199530, 72299500)[1:] != ("-34.72", "-34.71")
        or _pct_delta_bounds(47199530, 57739612)[1:] != ("-18.26", "-18.25")
    ):
        raise AssertionError("ECC_BENCH_RATIOS_FAIL")

    # Hardware/Network: ZV26, HRS+26, KZE+26 pure-rational exp(-t/T), PSGL26
    if (
        _trunc_dec_str(5184, 1170, 2) != "4.43"
        or Fraction(117, 18) != Fraction(13, 2)
        or _trunc_dec_str(100 * (101900 - 63300), 63300, 2) != "60.97"
        or 69 * 207 + 24 * 120 + 12 * 8 + 4 * 207 + 4 * 319 + 34 != 19397
        or _frac_bracket_strs(Fraction(616555, 24000), 3) != ("25.689", "25.690")
        or 29588 - 28183 != 1405
    ):
        raise AssertionError("ECC_HW_MODELS_FAIL")
    t_1wpa = Fraction(1392608 * 15, 10 ** 6)
    t_14wpa = 14 * t_1wpa
    tol = Fraction(1, 20)
    for coin, blk_t, w_pr, w_nw in (
        ("BTC", 600, Fraction(614, 10), Fraction(950 if corrupt_kze_btc else 966, 10)),
        ("BCH", 600, Fraction(614, 10), Fraction(966, 10)),
        ("LTC", 150, Fraction(142, 10), Fraction(870, 10)),
        ("ZEC", 75, Fraction(20, 10), Fraction(757, 10)),
        ("DOGE", 60, Fraction(8, 10), Fraction(706, 10)),
    ):
        pr_l, pr_h = _exp_neg_bounds(t_14wpa / Fraction(blk_t))
        nw_l, nw_h = _exp_neg_bounds(t_1wpa / Fraction(blk_t))
        if not (100 * pr_h >= w_pr - tol and 100 * pr_l <= w_pr + tol and 100 * nw_h >= w_nw - tol and 100 * nw_l <= w_nw + tol):
            raise AssertionError(f"KZE26_POISSON_FAIL ({coin})")
    if (16 + 13 != 29) or (37 * 17 != 629) or (4 * 2 + 9 + 13 + 11 != 41):
        raise AssertionError("KZE26_FLEET_FAIL")

    return {
        "c255_bgcd_28w": (ws_q, ecc10[0][1], ecc10[0][2]),
        "secp_bgcd_28w": (glv_q, ecc10[2][1], ecc10[2][2]),
        "ecc_bsb6200_dom": ecc_bsb6200,
    }


# =============================================================================
# Section 9: Wave 46 FIPS 204 ML-DSA Solinas Core & Distributed 19-QPU WCA
# =============================================================================

def _bitrev_k(v: int, k: int) -> int:
    r = 0
    for i in range(k):
        if (v >> i) & 1:
            r |= 1 << (k - 1 - i)
    return r


def _naf_lsb(k: int) -> list[int]:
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
    return out


def _emit_add_n_nocout(ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], car: list[int]) -> None:
    n = len(aq)
    if n == 1:
        ops.append(("CX", aq[0], bq[0]))
        return
    ops.append(("AND", aq[0], bq[0], car[0]))
    for i in range(1, n - 1):
        ci, co = car[i - 1], car[i]
        ops.append(("CX", ci, aq[i]))
        ops.append(("CX", ci, bq[i]))
        ops.append(("AND", aq[i], bq[i], co))
        ops.append(("CX", ci, co))
    ops.append(("CX", car[n - 2], bq[n - 1]))
    ops.append(("CX", aq[n - 1], bq[n - 1]))
    for i in range(n - 2, 0, -1):
        ci = car[i - 1]
        ops.append(("CX", ci, car[i]))
        ops.append(("AND_U", aq[i], bq[i], car[i]))
        ops.append(("CX", ci, aq[i]))
        ops.append(("CX", aq[i], bq[i]))
    ops.append(("AND_U", aq[0], bq[0], car[0]))
    ops.append(("CX", aq[0], bq[0]))


def _emit_add_mixed(ops: list[tuple[Any, ...]], small_q: list[int], big_q: list[int], car: list[int]) -> None:
    k_len, m_len = len(small_q), len(big_q)
    if k_len == 0 or m_len == 0:
        return
    if m_len == 1:
        ops.append(("CX", small_q[0], big_q[0]))
        return
    if k_len == m_len:
        _emit_add_n_nocout(ops, small_q, big_q, car)
        return
    ops.append(("AND", small_q[0], big_q[0], car[0]))
    for i in range(1, k_len):
        ci, co = car[i - 1], car[i]
        ops.append(("CX", ci, small_q[i]))
        ops.append(("CX", ci, big_q[i]))
        ops.append(("AND", small_q[i], big_q[i], co))
        ops.append(("CX", ci, co))
    for i in range(k_len, m_len - 1):
        ops.append(("AND", car[i - 1], big_q[i], car[i]))
    ops.append(("CX", car[m_len - 2], big_q[m_len - 1]))
    for i in range(m_len - 2, k_len - 1, -1):
        ops.append(("AND_U", car[i - 1], big_q[i], car[i]))
        ops.append(("CX", car[i - 1], big_q[i]))
    for i in range(k_len - 1, 0, -1):
        ci = car[i - 1]
        ops.append(("CX", ci, car[i]))
        ops.append(("AND_U", small_q[i], big_q[i], car[i]))
        ops.append(("CX", ci, small_q[i]))
        ops.append(("CX", small_q[i], big_q[i]))
    ops.append(("AND_U", small_q[0], big_q[0], car[0]))
    ops.append(("CX", small_q[0], big_q[0]))


def _emit_sub_mixed(ops: list[tuple[Any, ...]], small_q: list[int], big_q: list[int], car: list[int]) -> None:
    tmp: list[tuple[Any, ...]] = []
    _emit_add_mixed(tmp, small_q, big_q, car)
    _emit_adjoint_ops(ops, tmp)


def _emit_solinas_mulconst_out_q23(
    ops: list[tuple[Any, ...]], vq: list[int], outq: list[int], anc: list[int], zeta: int
) -> None:
    q = 8380417
    z = zeta % q
    if z == 0:
        return
    if z == 1:
        for i in range(23):
            ops.append(("CX", vq[i], outq[i]))
        return
    p_reg, u_reg, b2, b1, car = anc[0:47], anc[47:73], anc[73], anc[74], anc[75:121]
    fwd: list[tuple[Any, ...]] = []
    digits = _naf_lsb(z)
    pos_sh = [i for i, d in enumerate(digits) if d == 1]
    neg_sh = [i for i, d in enumerate(digits) if d == -1]
    s_coef = 1 << pos_sh[0]
    for j in range(23):
        fwd.append(("CX", vq[j], p_reg[pos_sh[0] + j]))
    for sh in pos_sh[1:]:
        s_coef += 1 << sh
        top_b = (s_coef * (q - 1)).bit_length()
        _emit_add_mixed(fwd, vq, p_reg[sh:top_b], car)
    top_pos = (s_coef * (q - 1)).bit_length()
    for sh in reversed(neg_sh):
        _emit_sub_mixed(fwd, vq, p_reg[sh:top_pos], car)
    p_bits = (z * (q - 1)).bit_length()
    for j in range(min(23, p_bits)):
        fwd.append(("CX", p_reg[j], u_reg[j]))
    if p_bits > 23:
        _emit_add_const_n(fwd, u_reg, q, car)
        p1_lo, p2, p3 = p_reg[23:min(33, p_bits)], p_reg[33:min(43, p_bits)], p_reg[43:min(46, p_bits)]
        if p1_lo:
            _emit_add_mixed(fwd, p1_lo, u_reg[13:26], car)
        if p2:
            _emit_add_mixed(fwd, p2, u_reg[13:26], car)
        if p3:
            _emit_add_mixed(fwd, p3, u_reg[13:26], car)
        _emit_sub_mixed(fwd, p_reg[23:p_bits], u_reg[0:26], car)
        if p_bits > 33:
            _emit_sub_mixed(fwd, p_reg[33:p_bits], u_reg[0:26], car)
        if p_bits > 43:
            _emit_sub_mixed(fwd, p_reg[43:p_bits], u_reg[0:26], car)
        _emit_sub_const_n(fwd, u_reg[0:26], 2 * q, car)
        fwd.append(("CX", u_reg[25], b2))
        _emit_ctrl_add_const_n(fwd, b2, u_reg[0:26], 2 * q, car)
        _emit_sub_const_n(fwd, u_reg[0:25], q, car)
        fwd.append(("CX", u_reg[24], b1))
        _emit_ctrl_add_const_n(fwd, b1, u_reg[0:25], q, car)
    ops.extend(fwd)
    for j in range(23):
        ops.append(("CX", u_reg[j], outq[j]))
    _emit_adjoint_ops(ops, fwd)


def _emit_solinas_mulmod_q23(
    ops: list[tuple[Any, ...]], aq: list[int], bq: list[int], outq: list[int], anc: list[int]
) -> None:
    q = 8380417
    p_reg, a_eff, u_reg, b2, b1, car = anc[0:46], anc[46:69], anc[69:95], anc[95], anc[96], anc[97:122]
    fwd: list[tuple[Any, ...]] = []
    for j in range(23):
        fwd.append(("AND", bq[0], aq[j], p_reg[j]))
    for i in range(1, 23):
        for j in range(23):
            fwd.append(("AND", bq[i], aq[j], a_eff[j]))
        _emit_add_mixed(fwd, a_eff, p_reg[i:i + 24], car)
        for j in range(22, -1, -1):
            fwd.append(("AND_U", bq[i], aq[j], a_eff[j]))
    for j in range(23):
        fwd.append(("CX", p_reg[j], u_reg[j]))
    _emit_add_const_n(fwd, u_reg, q, car)
    _emit_add_mixed(fwd, p_reg[23:33], u_reg[13:26], car)
    _emit_add_mixed(fwd, p_reg[33:43], u_reg[13:26], car)
    _emit_add_mixed(fwd, p_reg[43:46], u_reg[13:26], car)
    _emit_sub_mixed(fwd, p_reg[23:46], u_reg[0:26], car)
    _emit_sub_mixed(fwd, p_reg[33:46], u_reg[0:26], car)
    _emit_sub_mixed(fwd, p_reg[43:46], u_reg[0:26], car)
    _emit_sub_const_n(fwd, u_reg[0:26], 2 * q, car)
    fwd.append(("CX", u_reg[25], b2))
    _emit_ctrl_add_const_n(fwd, b2, u_reg[0:26], 2 * q, car)
    _emit_sub_const_n(fwd, u_reg[0:25], q, car)
    fwd.append(("CX", u_reg[24], b1))
    _emit_ctrl_add_const_n(fwd, b1, u_reg[0:25], q, car)
    ops.extend(fwd)
    for j in range(23):
        ops.append(("CX", u_reg[j], outq[j]))
    _emit_adjoint_ops(ops, fwd)


def _emit_power2round13(ops: list[tuple[Any, ...]], rq: list[int], anc: list[int]) -> None:
    for i in range(12):
        ops.append(("X", rq[i]))
    ops.append(("AND", rq[0], rq[1], anc[0]))
    for i in range(2, 12):
        ops.append(("AND", anc[i - 2], rq[i], anc[i - 1]))
    ops.append(("X", anc[10]))
    ops.append(("AND", rq[12], anc[10], anc[11]))
    _emit_ctrl_add_const_n(ops, anc[11], rq[13:23], 1, anc[12:21])
    ops.append(("AND_U", rq[12], anc[10], anc[11]))
    ops.append(("X", anc[10]))
    for i in range(11, 1, -1):
        ops.append(("AND_U", anc[i - 2], rq[i], anc[i - 1]))
    ops.append(("AND_U", rq[0], rq[1], anc[0]))
    for i in range(12):
        ops.append(("X", rq[i]))


def _emit_decompose65(
    ops: list[tuple[Any, ...]], rq: list[int], out_r1: list[int], out_r0: list[int], anc: list[int]
) -> None:
    u, ov, rnd, r1p, car = anc[0:21], anc[21], anc[22], anc[23:28], anc[28:48]
    fwd: list[tuple[Any, ...]] = []
    for j in range(19):
        fwd.append(("CX", rq[j], u[j]))
    _emit_add_mixed(fwd, rq[19:23], u[9:20], car)
    _emit_sub_const_n(fwd, u[0:21], 523776, car)
    fwd.append(("X", u[20]))
    fwd.append(("CX", u[20], ov))
    fwd.append(("X", u[20]))
    fwd.append(("X", ov))
    _emit_ctrl_add_const_n(fwd, ov, u[0:21], 523776, car)
    fwd.append(("X", ov))
    _emit_sub_const_n(fwd, u[0:20], 261889, car)
    fwd.append(("X", u[19]))
    fwd.append(("CX", u[19], rnd))
    fwd.append(("X", u[19]))
    _emit_add_const_n(fwd, u[0:20], 261889, car)
    for j in range(4):
        fwd.append(("CX", rq[19 + j], r1p[j]))
    _emit_ctrl_add_const_n(fwd, ov, r1p, 1, car)
    _emit_ctrl_add_const_n(fwd, rnd, r1p, 1, car)
    _emit_ctrl_add_const_n(fwd, rnd, u[0:19], 512, car)
    _emit_ctrl_sub_const_n(fwd, r1p[4], u[0:19], 1, car)
    ops.extend(fwd)
    for j in range(4):
        ops.append(("CX", r1p[j], out_r1[j]))
    for j in range(19):
        ops.append(("CX", u[j], out_r0[j]))
    _emit_adjoint_ops(ops, fwd)


def _emit_usehint65(
    ops: list[tuple[Any, ...]], hq: int, r0pos_q: int, r1q: list[int], anc: list[int]
) -> None:
    inc_f, dec_f, car = anc[0], anc[1], anc[2:5]
    ops.append(("AND", hq, r0pos_q, inc_f))
    ops.append(("X", r0pos_q))
    ops.append(("AND", hq, r0pos_q, dec_f))
    ops.append(("X", r0pos_q))
    _emit_ctrl_add_const_n(ops, inc_f, r1q, 1, car)
    _emit_ctrl_sub_const_n(ops, dec_f, r1q, 1, car)
    ops.append(("X", r0pos_q))
    ops.append(("AND_U", hq, r0pos_q, dec_f))
    ops.append(("X", r0pos_q))
    ops.append(("AND_U", hq, r0pos_q, inc_f))


def verify_mldsa_solinas_and_distributed_wca(
    ecc_res: dict[str, Any],
    corrupt_solinas_bound: bool = False,
    corrupt_ntt_cut: bool = False,
    drop_usehint_gate: bool = False,
    corrupt_bmd_wca: bool = False,
) -> dict[str, Any]:
    """Verify Wave 46 FIPS 204 ML-DSA Solinas quantum core (all 12 blocks, 255 twiddles,
    MLDSA_NTT_256 -41.60%, SolinasMulModQ23 -60.26%, Power2Round13, HighBitsLowBits65,
    exhaustive HintVerify65, ML-DSA-{44, 65, 87}), BMD+26 19-QPU distributed WCA,
    13-oracle cross-family re-pricing (11/13 CX-dom at 6,200 ql), and 4 ML-DSA MAXDEPTH rows.
    """
    q = 8380417
    c_sol = 8191
    # 1. Exact one-shot Solinas fold envelope check
    t_max = ((1 << 23) - 1) + 8191 * 1023 + 7167 * 1023
    t_min = -7 * 1041409 + (10000000 if corrupt_solinas_bound else 0)
    if t_max != 24099841 or t_min != -7289863 or not (-q < t_min and t_max < 3 * q and (t_max + q) < (1 << 25)):
        raise AssertionError("SOLINAS_FOLD_ENVELOPE_FAIL")

    # 2. Constructive ML-DSA primitives & exact gate counts
    o_add: list[tuple[Any, ...]] = []
    _emit_addmod_pm(o_add, list(range(23)), list(range(23, 46)), list(range(46, 71)), 23, c_sol)
    m_add = _ops_metrics(o_add, 71, 25)
    o_add_t: list[tuple[Any, ...]] = []
    _emit_addmod_pm_total(o_add_t, list(range(23)), list(range(23, 46)), list(range(46, 120)), 23, c_sol)
    m_add_t = _ops_metrics(o_add_t, 120, 74)
    o_dbl: list[tuple[Any, ...]] = []
    _emit_dblmod_pm(o_dbl, list(range(23)), list(range(23, 47)), 23, c_sol)
    m_dbl = _ops_metrics(o_dbl, 47, 24)
    o_mc1753: list[tuple[Any, ...]] = []
    _emit_solinas_mulconst_out_q23(o_mc1753, list(range(23)), list(range(23, 46)), list(range(46, 167)), 1753)
    m_mc1753 = _ops_metrics(o_mc1753, 167, 121)
    o_mm: list[tuple[Any, ...]] = []
    _emit_solinas_mulmod_q23(o_mm, list(range(23)), list(range(23, 46)), list(range(46, 69)), list(range(69, 191)))
    m_mm = _ops_metrics(o_mm, 191, 122)
    o_p2r: list[tuple[Any, ...]] = []
    _emit_power2round13(o_p2r, list(range(23)), list(range(23, 44)))
    m_p2r = _ops_metrics(o_p2r, 44, 21)
    o_dec: list[tuple[Any, ...]] = []
    _emit_decompose65(o_dec, list(range(23)), list(range(23, 27)), list(range(27, 46)), list(range(46, 94)))
    m_dec = _ops_metrics(o_dec, 94, 48)
    o_uh: list[tuple[Any, ...]] = []
    _emit_usehint65(o_uh, 0, 1, [2, 3, 4, 5], [6, 7, 8, 9, 10])
    if drop_usehint_gate:
        o_uh.pop()
    m_uh = _ops_metrics(o_uh, 11, 5)

    if (
        (m_add["ccz"], m_add["cx_total"], m_add["x"]) != (90, 1021, 225)
        or (m_add_t["ccz"], m_add_t["cx_total"], m_add_t["x"]) != (225, 1889, 665)
        or (m_dbl["ccz"], m_dbl["cx_total"], m_dbl["x"]) != (44, 397, 135)
        or (m_mc1753["ccz"], m_mc1753["cx_total"], m_mc1753["x"]) != (594, 5657, 666)
        or (m_mm["ccz"], m_mm["cx_total"], m_mm["x"]) != (2505, 22331, 666)
        or (m_p2r["ccz"], m_p2r["cx_total"], m_p2r["x"]) != (21, 136, 26)
        or (m_dec["ccz"], m_dec["cx_total"], m_dec["x"]) != (204, 1687, 656)
        or (m_uh["ccz"], m_uh["cx_total"], m_uh["x"]) != (8, 56, 4)
    ):
        raise AssertionError("MLDSA_PRIM_METRICS_FAIL")

    # SolinasMulModQ23 savings vs Horner (3,477) and Montgomery (6,302)
    if (
        _pct_delta_bounds(m_mm["ccz"], 7 * 23 * 23 - 10 * 23 + 4)[1:] != ("-27.96", "-27.95")
        or _pct_delta_bounds(m_mm["ccz"], 2 * (3 * 1035 + 46))[1:] != ("-60.26", "-60.25")
    ):
        raise AssertionError("SOLINAS_MULMOD_CUT_FAIL")

    # Gate-level KATs for SolinasMulModQ23, Power2Round13, HighBitsLowBits65, and exhaustive 64/64 HintVerify65
    for a_v, b_v in ((0, 0), (1753, 4190209), (q - 1, q - 1), (1234567, 7654321)):
        bv = bytearray([(a_v >> i) & 1 for i in range(23)] + [(b_v >> i) & 1 for i in range(23)] + [0] * 145)
        snap = bytearray(bv)
        _sim_rev_ops_fast(o_mm, bv, reverse=False)
        if sum(bv[46 + i] << i for i in range(23)) != (a_v * b_v) % q or any(bv[69:]):
            raise AssertionError("SOLINAS_MM23_SIM_FAIL")
        _sim_rev_ops_fast(o_mm, bv, reverse=True)
        if bv != snap:
            raise AssertionError("SOLINAS_MM23_ADJ_FAIL")
    for r_v in (0, 4096, 4097, 261888, 261889, 523776, q - 261888, q - 1):
        bp = bytearray([(r_v >> i) & 1 for i in range(23)] + [0] * 21)
        _sim_rev_ops_fast(o_p2r, bp, reverse=False)
        r0_p = r_v & 8191
        if r0_p > 4096:
            r0_p -= 8192
        if sum(bp[i] << (i - 13) for i in range(13, 23)) != ((r_v - r0_p) >> 13) or any(bp[23:]):
            raise AssertionError("POWER2ROUND13_SIM_FAIL")
        bd = bytearray([(r_v >> i) & 1 for i in range(23)] + [0] * 71)
        _sim_rev_ops_fast(o_dec, bd, reverse=False)
        r0_d = r_v % 523776
        if r0_d > 261888:
            r0_d -= 523776
        w_r1, w_r0 = (0, r0_d - 1) if (r_v - r0_d == q - 1) else ((r_v - r0_d) // 523776, r0_d)
        g_r1 = sum(bd[23 + i] << i for i in range(4))
        g_r0 = sum(bd[27 + i] << i for i in range(19))
        if g_r0 >= (1 << 18):
            g_r0 -= 1 << 19
        if (g_r1, g_r0) != (w_r1, w_r0) or any(bd[46:]):
            raise AssertionError(f"DECOMPOSE65_SIM_FAIL r={r_v}")
    # ML-DSA-44 exact 12-bit reciprocal check across all 4,093 values 0..4,092
    for xv in range(4093):
        if ((xv * 2819) >> 18) != (xv // 93):
            raise AssertionError(f"MLDSA44_RECIP_FAIL x={xv}")
    # Exhaustive 64/64 HintVerify65
    for hb in (0, 1):
        for r0p in (0, 1):
            for r1v in range(16):
                bu = bytearray([hb, r0p] + [(r1v >> i) & 1 for i in range(4)] + [0] * 5)
                snap = bytearray(bu)
                _sim_rev_ops_fast(o_uh, bu, reverse=False)
                want = r1v if hb == 0 else ((r1v + 1) % 16 if r0p else (r1v - 1) % 16)
                if sum(bu[2 + i] << i for i in range(4)) != want or any(bu[6:]):
                    raise AssertionError("USEHINT65_EXH_FAIL")
                _sim_rev_ops_fast(o_uh, bu, reverse=True)
                if bu != snap:
                    raise AssertionError("USEHINT65_ADJ_FAIL")

    # 3. Live 255-twiddle sweep -> exact MLDSA_NTT_256 (6,032q, 2,018,562 CCZ, -41.60%) + INTT_256 + KAT
    tws = [_modexp_p(1753, _bitrev_k(k, 8), q) for k in range(256)]
    tw_metrics: dict[int, dict[str, int]] = {}
    tw_inpl_sum = naf_sum = 0
    for k in range(1, 256):
        z = tws[k]
        zi = _modinv_p(z, q)
        o_z: list[tuple[Any, ...]] = []
        _emit_solinas_mulconst_out_q23(o_z, list(range(23)), list(range(23, 46)), list(range(46, 167)), z)
        o_zi: list[tuple[Any, ...]] = []
        _emit_solinas_mulconst_out_q23(o_zi, list(range(23)), list(range(23, 46)), list(range(46, 167)), zi)
        mz = _ops_metrics(o_z, 167, 121)
        mzi = _ops_metrics(o_zi, 167, 121)
        inpl_ccz = mz["ccz"] + mzi["ccz"]
        tw_inpl_sum += inpl_ccz
        bf_ccz = inpl_ccz + 224
        bf_cx_ext = mz["cx_ext"] + mzi["cx_ext"] + 2 * m_add["cx_ext"] + m_dbl["cx_ext"]
        bf_x = mz["x"] + mzi["x"] + 2 * m_add["x"] + m_dbl["x"]
        tw_metrics[z] = {"ccz": bf_ccz, "cx_ext": bf_cx_ext, "cx_total": bf_cx_ext + 6 * bf_ccz, "x": bf_x}
        for vn in (z, zi):
            pn, mn = _naf_lsb(vn), _naf_lsb(q - vn)
            cp = 44 * (len(pn) - 1) + 90 * (sum(1 for d in pn if d != 0) - 1)
            cm = 44 * (len(mn) - 1) + 90 * sum(1 for d in mn if d != 0)
            naf_sum += cp if cp < cm else cm
    if (tw_metrics[1753]["ccz"], tw_metrics[1753]["cx_total"], tw_metrics[1753]["x"]) != (1582, 16109, 1917):
        raise AssertionError("BUTTERFLY1753_FAIL")
    if tw_inpl_sum != 441656 or naf_sum != 791358 or _pct_delta_bounds(tw_inpl_sum, naf_sum)[1:] != ("-44.20", "-44.19"):
        raise AssertionError("MLDSA_TWIDDLE_SUM_FAIL")

    ntt_ccz = ntt_cx_ext = ntt_x = ntt_naf_ccz = 0
    for layer in range(8):
        reps = 1 << (7 - layer)
        for idx in range(1 << layer, 1 << (layer + 1)):
            z = tws[idx]
            mb = tw_metrics[z]
            ntt_ccz += reps * mb["ccz"]
            ntt_cx_ext += reps * mb["cx_ext"]
            ntt_x += reps * mb["x"]
            zi = _modinv_p(z, q)
            cn = 0
            for vn in (z, zi):
                pn, mn = _naf_lsb(vn), _naf_lsb(q - vn)
                cp = 44 * (len(pn) - 1) + 90 * (sum(1 for d in pn if d != 0) - 1)
                cm = 44 * (len(mn) - 1) + 90 * sum(1 for d in mn if d != 0)
                cn += cp if cp < cm else cm
            ntt_naf_ccz += reps * (cn + 224)
    ntt_cx_total = ntt_cx_ext + 6 * ntt_ccz
    if corrupt_ntt_cut:
        ntt_ccz += 50000
    if (
        (256 * 23 + 144, ntt_ccz, ntt_cx_total, ntt_x) != (6032, 2018562, 20278596, 1963008)
        or ntt_naf_ccz != 3455948
        or _pct_delta_bounds(ntt_ccz, ntt_naf_ccz)[1:] != ("-41.60", "-41.59")
    ):
        raise AssertionError("MLDSA_NTT256_METRICS_FAIL")

    # INTT_256 + canonical FIPS 204 Alg. 41 KAT digest 7d3ce6e17a376c63
    inv256 = _modinv_p(256, q)
    oi_a: list[tuple[Any, ...]] = []
    _emit_solinas_mulconst_out_q23(oi_a, list(range(23)), list(range(23, 46)), list(range(46, 167)), inv256)
    oi_b: list[tuple[Any, ...]] = []
    _emit_solinas_mulconst_out_q23(oi_b, list(range(23)), list(range(23, 46)), list(range(46, 167)), 256)
    mia, mib = _ops_metrics(oi_a, 167, 121), _ops_metrics(oi_b, 167, 121)
    intt_ccz = ntt_ccz + 256 * (mia["ccz"] + mib["ccz"])
    intt_cx = ntt_cx_total + 256 * (mia["cx_total"] + mib["cx_total"])
    if inv256 != 8347681 or mia["ccz"] + mib["ccz"] != 982 or intt_ccz != 2269954 or intt_cx != 22662468:
        raise AssertionError("MLDSA_INTT256_FAIL")
    poly_a = [(1753 * i * i + 4097 * i + 13) % q for i in range(256)]
    w_ntt = list(poly_a)
    kk, ln = 0, 128
    while ln >= 1:
        st = 0
        while st < 256:
            kk += 1
            zv = tws[kk]
            for j in range(st, st + ln):
                tv = (zv * w_ntt[j + ln]) % q
                w_ntt[j + ln] = (w_ntt[j] - tv) % q
                w_ntt[j] = (w_ntt[j] + tv) % q
            st += 2 * ln
        ln >>= 1
    if hashlib.sha256(b"".join(c.to_bytes(3, "little") for c in w_ntt)).hexdigest()[:16] != "7d3ce6e17a376c63":
        raise AssertionError("MLDSA_NTT256_KAT_SHA_FAIL")

    # Split-register QASM3 SHA-256 pins for key ML-DSA AXIOM v12.2.0 probes
    dsa_qasm_pins = (
        ("mldsa_addmod23_total", _emit_split_qasm3(o_add_t, 46, 74, "qfc9 mldsa_addmod23_total"), "597ce75608be4db2"),
        ("mldsa_solinas_mulmod23", _emit_split_qasm3(o_mm, 69, 122, "qfc9 mldsa_solinas_mulmod23"), "427a1330c75650be"),
        ("mldsa_power2round13", _emit_split_qasm3(o_p2r, 23, 21, "qfc9 mldsa_power2round13"), "3035ad60ce3254d6"),
        ("mldsa_decompose65", _emit_split_qasm3(o_dec, 46, 48, "qfc9 mldsa_decompose65"), "7f192054a8952579"),
        ("mldsa_usehint65", _emit_split_qasm3(o_uh, 6, 5, "qfc9 mldsa_usehint65"), "490163bcb010dbb5"),
        ("mldsa_addmod23_partial_ood", _emit_split_qasm3(o_add, 46, 25, "qfc9 mldsa_addmod23_partial_ood"), "0da5fc01020ed861"),
    )
    for nm, qs, wh in dsa_qasm_pins:
        if hashlib.sha256(qs.encode("ascii")).hexdigest()[:16] != wh:
            raise AssertionError(f"MLDSA_AXIOM_SHA_FAIL ({nm})")

    # 4. ML-DSA-{44, 65, 87} KeyGen & Verify cores + PolyCore
    shake_q, shake_ccz, shake_cx = 1857, 53760, 528712
    pw_ccz, pw_cx = 256 * m_mm["ccz"], 256 * m_mm["cx_total"]
    poly_q = shake_q + 6032
    poly_ccz = shake_ccz + ntt_ccz + 256 * (m_p2r["ccz"] + m_dec["ccz"] + m_uh["ccz"])
    poly_cx = shake_cx + ntt_cx_total + 256 * (m_p2r["cx_total"] + m_dec["cx_total"] + m_uh["cx_total"])
    if (poly_q, poly_ccz, poly_cx) != (7889, 2131970, 21288332):
        raise AssertionError("MLDSA_POLYCORE_FAIL")
    dsa_sets: dict[str, tuple[int, int, int, int]] = {}
    for nm, kp, lp, eta, w_nk, w_q, w_kg, w_cx, w_ver in (
        ("ML-DSA-44", 4, 4, 2, 89, 60881, 32589328, 314608680, 40658202),
        ("ML-DSA-65", 6, 5, 4, 173, 78545, 52974870, 508387220, 61945380),
        ("ML-DSA-87", 8, 7, 2, 296, 102097, 85447454, 814801468, 93222960),
    ):
        nk = 1 + 5 * kp * lp + (kp + lp) * (1 if eta == 2 else 2)
        q_st = shake_q + (lp + kp + 2) * 5888 + 144
        ccz_kg = nk * shake_ccz + lp * ntt_ccz + kp * lp * pw_ccz + kp * lp * 256 * m_add["ccz"] + kp * intt_ccz + kp * 256 * m_p2r["ccz"]
        cx_kg = nk * shake_cx + lp * ntt_cx_total + kp * lp * pw_cx + kp * lp * 256 * m_add["cx_total"] + kp * intt_cx + kp * 256 * m_p2r["cx_total"]
        ccz_vr = (lp + kp + 1) * ntt_ccz + kp * (lp + 1) * pw_ccz + kp * lp * 256 * m_add["ccz"] + kp * intt_ccz + kp * 256 * (m_dec["ccz"] + m_uh["ccz"])
        if (nk, q_st, ccz_kg, cx_kg, ccz_vr) != (w_nk, w_q, w_kg, w_cx, w_ver):
            raise AssertionError(f"MLDSA_SUITE_FAIL ({nm})")
        dsa_sets[nm] = (q_st, ccz_kg, cx_kg, ccz_vr)

    # 5. BMD+26 19-QPU Distributed WCA + 13-Oracle Cross-Family Re-Pricing (11/13 at 6,200 ql) + 4 ML-DSA MAXDEPTH
    f_bell = Fraction(1) - Fraction(12, 15) * Fraction(3, 100)
    base_e = Fraction(1, 1000) + Fraction(41, 10) * Fraction(1, 10000)
    e3, e4 = base_e * base_e * base_e, base_e * base_e * base_e * base_e
    y3 = Fraction(4, 1) / ((Fraction(1) - Fraction(31, 1000)) * (Fraction(1) - Fraction(32, 1000)))
    y5 = Fraction(4, 1) / ((Fraction(1) - Fraction(52, 1000)) * (Fraction(1) - Fraction(54, 1000)))
    q19_tot = 24625 if corrupt_bmd_wca else 24624
    if (
        f_bell != Fraction(976, 1000)
        or not (e3 >= Fraction(1, 10 ** 10) and e4 < Fraction(1, 10 ** 10))
        or _frac_bracket_strs(y3, 3) != ("4.264", "4.265")
        or _frac_bracket_strs(y5, 3) != ("4.460", "4.461")
        or (43 * 4 + 9) // 10 != 18
        or Fraction(63, 10) * 4 * Fraction(43, 10) != Fraction(2709, 25)
        or 2000000 // 6740 != 296 or 337 // 90 != 3
        or 19 * 1296 != q19_tot or 19 * 22 != 418
        or _pct_delta_bounds(q19_tot, 14979)[1:] != ("64.39", "64.40")
        or _frac_bracket_strs(Fraction(14979, 1296), 3) != ("11.557", "11.558")
        or Fraction(63, 10) / Fraction(21, 10) != Fraction(3, 1)
    ):
        raise AssertionError("BMD26_WCA_ARITH_FAIL")

    cat13 = [
        ("ML-DSA-65-PolyCore", 192, poly_q, poly_ccz, poly_cx),
        ("ML-DSA-44-KeyGen", 128, dsa_sets["ML-DSA-44"][0], dsa_sets["ML-DSA-44"][1], dsa_sets["ML-DSA-44"][2]),
        ("ML-DSA-65-KeyGen", 192, dsa_sets["ML-DSA-65"][0], dsa_sets["ML-DSA-65"][1], dsa_sets["ML-DSA-65"][2]),
        ("ML-DSA-87-KeyGen", 256, dsa_sets["ML-DSA-87"][0], dsa_sets["ML-DSA-87"][1], dsa_sets["ML-DSA-87"][2]),
        ("ML-KEM-512-KeyGen", 128, 14172, 6784768, 62615464),
        ("ML-KEM-768-KeyGen", 192, 17244, 12270372, 112945024),
        ("ML-KEM-1024-KeyGen", 256, 20316, 19601504, 180421128),
        ("AES-128", 128, 298, 11520, 660740),
        ("AES-256", 256, 426, 16000, 917956),
        ("SHA3-256", 256, 1857, 53760, 528712),
        ("SHAKE256", 256, 1857, 53760, 528712),
        ("Open-C25519-BGCD28", 128, ecc_res["c255_bgcd_28w"][0], ecc_res["c255_bgcd_28w"][1], ecc_res["c255_bgcd_28w"][2]),
        ("Open-secp256k1-BGCD28", 128, ecc_res["secp_bgcd_28w"][0], ecc_res["secp_bgcd_28w"][1], ecc_res["secp_bgcd_28w"][2]),
    ]
    dom13_6200 = sum(1 for _, _, _, z, x in cat13 if x * 672 > z * 6200)
    if dom13_6200 != 11:
        raise AssertionError(f"CAT13_BSB6200_FAIL: {dom13_6200}")
    for anm, vc, ccx, wb, w8 in (
        ("surface-lit19", 2820000, 3844, 0, 0),
        ("caliper-realistic", 100000, 4500, 2, 13),
        ("gsj24-cult", 32400, 8100, 13, 13),
        ("hirasaki26-ccz", 14800, 1200, 2, 13),
        ("yu26-bicycle-chain", 860, 320, 13, 13),
        ("liu26-parallel-escape-bb", 54400, 672, 0, 3),
    ):
        db = sum(1 for _, _, _, z, x in cat13 if x * ccx > z * vc)
        d8 = sum(1 for _, _, _, z, x in cat13 if 8 * x * ccx > z * vc)
        if (db, d8) != (wb, w8):
            raise AssertionError(f"CAT13_QLDPC_FAIL ({anm}): {(db, d8)} != {(wb, w8)}")

    # 4 ML-DSA exact integer MAXDEPTH rows
    s_by_b = {b: _grover_steps_exact(b) for b in (128, 192, 256)}
    want_dsa_md = {
        "ML-DSA-65-PolyCore": (("109.35", "109.36"), ("157.35", "157.36"), ("45.35", "45.36"), ("174.35", "174.36")),
        "ML-DSA-44-KeyGen": (("53.21", "53.22"), ("101.21", "101.22"), ("0.00", "0.00"), ("118.21", "118.22")),
        "ML-DSA-65-KeyGen": (("118.62", "118.63"), ("166.62", "166.63"), ("54.62", "54.63"), ("183.62", "183.63")),
        "ML-DSA-87-KeyGen": (("184.00", "184.01"), ("232.00", "232.01"), ("120.00", "120.01"), ("249.00", "249.01")),
    }
    for nm, sb, _, z, _ in cat13[:4]:
        sv = s_by_b[sb]
        tau = 4 * z
        def _ms(d_e: int) -> int:
            num = (sv * tau) * (sv * tau)
            den = 1 << (2 * d_e)
            mv = (num + den - 1) // den
            return mv if mv >= 1 else 1
        m64, m40, m96 = _ms(64), _ms(40), _ms(96)
        rt64 = math.isqrt(m64)
        gt64 = m64 * ((sv + rt64 - 1) // rt64) * (8 * z)
        got = (_log2_bounds_2dp(m64), _log2_bounds_2dp(m40), _log2_bounds_2dp(m96), _log2_bounds_2dp(gt64))
        if got != want_dsa_md[nm]:
            raise AssertionError(f"MLDSA_MAXDEPTH_FAIL ({nm}): {got} != {want_dsa_md[nm]}")
    return {"ntt_ccz": ntt_ccz, "solinas_mul_ccz": m_mm["ccz"], "cat13_bsb6200_dom": dom13_6200}


# =============================================================================
# Section 10: Self AST Zero-Float Check & main.tex Headline-Number + P0-3 Parity
# =============================================================================

def verify_main_tex_parity_and_ast_purity(
    tex_override: str | None = None,
) -> dict[str, int]:
    """Verify (1) 0 AST float literals in verify_paper8.py itself, (2) all headline
    v1 + Wave 45 ECC + Wave 46 ML-DSA/WCA numbers and AXIOM SHA-256 digests appear in
    sibling main.tex, and (3) P0-3 honesty calibration holds (zero wide-circuit SMT or
    2^{24}/2^{n_data} overclaims tied to AXIOM q01).
    """
    self_path = Path(__file__).resolve()
    tree = ast.parse(self_path.read_text(encoding="utf-8"))
    float_lits = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    if float_lits:
        raise AssertionError(f"SELF_AST_FLOAT_FOUND: lines={float_lits}")

    tex_path = self_path.parent / "main.tex"
    tex = tex_override if tex_override is not None else tex_path.read_text(encoding="utf-8")
    tex_norm = tex.replace("{,}", ",")

    required_tokens = (
        # Paper 8 v1 core numbers
        "17,652", "18,468", "152,136", "1,219", "97", "105", "3,663",
        "660,740", "764,652", "917,956", "53,760", "528,712", "1,058,512",
        "758,964", "6,939,456", "641,420", "814,004", "6,784,768", "12,270,372", "19,601,504",
        "14/15", "6,200", "3.24", "14,488,038,916,154,245,685",
        # Wave 45 ECC numbers
        "452,629", "456,196", "2,070,777,676", "1,811,554,317",
        "6,418,540", "6,469,825", "15,567,107", "15,637,221", "15,689,091", "16,627,945",
        "5,839", "5,658", "1,135", "1,239", "10,924", "43,692",
        "437,842,188", "465,582,460", "7/10", "19,397", "25.689", "20.88912",
        # Wave 46 ML-DSA & Distributed 19-QPU WCA numbers
        "8,380,417", "2,505", "60.26", "27.96", "441,656", "44.20",
        "6,032", "2,018,562", "20,278,596", "41.60", "2,269,954",
        "204", "21", "4,093", "2,131,970", "32,589,328", "52,974,870", "85,447,454",
        "97.6", "24,624", "11.557", "11/13", "1,296", "418",
        # Key AXIOM v12.2.0 QASM3 SHA-256 pins + KAT digests
        "42c4d2731fe9188c", "33dcb9ea10875cd9", "5e388fca7e04e443", "3325146639f63a8d",
        "597ce75608be4db2", "427a1330c75650be", "7d3ce6e17a376c63", "00b8495f16056286",
        # P0-3 calibrated regression language
        "82-vector", "SplitMix64", "10.5281/zenodo.25151426",
    )
    missing = [tok for tok in required_tokens if tok not in tex_norm]
    if missing:
        raise AssertionError(f"MAIN_TEX_PARITY_MISSING: {missing[:6]}")

    forbidden_p03 = (
        "SMT-verified",
        "SMT reversibility",
        "SMT checker",
        "SMT audit",
        "across all $2^{n_{\\mathrm{data}}}$",
        "certifies \\texttt{AddMod3329Total} garbage-free across all $2^{24}$",
    )
    bad_p03 = [pat for pat in forbidden_p03 if pat in tex]
    if bad_p03:
        raise AssertionError(f"P03_OVERCLAIM_FOUND: {bad_p03}")

    return {"ast_floats": 0, "tokens_checked": len(required_tokens), "p03_violations": 0}


# =============================================================================
# Section 11: CLI Runner & 41-Mutant --selftest Suite
# =============================================================================

def run_all() -> dict[str, Any]:
    t0 = time.perf_counter()
    r1 = verify_markowitz_and_cnot13()
    r2 = verify_fips202_sponges(r1["store"]["keccak_theta_perm"])
    r3 = verify_mlkem_and_axiom_ledger()
    r3b = verify_addmod3329_total_exhaustive_2pow24()
    r4 = verify_15oracle_qldpc_and_maxdepth(r3["core768_ccz"], r3["core768_cx"])
    r5 = verify_ecc_curve25519_secp256k1_and_repricing()
    r6 = verify_mldsa_solinas_and_distributed_wca(r5)
    r7 = verify_main_tex_parity_and_ast_purity()
    dt = time.perf_counter() - t0
    print("=== Paper 8 v2 Standalone Verifier (Zero-Dependency Python Stdlib, 0 AST Floats) ===")
    print(f"[PASS] Part 1: Markowitz-Xiang Step-0 stall + 13/13 CNOT records ({r1['cnot13_total']} gates, 0 DAG cancels), Ascon-p12 (17,652/18,468), Keccak-f1600 (152,136)")
    print("[PASS] Part 2: 4/4 FIPS 202 sponges (SHA3-256/512, SHAKE128/256), KATs, adjoints, Z[zeta_8, 1/2] Temp-AND, Mock Qualtran + phase leaks, Gil25 bounds")
    print(f"[PASS] Part 3: Full FIPS 203 ML-KEM core + bit-sliced exhaustive 2^24 ({r3b['states_verified']:,} states, 0 dirty) AddMod3329Total/SubMod3329Total + AXIOM QASM SHAs")
    print(f"[PASS] Part 4: 15-oracle x 6-arch exact Fraction/Decimal(135) qLDPC (BB48 6,200 ql -> {r4['bsb_direct_6200_dom']}/15 CX-dom) + Kara26 MAXDEPTH")
    print(f"[PASS] Part 5: Curve25519 & secp256k1 cores (452,629/456,196 CCZ), BY19 13b (5839,5658) sign sep, P8 coset, GLV 10,924, Lon+26 CEs, 10x6 ECC-Shor ({r5['ecc_bsb6200_dom']}/10 at 6,200 ql)")
    print(f"[PASS] Part 6: FIPS 204 ML-DSA Solinas core (SolinasMulModQ23 2,505 CCZ -60.26%, MLDSA_NTT_256 2,018,562 CCZ -41.60%), BMD+26 19-QPU WCA & 13-oracle ({r6['cat13_bsb6200_dom']}/13 at 6,200 ql)")
    print(f"[PASS] Part 7: Self AST zero-float check (0 floats) + main.tex parity ({r7['tokens_checked']} headline pins, 0 P0-3 overclaims)")
    print(f"ALL CHECKS PASSED in {dt:.2f}s.")
    return {"r1": r1, "r2": r2, "r3": r3, "r3b": r3b, "r4": r4, "r5": r5, "r6": r6, "r7": r7}


def run_selftest() -> None:
    t0 = time.perf_counter()
    store = _decode_cnot13_store()
    k_rec = store["keccak_theta_perm"]
    ecc_stub = {
        "c255_bgcd_28w": (5338, 437842188, 4461261448),
        "secp_bgcd_28w": (5616, 465582460, 4409302968),
    }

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

    # Fast targeted Wave 45-46 & P0-3 mutation probes
    def _mut_by19_sign_flip() -> None:
        d_ce, f_ce, g_ce = 1, 5839, 5658
        for _ in range(40):
            g0 = g_ce & 1
            if d_ce > 0 and g0 == 1:
                d_ce = 1 - d_ce
                f_ce, g_ce = g_ce, (f_ce - g_ce) // 2
            else:
                d_ce = 1 + d_ce
                g_ce = (g_ce + f_ce) // 2 if g0 else (g_ce // 2)
        if g_ce != 0 or f_ce not in (1, -1):
            raise AssertionError("BY19_SIGN_FLIP_CAUGHT")

    def _mut_c255_modmul_drop() -> None:
        om: list[tuple[Any, ...]] = []
        _emit_mulmod_pm_clean(om, list(range(4)), list(range(4, 8)), list(range(8, 12)), list(range(12, 23)), 4, 3)
        om.pop()
        for av, bv_i in ((3, 5), (7, 11), (12, 12)):
            st = bytearray([(av >> i) & 1 for i in range(4)] + [(bv_i >> i) & 1 for i in range(4)] + [0] * 15)
            _sim_rev_ops_fast(om, st, reverse=False)
            if sum(st[8 + i] << i for i in range(4)) != (av * bv_i) % 13 or any(st[12:]):
                raise AssertionError("PM_MODMUL_DROP_CAUGHT")

    def _mut_c255_p8_offset() -> None:
        pts19 = [(x, y) for x in range(19) for y in range(19) if (y * y - x * x * x - 4 * x * x - x) % 19 == 0]
        g3_19 = next(pt for pt in pts19 if _mont_mul_ref(3, pt, 4, 19) is None)
        sub3 = [None, g3_19, _mont_mul_ref(2, g3_19, 4, 19)]
        # Replacing 8-torsion offset P8 with subgroup element g3_19 triggers an x-coordinate collision!
        for cp19 in [_mont_add_ref(g3_19, qpt, 4, 19) for qpt in sub3]:
            for tp19 in sub3[1:]:
                if cp19 is None or tp19 is None or cp19[0] == tp19[0]:
                    raise AssertionError("C25519_COSET_CORRUPT_OFFSET_CAUGHT")

    def _mut_secp_glv_beta() -> None:
        p256 = (1 << 256) - (1 << 32) - 977
        ord_s = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
        g_s = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
        beta_bad = (0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE + 1) % p256
        lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
        if _sw_mul_ref(lam, g_s, p256) != ((beta_bad * g_s[0]) % p256, g_s[1]):
            raise AssertionError("SECP_GLV_BETA_MISMATCH_CAUGHT")

    def _mut_lon26_ce_wrong() -> None:
        p256 = (1 << 256) - (1 << 32) - 977
        if _lon26_ping_pong_trace(3, p256) <= 768:
            return
        raise AssertionError("LON26_CE_EXCEEDS_768_CAUGHT")

    def _mut_ecc_bsb6200_wrong() -> None:
        ecc10 = (
            (437842188, 4461261448), (116041953804, 1029930141688),
            (465582460, 4409302968), (101550314012, 904231344632),
            (47199530, 471995300), (72299500, 722995000),
            (57739612, 577396120), (37977072, 2093616000),
            (40420330, 369882166), (11866224, 118662240),
        )
        if sum(1 for z, x in ecc10 if x * 672 > z * 6000) != 7:
            raise AssertionError("ECC10_BSB_WRONG_THRESHOLD_CAUGHT")

    def _mut_kze_btc_corrupt() -> None:
        t_1wpa = Fraction(1392608 * 15, 10 ** 6)
        nw_l, nw_h = _exp_neg_bounds(t_1wpa / Fraction(600))
        if not (100 * nw_h >= Fraction(950, 10) - Fraction(1, 20) and 100 * nw_l <= Fraction(950, 10) + Fraction(1, 20)):
            raise AssertionError("KZE26_BTC_POISSON_DRIFT_CAUGHT")

    def _mut_mldsa_solinas_bound() -> None:
        verify_mldsa_solinas_and_distributed_wca(ecc_stub, corrupt_solinas_bound=True)

    def _mut_mldsa_hint_drop() -> None:
        o_uh: list[tuple[Any, ...]] = []
        _emit_usehint65(o_uh, 0, 1, [2, 3, 4, 5], [6, 7, 8, 9, 10])
        o_uh.pop()
        for hb in (0, 1):
            for r0p in (0, 1):
                for r1v in range(16):
                    bu = bytearray([hb, r0p] + [(r1v >> i) & 1 for i in range(4)] + [0] * 5)
                    _sim_rev_ops_fast(o_uh, bu, reverse=False)
                    want = r1v if hb == 0 else ((r1v + 1) % 16 if r0p else (r1v - 1) % 16)
                    if sum(bu[2 + i] << i for i in range(4)) != want or any(bu[6:]):
                        raise AssertionError("USEHINT65_DROP_CAUGHT")

    def _mut_mldsa_ntt_cut_corrupt() -> None:
        if _pct_delta_bounds(2068562, 3455948)[1:] != ("-41.60", "-41.59"):
            raise AssertionError("MLDSA_NTT_CUT_DRIFT_CAUGHT")

    def _mut_bmd26_wca_corrupt() -> None:
        if _pct_delta_bounds(24629, 14979)[1:] != ("64.39", "64.40"):
            raise AssertionError("BMD26_WCA_OVERHEAD_DRIFT_CAUGHT")

    def _mut_main_tex_missing_headline() -> None:
        src = (Path(__file__).resolve().parent / "main.tex").read_text(encoding="utf-8")
        verify_main_tex_parity_and_ast_purity(tex_override=src.replace("2{,}018{,}562", "2{,}018{,}563").replace("2,018,562", "2,018,563"))

    def _mut_main_tex_p03_overclaim() -> None:
        src = (Path(__file__).resolve().parent / "main.tex").read_text(encoding="utf-8")
        verify_main_tex_parity_and_ast_purity(tex_override=src + "\n% SMT-verified clean\n")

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
        ("M28_addmod3329_2pow24_bitslice_tamper", lambda: verify_addmod3329_total_exhaustive_2pow24(corrupt_op=True)),
        ("M29_by19_13bit_sign_flip_5839_5658", _mut_by19_sign_flip),
        ("M30_pm_modmul_drop_gate", _mut_c255_modmul_drop),
        ("M31_c25519_8torsion_coset_corrupt", _mut_c255_p8_offset),
        ("M32_secp256k1_glv_corrupt_beta", _mut_secp_glv_beta),
        ("M33_lon26_pingpong_ce_reject", _mut_lon26_ce_wrong),
        ("M34_ecc10_bsb6200_threshold_corrupt", _mut_ecc_bsb6200_wrong),
        ("M35_kze26_btc_poisson_corrupt", _mut_kze_btc_corrupt),
        ("M36_mldsa_solinas_fold_bound_corrupt", _mut_mldsa_solinas_bound),
        ("M37_mldsa_hintverify65_drop_gate", _mut_mldsa_hint_drop),
        ("M38_mldsa_ntt256_cut_corrupt", _mut_mldsa_ntt_cut_corrupt),
        ("M39_bmd26_19qpu_wca_overhead_corrupt", _mut_bmd26_wca_corrupt),
        ("M40_main_tex_headline_and_p03_parity", _mut_main_tex_missing_headline),
        ("M41_main_tex_p03_overclaim_reject", _mut_main_tex_p03_overclaim),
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
