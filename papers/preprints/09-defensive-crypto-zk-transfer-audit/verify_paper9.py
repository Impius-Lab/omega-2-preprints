#!/usr/bin/env python3
"""Standalone zero-dependency verification script (Version 2) for:
  Closing the Formal-Model-to-Implementation Transfer Gap:
  A 39-Rule Fail-Closed Audit Architecture and Bit-Vector LRAT Certificates
  for Cryptographic, Zero-Knowledge, and Post-Quantum Systems
  (Houssem Aguentil, Impius-Lab, Algiers, Algeria, December 2026)

License: MIT

Zero external dependencies (Python 3.12+ standard library only; zero floating-
point operations). Independently verifies:
  1. Outward-rounded Decimal(135) interval engine self-calibration across
     precisions {50, 80, 135}, 51-digit non-exact denominator witness, near-1
     Taylor enclosure at 1 + 10^-40, and sign-inversion bounds.
  2. Wave 44 (Rules 1-6: A12, A02h, A11e, A14a-c; 72 contracts: 37/37 TP, 0/35 FP):
     Bro26 hashlib PBKDF2/scrypt vectors + 27/27 invariance; Plonky3 5 advisories,
     7 algebraic witnesses, & BaseFoldIOP.lean replay; BCKL26 CKKS outward bounds;
     FIPS 203 Sec. 7.2 4,096-value check; DT26 embedded 7,735/7,785-digit rational
     P_* = N_*/D_* (54-digit outward -log2 P_*); FP26 Phase-3 totals; Module 1
     AXIOM v12.2.0 BV-LRAT ledger (5 contracts, 10 obligs, 30,762 RUP, 0 RAT).
  3. Wave 45 (Rules 7-11: A02i, A14d-f, A15a; 57 contracts: 30/30 TP, 0/27 FP):
     8 Tier-1 2026 zkVM/Merkle advisories across 5 repos + 6 witnesses; 4 PQC
     advisories (RustCrypto ml-dsa, liboqs SLH-DSA) + DFSF26 PQCImplement-Bench,
     ZLC26 ILWE, RMD26 ML-KEM FO FPGA, JPK+26 HQC 0x11d<->0x11b (0/65,536 err);
     Wil26 Proteus miniature Wasm evaluator reproducing both cav/bugs.tex bugs;
     Rag26 Trank_{F_2}(det_n)=2^n-n exhaustive det_2/3/4 + Lemma 1-2; openai/math
     Family 379 integer crossovers; Module 2 AXIOM v12.2.0 BV-LRAT ledger
     (8 contracts, 14 obligs, 37,790 RUP, 0 RAT).
  4. Wave 46 (Rules 12-15: A02j, A14g-h, A15b; 50 contracts: 28/28 TP, 0/22 FP):
     CCFV26 PLINK 20-rule PLONK & addMod32 simulator (1,024 canon vs 496 forged)
     + SHA-256/Poseidon2 fits; Pol26 F_101 d=5 deg-81 2-round CICO witness;
     YLL+26 exhaustive 16,645-eval FIPS 203 Barrett CT Compress_d + 256-coeff NTT
     simulator; Sap26 exact Fraction even-modulus RLWE ramification & q=3329 odd
     immunity; Fer26 FerroLens primary arithmetic + Rust SAFETY / KES26 4,096-trial
     masking / Feu26 F_101 nonce-reuse simulators; Module 3 AXIOM v12.2.0 BV-LRAT
     ledger (8 contracts, 10 obligs, 26,533 RUP, 0 RAT, audit CLEAN).
  5. Grand totals across the 39-rule unified architecture (0 reuse of reserved A13):
     15 evaluated stateful rules (179 contracts: 95/95 TP, 0/84 FP), 17 published
     advisories (14 in 2026), 21 BV-LRAT proofs (34 obligs, 36,979 vars, 115,928
     clauses, 95,085 RUP, 0 RAT, 0 SMT, 11/11 tamper rejections), Diffo 16-state
     partition, main.tex headline + Appendix receipt parity (skipped gracefully if
     main.tex absent), AST 0-float self-audit, and 60-mutant --selftest suite.

Usage:
  python3 verify_paper9.py
  python3 verify_paper9.py --selftest
"""
from __future__ import annotations

import ast
import base64
import collections
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import re
import sys
import time
from typing import Any
import zlib


# =============================================================================
# Section 1: Outward-Rounded Decimal(135) Interval Engine & Calibration
# =============================================================================

def _add_lo(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.add(a, b)


def _add_hi(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.add(a, b)


def _sub_lo(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.subtract(a, b)


def _sub_hi(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.subtract(a, b)


def _mul_lo(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_FLOOR
    return ctx.multiply(a, b)


def _mul_hi(ctx: Any, a: Decimal, b: Decimal) -> Decimal:
    ctx.rounding = ROUND_CEILING
    return ctx.multiply(a, b)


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


def _pct_ratio_bounds(num: int, den: int) -> tuple[str, str, str]:
    if den <= 0 or num < 0:
        raise ValueError("PCT_RATIO_DOMAIN")
    q_h = (num * 10000) // den
    cons = f"{q_h // 100}.{q_h % 100:02d}%"
    lo, hi = _frac_bounds(Fraction(100 * num, den), 135)
    return cons, _fmt_dn(lo, 2), _fmt_up(hi, 2)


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


def _exp_neg_int_bounds(m: int, prec: int = 135) -> tuple[Decimal, Decimal]:
    if m < 0 or prec < 50:
        raise ValueError("EXP_NEG_INT_DOMAIN")
    if m == 0:
        return Decimal(1), Decimal(1)
    with localcontext() as ctx:
        ctx.prec = prec
        ctx.rounding = ROUND_FLOOR
        e1_lo = Decimal(1)
        fact_lo = 1
        for k in range(1, 111):
            fact_lo = fact_lo * k
            e1_lo = e1_lo + Decimal(1) / Decimal(fact_lo)
        ctx.rounding = ROUND_CEILING
        e1_hi = Decimal(1)
        fact_hi = 1
        for k in range(1, 111):
            fact_hi = fact_hi * k
            e1_hi = e1_hi + Decimal(1) / Decimal(fact_hi)
        fact_tail = fact_hi * 111
        e1_hi = e1_hi + Decimal(2) / Decimal(fact_tail)

        r_lo = Decimal(1)
        r_hi = Decimal(1)
        b_lo = e1_lo
        b_hi = e1_hi
        rem_e = m
        while rem_e > 0:
            if rem_e & 1:
                ctx.rounding = ROUND_FLOOR
                r_lo = r_lo * b_lo
                ctx.rounding = ROUND_CEILING
                r_hi = r_hi * b_hi
            rem_e >>= 1
            if rem_e > 0:
                ctx.rounding = ROUND_FLOOR
                b_lo = b_lo * b_lo
                ctx.rounding = ROUND_CEILING
                b_hi = b_hi * b_hi
        ctx.rounding = ROUND_FLOOR
        inv_lo = Decimal(1) / r_hi
        ctx.rounding = ROUND_CEILING
        inv_hi = Decimal(1) / r_lo
    if inv_lo > inv_hi:
        raise AssertionError("OUTWARD_EXP_INVERTED")
    return inv_lo, inv_hi


def verify_outward_calibration(
    swap_floor_ceil: bool = False,
    flip_denom_rounding: bool = False,
    swap_negate: bool = False,
    corrupt_51d_denom: bool = False,
) -> dict[str, Any]:
    for pr in (50, 80, 135):
        lo_r, hi_r = _frac_bounds(Fraction(1, 3), pr, swap_round=swap_floor_ceil)
        if not (Fraction(lo_r) <= Fraction(1, 3) and Fraction(1, 3) <= Fraction(hi_r)):
            raise AssertionError(f"OUTWARD_CAL_FRAC_FAIL: prec={pr}")
    ten50 = 10 ** 50
    x51_exact = Decimal("1." + "0" * 49 + "9")
    exact_q51 = Fraction(ten50, 2 * ten50 + 9)
    with localcontext() as ctx:
        ctx.prec = 50
        ctx.rounding = ROUND_FLOOR
        den_hi = _add_lo(ctx, x51_exact, Decimal(1)) if corrupt_51d_denom else _add_hi(ctx, x51_exact, Decimal(1))
        den_lo = _add_hi(ctx, x51_exact, Decimal(1)) if corrupt_51d_denom else _add_lo(ctx, x51_exact, Decimal(1))
        q51_lo = _div_lo(ctx, Decimal(1), den_hi)
        q51_hi = _div_hi(ctx, Decimal(1), den_lo)
    if not (q51_lo < q51_hi and Fraction(q51_lo) < exact_q51 and exact_q51 < Fraction(q51_hi)):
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
    if not ((Fraction(t_hi) - Fraction(t_lo)) < Fraction(1, 10 ** 130)):
        raise AssertionError("OUTWARD_CAL_WIDTH_FAIL")
    p_lo, p_hi = _frac_bounds(Fraction(20, 279), 135)
    n_lo = p_lo.copy_negate() if swap_negate else p_hi.copy_negate()
    n_hi = p_hi.copy_negate() if swap_negate else p_lo.copy_negate()
    if n_lo > n_hi or not (Fraction(n_lo) <= Fraction(-20, 279) and Fraction(-20, 279) <= Fraction(n_hi)):
        raise AssertionError("OUTWARD_CAL_NEGATE_FAIL")
    return {"precisions": (50, 80, 135), "denom_digits": 51, "near1_exp": -40, "ok": True}


# =============================================================================
# Section 2: Rule A12 (Bro26 PBKDF2 & scrypt HMAC Key-Collision Guard)
# =============================================================================

BRO26_META: dict[str, Any] = {
    "key": "Bro26",
    "arxiv": "2612.13554v1",
    "tar_bytes": 9992,
    "tar_sha16": "dec0d0ec3c92c816",
    "main_tex_bytes": 23664,
    "main_tex_lines": 438,
    "main_tex_sha16": "01fa26a66193bbf9",
    "rfc8018_documents_collisions": False,
    "nist_sp800_132_documents_collisions": False,
    "cryptsetup_fixed_version": "2.8.7",
    "trailing_zero_prob": Fraction(1, 256),
    "hash_table": (
        ("sha1", 64, 20), ("sha224", 64, 28), ("sha256", 64, 32),
        ("sha384", 128, 48), ("sha512", 128, 64),
        ("sha3_224", 144, 28), ("sha3_256", 136, 32),
        ("sha3_384", 104, 48), ("sha3_512", 72, 64),
    ),
    "openssl_salt_hex": "000102030405060708090a0b0c0d0e0f",
    "openssl_pbkdf2_iter": 1000,
    "openssl_dklen": 16,
    "openssl_pw_pbkdf2_hex": "25eb86acc76e43018f18b9a8f90c2fed",
    "openssl_pw_z57_pbkdf2_hex": "10090ac5b90537200212cf2cfee76576",
    "openssl_a65_sha256_hex": "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0",
    "openssl_a65_pbkdf2_hex": "e1bdd1008f0240eb9b5932e08423d683",
    "openssl_pw_scrypt_hex": "ea23095e981e22db97492de26a5e5c79",
    "openssl_pw_z57_scrypt_hex": "64bfb6d2e720d06b062a8fe84db08991",
    "openssl_a65_scrypt_hex": "32ba9f4b58bb449b2c119f7fa43988d3",
}


def data_a12_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {
            "id": "a12_vuln_pbkdf2_varlen_zero_pad",
            "expected_clean": False,
            "expected_rule": "A12_PBKDF2_ZERO_PADDING_COLLISION_RISK",
            "cfg": {
                "kdf": "pbkdf2_hmac", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": False,
                "prehash_fixed_len": False, "length_prefixed_within_block": False,
                "max_input_len": 64, "volume_key_digest_mode": False,
                "volume_key_len_checked_unconditionally": False,
            },
        },
        {
            "id": "a12_vuln_pbkdf2_long_key_alias",
            "expected_clean": False,
            "expected_rule": "A12_PBKDF2_LONG_KEY_HASH_ALIAS",
            "cfg": {
                "kdf": "pbkdf2_hmac", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": False,
                "prehash_fixed_len": False, "length_prefixed_within_block": False,
                "min_input_len": 65, "max_input_len": 256,
                "volume_key_digest_mode": False, "volume_key_len_checked_unconditionally": False,
            },
        },
        {
            "id": "a12_vuln_pbkdf2_sha512_unbounded",
            "expected_clean": False,
            "expected_rule": "A12_PBKDF2_LONG_KEY_HASH_ALIAS",
            "cfg": {
                "kdf": "pbkdf2_hmac", "hash_alg": "sha512",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": False,
                "prehash_fixed_len": False, "length_prefixed_within_block": False,
                "max_input_len": None, "volume_key_digest_mode": False,
                "volume_key_len_checked_unconditionally": False,
            },
        },
        {
            "id": "a12_vuln_scrypt_varlen_verifier",
            "expected_clean": False,
            "expected_rule": "A12_SCRYPT_INHERITED_HMAC_COLLISION",
            "cfg": {
                "kdf": "scrypt", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": False,
                "prehash_fixed_len": False, "length_prefixed_within_block": False,
                "max_input_len": 128, "volume_key_digest_mode": False,
                "volume_key_len_checked_unconditionally": False,
            },
        },
        {
            "id": "a12_vuln_luks_pre287_reencrypt",
            "expected_clean": False,
            "expected_rule": "A12_LUKS_DIGEST_MISSING_KEY_LEN_CHECK",
            "cfg": {
                "kdf": "pbkdf2_hmac", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": False,
                "prehash_fixed_len": False, "length_prefixed_within_block": False,
                "max_input_len": 64, "volume_key_digest_mode": True,
                "volume_key_len_checked_unconditionally": False,
            },
        },
        {
            "id": "a12_vuln_hkdf_varlen_domain_salt",
            "expected_clean": False,
            "expected_rule": "A12_HKDF_VARIABLE_SALT_HMAC_COLLISION",
            "cfg": {
                "kdf": "hkdf_extract", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True,
                "salt_used_for_domain_binding": True, "salt_fixed_len_enforced": False,
            },
        },
        {
            "id": "a12_vuln_unknown_kdf_fail_closed",
            "expected_clean": False,
            "expected_rule": "A12_UNKNOWN_KDF_OR_INVALID_TYPE",
            "cfg": {
                "kdf": "pbkdf2_custom_typo", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True,
            },
        },
        {
            "id": "a12_clean_fixed_32b_luks_287",
            "expected_clean": True,
            "expected_rule": "NONE",
            "cfg": {
                "kdf": "pbkdf2_hmac", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": True,
                "fixed_input_len": 32, "prehash_fixed_len": False,
                "length_prefixed_within_block": False, "volume_key_digest_mode": True,
                "volume_key_len_checked_unconditionally": True,
            },
        },
        {
            "id": "a12_clean_prehash_sha256_before_pbkdf2",
            "expected_clean": True,
            "expected_rule": "NONE",
            "cfg": {
                "kdf": "pbkdf2_hmac", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": False,
                "prehash_fixed_len": True, "prehash_digest_len": 32,
                "length_prefixed_within_block": False, "volume_key_digest_mode": False,
                "volume_key_len_checked_unconditionally": True,
            },
        },
        {
            "id": "a12_clean_length_prefixed_le_block",
            "expected_clean": True,
            "expected_rule": "NONE",
            "cfg": {
                "kdf": "pbkdf2_hmac", "hash_alg": "sha512",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": False,
                "prehash_fixed_len": False, "length_prefixed_within_block": True,
                "max_input_len": 120, "length_prefix_bytes": 4,
                "volume_key_digest_mode": False, "volume_key_len_checked_unconditionally": True,
            },
        },
        {
            "id": "a12_clean_scrypt_fixed_64b_key",
            "expected_clean": True,
            "expected_rule": "NONE",
            "cfg": {
                "kdf": "scrypt", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": True,
                "fixed_input_len": 64, "prehash_fixed_len": False,
                "length_prefixed_within_block": False, "volume_key_digest_mode": False,
                "volume_key_len_checked_unconditionally": True,
            },
        },
        {
            "id": "a12_clean_argon2id_varlen",
            "expected_clean": True,
            "expected_rule": "NONE",
            "cfg": {
                "kdf": "argon2id", "hash_alg": "blake2b",
                "used_as_verifier_or_digest": True, "fixed_input_len_enforced": False,
            },
        },
        {
            "id": "a12_clean_hkdf_fixed_salt",
            "expected_clean": True,
            "expected_rule": "NONE",
            "cfg": {
                "kdf": "hkdf_extract", "hash_alg": "sha256",
                "used_as_verifier_or_digest": True,
                "salt_used_for_domain_binding": True, "salt_fixed_len_enforced": True,
                "salt_len": 32,
            },
        },
        {
            "id": "a12_clean_human_pw_non_verifier",
            "expected_clean": True,
            "expected_rule": "NONE",
            "cfg": {
                "kdf": "pbkdf2_hmac", "hash_alg": "sha256",
                "used_as_verifier_or_digest": False, "fixed_input_len_enforced": False,
                "prehash_fixed_len": False, "length_prefixed_within_block": False,
                "volume_key_digest_mode": False,
            },
        },
    )


def audit_rule_a12(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    block_sizes = {
        "sha1": 64, "sha224": 64, "sha256": 64,
        "sha384": 128, "sha512": 128,
        "sha3_224": 144, "sha3_256": 136, "sha3_384": 104, "sha3_512": 72,
    }
    findings: list[str] = []
    if not isinstance(cfg, dict):
        return {"status": "CRITICAL", "findings": ["A12_UNKNOWN_KDF_OR_INVALID_TYPE"]}
    kdf = cfg.get("kdf")
    if kdf not in ("pbkdf2_hmac", "scrypt", "argon2id", "hkdf_extract"):
        if weaken_rule != "A12_UNKNOWN_KDF_OR_INVALID_TYPE":
            findings.append("A12_UNKNOWN_KDF_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if kdf == "argon2id":
        return {"status": "CLEAN", "findings": []}
    hash_alg = cfg.get("hash_alg")
    if hash_alg not in block_sizes:
        findings.append("A12_UNKNOWN_KDF_OR_INVALID_TYPE")
        return {"status": "CRITICAL", "findings": findings}
    if kdf == "scrypt" and hash_alg != "sha256":
        if weaken_rule != "A12_UNKNOWN_KDF_OR_INVALID_TYPE":
            findings.append("A12_UNKNOWN_KDF_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    blk_b = block_sizes[hash_alg]
    if kdf == "hkdf_extract":
        salt_bind = cfg.get("salt_used_for_domain_binding")
        salt_fixed = cfg.get("salt_fixed_len_enforced")
        if salt_bind is not False and salt_fixed is not True:
            if weaken_rule != "A12_HKDF_VARIABLE_SALT_HMAC_COLLISION":
                findings.append("A12_HKDF_VARIABLE_SALT_HMAC_COLLISION")
        elif salt_fixed is True:
            slen = cfg.get("salt_len")
            if isinstance(slen, bool) or not isinstance(slen, int) or slen <= 0:
                if weaken_rule != "A12_UNKNOWN_KDF_OR_INVALID_TYPE":
                    findings.append("A12_UNKNOWN_KDF_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    vol_mode = cfg.get("volume_key_digest_mode") is True
    used_ver = cfg.get("used_as_verifier_or_digest")
    if used_ver is False and not vol_mode:
        return {"status": "CLEAN", "findings": []}
    if vol_mode and cfg.get("volume_key_len_checked_unconditionally") is not True:
        if weaken_rule != "A12_LUKS_DIGEST_MISSING_KEY_LEN_CHECK":
            findings.append("A12_LUKS_DIGEST_MISSING_KEY_LEN_CHECK")
    fixed_ok = cfg.get("fixed_input_len_enforced") is True
    if fixed_ok:
        flen = cfg.get("fixed_input_len")
        if isinstance(flen, bool) or not isinstance(flen, int) or flen <= 0:
            findings.append("A12_UNKNOWN_KDF_OR_INVALID_TYPE")
            return {"status": "CRITICAL", "findings": findings}
    prehash_ok = cfg.get("prehash_fixed_len") is True
    if prehash_ok:
        plen = cfg.get("prehash_digest_len")
        if isinstance(plen, bool) or not isinstance(plen, int) or plen <= 0 or plen > blk_b:
            findings.append("A12_UNKNOWN_KDF_OR_INVALID_TYPE")
            return {"status": "CRITICAL", "findings": findings}
    len_pref_ok = cfg.get("length_prefixed_within_block") is True
    if len_pref_ok:
        mx = cfg.get("max_input_len")
        lp = cfg.get("length_prefix_bytes")
        if (
            isinstance(mx, bool) or not isinstance(mx, int) or mx < 0
            or isinstance(lp, bool) or not isinstance(lp, int) or lp <= 0
            or (mx + lp) > blk_b
        ):
            len_pref_ok = False
    if not (fixed_ok or prehash_ok or len_pref_ok):
        if kdf == "scrypt" and weaken_rule != "A12_SCRYPT_INHERITED_HMAC_COLLISION":
            findings.append("A12_SCRYPT_INHERITED_HMAC_COLLISION")
        min_len = cfg.get("min_input_len", 0)
        max_len = cfg.get("max_input_len")
        if isinstance(min_len, bool) or not isinstance(min_len, int) or min_len < 0:
            findings.append("A12_UNKNOWN_KDF_OR_INVALID_TYPE")
            return {"status": "CRITICAL", "findings": findings}
        if max_len is not None and (isinstance(max_len, bool) or not isinstance(max_len, int) or max_len < min_len):
            findings.append("A12_UNKNOWN_KDF_OR_INVALID_TYPE")
            return {"status": "CRITICAL", "findings": findings}
        if min_len <= blk_b and weaken_rule != "A12_PBKDF2_ZERO_PADDING_COLLISION_RISK":
            findings.append("A12_PBKDF2_ZERO_PADDING_COLLISION_RISK")
        if (max_len is None or max_len > blk_b) and weaken_rule != "A12_PBKDF2_LONG_KEY_HASH_ALIAS":
            findings.append("A12_PBKDF2_LONG_KEY_HASH_ALIAS")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def verify_section_a12(
    corrupt_block_size: bool = False,
    corrupt_zero_pad: bool = False,
    corrupt_long_key: bool = False,
    corrupt_scrypt: bool = False,
    weaken_rule: str = "",
) -> dict[str, Any]:
    meta = BRO26_META
    assert len(meta["hash_table"]) == 9 and meta["trailing_zero_prob"] == Fraction(1, 256)
    salt = bytes.fromhex(meta["openssl_salt_hex"])
    it = meta["openssl_pbkdf2_iter"]
    dklen = meta["openssl_dklen"]
    b_sha256 = 63 if corrupt_block_size else 64
    pw = b"password"
    dk_pw = hashlib.pbkdf2_hmac("sha256", pw, salt, it, dklen).hex()
    dk_pw_z1 = hashlib.pbkdf2_hmac("sha256", pw + (b"\x01" if corrupt_zero_pad else b"\x00"), salt, it, dklen).hex()
    dk_pw_zb = hashlib.pbkdf2_hmac("sha256", pw + b"\x00" * (b_sha256 - len(pw)), salt, it, dklen).hex()
    dk_pw_zb1 = hashlib.pbkdf2_hmac("sha256", pw + b"\x00" * (b_sha256 + 1 - len(pw)), salt, it, dklen).hex()
    if (
        dk_pw != meta["openssl_pw_pbkdf2_hex"]
        or dk_pw_z1 != dk_pw or dk_pw_zb != dk_pw
        or dk_pw_zb1 != meta["openssl_pw_z57_pbkdf2_hex"] or dk_pw_zb1 == dk_pw
    ):
        raise AssertionError("A12_PBKDF2_ZERO_PAD_WITNESS_FAIL")

    a65 = b"a" * 65
    h_a65 = hashlib.sha256(a65).digest()
    if h_a65.hex() != meta["openssl_a65_sha256_hex"]:
        raise AssertionError("A12_SHA256_DIGEST_MISMATCH")
    a65_mut = (b"b" + a65[1:]) if corrupt_long_key else a65
    dk_a65 = hashlib.pbkdf2_hmac("sha256", a65_mut, salt, it, dklen).hex()
    dk_ha65 = hashlib.pbkdf2_hmac("sha256", h_a65, salt, it, dklen).hex()
    dk_ha65_z = hashlib.pbkdf2_hmac("sha256", h_a65 + b"\x00" * 32, salt, it, dklen).hex()
    if dk_a65 != meta["openssl_a65_pbkdf2_hex"] or dk_ha65 != dk_a65 or dk_ha65_z != dk_a65:
        raise AssertionError("A12_PBKDF2_LONG_KEY_WITNESS_FAIL")

    salts = (salt, b"aud1-salt-alpha", b"")
    iters = (1, 7, 100)
    invariance_checks = 0
    for hname, b_sz, l_sz in (("sha1", 64, 20), ("sha256", 64, 32), ("sha512", 128, 64)):
        short_k = b"key-witness"
        long_k = b"K" * (b_sz + 1)
        h_long = hashlib.new(hname, long_k).digest()
        if len(h_long) != l_sz:
            raise AssertionError("A12_HASH_LEN_MISMATCH")
        for slt in salts:
            for c_it in iters:
                v0 = hashlib.pbkdf2_hmac(hname, short_k, slt, c_it, 16)
                v1 = hashlib.pbkdf2_hmac(hname, short_k + b"\x00" * (b_sz - len(short_k)), slt, c_it, 16)
                vb1 = hashlib.pbkdf2_hmac(hname, short_k + b"\x00" * (b_sz + 1 - len(short_k)), slt, c_it, 16)
                vl0 = hashlib.pbkdf2_hmac(hname, long_k, slt, c_it, 16)
                vl1 = hashlib.pbkdf2_hmac(hname, h_long, slt, c_it, 16)
                vl2 = hashlib.pbkdf2_hmac(hname, h_long + b"\x00" * (b_sz - l_sz), slt, c_it, 16)
                if v0 != v1 or vb1 == v0 or vl0 != vl1 or vl0 != vl2:
                    raise AssertionError(f"A12_INVARIANCE_FAIL: {hname} it={c_it}")
                invariance_checks += 1
    if invariance_checks != 27:
        raise AssertionError("A12_INVARIANCE_COUNT_FAIL")

    sc_pw = hashlib.scrypt(pw, salt=salt, n=16384, r=8, p=1, dklen=16).hex()
    sc_pw_z56 = hashlib.scrypt(
        pw + (b"\x00" * 55 + b"\x01" if corrupt_scrypt else b"\x00" * 56),
        salt=salt, n=16384, r=8, p=1, dklen=16,
    ).hex()
    sc_pw_z57 = hashlib.scrypt(pw + b"\x00" * 57, salt=salt, n=16384, r=8, p=1, dklen=16).hex()
    sc_a65 = hashlib.scrypt(a65, salt=salt, n=16384, r=8, p=1, dklen=16).hex()
    sc_ha65 = hashlib.scrypt(h_a65, salt=salt, n=16384, r=8, p=1, dklen=16).hex()
    sc_ha65_z32 = hashlib.scrypt(h_a65 + b"\x00" * 32, salt=salt, n=16384, r=8, p=1, dklen=16).hex()
    if (
        sc_pw != meta["openssl_pw_scrypt_hex"] or sc_pw_z56 != sc_pw
        or sc_pw_z57 != meta["openssl_pw_z57_scrypt_hex"] or sc_pw_z57 == sc_pw
        or sc_a65 != meta["openssl_a65_scrypt_hex"] or sc_ha65 != sc_a65 or sc_ha65_z32 != sc_a65
    ):
        raise AssertionError("A12_SCRYPT_WITNESS_FAIL")

    tp = 0
    tn = 0
    for item in data_a12_corpus():
        res = audit_rule_a12(item["cfg"], weaken_rule=weaken_rule)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A12_FP: {item['id']}")
            tn += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A12_FN: {item['id']} -> {res}")
            tp += 1
    for ecfg in (
        {"kdf": "scrypt", "hash_alg": "sha512", "used_as_verifier_or_digest": True, "fixed_input_len_enforced": True, "fixed_input_len": 64},
        {"kdf": "hkdf_extract", "hash_alg": "sha256", "salt_used_for_domain_binding": True, "salt_fixed_len_enforced": True, "salt_len": True},
        {"kdf": "pbkdf2_hmac", "hash_alg": "sha256", "used_as_verifier_or_digest": False, "volume_key_digest_mode": True, "volume_key_len_checked_unconditionally": False},
    ):
        eres = audit_rule_a12(ecfg, weaken_rule=weaken_rule)
        if eres["status"] != "CRITICAL" or not eres["findings"]:
            raise AssertionError(f"A12_EDGE_FAIL: {ecfg}")
    if tp != 7 or tn != 7:
        raise AssertionError("A12_COUNTS_FAIL")
    return {"tp": tp, "tn": tn, "invariance_checks": invariance_checks}


# =============================================================================
# Section 3: Rule A02h (Plonky3 5 Advisories + AXIOM LRAT + BaseFoldIOP.lean)
# =============================================================================

AXIOM_CONTRACTS_SRC = (
    "fn a02h_reduce32_alias(x: u64, y: u64) -> u64\n"
    "    req x < 4294967296\n"
    "    req y < 4294967296\n"
    "    ens (y == 0 && ret == 1) || (y != 0 && ret == 0)\n"
    "{\n"
    "    let pack1: u64 = x;\n"
    "    let pack2: u64 = (y << 32) | x;\n"
    "    if pack1 == pack2 then { 1 } else { 0 }\n"
    "}\n"
    "\n"
    "fn a02h_split32_m31_collapse(r: u64, k: u64) -> u64\n"
    "    req r < 2147483647\n"
    "    req k >= 2 && k <= 255\n"
    "    ens ret == 1\n"
    "{\n"
    "    let p: u64 = 2147483647;\n"
    "    let b: u64 = r + k * p;\n"
    "    let lo1: u64 = b & p;\n"
    "    let hi1: u64 = b >> 31;\n"
    "    let s1: u64 = lo1 + hi1;\n"
    "    let lo2: u64 = s1 & p;\n"
    "    let hi2: u64 = s1 >> 31;\n"
    "    let s2: u64 = lo2 + hi2;\n"
    "    let red_b: u64 = if s2 >= p then { s2 - p } else { s2 };\n"
    "    if b != r && (b >> 31) != 0 && red_b == r then { 1 } else { 0 }\n"
    "}\n"
    "\n"
    "fn a02h_bn254_high62_trunc(w0: u64, w1: u64, w2: u64, w3_a: u64, w3_b: u64) -> u64\n"
    "    req w3_a < 4611686018427387904\n"
    "    req w3_b < 4611686018427387904\n"
    "    req w3_a != w3_b\n"
    "    ens ret == 1\n"
    "{\n"
    "    let pf_bits: u64 = 254;\n"
    "    let num_limbs: u64 = pf_bits >> 6;\n"
    "    let kept_bits: u64 = num_limbs << 6;\n"
    "    let dropped_bits: u64 = pf_bits - kept_bits;\n"
    "    let mask3: u64 = if num_limbs > 3 then { 4611686018427387903 } else { 0 };\n"
    "    let obs_a: u64 = ((w0 ^ (w1 << 1)) ^ (w2 << 2)) ^ (w3_a & mask3);\n"
    "    let obs_b: u64 = ((w0 ^ (w1 << 1)) ^ (w2 << 2)) ^ (w3_b & mask3);\n"
    "    if num_limbs == 3 && kept_bits == 192 && dropped_bits == 62 && obs_a == obs_b && w3_a != w3_b then { 1 } else { 0 }\n"
    "}\n"
    "\n"
    "fn fips203_canon_u64(x: u64) -> u64\n"
    "    req x < 4096\n"
    "    ens ret <= 1\n"
    "    ens (x < 3329 && ret == 1) || (x >= 3329 && ret == 0)\n"
    "    ens ret == 1 || (x - 3329) < 767\n"
    "{\n"
    "    let c: u64 = x & 4095;\n"
    "    if c < 3329 then { 1 } else { 0 }\n"
    "}\n"
    "\n"
    "fn fips203_reject_noncanon(x: u64) -> u64\n"
    "    req x >= 3329 && x < 4096\n"
    "    ens ret == 0\n"
    "    ens (x - 3329) < 767\n"
    "{\n"
    "    let c: u64 = x & 4095;\n"
    "    if c < 3329 then { 1 } else { 0 }\n"
    "}\n"
)

AXIOM_V122_RECEIPTS: dict[str, Any] = {
    "axiom_version": "12.2.0",
    "binwire_prefix16": "59575ea4b8b49c12",
    "source_sha16": "242603552c55e47d",
    "tcb_kernel": "axiom-bv-lrat-tcb+axiom-lrat-tcb",
    "solver_used": "cadical_lrat",
    "contracts": (
        {"group": "A02h", "fn": "a02h_reduce32_alias", "obligs": 1, "vars": 258, "orig_clauses": 517, "rup_steps": 322, "rat_steps": 0, "receipt_prefix16": "6c4c5f755ed24ed7", "l0_lrat_prefix16": "55a842fde581bec3", "status": "VERIFIED_LRAT"},
        {"group": "A02h", "fn": "a02h_split32_m31_collapse", "obligs": 1, "vars": 9047, "orig_clauses": 30110, "rup_steps": 27553, "rat_steps": 0, "receipt_prefix16": "8605c0c4c87724ad", "l0_lrat_prefix16": "6987ec6541ecf258", "status": "VERIFIED_LRAT"},
        {"group": "A02h", "fn": "a02h_bn254_high62_trunc", "obligs": 1, "vars": 1406, "orig_clauses": 3749, "rup_steps": 1333, "rat_steps": 0, "receipt_prefix16": "f9b5e09898e11916", "l0_lrat_prefix16": "b510d639d874eeaf", "status": "VERIFIED_LRAT"},
        {"group": "A14a", "fn": "fips203_canon_u64", "obligs": 4, "vars": 740, "orig_clauses": 1714, "rup_steps": 799, "rat_steps": 0, "receipt_prefix16": "c2962d4feee88a4c", "l0_lrat_prefix16": "212b2b1366b89235", "status": "VERIFIED_LRAT"},
        {"group": "A14a", "fn": "fips203_reject_noncanon", "obligs": 3, "vars": 741, "orig_clauses": 1719, "rup_steps": 755, "rat_steps": 0, "receipt_prefix16": "c19f935f10e03643", "l0_lrat_prefix16": "2541f6fac250167f", "status": "VERIFIED_LRAT"},
    ),
    "tamper_controls": (
        ("fips203_off_by_one_3330", "E0330_TIER3_PROOF_REJECTED"),
        ("a02h_reduce32_false_injective", "E0330_TIER3_PROOF_REJECTED"),
        ("binwire_hash_zero_mismatch", "E0331_LRAT_HASH_MISMATCH"),
    ),
}

PLONKY3_ADVISORIES: tuple[dict[str, Any], ...] = (
    {"ghsa": "GHSA-vj64-rjf3-w3v7", "cve": "CVE-2026-46654", "published": "2026-05-15", "crate": "p3-challenger"},
    {"ghsa": "GHSA-3g92-f9ch-qjcm", "cve": "NONE", "published": "2026-04-16", "crate": "p3-symmetric"},
    {"ghsa": "GHSA-f69f-5fx9-w9r9", "cve": "NONE", "published": "2025-06-03", "crate": "p3-fri"},
    {"ghsa": "GHSA-m23j-cj9m-ppg9", "cve": "NONE", "published": "2025-03-28", "crate": "p3-fri"},
    {"ghsa": "GHSA-vrmm-4mm5-38vm", "cve": "NONE", "published": "2025-01-27", "crate": "p3-pcs / p3-uni-stark"},
)


def data_a02h_corpus() -> tuple[dict[str, Any], ...]:
    base = {
        "challenger_mode": "multi_field_32",
        "partial_chunk_length_tagged": True,
        "unused_rate_slots_zeroed": True,
        "squeeze_radix_bits": 31,
        "target_field_bits": 31,
        "pf_bits": 254,
        "digest_limbs": 4,
        "limb_bits": 64,
        "sponge_mode": "pad10_sponge",
        "variable_len_sponge_inputs": True,
        "fri_final_poly_degree_checked": True,
        "fri_low_deg_rollin_randomized": True,
        "fri_proof_shape_sizes_checked": True,
        "opened_values_observed_in_transcript": True,
    }
    return (
        {"id": "a02h_vuln_partial_chunk_alias", "expected_clean": False, "expected_rule": "A02H_MULTI_FIELD_PARTIAL_CHUNK_ALIAS", "cfg": {**base, "partial_chunk_length_tagged": False, "unused_rate_slots_zeroed": False}},
        {"id": "a02h_vuln_split32_squeeze_collapse", "expected_clean": False, "expected_rule": "A02H_NON_INJECTIVE_SQUEEZE_REDUCTION", "cfg": {**base, "squeeze_radix_bits": 64, "target_field_bits": 31}},
        {"id": "a02h_vuln_bn254_high62_trunc", "expected_clean": False, "expected_rule": "A02H_DIGEST_HIGH_BIT_TRUNCATION", "cfg": {**base, "pf_bits": 254, "digest_limbs": 3, "limb_bits": 64}},
        {"id": "a02h_vuln_padding_free_sponge_varlen", "expected_clean": False, "expected_rule": "A02H_SPONGE_VARIABLE_LEN_NO_DOMAIN_PAD", "cfg": {**base, "sponge_mode": "padding_free_sponge", "variable_len_sponge_inputs": True}},
        {"id": "a02h_vuln_fri_missing_final_deg", "expected_clean": False, "expected_rule": "A02H_FRI_MISSING_FINAL_POLY_DEGREE_CHECK", "cfg": {**base, "fri_final_poly_degree_checked": False}},
        {"id": "a02h_vuln_fri_unrandomized_rollin", "expected_clean": False, "expected_rule": "A02H_FRI_MISSING_FINAL_POLY_DEGREE_CHECK", "cfg": {**base, "fri_low_deg_rollin_randomized": False}},
        {"id": "a02h_vuln_fri_missing_size_checks", "expected_clean": False, "expected_rule": "A02H_FRI_MISSING_SIZE_CHECKS", "cfg": {**base, "fri_proof_shape_sizes_checked": False}},
        {"id": "a02h_vuln_opened_vals_unbound", "expected_clean": False, "expected_rule": "A02H_OPENED_VALUES_UNBOUND_IN_TRANSCRIPT", "cfg": {**base, "opened_values_observed_in_transcript": False}},
        {"id": "a02h_vuln_unknown_challenger_mode", "expected_clean": False, "expected_rule": "A02H_UNKNOWN_MODE_OR_INVALID_TYPE", "cfg": {**base, "challenger_mode": "custom_unverified_challenger"}},
        {"id": "a02h_clean_patched_multifield_bn254", "expected_clean": True, "expected_rule": "NONE", "cfg": dict(base)},
        {"id": "a02h_clean_duplex_babybear_pad10", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "challenger_mode": "duplex_challenger", "pf_bits": 31, "digest_limbs": 1, "limb_bits": 31}},
        {"id": "a02h_clean_goldilocks_64b_aligned", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "pf_bits": 64, "digest_limbs": 1, "limb_bits": 64}},
        {"id": "a02h_clean_padding_free_fixed_len", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "sponge_mode": "padding_free_sponge", "variable_len_sponge_inputs": False}},
        {"id": "a02h_clean_m31_quartic_ext", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "challenger_mode": "duplex_challenger", "pf_bits": 31, "digest_limbs": 1, "limb_bits": 31}},
        {"id": "a02h_clean_bn254_8x32_limbs", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "pf_bits": 254, "digest_limbs": 8, "limb_bits": 32}},
        {"id": "a02h_clean_bls12_381_4x64_limbs", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "pf_bits": 255, "digest_limbs": 4, "limb_bits": 64}},
    )


def audit_rule_a02h(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        return {"status": "CRITICAL", "findings": ["A02H_UNKNOWN_MODE_OR_INVALID_TYPE"]}
    mode = cfg.get("challenger_mode")
    if mode not in ("multi_field_32", "duplex_challenger"):
        if weaken_rule != "A02H_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A02H_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if mode == "multi_field_32":
        if cfg.get("partial_chunk_length_tagged") is not True or cfg.get("unused_rate_slots_zeroed") is not True:
            if weaken_rule != "A02H_MULTI_FIELD_PARTIAL_CHUNK_ALIAS":
                findings.append("A02H_MULTI_FIELD_PARTIAL_CHUNK_ALIAS")
    sq_bits = cfg.get("squeeze_radix_bits")
    tf_bits = cfg.get("target_field_bits")
    if (
        isinstance(sq_bits, bool) or not isinstance(sq_bits, int) or sq_bits <= 0
        or isinstance(tf_bits, bool) or not isinstance(tf_bits, int) or tf_bits <= 0
    ):
        findings.append("A02H_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL", "findings": findings}
    if sq_bits > tf_bits and weaken_rule != "A02H_NON_INJECTIVE_SQUEEZE_REDUCTION":
        findings.append("A02H_NON_INJECTIVE_SQUEEZE_REDUCTION")
    pf_bits = cfg.get("pf_bits")
    d_limbs = cfg.get("digest_limbs")
    l_bits = cfg.get("limb_bits")
    if (
        isinstance(pf_bits, bool) or not isinstance(pf_bits, int) or pf_bits <= 0
        or isinstance(d_limbs, bool) or not isinstance(d_limbs, int) or d_limbs <= 0
        or isinstance(l_bits, bool) or not isinstance(l_bits, int) or l_bits <= 0
    ):
        findings.append("A02H_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL", "findings": findings}
    if d_limbs * l_bits < pf_bits and weaken_rule != "A02H_DIGEST_HIGH_BIT_TRUNCATION":
        findings.append("A02H_DIGEST_HIGH_BIT_TRUNCATION")
    sp_mode = cfg.get("sponge_mode")
    if sp_mode not in ("pad10_sponge", "padding_free_sponge"):
        findings.append("A02H_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL", "findings": findings}
    if sp_mode == "padding_free_sponge" and cfg.get("variable_len_sponge_inputs") is not False:
        if weaken_rule != "A02H_SPONGE_VARIABLE_LEN_NO_DOMAIN_PAD":
            findings.append("A02H_SPONGE_VARIABLE_LEN_NO_DOMAIN_PAD")
    if cfg.get("fri_final_poly_degree_checked") is not True or cfg.get("fri_low_deg_rollin_randomized") is not True:
        if weaken_rule != "A02H_FRI_MISSING_FINAL_POLY_DEGREE_CHECK":
            findings.append("A02H_FRI_MISSING_FINAL_POLY_DEGREE_CHECK")
    if cfg.get("fri_proof_shape_sizes_checked") is not True and weaken_rule != "A02H_FRI_MISSING_SIZE_CHECKS":
        findings.append("A02H_FRI_MISSING_SIZE_CHECKS")
    if cfg.get("opened_values_observed_in_transcript") is not True and weaken_rule != "A02H_OPENED_VALUES_UNBOUND_IN_TRANSCRIPT":
        findings.append("A02H_OPENED_VALUES_UNBOUND_IN_TRANSCRIPT")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def verify_basefold_iop(corrupt: str = "") -> dict[str, Any]:
    bb_p = (1 << 31) - (1 << 27) + 1
    m31_p = (1 << 31) - 1
    if corrupt == "babybear_prime":
        bb_p = bb_p + 2
    if bb_p != 2013265921 or m31_p != 2147483647:
        raise AssertionError("BASEFOLD_PRIME_FAIL")
    e8_lo, e8_hi = _exp_neg_int_bounds(8, 135)
    if corrupt == "exp_neg8":
        e8_hi = Decimal("0.0011")
    if not (e8_hi < Decimal("0.001") and Decimal("0.00033546") < e8_lo and e8_hi < Decimal("0.00033547")):
        raise AssertionError("BASEFOLD_EXP_NEG8_FAIL")
    for mu_v in range(0, 33):
        p2 = 1 << mu_v
        for c_v in (8, 12, 16, 32):
            n_v = c_v * p2
            lhs1 = 3 * mu_v + (n_v // 8)
            rhs1 = 2 * mu_v + n_v
            lhs2 = 3 * mu_v + 2 * (n_v // 8) + 1
            rhs2 = 2 * mu_v + 2 * n_v + 2
            if corrupt == "lean_spec_ineq" and mu_v == 20 and c_v == 8:
                lhs1 = rhs1 + 1
            if lhs1 > rhs1 or lhs2 > rhs2:
                raise AssertionError("BASEFOLD_SPEC_INEQ_FAIL")
    n_cw = 8 * (1 << 20)
    num_single_34 = 2 * 20 + n_cw
    if n_cw != 8388608 or num_single_34 != 8388648:
        raise AssertionError("BASEFOLD_CONCRETE_NUM_FAIL")
    out_fields: dict[str, tuple[str, str]] = {}
    for fname, p_val in (("BabyBear", bb_p), ("M31", m31_p)):
        b_lo, b_hi = _frac_bounds(Fraction(num_single_34, p_val), 135)
        _, e_hi = _frac_bounds(Fraction(num_single_34, p_val ** 4), 135)
        if not (b_lo > Decimal("0.0039") and e_hi < Decimal("1e-30")):
            raise AssertionError(f"BASEFOLD_FIELD_SCALE_FAIL: {fname}")
        out_fields[fname] = (_fmt_dn(b_lo, 6), _fmt_up(b_hi, 6))
    if out_fields["BabyBear"] != ("0.004166", "0.004167") or out_fields["M31"] != ("0.003906", "0.003907"):
        raise AssertionError(f"BASEFOLD_BRACKET_FAIL: {out_fields}")
    _, e100_hi = _exp_neg_int_bounds(100, 135)
    inv_2_144_lo, _ = _frac_bounds(Fraction(1, 1 << 144), 135)
    if not (e100_hi < inv_2_144_lo):
        raise AssertionError("BASEFOLD_EXP_NEG100_FAIL")
    return {"exp_neg8": (_fmt_dn(e8_lo, 8), _fmt_up(e8_hi, 8)), "fields": out_fields}


def verify_section_a02h(
    corrupt_witness: str = "",
    weaken_rule: str = "",
    corrupt_basefold: str = "",
) -> dict[str, Any]:
    assert len(PLONKY3_ADVISORIES) == 5

    def _reduce_32(vals: tuple[int, ...]) -> int:
        acc = 0
        for v in reversed(vals):
            acc = (acc << 32) + v
        return acc

    w_x = 123456789
    if _reduce_32((w_x,)) != _reduce_32((w_x, 1 if corrupt_witness == "reduce32" else 0, 0)):
        raise AssertionError("A02H_WITNESS_REDUCE32_FAIL")

    bb_p = 2013265921
    m31_p = 2147483647
    bb_a = 42
    bb_b = bb_a + (2 if corrupt_witness == "split32" else 3) * bb_p + (1 if corrupt_witness == "split32" else 0)
    m31_a = 77
    m31_b = m31_a + 5 * m31_p
    if bb_a == bb_b or (bb_b >> 31) == 0 or (bb_a % bb_p) != (bb_b % bb_p):
        raise AssertionError("A02H_WITNESS_SPLIT32_BB_FAIL")
    if m31_a == m31_b or (m31_b >> 31) == 0 or (m31_a % m31_p) != (m31_b % m31_p):
        raise AssertionError("A02H_WITNESS_SPLIT32_M31_FAIL")

    bn_limbs = 254 // 64
    bn_kept = bn_limbs * 64
    bn_dropped = 61 if corrupt_witness == "bn254" else (254 - bn_kept)
    if bn_limbs != 3 or bn_kept != 192 or bn_dropped != 62:
        raise AssertionError("A02H_WITNESS_BN254_FAIL")

    def _toy_perm(st: list[int]) -> list[int]:
        return [((st[i] * 17 + st[(i + 1) % 8] * 31 + i + 5) % m31_p) for i in range(8)]

    def _pfree_sponge(inp: list[int]) -> tuple[int, ...]:
        st = [0] * 8
        for idx in range(0, len(inp), 4):
            for j, v in enumerate(inp[idx:idx + 4]):
                st[j] = v
            st = _toy_perm(st)
        return tuple(st[:4])

    def _pad10_sponge(inp: list[int]) -> tuple[int, ...]:
        st = [0] * 8
        rem = len(inp) % 4
        full_end = len(inp) - rem
        for idx in range(0, full_end, 4):
            for j in range(4):
                st[j] = inp[idx + j]
            if idx + 4 == len(inp):
                st[4] = (st[4] + 1) % m31_p
            st = _toy_perm(st)
        if rem > 0 or len(inp) == 0:
            for j in range(rem):
                st[j] = inp[full_end + j]
            st[rem] = 1
            for j in range(rem + 1, 4):
                st[j] = 0
            st = _toy_perm(st)
        return tuple(st[:4])

    msg8 = [11, 22, 33, 44, 55, 66, 77, 88]
    st_after_8 = _toy_perm([55, 66, 77, 88] + _toy_perm([11, 22, 33, 44, 0, 0, 0, 0])[4:])
    msg9 = msg8 + [99]
    msg12 = msg8 + [99, st_after_8[1], st_after_8[2], st_after_8[3] + (1 if corrupt_witness == "sponge" else 0)]
    if _pfree_sponge(msg9) != _pfree_sponge(msg12) or _pad10_sponge(msg9) == _pad10_sponge(msg12):
        raise AssertionError("A02H_WITNESS_SPONGE_FAIL")

    c4 = 0 if corrupt_witness == "fri_deg" else 5
    evals_5 = [(1 + 2 * x + 3 * x * x + 4 * x ** 3 + c4 * x ** 4) % m31_p for x in range(5)]
    d1 = [(evals_5[i + 1] - evals_5[i]) % m31_p for i in range(4)]
    d2 = [(d1[i + 1] - d1[i]) % m31_p for i in range(3)]
    d3 = [(d2[i + 1] - d2[i]) % m31_p for i in range(2)]
    d4 = (d3[1] - d3[0]) % m31_p
    if d4 == 0 or d4 != (24 * c4) % m31_p:
        raise AssertionError("A02H_WITNESS_FRI_DEG_FAIL")

    if len(list(zip((101, 202, 303), (101,)))) == 3:
        raise AssertionError("A02H_WITNESS_FRI_SIZE_FAIL")

    comm = b"p3-pcs-merkle-commit-root"
    v1 = (1001).to_bytes(8, "little")
    v2 = (2002).to_bytes(8, "little")
    if hashlib.sha256(comm).digest() != hashlib.sha256(comm).digest() or hashlib.sha256(comm + v1).digest() == hashlib.sha256(comm + v2).digest():
        raise AssertionError("A02H_WITNESS_UNBOUND_OPEN_FAIL")

    tp = 0
    tn = 0
    corpus = data_a02h_corpus()
    for item in corpus:
        res = audit_rule_a02h(item["cfg"], weaken_rule=weaken_rule)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A02H_FP: {item['id']}")
            tn += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A02H_FN: {item['id']} -> {res}")
            tp += 1
    dup_base = dict(corpus[10]["cfg"])
    for dcfg, exp_f in (
        ({**dup_base, "pf_bits": 254, "digest_limbs": 3, "limb_bits": 64}, "A02H_DIGEST_HIGH_BIT_TRUNCATION"),
        ({**dup_base, "squeeze_radix_bits": 64, "target_field_bits": 31}, "A02H_NON_INJECTIVE_SQUEEZE_REDUCTION"),
    ):
        dres = audit_rule_a02h(dcfg, weaken_rule=weaken_rule)
        if dres["status"] != "CRITICAL" or exp_f not in dres["findings"]:
            raise AssertionError("A02H_DUPLEX_EDGE_FAIL")
    if tp != 9 or tn != 7:
        raise AssertionError("A02H_COUNTS_FAIL")
    bf = verify_basefold_iop(corrupt=corrupt_basefold)
    return {"tp": tp, "tn": tn, "basefold": bf}


# =============================================================================
# Section 4: Rule A11e (BCKL26 CKKS C2S) & Rules A14a-c (NIST PQC)
# =============================================================================

DT26_PSTAR_BLOB_B64 = (
    "eNrt1OUjHI7jwHE9ndN9cjrH5nC6m2nmGIdj2vTEqYk5pma6h+Ecpjc9w5lupvM0U/f7/hm/B5/X4/fjNxYWaVIA4cXQ9B9KirCC"
    "9TPIOfUd4eap2GOoKtLScwKHl6lnR6wZSEgY+rviHiuBXX47Qfntmd36DxCcMRbSjeJn8y4Xpl5XL/NrzHDbc9mbbAcBdlmP1Ff2"
    "hMxHVm91e3RezaTLkh+JQVjzvg9SDZnFtp58z9xpNcd72efmXq3jUhHSKZKFSfndgIy+DHTo/EpqyxSxhqZSUBG5pPZEX5kidCSI"
    "uALypaERWseIkaSx7/4DlTPVthNSvy+fZIF9dLoXUpSqDDBZTgcKqQ7e8z11pECGDVHpRs4d2HB9yx5y0WhL7104UCHrKFCuC6c9"
    "HE+1qJoj+KsPeDJ+/YrZLHLJE4D4Jj7Y1RhfcSL4NghEGVTURf2F1Yjtkde91N+HVtbEZuzfSWU5DTwljCPI6Rcjg0GHIHmlovPL"
    "yqrVG0eGEqJHRPoqL/1S3Aq/h5Legg1a2f2QBmnmszihFl5DqJ72LbsnDXe0hmINu+eowkYVIYZH7/e/OnPiSiZjo8UOfes6Kuer"
    "Nj8AGqd32BRk3fRW4AorEYLlDpi+lx9U/U28znsbCj7PT7fxaIyCPUnuslh2BT178TufodJmoQYNWsKBm3g2GAgbMVXWNtr2fU1t"
    "3cI+Zn4j8GxYvTtVSfJP286/cCaoGYCN6NgXCYQqPj/h2ftO76Vj2WrNgG+z+pTH4/ZqjM8FWJhA98wxaq380Tu2z8PxOcX04VmE"
    "WminPqFZ/6NtU7DKc3/FNu/Vmf1rX5QgEc/4mIk9pfBXTOnzJux6yCrz6AdysZnDlVWYWNInlOZFeETX3sCyP30mw7t33gOhgcaD"
    "3ipcTbl/KPUGNhaUxZR93AJHBQyVI+t/mK+Qt+02q4pqxB3MTpjoEbZi79WJeN6X1LomcqeubbhHAaSKE3GrmJmOVGqqNXxXGdCd"
    "HeleFrdvxxk3VEwSkVm6+bq4aUIfhOIMpWV3428cZLTbfi0K9ErLDLryTEfN5boQSTnQ621sJlpIiZy6DaZI//PXUyaNx4izaofs"
    "BEYqczy5N7uYXSeLg0l2eX61+HkgjDznHpYfH9KsvSNcLQm0YuNRTaOyzwVY6t9XGrksq1Jp8RrdMGM9PvN45vkXMnzVWfk+0O+p"
    "6dTtWn6EPbGtnCXntd4xccf4agf3TcfP7JbnqkGkSVwHCsbiiUlogeBmjbxp+0tw4F0bWki695uEVuIfO83WAOrZVrbH8a76PHrD"
    "pqVz+I2BPzJEYSSMdnrY6fhpUhEiQ/7j9IrtBW/9+9B3ZDOJ1vX8JZgecBfLD0CzBsKiaG3rAf5OKx1DaO/iGuro1qxfUp0F9/6Q"
    "ot8CHQikSZjounKXl66n4hUhUysjlayk8v9J8RfCm3afIidz3v5vJ70Nbcj9cfhjqRI4KahSe0Wo3Y2Z30g+pJKXr9zqgsj9zHZD"
    "s0BrwaX8VYrNDetbpSJZ+g2AQJy2QBzxpwQxo2DMYG3tfRy1McG84otu0+IUdAC/yGdJRddQjNIyAodg1j+PI7qv1QxXT1/5YlXA"
    "6uezxveyjj2IOsl+7OoRCWmkB/grHhU5y+1DSizO64X3PVb378Rn01mYuFcHXbMW1h+wZMdt3HDvBvoPowCPmYmyzTQo5xMHhf6U"
    "nKjZKZrLRvtQQXZFRit4x33DybboK6K6WesmVxI6bMkpEmTr5xSs7XoIY/LCdLeWJDiJa3IMx/eMRuYVniD3HBAOZEv4O/1QcbLF"
    "3yC3qSo/yBWdJUAjfZ7p0XS7BFN+laMENlSZ3qbfwSvLfCt65H25/l4Kib1l8CWbkO1czGoIt0hE45X8Rlhl9sqY49DhUywR4XPb"
    "4j0yQ5TOziZOrTp24txOj7bUwSuJXoTvvoCgeVllmFBAM6XT8qsXapd1hxS38y9mYo0EE2DQIueZ3pryeBQoP3vdD5mMkVk/zNk6"
    "XXPz7ImT+jIGlBjrT6eOO2wnXPL6m30UvJtBfVKXb2Q4J5F7d/z3+4lSi0s6AHz0v7+OtOKzmI+yRm0rv1/BH8fu5ZyI18eqXPls"
    "aBBY7NcAJdT9kCwv/iZhxnOWsNDXuC/Yw/oaFeBRvCvJvvwo2Y4uqjg1Np6f7ECJGiZek6KN41VPVkIu18Nl1xN+yfG93vAe6EXH"
    "d6k1s670UOaAOVcvp8p2EU44o1BhcNfG3nrX0Wf213jC+ZkkXmZAV2x3CvftnHe0XV86f1tH/ElgWvDItwTpvsX9nleWJS24jguO"
    "Fx04Cw3WjBv1sG3jpYNuDnuO/61ic9lK099abah+Kl3ARFAhYif7tvaBVZELjZDly43ykZrHnWLT7o2sLfPMrAs+s7mz/xssb28V"
    "FvoNBArFrSwiwK9p6c3T/HITckx2fHR6LlXxHVwlPOS/xGpkungfgzBdJCnm8rdpCKdh//yH3A+oMW8NMxhDs/LnseFRMmV0NQbD"
    "OQMdolehch4kCbhJA3JIUrMoi9b3WLflDXU1267IvIsUdiNIlzhKdl8HmCa3nVb6maXM6obLQYpLeXTcMp7Iep0oiBPmRJRmjpOZ"
    "Rb1PfRu4Ec/EsR/plvaSWJ9wcjj5klnXZFio93F2knR8N3jqCqMbKE691a397Q158dNIUSneZ9Gg6zc8xZuSehk0QtC3xSqGJsY6"
    "r/NgF3KFmS2ymcT6ONHkXZCb8AFFgeHCnTuFrqmBON1oQUoOcVTn3eeOwlp8sX5w1jmgL0yAmpkXeAwKiuyjIgz6eACTGyTqRffX"
    "rAR+UM89STc2kepaU3IMlvNQ2Fyr6J9dFcgFtLkFVjzYoe18HxW8TxCP3G57a5yifpp0fvX0YuwLNrakIXhceIfb+TfdLr2ebiy2"
    "4Wlbbu/hIC8a1fUWvmg9yuuhjsVDfuEbn/crnYBxhGdBlIQCqCPEmzSofq4tw619qQc8EFNE+6QddfpdLgfz0Z3bHpK1Y5XRMJZY"
    "2b06lxTYeH5QxrtCB7rLgJyVoskn9PC1GVjsea65YUfyWodTEyF79l6M+dVSV9o5yWR/Ze4JkBeyKJBD4v059+ZPp7zalD3ZJdH5"
    "Pv/u3Hy7Q2Bwu38daeJN9XlxPu6lweTIyU+KSPiHE6cYF3w6QlgI/d1o3ylOuuTMC2i+jXP22YJfGKtLAV2iFNcSAjLjIEsdgXot"
    "WtFHAigAaKjzpdHergJU7Yx4tFbUrnZxeqa1PcccCBZXWUIJZCYJZPni2DEXnDdLU1zPa9V+WuCOtKkx3qa0OZ1ZnAZ2ZdrpZaB2"
    "GA4vSy7W2zyv3wTx0LFjKnJDpO8yYs0zZAQOLwOOYpr8t0FxKV9oRfeJz2/fUqqDLtbooBC68Rd9ChoBzREiv7Q4Jn4yJxlhRQfP"
    "ZpiVd5RGpgfEQmwIv6z/vbgZMKcuQr7JGZ95U0Q6z2HYHlDF6AQ7GGsdu5X5+JkogTMjuoHkt9Ts0ZAzAbaOi5IXI75lnyxpSkF3"
    "fhNswZMvP9CuPQblnDZrfSeU1Orj9aOam+3w59XXqChcuZbNcZVfO3X7WpvY5y/bQkxoN02zig1g0HtOO8WbI/vo1ZjfEUvJxtp3"
    "G1WuMy/bjMMSjc5I1weSX2vFpfCHysMNCdAJh3GgcKSzVfBGQfbCa9SCCiTqdEw/hN+WFA9aTDKFpu+Azf1McBtmsU4JizqKdbG/"
    "PVzIoi8YChwP764Cz18/Uy28V0l5HkDhCBaMToOHwLDMhfN3nwTjjSDq8tKDmtN30hruiy6qUqdNuj8BIyNR/CZWkq7+MOW2tcbo"
    "Bj5hoC7AciyvSq/6SPTmeoSOCriTm73k9xvC3lPK6SeuxTKdJYKWz/fyzm2PylG6xqSC21mAu4o5/DfavtdPbd2+z1pAXQY6dOJ+"
    "PGWZKHmzKrQjPHjDaGWNS0JVF0FbhIcXmVRDg9oKtnXH8xIiX759pSVe9p7AaMjEAMOY+GN7PAgDXd7Se1tdfqqXo2vmomD+d7w2"
    "6ugi0ygup+dKBtczvXWykJkBymiBX9VQ0o6I1PbujElOyGlMV4iKY08rBSxgg0ebbktHqsZAGs9FGdqLhVppnybgD5Gxj1K3BHLu"
    "fGq2rizrU2Q8RHo8eMOrIlsKTWunbqQSpRgYUUvyi3V/ph0LLbh41BanjKNtv0heci62qnMS35xp+YTLfqK1nP3BMZgsFacDI2QS"
    "YoieORw0ZnjL6n4U7PgitKFp884DOtACbjtLTEVNTIGS6ZkZXXuxKL4sH5l4JbHXoywm7AKt9+fPHIm5VtTuH/tePLNJvXtDEabV"
    "Ziz6GTgNN3s4JhZmKkTe50bL1Evd1VKniw0t5uQRTtnyuH3M2PRX9G+/p/cuMSI9qdc/+Ag28N0l+TeWndeoaQ2yCdugKBS+Jaoc"
    "LnUCqZmXW/Q0Ip6kDtunAzlD8IuJyRTexGTY1faxDuDmviPBQ+aj8AXLxXTAW9eLSmdcy75k85qJxAularVwMImm81sqZvqefOVy"
    "/Y0UuK0ALTKDUY4iII7FovmB97o8bmSq34q4RVFlHdAfYOMfOLrR79ANGdVcSQ8TgSpAMd0dUG39ObWKl0lNKvI9nwgotcNYMlFB"
    "JfE11yM5gYIJ2CnYHMOO2gtiVlGx6t4OpdZvMEWYEaVcFPsMpN7KtP8IOCxKbxSDHYRPAq2ryjyCC/HKc79PXIfMBWGbmscihq8L"
    "hkwJ9ZHYi4s2cDFhxpG9TQPkysN92b5bjOdHppZhwypHabUg3bZpxjcGQGXdry/vr3sUUECxtM8BFvUS5zsE5NIZRl9hfNJmpUm6"
    "ZLP5GRDbG4Z3u2OSnWj3ThYDTAzAAnK3V1UfExSzUpvgLO/G1EAgcD1yNfpVSKLtr9K/fvR1Ckdf8q/2/WqOKLhVWlwi74H6frdK"
    "DSC55IU9zfB5ndUTx2K5J+mdk/adseLmghYLmvWnE2iPdKYZ68ErroCGTT8S+emzs6hjdwVEGIB7+UW2sDsfg4C/zx70aq5/kvis"
    "IqmM5d6icXK21MgD20LS8jsC/WKZWSp0gFATO6fgZ2XON7t93+Ro+482bC67zC8KJoo1NYE5vsq0WFvugZ2fQgiJM58+43qS4a5K"
    "Lk8OV/kg+WXNdD1uqmwZ/kf/PPNDt0aaZs9c1hjNYyKT8XU15W3jCNgWz5vCGm6i+INUUW6wmzh8uvYxdUfet3+TCw3W+vipmcco"
    "7cR4X5JBKH51aNK5N9UMBsafl6kBUXGrLrN7NDJioIXYx/5mw/GoTKno76hYskL6Mp0p1sTNLEHKx7N//iJ1PXeWhQz9X7q5h+3y"
    "MfXg0GvvGznLlsJM5Dlo0ccFDqnqI28fnUE0voq15BFZtOoXPoYGsyqekaha4Az3aHBoQKvZ/wT85vZnhmPkM2Kl9Pa3hVKrzLIm"
    "yjbW4oes50B0Gnryca+bnNAaz1eY+vEoLnd+U/0YknJ9hv+aQwFwvu+7D12vCBahTL2Zy6eTDsqboI1VWEST/9NWZ+x4aSQbIYIX"
    "4iNAczpdk2WkvO1I4f5DVKsHrGZlwmWgeYVnmJgisArsDol06YSBkmQm2H9nlhI6wmxXX0s/PYcuuq52z4lNV/eXqREssLZsScTY"
    "fKjbfqs290hFDDDE9hxSpfogPrBXt5DIiw7ZZJfR0Fqm4Og70vAqmyTyDzlkHZ6pcDA+FOiFkIVeZ+0Suu2wwqOwgCyFnbFNa2SP"
    "loXf3+Eqv7Fs/HAv1GPdOt4NFIiyGJ8yBk+SUmQfwZRmFbQ56G/neb9NopED39TyT9nO+2l+eNunT/h+7+44CE3kttgyfZorgctI"
    "G53G8VKXk4Sd0Zm/i7nvU3oy8pk867UpUbfkDIwv0PiyInJ/nuvwEfh370sSluEv1kWKQW9KZLNg1nPTVmJmCHsVNLx0yBHpNw3S"
    "YUMe0Itd9uQE5fWpH9LIczw4i85y49puR5/8YWTcgMb8I198/VmGVTqdiM/P0qGsmFo5zVXp9n5u834mcQqyaBjFbNykc6OHkCtI"
    "NmcVJeEFAXz4reXhCM2mf4I4QmsUXzcgtFoJH4zUKJ/ri4p3FmDBIdFa+zVIsaW0d3O3lOoWWiRx5PQvt1knxV5tBTBTTI9N9VoE"
    "PKwVB08u2HcSkBQCsqqTi/6pFxW6WsOUFLJhB9FdQWNOP0WP0xgnJHxkI30AjASCqyZLotHm4z7+vRGx2CC6IIy12bnuxH6HRvIf"
    "FD/TahLX+5MfVysnGNQ2lsNgDD3993DzaeJHYfv5IZ+/bfOtfa7d3BFJ7Tf22VCqtF14iqV+D8S9ZHBTPNoJolXG8yo8zzOkcY2x"
    "Nn9WSaG5qJFTbqhECi9o4MagW0LCGbBdVYVdQPkUYM+6F8HuUi/rpEmt2EaUceqH2fvVVjaEMd4ZfjoayzaBAKQJttY+Q4lJ4bwe"
    "92ID13d9C8+VBHryQwOeHWTxeTEIkdApb/mL+a1sOA3pUsO6AniFtnYvlR4B0+g3v4HwWPORFbemnlfzgZ4/gqboWMBV12ZzwdhZ"
    "SfSqqHI0zor9vvDVEz79BaMmFiZq5weGxvxGab7gkKPlcdBFJaxBkbL654VgftG+IfMHOlFqDA3QMkdN24Vd0Z0/ZtiVj5A2DiF+"
    "XupQ9StD+htnGD/byaxrKJdu7VLWQqrivqaTEqjZJoUj97xzYRz3IeSIrHyBBVH/8nz5WFE0zy6eI2C9Xj/v21L2i4g7iSGFlqMW"
    "ae1BsZPZmnvtkCkqbIe6/W8VlyPTiD9B4MNH3pDR7YgkaVdsrP/85z//+c//R/8Ht3LZ0w=="
)


def _int_to_dec_str(n: int) -> str:
    if n < 0:
        raise ValueError("INT_TO_DEC_NEG")
    if n == 0:
        return "0"
    chunks: list[str] = []
    base = 10 ** 1000
    cur = n
    while cur > 0:
        cur, rem = divmod(cur, base)
        chunks.append(f"{rem:01000d}" if cur > 0 else str(rem))
    return "".join(reversed(chunks))


def _decode_dt26_rational(blob_b64: str) -> tuple[int, int]:
    raw = zlib.decompress(base64.b64decode(blob_b64.encode("ascii")))
    n_len = int.from_bytes(raw[:4], "big")
    return int.from_bytes(raw[4:4 + n_len], "big"), int.from_bytes(raw[4 + n_len:], "big")


def data_a11e_corpus() -> tuple[dict[str, Any], ...]:
    base = {
        "integrity_mode": "piop_ccv26b",
        "dropped_prime_side_check": True,
        "rational_remainder_bounded": True,
        "public_c2s_rotkeys_exposed": True,
        "external_validity_reaction_observable": False,
        "standardized_constant_response": True,
        "verifiable_fhe_integrity_enforced": True,
        "client_logit_range_check_leaks_bit": False,
        "reaction_rate_limiting_mode": False,
        "fresh_cipher_rerand_detection_relied_on": False,
        "ring_dim_n": 16384,
        "secret_hamming_weight": 128,
    }
    return (
        {"id": "a11e_vuln_c2s_1bit_reaction_exposed", "expected_clean": False, "expected_rule": "A11E_CKKS_C2S_REACTION_ORACLE_EXPOSED", "cfg": {**base, "integrity_mode": "none", "verifiable_fhe_integrity_enforced": False, "external_validity_reaction_observable": True, "standardized_constant_response": False}},
        {"id": "a11e_vuln_reaction_budget_unbounded", "expected_clean": False, "expected_rule": "A11E_CKKS_REACTION_BUDGET_UNBOUNDED", "cfg": {**base, "integrity_mode": "none", "verifiable_fhe_integrity_enforced": False, "external_validity_reaction_observable": True, "standardized_constant_response": False, "reaction_rate_limiting_mode": True, "max_reactions_per_key": 32768}},
        {"id": "a11e_vuln_rerand_log_detector_bypass", "expected_clean": False, "expected_rule": "A11E_CKKS_REACTION_BUDGET_UNBOUNDED", "cfg": {**base, "integrity_mode": "none", "verifiable_fhe_integrity_enforced": False, "external_validity_reaction_observable": True, "standardized_constant_response": False, "reaction_rate_limiting_mode": True, "max_reactions_per_key": 64, "fresh_cipher_rerand_detection_relied_on": True}},
        {"id": "a11e_vuln_client_logit_range_leak", "expected_clean": False, "expected_rule": "A11E_CKKS_SLOT_MARGIN_ORACLE_UNMITIGATED", "cfg": {**base, "integrity_mode": "none", "verifiable_fhe_integrity_enforced": False, "external_validity_reaction_observable": False, "client_logit_range_check_leaks_bit": True}},
        {"id": "a11e_vuln_a11d_missing_side_check", "expected_clean": False, "expected_rule": "A11E_A11D_COMPAT_OR_INVALID_TYPE", "cfg": {**base, "dropped_prime_side_check": False}},
        {"id": "a11e_vuln_unknown_mode_fail_closed", "expected_clean": False, "expected_rule": "A11E_A11D_COMPAT_OR_INVALID_TYPE", "cfg": {**base, "integrity_mode": "unknown_fhe_mode"}},
        {"id": "a11e_clean_ccv26b_verifiable_fhe", "expected_clean": True, "expected_rule": "NONE", "cfg": dict(base)},
        {"id": "a11e_clean_standardized_constant_resp", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "integrity_mode": "none", "verifiable_fhe_integrity_enforced": False, "external_validity_reaction_observable": False, "standardized_constant_response": True}},
        {"id": "a11e_clean_no_public_c2s_rotkeys", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "integrity_mode": "none", "verifiable_fhe_integrity_enforced": False, "public_c2s_rotkeys_exposed": False, "external_validity_reaction_observable": True, "standardized_constant_response": False}},
        {"id": "a11e_clean_strict_subthreshold_budget", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "integrity_mode": "none", "verifiable_fhe_integrity_enforced": False, "external_validity_reaction_observable": True, "standardized_constant_response": False, "reaction_rate_limiting_mode": True, "max_reactions_per_key": 16, "fresh_cipher_rerand_detection_relied_on": False}},
        {"id": "a11e_clean_vcca_ciphertext_auth", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "integrity_mode": "vcca_authenticated", "verifiable_fhe_integrity_enforced": True, "external_validity_reaction_observable": True, "standardized_constant_response": False}},
        {"id": "a11e_clean_client_mac_a11d_compat", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "integrity_mode": "client_mac", "verifiable_fhe_integrity_enforced": True, "external_validity_reaction_observable": False}},
    )


def audit_rule_a11e(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        return {"status": "CRITICAL", "findings": ["A11E_A11D_COMPAT_OR_INVALID_TYPE"]}
    imode = cfg.get("integrity_mode")
    if imode not in ("piop_ccv26b", "piop_ccv26", "vcca_authenticated", "client_mac", "none"):
        if weaken_rule != "A11E_A11D_COMPAT_OR_INVALID_TYPE":
            findings.append("A11E_A11D_COMPAT_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if imode in ("piop_ccv26b", "piop_ccv26"):
        if cfg.get("dropped_prime_side_check") is not True or cfg.get("rational_remainder_bounded") is not True:
            if weaken_rule != "A11E_A11D_COMPAT_OR_INVALID_TYPE":
                findings.append("A11E_A11D_COMPAT_OR_INVALID_TYPE")
    v_fhe = cfg.get("verifiable_fhe_integrity_enforced") is True and imode != "none"
    pub_c2s = cfg.get("public_c2s_rotkeys_exposed") is not False
    ext_obs = cfg.get("external_validity_reaction_observable") is not False
    std_resp = cfg.get("standardized_constant_response") is True
    rate_lim = cfg.get("reaction_rate_limiting_mode") is True
    if pub_c2s and not v_fhe:
        if cfg.get("client_logit_range_check_leaks_bit") is True and weaken_rule != "A11E_CKKS_SLOT_MARGIN_ORACLE_UNMITIGATED":
            findings.append("A11E_CKKS_SLOT_MARGIN_ORACLE_UNMITIGATED")
        if ext_obs and not std_resp:
            if rate_lim:
                cap = cfg.get("max_reactions_per_key")
                h_wt = cfg.get("secret_hamming_weight")
                n_ring = cfg.get("ring_dim_n")
                if (
                    isinstance(cap, bool) or not isinstance(cap, int) or cap <= 0
                    or isinstance(h_wt, bool) or not isinstance(h_wt, int) or h_wt <= 0
                    or isinstance(n_ring, bool) or not isinstance(n_ring, int) or n_ring <= 0
                    or cap >= h_wt or cap >= n_ring
                    or cfg.get("fresh_cipher_rerand_detection_relied_on") is True
                ):
                    if weaken_rule != "A11E_CKKS_REACTION_BUDGET_UNBOUNDED":
                        findings.append("A11E_CKKS_REACTION_BUDGET_UNBOUNDED")
            elif weaken_rule != "A11E_CKKS_C2S_REACTION_ORACLE_EXPOSED":
                findings.append("A11E_CKKS_C2S_REACTION_ORACLE_EXPOSED")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def data_a14a_corpus() -> tuple[dict[str, Any], ...]:
    base = {"mlkem_param_set": "ML-KEM-768", "modulus_q": 3329, "decode_bits": 12, "reject_ge_q": True, "silent_mod_q_on_decode": False, "checked_bound": 3329}
    return (
        {"id": "a14a_vuln_off_by_one_3330", "expected_clean": False, "expected_rule": "A14A_FIPS203_NONCANON_BOUND_MISMATCH", "cfg": {**base, "checked_bound": 3330}},
        {"id": "a14a_vuln_silent_mod_reduce", "expected_clean": False, "expected_rule": "A14A_FIPS203_SILENT_MOD_REDUCTION", "cfg": {**base, "reject_ge_q": False, "silent_mod_q_on_decode": True}},
        {"id": "a14a_vuln_unchecked_bytedecode12", "expected_clean": False, "expected_rule": "A14A_FIPS203_MISSING_MODULUS_CHECK", "cfg": {**base, "reject_ge_q": False, "silent_mod_q_on_decode": False}},
        {"id": "a14a_vuln_wrong_decode_width_11", "expected_clean": False, "expected_rule": "A14A_FIPS203_INVALID_PARAM_OR_TYPE", "cfg": {**base, "decode_bits": 11}},
        {"id": "a14a_vuln_unknown_param_set", "expected_clean": False, "expected_rule": "A14A_FIPS203_INVALID_PARAM_OR_TYPE", "cfg": {**base, "mlkem_param_set": "ML-KEM-999"}},
        {"id": "a14a_clean_mlkem_512_sec72", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "mlkem_param_set": "ML-KEM-512"}},
        {"id": "a14a_clean_mlkem_768_sec72", "expected_clean": True, "expected_rule": "NONE", "cfg": dict(base)},
        {"id": "a14a_clean_mlkem_1024_sec72", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "mlkem_param_set": "ML-KEM-1024"}},
        {"id": "a14a_clean_mlkem_768_explicit_3328", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "checked_bound": 3329, "max_accepted": 3328}},
        {"id": "a14a_clean_mlkem_512_explicit_3328", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "mlkem_param_set": "ML-KEM-512", "max_accepted": 3328}},
    )


def audit_rule_a14a(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        return {"status": "CRITICAL", "findings": ["A14A_FIPS203_INVALID_PARAM_OR_TYPE"]}
    pset, q_val, dbits = cfg.get("mlkem_param_set"), cfg.get("modulus_q"), cfg.get("decode_bits")
    if pset not in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024") or isinstance(q_val, bool) or q_val != 3329 or isinstance(dbits, bool) or dbits != 12:
        if weaken_rule != "A14A_FIPS203_INVALID_PARAM_OR_TYPE":
            findings.append("A14A_FIPS203_INVALID_PARAM_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if cfg.get("silent_mod_q_on_decode") is True and weaken_rule != "A14A_FIPS203_SILENT_MOD_REDUCTION":
        findings.append("A14A_FIPS203_SILENT_MOD_REDUCTION")
    if cfg.get("reject_ge_q") is not True and weaken_rule != "A14A_FIPS203_MISSING_MODULUS_CHECK":
        findings.append("A14A_FIPS203_MISSING_MODULUS_CHECK")
    cb = cfg.get("checked_bound")
    if (isinstance(cb, bool) or cb != 3329) and weaken_rule != "A14A_FIPS203_NONCANON_BOUND_MISMATCH":
        findings.append("A14A_FIPS203_NONCANON_BOUND_MISMATCH")
    ma = cfg.get("max_accepted", 3328)
    if (isinstance(ma, bool) or ma != 3328) and weaken_rule != "A14A_FIPS203_NONCANON_BOUND_MISMATCH":
        findings.append("A14A_FIPS203_NONCANON_BOUND_MISMATCH")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def data_a14b_corpus() -> tuple[dict[str, Any], ...]:
    base = {
        "scheme": "ML-KEM-768", "claimed_neglog2_num": 16481, "claimed_neglog2_den": 100,
        "rom_cbd_abstraction_disclosed": True, "claims_fixed_shake_equivalence": False,
        "claims_exact_dfr": False, "claims_adaptive_delta_correctness": False,
        "claims_new_ind_cca": False, "bit0_safe_hi": 832, "bit1_safe_hi": 831,
    }
    return (
        {"id": "a14b_vuln_uncertified_164_82", "expected_clean": False, "expected_rule": "A14B_DT26_UNCERTIFIED_DFR_EXPONENT", "cfg": {**base, "claimed_neglog2_num": 16482, "claimed_neglog2_den": 100}},
        {"id": "a14b_vuln_fixed_shake_overclaim", "expected_clean": False, "expected_rule": "A14B_DT26_SCOPE_OVERCLAIM", "cfg": {**base, "claims_fixed_shake_equivalence": True}},
        {"id": "a14b_vuln_adaptive_overclaim", "expected_clean": False, "expected_rule": "A14B_DT26_SCOPE_OVERCLAIM", "cfg": {**base, "claims_adaptive_delta_correctness": True}},
        {"id": "a14b_vuln_exact_dfr_overclaim", "expected_clean": False, "expected_rule": "A14B_DT26_SCOPE_OVERCLAIM", "cfg": {**base, "claims_exact_dfr": True}},
        {"id": "a14b_vuln_bit1_safe_region_off_by_one", "expected_clean": False, "expected_rule": "A14B_DT26_BIT_SAFE_REGION_MISMATCH", "cfg": {**base, "bit1_safe_hi": 832}},
        {"id": "a14b_clean_dt26_164_81_rom_cbd", "expected_clean": True, "expected_rule": "NONE", "cfg": dict(base)},
        {"id": "a14b_clean_dt26_164_80_fips_scale", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "claimed_neglog2_num": 824, "claimed_neglog2_den": 5}},
        {"id": "a14b_clean_dt26_164_00_conservative", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "claimed_neglog2_num": 164, "claimed_neglog2_den": 1}},
        {"id": "a14b_clean_dt26_160_00_conservative", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "claimed_neglog2_num": 160, "claimed_neglog2_den": 1}},
        {"id": "a14b_clean_dt26_80_00_provable_scale", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "claimed_neglog2_num": 80, "claimed_neglog2_den": 1}},
    )


def audit_rule_a14b(cfg: dict[str, Any], n_star: int, d_star: int, weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict) or cfg.get("scheme") != "ML-KEM-768":
        return {"status": "CRITICAL", "findings": ["A14B_DT26_INVALID_SCHEME_OR_TYPE"]}
    num_e, den_e = cfg.get("claimed_neglog2_num"), cfg.get("claimed_neglog2_den")
    if isinstance(num_e, bool) or not isinstance(num_e, int) or num_e <= 0 or isinstance(den_e, bool) or not isinstance(den_e, int) or den_e <= 0 or den_e > 100:
        return {"status": "CRITICAL", "findings": ["A14B_DT26_INVALID_SCHEME_OR_TYPE"]}
    g_nd = math.gcd(num_e, den_e)
    rn, rd = num_e // g_nd, den_e // g_nd
    if (n_star ** rd) * (1 << rn) > (d_star ** rd) and weaken_rule != "A14B_DT26_UNCERTIFIED_DFR_EXPONENT":
        findings.append("A14B_DT26_UNCERTIFIED_DFR_EXPONENT")
    if (
        cfg.get("rom_cbd_abstraction_disclosed") is not True
        or cfg.get("claims_fixed_shake_equivalence") is not False
        or cfg.get("claims_exact_dfr") is not False
        or cfg.get("claims_adaptive_delta_correctness") is not False
        or cfg.get("claims_new_ind_cca") is not False
    ) and weaken_rule != "A14B_DT26_SCOPE_OVERCLAIM":
        findings.append("A14B_DT26_SCOPE_OVERCLAIM")
    b0_hi, b1_hi = cfg.get("bit0_safe_hi"), cfg.get("bit1_safe_hi")
    b0_lo, b1_lo = cfg.get("bit0_safe_lo", -832), cfg.get("bit1_safe_lo", -832)
    if (
        isinstance(b0_hi, bool) or b0_hi != 832 or isinstance(b1_hi, bool) or b1_hi != 831
        or isinstance(b0_lo, bool) or b0_lo != -832 or isinstance(b1_lo, bool) or b1_lo != -832
    ) and weaken_rule != "A14B_DT26_BIT_SAFE_REGION_MISMATCH":
        findings.append("A14B_DT26_BIT_SAFE_REGION_MISMATCH")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def data_a14c_corpus() -> tuple[dict[str, Any], ...]:
    base = {
        "scheme": "ML-DSA-44", "publication_mode": "w5_hardened_private_staging",
        "private_staging_buffer": True, "caller_buffer_untouched_before_release": True,
        "dual_independent_tokens": True, "masked_copy_on_release": True,
        "sentinel_length_on_reject": True, "disassembly_reverified_for_toolchain": True,
    }
    return (
        {"id": "a14c_vuln_w1_direct_buffer", "expected_clean": False, "expected_rule": "A14C_MLDSA_NO_PRIVATE_STAGING", "cfg": {**base, "publication_mode": "w1_direct_buffer", "private_staging_buffer": False, "caller_buffer_untouched_before_release": False}},
        {"id": "a14c_vuln_w5_single_branch_checked", "expected_clean": False, "expected_rule": "A14C_MLDSA_SINGLE_CHECK_RELEASE_DECISION", "cfg": {**base, "publication_mode": "w5_checked_single_branch", "dual_independent_tokens": False, "masked_copy_on_release": False}},
        {"id": "a14c_vuln_w6e_xor_masked_in_place", "expected_clean": False, "expected_rule": "A14C_MLDSA_NO_PRIVATE_STAGING", "cfg": {**base, "publication_mode": "w6e_masked_in_place", "private_staging_buffer": False, "caller_buffer_untouched_before_release": False}},
        {"id": "a14c_vuln_missing_sentinel_or_mask", "expected_clean": False, "expected_rule": "A14C_MLDSA_UNMASKED_COPY_OR_SENTINEL", "cfg": {**base, "masked_copy_on_release": False, "sentinel_length_on_reject": False}},
        {"id": "a14c_vuln_unverified_compiler_rebuild", "expected_clean": False, "expected_rule": "A14C_MLDSA_TOOLCHAIN_DISASM_UNVERIFIED", "cfg": {**base, "disassembly_reverified_for_toolchain": False}},
        {"id": "a14c_clean_w5_hardened_rv32_o2", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "target_isa": "RV32IMC", "opt_flag": "-O2"}},
        {"id": "a14c_clean_w5_hardened_rv32_os", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "target_isa": "RV32IMC", "opt_flag": "-Os"}},
        {"id": "a14c_clean_w5_hardened_cm3_o2", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "target_isa": "Cortex-M3", "opt_flag": "-O2"}},
        {"id": "a14c_clean_w5_hardened_cm3_os", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "target_isa": "Cortex-M3", "opt_flag": "-Os"}},
        {"id": "a14c_clean_w5_hardened_mldsa65", "expected_clean": True, "expected_rule": "NONE", "cfg": {**base, "scheme": "ML-DSA-65"}},
    )


def audit_rule_a14c(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict) or cfg.get("scheme") not in ("ML-DSA-44", "ML-DSA-65", "ML-DSA-87"):
        return {"status": "CRITICAL", "findings": ["A14C_MLDSA_INVALID_SCHEME_OR_TYPE"]}
    pmode = cfg.get("publication_mode")
    if pmode is not None and pmode != "w5_hardened_private_staging":
        if pmode in ("w1_direct_buffer", "w6e_masked_in_place"):
            if weaken_rule != "A14C_MLDSA_NO_PRIVATE_STAGING":
                findings.append("A14C_MLDSA_NO_PRIVATE_STAGING")
        elif pmode == "w5_checked_single_branch":
            if weaken_rule != "A14C_MLDSA_SINGLE_CHECK_RELEASE_DECISION":
                findings.append("A14C_MLDSA_SINGLE_CHECK_RELEASE_DECISION")
        else:
            findings.append("A14C_MLDSA_INVALID_SCHEME_OR_TYPE")
    if cfg.get("private_staging_buffer") is not True or cfg.get("caller_buffer_untouched_before_release") is not True:
        if weaken_rule != "A14C_MLDSA_NO_PRIVATE_STAGING" and "A14C_MLDSA_NO_PRIVATE_STAGING" not in findings:
            findings.append("A14C_MLDSA_NO_PRIVATE_STAGING")
    if cfg.get("dual_independent_tokens") is not True:
        if weaken_rule != "A14C_MLDSA_SINGLE_CHECK_RELEASE_DECISION" and "A14C_MLDSA_SINGLE_CHECK_RELEASE_DECISION" not in findings:
            findings.append("A14C_MLDSA_SINGLE_CHECK_RELEASE_DECISION")
    if (cfg.get("masked_copy_on_release") is not True or cfg.get("sentinel_length_on_reject") is not True) and weaken_rule != "A14C_MLDSA_UNMASKED_COPY_OR_SENTINEL":
        findings.append("A14C_MLDSA_UNMASKED_COPY_OR_SENTINEL")
    if cfg.get("disassembly_reverified_for_toolchain") is not True and weaken_rule != "A14C_MLDSA_TOOLCHAIN_DISASM_UNVERIFIED":
        findings.append("A14C_MLDSA_TOOLCHAIN_DISASM_UNVERIFIED")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def verify_section_a11e_a14(
    corrupt_bckl_ratio: bool = False,
    weaken_a11e: str = "",
    corrupt_fips_bound: bool = False,
    weaken_a14a: str = "",
    corrupt_dt26: str = "",
    weaken_a14b: str = "",
    corrupt_fp26: bool = False,
    weaken_a14c: str = "",
) -> dict[str, Any]:
    # 1. BCKL26 outward Decimal(135) entropy ratios
    ln2_lo, ln2_hi = _ln_1_to_2_bounds(Decimal(2), Decimal(2), 135)
    ln15_lo, ln15_hi = _ln_1_to_2_bounds(Decimal("1.5"), Decimal("1.5"), 135)
    with localcontext() as ctx:
        ctx.prec = 135
        ctx.rounding = ROUND_FLOOR
        ln3_lo = _add_lo(ctx, Decimal(ln2_lo), Decimal(ln15_lo))
        ln3_hi = _add_hi(ctx, Decimal(ln2_hi), Decimal(ln15_hi))
        log2_3_lo = _div_lo(ctx, ln3_lo, Decimal(ln2_hi))
        log2_3_hi = _div_hi(ctx, ln3_hi, Decimal(ln2_lo))
        r2_lo = _div_lo(ctx, Decimal(2), log2_3_hi)
        r2_hi = _div_hi(ctx, Decimal(2), log2_3_lo)
        den3_hi = _mul_hi(ctx, Decimal(3), log2_3_hi)
        den3_lo = _mul_lo(ctx, Decimal(3), log2_3_lo)
        avg_lo = _div_lo(ctx, Decimal(5), den3_hi)
        avg_hi = _div_hi(ctx, Decimal(5), den3_lo)
    if corrupt_bckl_ratio:
        r2_hi = Decimal("2.01")
    if not (
        Decimal("1.584962") < log2_3_lo and log2_3_hi < Decimal("1.584963")
        and Decimal("1.261859") < r2_lo and r2_hi < Decimal("1.261860") and r2_hi < Decimal(2)
        and Decimal("1.051549") < avg_lo and avg_hi < Decimal("1.051550")
    ):
        raise AssertionError("BCKL26_ENTROPY_BOUND_FAIL")

    tp_a11e = tn_a11e = 0
    for item in data_a11e_corpus():
        res = audit_rule_a11e(item["cfg"], weaken_rule=weaken_a11e)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A11E_FP: {item['id']}")
            tn_a11e += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A11E_FN: {item['id']} -> {res}")
            tp_a11e += 1
    if tp_a11e != 6 or tn_a11e != 6:
        raise AssertionError("A11E_COUNTS_FAIL")

    # 2. A14a FIPS 203 exhaustive 4,096 check + 10 contracts
    canon_ok = noncanon_rej = 0
    alias_set: set[int] = set()
    lim = 3330 if corrupt_fips_bound else 3329
    for xv in range(4096):
        if xv < lim:
            canon_ok += 1
        else:
            noncanon_rej += 1
            alias_set.add(xv - 3329)
    if canon_ok != 3329 or noncanon_rej != 767 or len(alias_set) != 767 or min(alias_set) != 0 or max(alias_set) != 766:
        raise AssertionError("A14A_EXHAUSTIVE_4096_FAIL")
    tp_a14a = tn_a14a = 0
    for item in data_a14a_corpus():
        res = audit_rule_a14a(item["cfg"], weaken_rule=weaken_a14a)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A14A_FP: {item['id']}")
            tn_a14a += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A14A_FN: {item['id']} -> {res}")
            tp_a14a += 1
    if tp_a14a != 5 or tn_a14a != 5:
        raise AssertionError("A14A_COUNTS_FAIL")

    # 3. A14b DT26 exact reduced rational P_* = N_*/D_* + outward Decimal(135) + 10 contracts
    n_star, d_star = _decode_dt26_rational(DT26_PSTAR_BLOB_B64)
    if corrupt_dt26 == "gcd_2":
        n_star *= 2
        d_star *= 2
    if math.gcd(n_star, d_star) != 1:
        raise AssertionError("DT26_NOT_REDUCED")
    n_str = _int_to_dec_str(n_star)
    d_str = _int_to_dec_str(d_star)
    can_sha = hashlib.sha256((n_str + "/" + d_str).encode("ascii")).hexdigest()
    if (
        len(n_str) != 7735 or len(d_str) != 7785
        or n_star.bit_length() != 25695 or d_star.bit_length() != 25860
        or can_sha != "46bcd82e73b61b2d0c37fc894a311fc1adf67f99ed756b9989866780fd51ea47"
    ):
        raise AssertionError("DT26_RATIONAL_IDENTITY_FAIL")
    p_164_8 = (n_star ** 5) * (1 << 824) <= (d_star ** 5)
    p_164_81 = (n_star ** 100) * (1 << 16481) <= (d_star ** 100)
    p_164_82 = (n_star ** 50) * (1 << 8241) <= (d_star ** 50)
    if corrupt_dt26 == "flip_16482":
        p_164_82 = True
    if not (p_164_8 and p_164_81 and not p_164_82):
        raise AssertionError("DT26_EXACT_INT_THRESHOLD_FAIL")
    ten140 = 10 ** 140
    q_int = (d_star * ten140) // (n_star << 164)
    with localcontext() as ctx:
        ctx.prec = 150
        ctx.rounding = ROUND_FLOOR
        z_lo = Decimal(q_int).scaleb(-140)
        z_hi = Decimal(q_int + 1).scaleb(-140)
    lnz_lo, lnz_hi = _ln_1_to_2_bounds(z_lo, z_hi, 135)
    with localcontext() as ctx:
        ctx.prec = 135
        ctx.rounding = ROUND_FLOOR
        dt_e_lo = _add_lo(ctx, Decimal(164), _div_lo(ctx, Decimal(lnz_lo), Decimal(ln2_hi)))
        margin_lo = _sub_lo(ctx, dt_e_lo, Decimal("164.81"))
        dt_e_hi = _add_hi(ctx, Decimal(164), _div_hi(ctx, Decimal(lnz_hi), Decimal(ln2_lo)))
        margin_hi = _sub_hi(ctx, dt_e_hi, Decimal("164.81"))
    exp_54 = "164.810716201343121023033838332580034777995225649259958984"
    if _fmt_dn(dt_e_lo, 54) != exp_54 or _fmt_dn(dt_e_hi, 54) != exp_54:
        raise AssertionError("DT26_54DIGIT_MISMATCH")
    if _fmt_dn(margin_lo, 10) != "0.0007162013" or _fmt_up(margin_hi, 10) != "0.0007162014":
        raise AssertionError("DT26_MARGIN_MISMATCH")
    tp_a14b = tn_a14b = 0
    for item in data_a14b_corpus():
        res = audit_rule_a14b(item["cfg"], n_star, d_star, weaken_rule=weaken_a14b)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A14B_FP: {item['id']}")
            tn_a14b += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A14B_FN: {item['id']} -> {res}")
            tp_a14b += 1
    if tp_a14b != 5 or tn_a14b != 5:
        raise AssertionError("A14B_COUNTS_FAIL")

    # 4. A14c FP26 Phase-3 table sums + 10 contracts
    w5_chk = (("RV32IMC", "-O2", 260855, 34, 2), ("RV32IMC", "-Os", 26888, 34, 2), ("Cortex-M3", "-O2", 214182, 35, 3), ("Cortex-M3", "-Os", 22560, 51, 3))
    w5_hrd = (("RV32IMC", "-O2", 262017, 0, 0), ("RV32IMC", "-Os", 28032, 0, 0), ("Cortex-M3", "-O2", 215226, 0, 0), ("Cortex-M3", "-Os", 23586, 0, 0))
    hrd_exp = 1 if corrupt_fp26 else sum(r[3] + r[4] for r in w5_hrd)
    if sum(r[2] for r in w5_chk) != 524485 or sum(r[3] for r in w5_chk) != 154 or sum(r[4] for r in w5_chk) != 10 or sum(r[2] for r in w5_hrd) != 528861 or hrd_exp != 0:
        raise AssertionError("FP26_PHASE3_SUM_FAIL")
    tp_a14c = tn_a14c = 0
    for item in data_a14c_corpus():
        res = audit_rule_a14c(item["cfg"], weaken_rule=weaken_a14c)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A14C_FP: {item['id']}")
            tn_a14c += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A14C_FN: {item['id']} -> {res}")
            tp_a14c += 1
    if tp_a14c != 5 or tn_a14c != 5:
        raise AssertionError("A14C_COUNTS_FAIL")

    return {
        "a11e": (tp_a11e, tn_a11e),
        "a14a": (tp_a14a, tn_a14a),
        "a14b": (tp_a14b, tn_a14b),
        "a14c": (tp_a14c, tn_a14c),
        "two_over_log2_3": (_fmt_dn(r2_lo, 6), _fmt_up(r2_hi, 6)),
        "dt26_neglog2": (_fmt_dn(dt_e_lo, 6), _fmt_up(dt_e_hi, 6)),
    }


# =============================================================================
# Section 5: AXIOM v12.2.0 Receipt Ledger, Diffo 5-Class Proof, & Lean Scope
# =============================================================================

def verify_axiom_receipts_and_semantics(
    corrupt_src: bool = False, corrupt_rat: bool = False
) -> dict[str, Any]:
    src = AXIOM_CONTRACTS_SRC + ("\n" if corrupt_src else "")
    sha16 = hashlib.sha256(src.encode("utf-8")).hexdigest()[:16]
    if sha16 != AXIOM_V122_RECEIPTS["source_sha16"]:
        raise AssertionError(f"AXIOM_SRC_SHA_FAIL: {sha16}")
    contracts = [dict(c) for c in AXIOM_V122_RECEIPTS["contracts"]]
    if corrupt_rat:
        contracts[0]["rat_steps"] = 1
    tot_obligs = sum(c["obligs"] for c in contracts)
    tot_vars = sum(c["vars"] for c in contracts)
    tot_cls = sum(c["orig_clauses"] for c in contracts)
    tot_rup = sum(c["rup_steps"] for c in contracts)
    tot_rat = sum(c["rat_steps"] for c in contracts)
    a02h_rup = sum(c["rup_steps"] for c in contracts if c["group"] == "A02h")
    a14a_rup = sum(c["rup_steps"] for c in contracts if c["group"] == "A14a")
    if (
        len(contracts) != 5 or tot_obligs != 10 or tot_vars != 12192
        or tot_cls != 37809 or tot_rup != 30762 or tot_rat != 0
        or a02h_rup != 29208 or a14a_rup != 1554
        or any(c["status"] != "VERIFIED_LRAT" for c in contracts)
        or len(AXIOM_V122_RECEIPTS["tamper_controls"]) != 3
    ):
        raise AssertionError("AXIOM_RECEIPT_LEDGER_FAIL")

    # Executable semantic spot-checks matching all 5 AXIOM contracts
    p = 2147483647
    for r_v, k_v in ((0, 2), (77, 5), (p - 1, 255)):
        b = r_v + k_v * p
        s1 = (b & p) + (b >> 31)
        s2 = (s1 & p) + (s1 >> 31)
        red_b = (s2 - p) if s2 >= p else s2
        if not (b != r_v and (b >> 31) != 0 and red_b == r_v):
            raise AssertionError("AXIOM_SPLIT32_SEM_FAIL")
    for xv in range(4096):
        c = xv & 4095
        ret = 1 if c < 3329 else 0
        if not ((xv < 3329 and ret == 1) or (xv >= 3329 and ret == 0 and (xv - 3329) < 767)):
            raise AssertionError("AXIOM_FIPS203_SEM_FAIL")
    return {"contracts": 5, "obligs": tot_obligs, "rup_steps": tot_rup, "rat_steps": tot_rat, "src_sha16": sha16}


def classify_diffo_transfer_failure(
    t_empty: bool,
    orig_breaks: bool,
    model_breaks: bool,
    any_pre_holds: bool,
    drop_class: str = "",
    allow_model_no_pre: bool = False,
) -> str:
    if t_empty:
        if orig_breaks or model_breaks or any_pre_holds:
            raise ValueError("INVALID_EMPTY_T_STATE")
        return "TOO_WEAK" if drop_class == "NO_THEOREM" else "NO_THEOREM"
    if model_breaks and not any_pre_holds and not allow_model_no_pre:
        raise ValueError("INVALID_MODEL_BREAKS_WITHOUT_PRE")
    if orig_breaks:
        return "TOO_WEAK" if drop_class == "FALSE_OF_ORIGINAL" else "FALSE_OF_ORIGINAL"
    if model_breaks:
        return "TOO_WEAK" if drop_class == "ANOTHER_COPY" else "ANOTHER_COPY"
    if not any_pre_holds:
        return "TOO_WEAK" if drop_class == "LEAVES_X_OUT" else "LEAVES_X_OUT"
    return "LEAVES_X_OUT" if drop_class == "TOO_WEAK" else "TOO_WEAK"


def oai379_omega_rect(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    x, y, z = sorted((Fraction(a), Fraction(b), Fraction(c)), reverse=True)
    if z <= 0:
        raise ValueError("OMEGA_NONPOS")
    gap = (x + y) * z - x * y
    return x + y if gap <= 0 else x + y + (gap * gap) / (Fraction(4) * x * y * z)


def verify_section_diffo_and_lean_scope(
    drop_diffo_class: str = "",
    allow_model_no_pre: bool = False,
    corrupt_oai379: bool = False,
) -> dict[str, Any]:
    diff_pct = _pct_ratio_bounds(20, 279)
    if diff_pct != ("7.16%", "7.16", "7.17"):
        raise AssertionError(f"DIFFO_PCT_FAIL: {diff_pct}")
    seen: collections.Counter[str] = collections.Counter()
    sole_seen: set[str] = set()
    valid = invalid = 0
    for mask in range(16):
        t_emp = bool(mask & 1)
        o_brk = bool(mask & 2)
        m_brk = bool(mask & 4)
        p_hld = bool(mask & 8)
        is_inv = (t_emp and (o_brk or m_brk or p_hld)) or (m_brk and not p_hld)
        if is_inv:
            try:
                classify_diffo_transfer_failure(
                    t_emp, o_brk, m_brk, p_hld, drop_class=drop_diffo_class, allow_model_no_pre=allow_model_no_pre
                )
            except ValueError:
                invalid += 1
            else:
                raise AssertionError("DIFFO_INVALID_STATE_ACCEPTED")
        else:
            cls = classify_diffo_transfer_failure(t_emp, o_brk, m_brk, p_hld, drop_class=drop_diffo_class)
            seen[cls] += 1
            valid += 1
            raw: list[str] = []
            if t_emp:
                raw.append("NO_THEOREM")
            if o_brk:
                raw.append("FALSE_OF_ORIGINAL")
            if m_brk:
                raw.append("ANOTHER_COPY")
            if (not t_emp) and (not p_hld):
                raw.append("LEAVES_X_OUT")
            if (not t_emp) and p_hld and (not o_brk) and (not m_brk):
                raw.append("TOO_WEAK")
            if not raw or (len(raw) >= 2 and "FALSE_OF_ORIGINAL" not in raw):
                raise AssertionError("DIFFO_PROP2_FAIL")
            if len(raw) == 1:
                sole_seen.add(raw[0])
    expected = collections.Counter({"NO_THEOREM": 1, "FALSE_OF_ORIGINAL": 3, "ANOTHER_COPY": 1, "LEAVES_X_OUT": 1, "TOO_WEAK": 1})
    if valid != 7 or invalid != 9 or seen != expected or sole_seen != set(expected.keys()):
        raise AssertionError(f"DIFFO_PARTITION_FAIL: {dict(seen)}")

    w_111 = Fraction(2, 1) if corrupt_oai379 else oai379_omega_rect(Fraction(1), Fraction(1), Fraction(1))
    w_11half = oai379_omega_rect(Fraction(1), Fraction(1), Fraction(1, 2))
    w_1134 = oai379_omega_rect(Fraction(1), Fraction(1), Fraction(3, 4))
    if w_111 != Fraction(9, 4) or w_11half != Fraction(2, 1) or w_1134 != Fraction(25, 12):
        raise AssertionError("OAI379_OMEGA_RECT_FAIL")
    return {"diffo_pct": diff_pct, "valid_states": valid, "invalid_states": invalid, "omega_1134": (w_1134.numerator, w_1134.denominator)}


# =============================================================================
# Section 6: Wave 45 (Rules 7-11: A02i, A14d-f, A15a, Rag26 det_n, OAI379)
# =============================================================================

def _perms_n(n: int) -> list[tuple[int, ...]]:
    if n == 0:
        return [()]
    res: list[tuple[int, ...]] = []
    used = [False] * n
    cur: list[int] = []

    def _bt() -> None:
        if len(cur) == n:
            res.append(tuple(cur))
            return
        for i in range(n):
            if not used[i]:
                used[i] = True
                cur.append(i)
                _bt()
                cur.pop()
                used[i] = False

    _bt()
    return res


def _gen_det_f2_axiom(n: int) -> str:
    lines: list[str] = []
    fn_name = f"rag26_det{n}_f2_rank{(1 << n) - n}"
    lines.append(f"fn {fn_name}(x: u16) -> u16")
    if n < 4:
        lines.append(f"    req x < {1 << (n * n)}")
    lines.append("    ens ret == 1")
    lines.append("{")
    for r in range(n):
        for c in range(n):
            idx = r * n + c
            lines.append(f"    let m{r}{c}: u16 = (x >> {idx}) & 1;")
    det_terms: list[str] = []
    for k, perm in enumerate(_perms_n(n)):
        term_expr = " & ".join(f"m{r}{perm[r]}" for r in range(n))
        lines.append(f"    let p{k}: u16 = {term_expr};")
        det_terms.append(f"p{k}")

    def _xor_tree(terms: list[str], prefix: str) -> str:
        cur = list(terms)
        lvl = 0
        while len(cur) > 1:
            nxt: list[str] = []
            for i in range(0, len(cur), 2):
                if i + 1 < len(cur):
                    nm = f"{prefix}_{lvl}_{i // 2}"
                    lines.append(f"    let {nm}: u16 = {cur[i]} ^ {cur[i + 1]};")
                    nxt.append(nm)
                else:
                    nxt.append(cur[i])
            cur = nxt
            lvl += 1
        return cur[0]

    det_var = _xor_tree(det_terms, "dx")
    hgj_terms: list[str] = []
    t_idx = 0
    for mask in range(1 << n):
        if mask.bit_count() == 1:
            continue
        facs: list[str] = []
        for r in range(n):
            sm = mask ^ (1 << r)
            cols = [f"m{r}{c}" for c in range(n) if (sm >> c) & 1]
            f_nm = f"f_{t_idx}_{r}"
            lines.append(f"    let {f_nm}: u16 = {' ^ '.join(cols)};")
            facs.append(f_nm)
        t_nm = f"t{t_idx}"
        lines.append(f"    let {t_nm}: u16 = {' & '.join(facs)};")
        hgj_terms.append(t_nm)
        t_idx += 1
    hgj_var = _xor_tree(hgj_terms, "hx")
    lines.append(f"    if {det_var} == {hgj_var} then {{ 1 }} else {{ 0 }}")
    lines.append("}")
    return "\n".join(lines)


def data_axiom_module2_src() -> str:
    parts = (
        (
            "fn a02i_risc0_babybear_canon(x: u64) -> u64\n"
            "    req x < 2147483648\n"
            "    ens ret <= 1\n"
            "    ens (x < 2013265921 && ret == 1) || (x >= 2013265921 && ret == 0)\n"
            "    ens ret == 1 || (x - 2013265921) < 134217727\n"
            "{\n"
            "    let p: u64 = 2013265921;\n"
            "    let red: u64 = if x >= p then { x - p } else { x };\n"
            "    if x < p && red == x then { 1 } else { 0 }\n"
            "}"
        ),
        (
            "fn a02i_openvm_bn254_canon_hi64(hi: u64, lo_ge: u64) -> u64\n"
            "    req lo_ge <= 1\n"
            "    ens ret <= 1\n"
            "    ens ((hi < 3486998266802970665 || (hi == 3486998266802970665 && lo_ge == 0)) && ret == 1) || ((hi > 3486998266802970665 || (hi == 3486998266802970665 && lo_ge == 1)) && ret == 0)\n"
            "{\n"
            "    let r_hi: u64 = 3486998266802970665;\n"
            "    if hi < r_hi then {\n"
            "        1\n"
            "    } else {\n"
            "        if hi == r_hi && lo_ge == 0 then { 1 } else { 0 }\n"
            "    }\n"
            "}"
        ),
        (
            "fn a02i_arkworks_cache_check(cached: u64, derived: u64, hit: u64) -> u64\n"
            "    req hit <= 1\n"
            "    ens ret <= 1\n"
            "    ens (hit == 0 && ret == 1) || (hit == 1 && cached == derived && ret == 1) || (hit == 1 && cached != derived && ret == 0)\n"
            "{\n"
            "    if hit == 1 then {\n"
            "        if derived == cached then { 1 } else { 0 }\n"
            "    } else {\n"
            "        1\n"
            "    }\n"
            "}"
        ),
        (
            "fn a14d_usehint_r0_zero(h: u64, r1: u64, r0_pos: u64, r0_zero: u64, m_sel: u64) -> u64\n"
            "    req h <= 1\n"
            "    req r0_pos <= 1\n"
            "    req r0_zero <= 1\n"
            "    req !(r0_pos == 1 && r0_zero == 1)\n"
            "    req m_sel <= 1\n"
            "    req (m_sel == 0 && r1 < 16) || (m_sel == 1 && r1 < 44)\n"
            "    ens ret == 1\n"
            "{\n"
            "    let m: u64 = if m_sel == 0 then { 16 } else { 44 };\n"
            "    let inc: u64 = if r1 + 1 == m then { 0 } else { r1 + 1 };\n"
            "    let dec: u64 = if r1 == 0 then { m - 1 } else { r1 - 1 };\n"
            "    let spec_out: u64 = if h == 0 then { r1 } else { if r0_pos == 1 then { inc } else { dec } };\n"
            "    let buggy_out: u64 = if h == 0 then { r1 } else { if r0_pos == 1 || r0_zero == 1 then { inc } else { dec } };\n"
            "    let diff: u64 = if buggy_out >= spec_out then { buggy_out - spec_out } else { buggy_out + m - spec_out };\n"
            "    if h == 1 && r0_zero == 1 then {\n"
            "        if spec_out == dec && buggy_out == inc && diff == 2 then { 1 } else { 0 }\n"
            "    } else {\n"
            "        if spec_out == buggy_out then { 1 } else { 0 }\n"
            "    }\n"
            "}"
        ),
        (
            "fn a15a_proteus_branch_stack_height(pre_h: u64, blk_arity: u64, pushed: u64) -> u64\n"
            "    req pre_h < 64\n"
            "    req blk_arity <= 4\n"
            "    req pushed >= blk_arity && pushed < 64\n"
            "    ens ret <= 1\n"
            "    ens (pushed == blk_arity && ret == 1) || (pushed > blk_arity && ret == 0)\n"
            "{\n"
            "    let cur_h: u64 = pre_h + pushed;\n"
            "    let sem_h: u64 = pre_h + blk_arity;\n"
            "    let discard: u64 = cur_h - sem_h;\n"
            "    if discard == 0 && cur_h == sem_h then { 1 } else { 0 }\n"
            "}"
        ),
        _gen_det_f2_axiom(2),
        _gen_det_f2_axiom(3),
        _gen_det_f2_axiom(4),
    )
    return "\n\n".join(parts) + "\n"


AXIOM_MODULE2_RECEIPTS: dict[str, Any] = {
    "axiom_version": "12.2.0",
    "binwire_prefix16": "92582b66c89189c0",
    "source_sha16": "1b52f9cf88067c80",
    "tcb_kernel": "axiom-bv-lrat-tcb+axiom-lrat-tcb",
    "contracts": (
        {"group": "A02i", "fn": "a02i_risc0_babybear_canon", "obligs": 4, "vars": 1721, "orig_clauses": 5536, "rup_steps": 2275, "rat_steps": 0, "receipt_prefix16": "4825c4fd54efe241", "l0_lrat_prefix16": "212b2b1366b89235", "status": "VERIFIED_LRAT"},
        {"group": "A02i", "fn": "a02i_openvm_bn254_canon_hi64", "obligs": 2, "vars": 449, "orig_clauses": 1150, "rup_steps": 450, "rat_steps": 0, "receipt_prefix16": "86f1867c82bc9f06", "l0_lrat_prefix16": "212b2b1366b89235", "status": "VERIFIED_LRAT"},
        {"group": "A02i", "fn": "a02i_arkworks_cache_check", "obligs": 2, "vars": 393, "orig_clauses": 916, "rup_steps": 266, "rat_steps": 0, "receipt_prefix16": "33dc76f7a4561f4d", "l0_lrat_prefix16": "212b2b1366b89235", "status": "VERIFIED_LRAT"},
        {"group": "A14d", "fn": "a14d_usehint_r0_zero", "obligs": 1, "vars": 3957, "orig_clauses": 13126, "rup_steps": 4871, "rat_steps": 0, "receipt_prefix16": "7cc7d5db7af269ab", "l0_lrat_prefix16": "0475af2254c32940", "status": "VERIFIED_LRAT"},
        {"group": "A15a", "fn": "a15a_proteus_branch_stack_height", "obligs": 2, "vars": 2092, "orig_clauses": 6205, "rup_steps": 2830, "rat_steps": 0, "receipt_prefix16": "1cb3bfb8cd490023", "l0_lrat_prefix16": "212b2b1366b89235", "status": "VERIFIED_LRAT"},
        {"group": "Rag26", "fn": "rag26_det2_f2_rank2", "obligs": 1, "vars": 1, "orig_clauses": 2, "rup_steps": 1, "rat_steps": 0, "receipt_prefix16": "6647ab8563062425", "l0_lrat_prefix16": "212b2b1366b89235", "status": "VERIFIED_LRAT"},
        {"group": "Rag26", "fn": "rag26_det3_f2_rank5", "obligs": 1, "vars": 777, "orig_clauses": 2299, "rup_steps": 930, "rat_steps": 0, "receipt_prefix16": "77163b88c0934266", "l0_lrat_prefix16": "82ae42b1ea742e74", "status": "VERIFIED_LRAT"},
        {"group": "Rag26", "fn": "rag26_det4_f2_rank12", "obligs": 1, "vars": 3077, "orig_clauses": 9786, "rup_steps": 26167, "rat_steps": 0, "receipt_prefix16": "eb414bb6fdb4e645", "l0_lrat_prefix16": "da51f0bb2f34a7cd", "status": "VERIFIED_LRAT"},
    ),
    "tamper_controls": (
        ("det4_drop_1_term", "E0330_TIER3_PROOF_REJECTED"),
        ("usehint_r0_ge_zero_bug", "E0330_TIER3_PROOF_REJECTED"),
        ("risc0_noncanon_le_p", "E0330_TIER3_PROOF_REJECTED"),
        ("binwire_hash_mismatch", "E0331_LRAT_HASH_MISMATCH"),
    ),
}

A02I_ADVISORIES: tuple[dict[str, Any], ...] = (
    {"repo": "arkworks-rs/crypto-primitives", "ghsa": "GHSA-h586-79f8-86p4", "cve": "NONE", "published": "2026-12-09", "json_bytes": 5070, "json_sha16": "49ec952870c969e6", "sub_rule": "A02I_MERKLE_MULTIPATH_CACHE_REUSE"},
    {"repo": "succinctlabs/sp1", "ghsa": "GHSA-p7v2-jjv3-8p8f", "cve": "NONE", "published": "2026-10-11", "json_bytes": 5523, "json_sha16": "70d1e2cc04a45ddf", "sub_rule": "A02I_PROOF_TENSOR_LEN_SHAPE_MISMATCH"},
    {"repo": "succinctlabs/sp1", "ghsa": "GHSA-63x8-x938-vx33", "cve": "CVE-2026-40323", "published": "2026-04-11", "json_bytes": 5545, "json_sha16": "536219f5afbb487f", "sub_rule": "A02I_JAGGED_PCS_TRACE_ROW_BINDING"},
    {"repo": "risc0/risc0", "ghsa": "GHSA-g6qg-9j8p-7j87", "cve": "NONE", "published": "2026-11-11", "json_bytes": 4303, "json_sha16": "adc5f27f96606b54", "sub_rule": "A02I_NONCANON_IOP_LIMB_REBINDING"},
    {"repo": "openvm-org/openvm", "ghsa": "GHSA-w82q-w67c-67wv", "cve": "CVE-2026-62335", "published": "2026-06-26", "json_bytes": 3376, "json_sha16": "70c578878d8b5653", "sub_rule": "A02I_BN254_COMMIT_CANON_OR_BELOW_LEAF_AIR"},
    {"repo": "openvm-org/openvm", "ghsa": "GHSA-396x-v8w4-9x82", "cve": "CVE-2026-62333", "published": "2026-06-26", "json_bytes": 3737, "json_sha16": "bdd6deb847925fe7", "sub_rule": "A02I_BN254_COMMIT_CANON_OR_BELOW_LEAF_AIR"},
    {"repo": "Consensys/gnark", "ghsa": "GHSA-7fx8-hmgc-82jp", "cve": "NONE", "published": "2026-10-07", "json_bytes": 9198, "json_sha16": "8fac6d5ca0ed6d5b", "sub_rule": "A02I_EMULATED_GLV_ONCURVE_OR_SUBGROUP"},
    {"repo": "Consensys/gnark", "ghsa": "GHSA-4g5f-3gmm-9q87", "cve": "NONE", "published": "2026-11-09", "json_bytes": 17152, "json_sha16": "4f1ef61646c48775", "sub_rule": "A02I_EMULATED_GLV_ONCURVE_OR_SUBGROUP"},
)

PQC_2026_ADVISORIES: tuple[dict[str, Any], ...] = (
    {"repo": "RustCrypto/signatures", "ghsa": "GHSA-h37v-hp6w-2pp8", "cve": "NONE", "published": "2026-01-31", "json_bytes": 5921, "json_sha16": "13fdd60daa1b4af2", "sub_rule": "A14D_MLDSA_USEHINT_R0_ZERO_BOUNDARY"},
    {"repo": "RustCrypto/signatures", "ghsa": "GHSA-5x2r-hc65-25f9", "cve": "CVE-2026-24850", "published": "2026-01-27", "json_bytes": 9335, "json_sha16": "cc8a0b0ab89333b3", "sub_rule": "A14D_MLDSA_DUPLICATE_HINT_INDICES"},
    {"repo": "RustCrypto/signatures", "ghsa": "GHSA-hcp2-x6j4-29j7", "cve": "CVE-2026-22705", "published": "2026-01-09", "json_bytes": 8183, "json_sha16": "e48af80891318814", "sub_rule": "A14D_MLDSA_VARTIME_DIV_DECOMPOSE"},
    {"repo": "open-quantum-safe/liboqs", "ghsa": "GHSA-4v62-6gqr-8xw7", "cve": "NONE", "published": "2026-11-25", "json_bytes": 4592, "json_sha16": "77e187e08c88f3c8", "sub_rule": "A14E_SLHDSA_SIG_LEN_CHECK_AFTER_HMSG"},
)


def _mod_inv_extgcd(a: int, p: int) -> int:
    t, new_t = 0, 1
    r, new_r = p, a % p
    while new_r != 0:
        q = r // new_r
        t, new_t = new_t, t - q * new_t
        r, new_r = new_r, r - q * new_r
    if r != 1:
        raise ValueError("NOT_INVERTIBLE")
    return t % p


def _mod_pow_int(base: int, exp: int, mod: int) -> int:
    if mod <= 0 or exp < 0:
        raise ValueError("MOD_POW_BAD_ARGS")
    res = 1 % mod
    b = base % mod
    k = exp
    while k > 0:
        if k & 1:
            res = (res * b) % mod
        b = (b * b) % mod
        k >>= 1
    return res


def _ec31_add(p1: tuple[int, int] | None, p2: tuple[int, int] | None) -> tuple[int, int] | None:
    p = 31
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * _mod_inv_extgcd(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * _mod_inv_extgcd(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def _ec31_mul(k: int, pt: tuple[int, int] | None) -> tuple[int, int] | None:
    acc: tuple[int, int] | None = None
    cur = pt
    rem = k
    while rem > 0:
        if rem & 1:
            acc = _ec31_add(acc, cur)
        cur = _ec31_add(cur, cur)
        rem >>= 1
    return acc


def data_a02i_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a02i_vuln_arkworks_multipath_cache", "expected_clean": False, "expected_rule": "A02I_MERKLE_MULTIPATH_CACHE_REUSE", "cfg": {"component": "merkle_multipath", "caches_inner_hashes": True, "verifies_cached_hash_equality": False}},
        {"id": "a02i_vuln_sp1_tensor_len_mismatch", "expected_clean": False, "expected_rule": "A02I_PROOF_TENSOR_LEN_SHAPE_MISMATCH", "cfg": {"component": "proof_tensor_verifier", "checks_storage_eq_dim_product": False, "checks_physical_shape_before_read": True}},
        {"id": "a02i_vuln_sp1_jagged_row_gap", "expected_clean": False, "expected_rule": "A02I_JAGGED_PCS_TRACE_ROW_BINDING", "cfg": {"component": "jagged_pcs_recursion", "binds_commit_and_eval_row_counts": False}},
        {"id": "a02i_vuln_risc0_noncanon_iop_limbs", "expected_clean": False, "expected_rule": "A02I_NONCANON_IOP_LIMB_REBINDING", "cfg": {"component": "iop_limb_recomposition", "range_checks_output_limbs": False, "enforces_canonical_field_bit_decomp": False}},
        {"id": "a02i_vuln_openvm_bn254_noncanon", "expected_clean": False, "expected_rule": "A02I_BN254_COMMIT_CANON_OR_BELOW_LEAF_AIR", "cfg": {"component": "bn254_verifier_wrapper", "checks_commit_lt_r_bn254": False}},
        {"id": "a02i_vuln_openvm_below_leaf_air", "expected_clean": False, "expected_rule": "A02I_BN254_COMMIT_CANON_OR_BELOW_LEAF_AIR", "cfg": {"component": "memory_merkle_air", "forbids_parent_height_zero_expand": False}},
        {"id": "a02i_vuln_gnark_fake_glv_offcurve", "expected_clean": False, "expected_rule": "A02I_EMULATED_GLV_ONCURVE_OR_SUBGROUP", "cfg": {"component": "emulated_glv_scalarmul", "asserts_hint_on_curve": False, "uses_incomplete_chord_loop": False, "guards_exceptional_addition_offset": True, "cofactor_gt_1": False, "asserts_subgroup_membership": True}},
        {"id": "a02i_vuln_gnark_glv_chord_subgroup", "expected_clean": False, "expected_rule": "A02I_EMULATED_GLV_ONCURVE_OR_SUBGROUP", "cfg": {"component": "emulated_glv_scalarmul", "asserts_hint_on_curve": True, "uses_incomplete_chord_loop": True, "guards_exceptional_addition_offset": False, "cofactor_gt_1": True, "asserts_subgroup_membership": False}},
        {"id": "a02i_vuln_unknown_component_fail_closed", "expected_clean": False, "expected_rule": "A02I_UNKNOWN_MODE_OR_INVALID_TYPE", "cfg": {"component": "unrecognized_verifier_mode"}},
        {"id": "a02i_clean_arkworks_061_cache_eq", "expected_clean": True, "expected_rule": "NONE", "cfg": {"component": "merkle_multipath", "caches_inner_hashes": True, "verifies_cached_hash_equality": True}},
        {"id": "a02i_clean_sp1_681_tensor_bound", "expected_clean": True, "expected_rule": "NONE", "cfg": {"component": "proof_tensor_verifier", "checks_storage_eq_dim_product": True, "checks_physical_shape_before_read": True}},
        {"id": "a02i_clean_sp1_610_jagged_bound", "expected_clean": True, "expected_rule": "NONE", "cfg": {"component": "jagged_pcs_recursion", "binds_commit_and_eval_row_counts": True}},
        {"id": "a02i_clean_risc0_310_canon_limbs", "expected_clean": True, "expected_rule": "NONE", "cfg": {"component": "iop_limb_recomposition", "range_checks_output_limbs": True, "enforces_canonical_field_bit_decomp": True}},
        {"id": "a02i_clean_openvm_170_bn254_canon", "expected_clean": True, "expected_rule": "NONE", "cfg": {"component": "bn254_verifier_wrapper", "checks_commit_lt_r_bn254": True}},
        {"id": "a02i_clean_openvm_170_air_height_inv", "expected_clean": True, "expected_rule": "NONE", "cfg": {"component": "memory_merkle_air", "forbids_parent_height_zero_expand": True}},
        {"id": "a02i_clean_gnark_0165_glv_t0_subgroup", "expected_clean": True, "expected_rule": "NONE", "cfg": {"component": "emulated_glv_scalarmul", "asserts_hint_on_curve": True, "uses_incomplete_chord_loop": True, "guards_exceptional_addition_offset": True, "cofactor_gt_1": True, "asserts_subgroup_membership": True}},
    )


def audit_rule_a02i(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        if weaken_rule != "A02I_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    comp = cfg.get("component")
    valid_comps = (
        "merkle_multipath", "proof_tensor_verifier", "jagged_pcs_recursion",
        "iop_limb_recomposition", "bn254_verifier_wrapper", "memory_merkle_air",
        "emulated_glv_scalarmul",
    )
    if comp not in valid_comps:
        if weaken_rule != "A02I_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if comp == "merkle_multipath":
        c_in, v_eq = cfg.get("caches_inner_hashes"), cfg.get("verifies_cached_hash_equality")
        if not isinstance(c_in, bool) or not isinstance(v_eq, bool):
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        elif c_in and not v_eq and weaken_rule != "A02I_MERKLE_MULTIPATH_CACHE_REUSE":
            findings.append("A02I_MERKLE_MULTIPATH_CACHE_REUSE")
    elif comp == "proof_tensor_verifier":
        c_len, c_shp = cfg.get("checks_storage_eq_dim_product"), cfg.get("checks_physical_shape_before_read")
        if not isinstance(c_len, bool) or not isinstance(c_shp, bool):
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        elif ((not c_len) or (not c_shp)) and weaken_rule != "A02I_PROOF_TENSOR_LEN_SHAPE_MISMATCH":
            findings.append("A02I_PROOF_TENSOR_LEN_SHAPE_MISMATCH")
    elif comp == "jagged_pcs_recursion":
        b_rc = cfg.get("binds_commit_and_eval_row_counts")
        if not isinstance(b_rc, bool):
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        elif (not b_rc) and weaken_rule != "A02I_JAGGED_PCS_TRACE_ROW_BINDING":
            findings.append("A02I_JAGGED_PCS_TRACE_ROW_BINDING")
    elif comp == "iop_limb_recomposition":
        r_out, c_bit = cfg.get("range_checks_output_limbs"), cfg.get("enforces_canonical_field_bit_decomp")
        if not isinstance(r_out, bool) or not isinstance(c_bit, bool):
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        elif ((not r_out) or (not c_bit)) and weaken_rule != "A02I_NONCANON_IOP_LIMB_REBINDING":
            findings.append("A02I_NONCANON_IOP_LIMB_REBINDING")
    elif comp == "bn254_verifier_wrapper":
        c_bn = cfg.get("checks_commit_lt_r_bn254")
        if not isinstance(c_bn, bool):
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        elif (not c_bn) and weaken_rule != "A02I_BN254_COMMIT_CANON_OR_BELOW_LEAF_AIR":
            findings.append("A02I_BN254_COMMIT_CANON_OR_BELOW_LEAF_AIR")
    elif comp == "memory_merkle_air":
        f_h0 = cfg.get("forbids_parent_height_zero_expand")
        if not isinstance(f_h0, bool):
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        elif (not f_h0) and weaken_rule != "A02I_BN254_COMMIT_CANON_OR_BELOW_LEAF_AIR":
            findings.append("A02I_BN254_COMMIT_CANON_OR_BELOW_LEAF_AIR")
    elif comp == "emulated_glv_scalarmul":
        on_c = cfg.get("asserts_hint_on_curve")
        inc = cfg.get("uses_incomplete_chord_loop")
        off_g = cfg.get("guards_exceptional_addition_offset")
        cof = cfg.get("cofactor_gt_1")
        sub_g = cfg.get("asserts_subgroup_membership")
        if not all(isinstance(v, bool) for v in (on_c, inc, off_g, cof, sub_g)):
            findings.append("A02I_UNKNOWN_MODE_OR_INVALID_TYPE")
        elif ((not on_c) or (inc and not off_g) or (cof and not sub_g)) and weaken_rule != "A02I_EMULATED_GLV_ONCURVE_OR_SUBGROUP":
            findings.append("A02I_EMULATED_GLV_ONCURVE_OR_SUBGROUP")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def verify_section_a02i(corrupt_witness: str = "", weaken_rule: str = "") -> dict[str, Any]:
    if len(A02I_ADVISORIES) != 8 or len({a["repo"] for a in A02I_ADVISORIES}) != 5:
        raise AssertionError("A02I_ADVISORY_COUNT_FAIL")

    def _h2(x: bytes, y: bytes) -> bytes:
        return hashlib.sha256(x + y).digest()

    def _mp_verify(expected_root: bytes, openings: tuple[tuple[int, bytes, tuple[bytes, ...]], ...], check_cached_eq: bool) -> bool:
        node_cache: dict[tuple[int, int], bytes] = {}
        for leaf_idx, leaf_h, sibs in openings:
            cur = leaf_h
            idx_c = leaf_idx
            for lvl, sib in enumerate(sibs):
                parent_idx = idx_c >> 1
                derived = _h2(cur, sib) if (idx_c & 1) == 0 else _h2(sib, cur)
                key = (lvl + 1, parent_idx)
                if key in node_cache:
                    if check_cached_eq and node_cache[key] != derived:
                        return False
                    cur = node_cache[key]
                else:
                    node_cache[key] = derived
                    cur = derived
                idx_c = parent_idx
            if cur != expected_root:
                return False
        return True

    leaves = [hashlib.sha256(f"leaf-{i}".encode("utf-8")).digest() for i in range(4)]
    n01 = _h2(leaves[0], leaves[1])
    n23 = _h2(leaves[2], leaves[3])
    root_true = _h2(n01, n23)
    bad_leaf2 = hashlib.sha256(b"mismatched-leaf-2").digest()
    honest_mp = ((0, leaves[0], (leaves[1], n23)), (2, leaves[2], (leaves[3], n01)))
    tampered_mp = ((0, leaves[0], (leaves[1], n23)), (2, bad_leaf2, (leaves[3], n01)))
    if not _mp_verify(root_true, honest_mp, True) or not _mp_verify(root_true, tampered_mp, corrupt_witness == "arkworks") or _mp_verify(root_true, tampered_mp, True):
        raise AssertionError("A02I_WITNESS_ARKWORKS_FAIL")

    dims = (2, 3)
    storage_bad = (1, 2, 3, 4) if corrupt_witness != "sp1_tensor" else (1, 2, 3, 4, 5, 6)
    if math.prod(dims) != 6 or len(storage_bad) == math.prod(dims):
        raise AssertionError("A02I_WITNESS_SP1_TENSOR_FAIL")
    rc_commit, rc_eval = (16, 16), ((16, 16) if corrupt_witness == "sp1_jagged" else (16, 32))
    if rc_commit == rc_eval:
        raise AssertionError("A02I_WITNESS_SP1_JAGGED_FAIL")

    p_bb = 2013265921
    alias_cnt = (1 << 31) - p_bb
    r_val = 42
    r_noncanon = r_val + (0 if corrupt_witness == "risc0" else p_bb)
    if (
        alias_cnt != 134217727 or r_noncanon >= (1 << 31) or (r_noncanon % p_bb) != r_val
        or (r_val & 65535, r_val >> 16) != (42, 0)
        or (r_noncanon & 65535, r_noncanon >> 16) != (43, 30720)
    ):
        raise AssertionError("A02I_WITNESS_RISC0_FAIL")

    r_bn254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
    x_ov = 17
    x_ov_nc = x_ov + (0 if corrupt_witness == "openvm_bn254" else r_bn254)
    if (r_bn254 >> 192) != 3486998266802970665 or x_ov_nc >= (1 << 256) or x_ov_nc == x_ov or (x_ov_nc % r_bn254) != x_ov:
        raise AssertionError("A02I_WITNESS_OPENVM_BN254_FAIL")
    parent_h_bad = 1 if corrupt_witness == "openvm_air" else 0
    if any((parent_h_bad * inv_t) % 31 == 1 for inv_t in range(31)) or not all(any((h_nz * inv_t) % 31 == 1 for inv_t in range(31)) for h_nz in range(1, 31)):
        raise AssertionError("A02I_WITNESS_OPENVM_AIR_FAIL")

    p31 = 31
    pts31 = [(x, y) for x in range(p31) for y in range(p31) if (y * y - x * x * x - 7) % p31 == 0]
    g1_pts = [pt for pt in pts31 if _ec31_mul(7, pt) is None]
    t3_pts = [pt for pt in pts31 if _ec31_mul(3, pt) is None]
    q_res = 0 if corrupt_witness == "gnark_offcurve" else ((1 * 1 - 1 * 1 * 1 - 7) % p31)
    if len(pts31) != 20 or len(g1_pts) != 6 or len(t3_pts) != 2 or q_res != 24:
        raise AssertionError("A02I_WITNESS_GNARK_OFFCURVE_FAIL")
    p0_g1, t0_off = g1_pts[0], t3_pts[0]
    if p0_g1 != (11, 6) or t0_off != (0, 10) or _ec31_mul(4, p0_g1) != ((5 * p0_g1[0]) % p31, p0_g1[1]):
        raise AssertionError("A02I_WITNESS_GNARK_GLV_FAIL")
    chord_free = 1 if corrupt_witness == "gnark_chord" else sum(1 for lam in range(p31) if (lam * (p0_g1[0] - p0_g1[0]) - (p0_g1[1] - p0_g1[1])) % p31 == 0)
    if chord_free != 31 or _ec31_mul(7, t0_off) is None:
        raise AssertionError("A02I_WITNESS_GNARK_CHORD_FAIL")
    for c_mul in (1, 2):
        ct = _ec31_mul(c_mul, t0_off)
        for g_pt in g1_pts:
            sh = _ec31_add(g_pt, ct)
            if sh is None or _ec31_mul(7, sh) is None:
                raise AssertionError("A02I_WITNESS_GNARK_OFFSET_FAIL")

    tp = tn = 0
    for item in data_a02i_corpus():
        res = audit_rule_a02i(item["cfg"], weaken_rule=weaken_rule)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A02I_FP: {item['id']}")
            tn += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A02I_FN: {item['id']} -> {res}")
            tp += 1
    if tp != 9 or tn != 7:
        raise AssertionError("A02I_COUNTS_FAIL")
    return {"tp": tp, "tn": tn, "risc0_aliases": alias_cnt, "gnark_order": len(pts31) + 1}


def _mldsa_decompose(r: int, gamma2: int) -> tuple[int, int]:
    q = 8380417
    two_g2 = 2 * gamma2
    rp = r % q
    r0 = rp % two_g2
    if r0 > gamma2:
        r0 -= two_g2
    if rp - r0 == q - 1:
        return 0, r0 - 1
    return (rp - r0) // two_g2, r0


def _mldsa_decompose_ct(r: int, gamma2: int) -> tuple[int, int]:
    q = 8380417
    rp = r % q
    if gamma2 == 95232:
        a1 = (rp + 127) >> 7
        a1 = (a1 * 11275 + (1 << 23)) >> 24
        a1 = a1 ^ (((43 - a1) >> 31) & a1)
    elif gamma2 == 261888:
        a1 = (rp + 127) >> 7
        a1 = (a1 * 1025 + (1 << 21)) >> 22
        a1 = a1 & 15
    else:
        raise ValueError("BAD_GAMMA2")
    a0 = rp - a1 * 2 * gamma2
    half_q = (q - 1) >> 1
    mask = -1 if a0 > half_q else 0
    a0 = a0 - (q & mask)
    return a1, a0


def _gf256_mul(a: int, b: int, poly: int) -> int:
    res = 0
    aa, bb = a, b
    for _ in range(8):
        if bb & 1:
            res ^= aa
        aa <<= 1
        if aa & 0x100:
            aa ^= poly
        bb >>= 1
    return res


def data_a14d_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a14d_vuln_usehint_r0_ge_zero", "expected_clean": False, "expected_rule": "A14D_MLDSA_USEHINT_R0_ZERO_BOUNDARY", "cfg": {"param_set": "ML-DSA-44", "m": 44, "usehint_strict_gt_zero_for_plus1": False, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": True}},
        {"id": "a14d_vuln_dup_hint_le_check", "expected_clean": False, "expected_rule": "A14D_MLDSA_DUPLICATE_HINT_INDICES", "cfg": {"param_set": "ML-DSA-65", "m": 16, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": False, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": True}},
        {"id": "a14d_vuln_vartime_udiv_decompose", "expected_clean": False, "expected_rule": "A14D_MLDSA_VARTIME_DIV_DECOMPOSE", "cfg": {"param_set": "ML-DSA-87", "m": 16, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": False, "signing_nonce_isolated_zero_leak": True}},
        {"id": "a14d_vuln_ilwe_nonce_bit_leak", "expected_clean": False, "expected_rule": "A14D_MLDSA_ILWE_NONCE_LEAKAGE_RISK", "cfg": {"param_set": "ML-DSA-44", "m": 44, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": False}},
        {"id": "a14d_vuln_m_param_mismatch", "expected_clean": False, "expected_rule": "A14D_MLDSA_INVALID_PARAM_OR_TYPE", "cfg": {"param_set": "ML-DSA-44", "m": 16, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": True}},
        {"id": "a14d_vuln_unknown_param_fail_closed", "expected_clean": False, "expected_rule": "A14D_MLDSA_INVALID_PARAM_OR_TYPE", "cfg": {"param_set": "ML-DSA-99", "m": 16}},
        {"id": "a14d_clean_mldsa44_rc5_hardened", "expected_clean": True, "expected_rule": "NONE", "cfg": {"param_set": "ML-DSA-44", "m": 44, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": True}},
        {"id": "a14d_clean_mldsa65_rc5_hardened", "expected_clean": True, "expected_rule": "NONE", "cfg": {"param_set": "ML-DSA-65", "m": 16, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": True}},
        {"id": "a14d_clean_mldsa87_rc5_hardened", "expected_clean": True, "expected_rule": "NONE", "cfg": {"param_set": "ML-DSA-87", "m": 16, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": True}},
        {"id": "a14d_clean_mldsa44_hedged_ct", "expected_clean": True, "expected_rule": "NONE", "cfg": {"param_set": "ML-DSA-44", "m": 44, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": True}},
        {"id": "a14d_clean_mldsa65_strict_acvp", "expected_clean": True, "expected_rule": "NONE", "cfg": {"param_set": "ML-DSA-65", "m": 16, "usehint_strict_gt_zero_for_plus1": True, "hint_indices_strictly_increasing": True, "decompose_constant_time_no_hw_div": True, "signing_nonce_isolated_zero_leak": True}},
    )


def audit_rule_a14d(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    expected_m = {"ML-DSA-44": 44, "ML-DSA-65": 16, "ML-DSA-87": 16}
    if not isinstance(cfg, dict):
        if weaken_rule != "A14D_MLDSA_INVALID_PARAM_OR_TYPE":
            findings.append("A14D_MLDSA_INVALID_PARAM_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    ps, m_val = cfg.get("param_set"), cfg.get("m")
    if ps not in expected_m or isinstance(m_val, bool) or not isinstance(m_val, int) or m_val != expected_m[ps]:
        if weaken_rule != "A14D_MLDSA_INVALID_PARAM_OR_TYPE":
            findings.append("A14D_MLDSA_INVALID_PARAM_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    uh = cfg.get("usehint_strict_gt_zero_for_plus1")
    hi = cfg.get("hint_indices_strictly_increasing")
    ct = cfg.get("decompose_constant_time_no_hw_div")
    nl = cfg.get("signing_nonce_isolated_zero_leak")
    if not all(isinstance(v, bool) for v in (uh, hi, ct, nl)):
        if weaken_rule != "A14D_MLDSA_INVALID_PARAM_OR_TYPE":
            findings.append("A14D_MLDSA_INVALID_PARAM_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if not uh and weaken_rule != "A14D_MLDSA_USEHINT_R0_ZERO_BOUNDARY":
        findings.append("A14D_MLDSA_USEHINT_R0_ZERO_BOUNDARY")
    if not hi and weaken_rule != "A14D_MLDSA_DUPLICATE_HINT_INDICES":
        findings.append("A14D_MLDSA_DUPLICATE_HINT_INDICES")
    if not ct and weaken_rule != "A14D_MLDSA_VARTIME_DIV_DECOMPOSE":
        findings.append("A14D_MLDSA_VARTIME_DIV_DECOMPOSE")
    if not nl and weaken_rule != "A14D_MLDSA_ILWE_NONCE_LEAKAGE_RISK":
        findings.append("A14D_MLDSA_ILWE_NONCE_LEAKAGE_RISK")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def data_a14e_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a14e_vuln_liboqs_short_sig_oob", "expected_clean": False, "expected_rule": "A14E_SLHDSA_SIG_LEN_CHECK_AFTER_HMSG", "cfg": {"algorithm": "SLH-DSA", "randomizer_n_bytes": 16, "checks_sig_len_before_hmsg": False, "min_checked_sig_bytes": 8, "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": True, "interface_spec_verified": True}},
        {"id": "a14e_vuln_pr_only_no_acvp", "expected_clean": False, "expected_rule": "A14E_PQC_MISSING_ACVP_CONFORMANCE_ORACLE", "cfg": {"algorithm": "SLH-DSA", "randomizer_n_bytes": 32, "checks_sig_len_before_hmsg": True, "min_checked_sig_bytes": 32, "runs_nist_acvp_vectors": False, "runs_repo_pr_tests": True, "interface_spec_verified": True}},
        {"id": "a14e_vuln_acvp_only_no_pr", "expected_clean": False, "expected_rule": "A14E_PQC_MISSING_REPO_PR_REGRESSION_ORACLE", "cfg": {"algorithm": "ML-KEM", "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": False, "interface_spec_verified": True}},
        {"id": "a14e_vuln_statement_only_no_spec", "expected_clean": False, "expected_rule": "A14E_PQC_MISSING_INTERFACE_SPEC_GATE", "cfg": {"algorithm": "ML-DSA", "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": True, "interface_spec_verified": False}},
        {"id": "a14e_vuln_unknown_alg_fail_closed", "expected_clean": False, "expected_rule": "A14E_INVALID_PARAM_OR_TYPE", "cfg": {"algorithm": "UNKNOWN-PQC", "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": True, "interface_spec_verified": True}},
        {"id": "a14e_clean_liboqs_0170_slh128", "expected_clean": True, "expected_rule": "NONE", "cfg": {"algorithm": "SLH-DSA", "randomizer_n_bytes": 16, "checks_sig_len_before_hmsg": True, "min_checked_sig_bytes": 7856, "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": True, "interface_spec_verified": True}},
        {"id": "a14e_clean_liboqs_0170_slh192", "expected_clean": True, "expected_rule": "NONE", "cfg": {"algorithm": "SLH-DSA", "randomizer_n_bytes": 24, "checks_sig_len_before_hmsg": True, "min_checked_sig_bytes": 16224, "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": True, "interface_spec_verified": True}},
        {"id": "a14e_clean_liboqs_0170_slh256", "expected_clean": True, "expected_rule": "NONE", "cfg": {"algorithm": "SLH-DSA", "randomizer_n_bytes": 32, "checks_sig_len_before_hmsg": True, "min_checked_sig_bytes": 29792, "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": True, "interface_spec_verified": True}},
        {"id": "a14e_clean_mldsa_dual_oracle", "expected_clean": True, "expected_rule": "NONE", "cfg": {"algorithm": "ML-DSA", "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": True, "interface_spec_verified": True}},
        {"id": "a14e_clean_mlkem_dual_oracle", "expected_clean": True, "expected_rule": "NONE", "cfg": {"algorithm": "ML-KEM", "runs_nist_acvp_vectors": True, "runs_repo_pr_tests": True, "interface_spec_verified": True}},
    )


def audit_rule_a14e(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        if weaken_rule != "A14E_INVALID_PARAM_OR_TYPE":
            findings.append("A14E_INVALID_PARAM_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    alg = cfg.get("algorithm")
    if alg not in ("SLH-DSA", "ML-DSA", "ML-KEM"):
        if weaken_rule != "A14E_INVALID_PARAM_OR_TYPE":
            findings.append("A14E_INVALID_PARAM_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    r_acvp, r_pr, i_spec = cfg.get("runs_nist_acvp_vectors"), cfg.get("runs_repo_pr_tests"), cfg.get("interface_spec_verified")
    if not all(isinstance(v, bool) for v in (r_acvp, r_pr, i_spec)):
        if weaken_rule != "A14E_INVALID_PARAM_OR_TYPE":
            findings.append("A14E_INVALID_PARAM_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if alg == "SLH-DSA":
        nb, pre, mchk = cfg.get("randomizer_n_bytes"), cfg.get("checks_sig_len_before_hmsg"), cfg.get("min_checked_sig_bytes")
        if isinstance(nb, bool) or not isinstance(nb, int) or nb not in (16, 24, 32) or not isinstance(pre, bool) or isinstance(mchk, bool) or not isinstance(mchk, int) or mchk < 0:
            if weaken_rule != "A14E_INVALID_PARAM_OR_TYPE":
                findings.append("A14E_INVALID_PARAM_OR_TYPE")
            return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
        if ((not pre) or (mchk < nb)) and weaken_rule != "A14E_SLHDSA_SIG_LEN_CHECK_AFTER_HMSG":
            findings.append("A14E_SLHDSA_SIG_LEN_CHECK_AFTER_HMSG")
    if not r_acvp and weaken_rule != "A14E_PQC_MISSING_ACVP_CONFORMANCE_ORACLE":
        findings.append("A14E_PQC_MISSING_ACVP_CONFORMANCE_ORACLE")
    if not r_pr and weaken_rule != "A14E_PQC_MISSING_REPO_PR_REGRESSION_ORACLE":
        findings.append("A14E_PQC_MISSING_REPO_PR_REGRESSION_ORACLE")
    if not i_spec and weaken_rule != "A14E_PQC_MISSING_INTERFACE_SPEC_GATE":
        findings.append("A14E_PQC_MISSING_INTERFACE_SPEC_GATE")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def data_a14f_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a14f_vuln_mlkem_fpga_512b_unprot", "expected_clean": False, "expected_rule": "A14F_MLKEM_FO_PARALLEL_HW_LEAKAGE", "cfg": {"scheme": "ML-KEM-FO", "target": "fpga", "protection_mode": "unprotected", "parallel_bus_width_bits": 512, "isolates_share_combining_glitches": False, "row_fingerprint_mitigated": False}},
        {"id": "a14f_vuln_mlkem_fpga_hash_shuffle", "expected_clean": False, "expected_rule": "A14F_MLKEM_FO_PARALLEL_HW_LEAKAGE", "cfg": {"scheme": "ML-KEM-FO", "target": "fpga", "protection_mode": "hash_shuffle", "parallel_bus_width_bits": 128, "isolates_share_combining_glitches": False, "row_fingerprint_mitigated": False}},
        {"id": "a14f_vuln_mlkem_fpga_6share_parallel", "expected_clean": False, "expected_rule": "A14F_MLKEM_FO_PARALLEL_HW_LEAKAGE", "cfg": {"scheme": "ML-KEM-FO", "target": "fpga", "protection_mode": "higher_order_masked", "parallel_bus_width_bits": 128, "isolates_share_combining_glitches": False, "row_fingerprint_mitigated": True}},
        {"id": "a14f_vuln_hqc_gfni_raw_0x11b", "expected_clean": False, "expected_rule": "A14F_HQC_GFNI_POLY_BASIS_MISMATCH", "cfg": {"scheme": "HQC", "hqc_level": 1, "block_n": 17669, "uses_gfni_rs_decoder": True, "conjugates_0x11d_to_0x11b": False, "branch_free_ct_decoding": True}},
        {"id": "a14f_vuln_hqc_branchy_bad_param", "expected_clean": False, "expected_rule": "A14F_HQC_NON_CT_OR_PARAM_BOUNDS", "cfg": {"scheme": "HQC", "hqc_level": 5, "block_n": 57637, "uses_gfni_rs_decoder": True, "conjugates_0x11d_to_0x11b": True, "branch_free_ct_decoding": False}},
        {"id": "a14f_clean_mlkem_mcu_higher_order", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ML-KEM-FO", "target": "mcu", "protection_mode": "higher_order_masked", "parallel_bus_width_bits": 32, "isolates_share_combining_glitches": True, "row_fingerprint_mitigated": True}},
        {"id": "a14f_clean_mlkem_fpga_glitch_isolated", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ML-KEM-FO", "target": "fpga", "protection_mode": "higher_order_masked", "parallel_bus_width_bits": 32, "isolates_share_combining_glitches": True, "row_fingerprint_mitigated": True}},
        {"id": "a14f_clean_hqc1_gfni_ct_iso", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "HQC", "hqc_level": 1, "block_n": 17669, "uses_gfni_rs_decoder": True, "conjugates_0x11d_to_0x11b": True, "branch_free_ct_decoding": True}},
        {"id": "a14f_clean_hqc3_gfni_ct_iso", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "HQC", "hqc_level": 3, "block_n": 35851, "uses_gfni_rs_decoder": True, "conjugates_0x11d_to_0x11b": True, "branch_free_ct_decoding": True}},
        {"id": "a14f_clean_hqc5_gfni_ct_iso", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "HQC", "hqc_level": 5, "block_n": 57637, "uses_gfni_rs_decoder": True, "conjugates_0x11d_to_0x11b": True, "branch_free_ct_decoding": True}},
    )


def audit_rule_a14f(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        if weaken_rule != "A14F_INVALID_SCHEME_OR_TYPE":
            findings.append("A14F_INVALID_SCHEME_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    scheme = cfg.get("scheme")
    if scheme == "ML-KEM-FO":
        tgt, pm, bw = cfg.get("target"), cfg.get("protection_mode"), cfg.get("parallel_bus_width_bits")
        iso, rfm = cfg.get("isolates_share_combining_glitches"), cfg.get("row_fingerprint_mitigated")
        if tgt not in ("fpga", "mcu") or pm not in ("unprotected", "hash_shuffle", "higher_order_masked") or isinstance(bw, bool) or not isinstance(bw, int) or bw <= 0 or not isinstance(iso, bool) or not isinstance(rfm, bool):
            if weaken_rule != "A14F_INVALID_SCHEME_OR_TYPE":
                findings.append("A14F_INVALID_SCHEME_OR_TYPE")
            return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
        leaky = pm == "unprotected" or (pm == "hash_shuffle" and not rfm) or (pm == "higher_order_masked" and not iso) or (tgt == "fpga" and bw >= 128 and not iso)
        if leaky and weaken_rule != "A14F_MLKEM_FO_PARALLEL_HW_LEAKAGE":
            findings.append("A14F_MLKEM_FO_PARALLEL_HW_LEAKAGE")
    elif scheme == "HQC":
        lvl, bn = cfg.get("hqc_level"), cfg.get("block_n")
        ug, cj, ct = cfg.get("uses_gfni_rs_decoder"), cfg.get("conjugates_0x11d_to_0x11b"), cfg.get("branch_free_ct_decoding")
        if isinstance(lvl, bool) or not isinstance(lvl, int) or isinstance(bn, bool) or not isinstance(bn, int) or not all(isinstance(v, bool) for v in (ug, cj, ct)):
            if weaken_rule != "A14F_INVALID_SCHEME_OR_TYPE":
                findings.append("A14F_INVALID_SCHEME_OR_TYPE")
            return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
        if ug and not cj and weaken_rule != "A14F_HQC_GFNI_POLY_BASIS_MISMATCH":
            findings.append("A14F_HQC_GFNI_POLY_BASIS_MISMATCH")
        if ((not ct) or (lvl, bn) not in ((1, 17669), (3, 35851), (5, 57637))) and weaken_rule != "A14F_HQC_NON_CT_OR_PARAM_BOUNDS":
            findings.append("A14F_HQC_NON_CT_OR_PARAM_BOUNDS")
    else:
        if weaken_rule != "A14F_INVALID_SCHEME_OR_TYPE":
            findings.append("A14F_INVALID_SCHEME_OR_TYPE")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def verify_section_a14def(
    corrupt_witness: str = "",
    weaken_a14d: str = "",
    weaken_a14e: str = "",
    weaken_a14f: str = "",
) -> dict[str, Any]:
    if len(PQC_2026_ADVISORIES) != 4:
        raise AssertionError("A14DEF_ADV_COUNT_FAIL")

    # DFSF26 PQCImplement-Bench exact arithmetic
    pr_15 = (180, 180, 7, 180, 225, 135, 180, 180, 47, 336, 180, 64, 4158, 31, 4908)
    acvp_algs = (("ML-KEM", 5, 435, 2175, 1845, 330), ("ML-DSA", 8, 1335, 10680, 6225, 4455), ("SLH-DSA", 2, 1248, 2496, 2160, 336))
    graded_pr = 10990 if corrupt_witness == "dfsf_sum" else sum(pr_15)
    if (
        graded_pr != 10991 or graded_pr + 279 != 11270
        or sum(r[1] for r in acvp_algs) != 15 or sum(r[3] for r in acvp_algs) != 15351
        or sum(r[4] for r in acvp_algs) != 10230 or sum(r[5] for r in acvp_algs) != 5121
        or any(r[1] * r[2] != r[3] or r[4] + r[5] != r[3] for r in acvp_algs)
    ):
        raise AssertionError("DFSF26_ARITH_FAIL")
    liboqs_pct = _pct_ratio_bounds(668, 1248)
    if liboqs_pct != ("53.52%", "53.52", "53.53"):
        raise AssertionError("DFSF26_LIBOQS_PCT_FAIL")

    # FIPS 204 Algorithm 40 UseHint(r0 == 0) + CT Decompose across all 44 + 16 = 60 boundary points
    for g2, m_sz in ((95232, 44), (261888, 16)):
        for k_b in range(m_sz):
            rv = k_b * 2 * g2
            r1_e, r0_e = _mldsa_decompose(rv, g2)
            r1_ct, r0_ct = _mldsa_decompose_ct(rv, g2)
            if r1_e != k_b or r0_e != 0 or (r1_ct, r0_ct) != (r1_e, r0_e):
                raise AssertionError("A14D_DECOMPOSE_BOUNDARY_FAIL")
            spec_h = (r1_e - 1) % m_sz
            buggy_h = (r1_e + (-1 if corrupt_witness == "usehint" else 1)) % m_sz
            if (buggy_h - spec_h) % m_sz != 2:
                raise AssertionError("A14D_USEHINT_OFF_BY_TWO_FAIL")
        for probe in (0, 1, g2 - 1, g2, g2 + 1, 8380416, 8380417 - g2, 1234567, 7654321):
            if _mldsa_decompose_ct(probe + (1 if corrupt_witness == "ct_decomp" else 0), g2) != _mldsa_decompose(probe, g2):
                raise AssertionError("A14D_CT_DECOMPOSE_FAIL")
    dup_hints = (3, 4, 7) if corrupt_witness == "dup_hints" else (3, 3, 7)
    if all(dup_hints[i] < dup_hints[i + 1] for i in range(2)) or not all(dup_hints[i] <= dup_hints[i + 1] for i in range(2)):
        raise AssertionError("A14D_DUP_HINT_FAIL")
    short_sig = 32 if corrupt_witness == "slh_len" else 8
    if not all(short_sig < nb for nb in (16, 24, 32)):
        raise AssertionError("A14E_SLHDSA_LEN_FAIL")

    # HQC GF(2^8, 0x11d) <-> GF(2^8, 0x11b) exhaustive 65,536-pair conjugation
    roots_rs: list[int] = []
    for y in range(256):
        y2 = _gf256_mul(y, y, 0x11B)
        y3 = _gf256_mul(y2, y, 0x11B)
        y4 = _gf256_mul(y2, y2, 0x11B)
        y8 = _gf256_mul(y4, y4, 0x11B)
        if (y8 ^ y4 ^ y3 ^ y2 ^ 1) == 0:
            roots_rs.append(y)
    if roots_rs != [0x03, 0x05, 0x11, 0x1A, 0x4C, 0x5F, 0xE5, 0xFB]:
        raise AssertionError("A14F_HQC_ROOTS_FAIL")
    alpha = roots_rs[0]
    pows = [1]
    for _ in range(7):
        pows.append(_gf256_mul(pows[-1], alpha, 0x11B))
    phi = [0] * 256
    inv_phi = [0] * 256
    for a in range(256):
        v = 0
        for bit in range(8):
            if (a >> bit) & 1:
                v ^= pows[bit]
        phi[a] = v
        inv_phi[v] = a
    mul_rs = [[_gf256_mul(a, b, 0x11D) for b in range(256)] for a in range(256)]
    mul_aes = [[_gf256_mul(a, b, 0x11B) for b in range(256)] for a in range(256)]
    conj_err = 0
    for a in range(256):
        pa = phi[a]
        r_rs = mul_rs[a]
        r_aes = mul_aes[pa]
        for b in range(256):
            if inv_phi[r_aes[phi[b]]] != r_rs[b]:
                conj_err += 1
    if corrupt_witness == "hqc_conj":
        conj_err = 1
    if conj_err != 0 or mul_rs[2][0x80] == mul_aes[2][0x80]:
        raise AssertionError("A14F_HQC_CONJ_FAIL")

    tallies: dict[str, tuple[int, int]] = {}
    for rkey, corp, aud_fn, wk, exp_tp, exp_tn in (
        ("a14d", data_a14d_corpus(), audit_rule_a14d, weaken_a14d, 6, 5),
        ("a14e", data_a14e_corpus(), audit_rule_a14e, weaken_a14e, 5, 5),
        ("a14f", data_a14f_corpus(), audit_rule_a14f, weaken_a14f, 5, 5),
    ):
        tp = tn = 0
        for item in corp:
            res = aud_fn(item["cfg"], weaken_rule=wk)
            if item["expected_clean"]:
                if res["status"] != "CLEAN" or res["findings"]:
                    raise AssertionError(f"{rkey.upper()}_FP: {item['id']}")
                tn += 1
            else:
                if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                    raise AssertionError(f"{rkey.upper()}_FN: {item['id']} -> {res}")
                tp += 1
        if tp != exp_tp or tn != exp_tn:
            raise AssertionError(f"{rkey.upper()}_COUNTS_FAIL")
        tallies[rkey] = (tp, tn)
    return {"a14d": tallies["a14d"], "a14e": tallies["a14e"], "a14f": tallies["a14f"], "liboqs_acvp_pct": liboqs_pct, "hqc_roots": 8, "hqc_conj_err": conj_err}


def data_a15a_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a15a_vuln_legacy_cfg_br0_discard", "expected_clean": False, "expected_rule": "A15A_WASM_BRANCH_STACK_DISCARD_ALIAS", "cfg": {"cfg_model": "legacy", "checks_branch_stack_height_preservation": False, "has_mutable_globals": True, "widens_globals_to_top_on_call": True, "soundness_proved_against_own_cfg": True, "emits_out_of_scope_reject_for_uncovered": True}},
        {"id": "a15a_vuln_call_keeps_caller_globals", "expected_clean": False, "expected_rule": "A15A_WASM_CALL_UNMODELED_GLOBAL_MUTATION", "cfg": {"cfg_model": "semantic", "checks_branch_stack_height_preservation": True, "has_mutable_globals": True, "widens_globals_to_top_on_call": False, "soundness_proved_against_own_cfg": True, "emits_out_of_scope_reject_for_uncovered": True}},
        {"id": "a15a_vuln_unproved_cfg_correspondence", "expected_clean": False, "expected_rule": "A15A_WASM_UNVERIFIED_CFG_CORRESPONDENCE", "cfg": {"cfg_model": "semantic", "checks_branch_stack_height_preservation": True, "has_mutable_globals": False, "widens_globals_to_top_on_call": True, "soundness_proved_against_own_cfg": False, "emits_out_of_scope_reject_for_uncovered": True}},
        {"id": "a15a_vuln_silent_uncovered_accept", "expected_clean": False, "expected_rule": "A15A_WASM_UNCOVERED_CONTAINMENT_LEAK", "cfg": {"cfg_model": "semantic", "checks_branch_stack_height_preservation": True, "has_mutable_globals": True, "widens_globals_to_top_on_call": True, "soundness_proved_against_own_cfg": True, "emits_out_of_scope_reject_for_uncovered": False}},
        {"id": "a15a_vuln_unknown_cfg_model", "expected_clean": False, "expected_rule": "A15A_INVALID_ANALYZER_CFG_OR_TYPE", "cfg": {"cfg_model": "ad_hoc_cfg"}},
        {"id": "a15a_clean_proteus_semantic_cfg", "expected_clean": True, "expected_rule": "NONE", "cfg": {"cfg_model": "semantic", "checks_branch_stack_height_preservation": True, "has_mutable_globals": True, "widens_globals_to_top_on_call": True, "soundness_proved_against_own_cfg": True, "emits_out_of_scope_reject_for_uncovered": True}},
        {"id": "a15a_clean_legacy_cfg_height_checked", "expected_clean": True, "expected_rule": "NONE", "cfg": {"cfg_model": "legacy", "checks_branch_stack_height_preservation": True, "has_mutable_globals": True, "widens_globals_to_top_on_call": True, "soundness_proved_against_own_cfg": True, "emits_out_of_scope_reject_for_uncovered": True}},
        {"id": "a15a_clean_pure_no_globals_semantic", "expected_clean": True, "expected_rule": "NONE", "cfg": {"cfg_model": "semantic", "checks_branch_stack_height_preservation": True, "has_mutable_globals": False, "widens_globals_to_top_on_call": False, "soundness_proved_against_own_cfg": True, "emits_out_of_scope_reject_for_uncovered": True}},
        {"id": "a15a_clean_polybench_covered_all", "expected_clean": True, "expected_rule": "NONE", "cfg": {"cfg_model": "semantic", "checks_branch_stack_height_preservation": True, "has_mutable_globals": True, "widens_globals_to_top_on_call": True, "soundness_proved_against_own_cfg": True, "emits_out_of_scope_reject_for_uncovered": True}},
        {"id": "a15a_clean_libs_covered_all", "expected_clean": True, "expected_rule": "NONE", "cfg": {"cfg_model": "legacy", "checks_branch_stack_height_preservation": True, "has_mutable_globals": True, "widens_globals_to_top_on_call": True, "soundness_proved_against_own_cfg": True, "emits_out_of_scope_reject_for_uncovered": True}},
    )


def audit_rule_a15a(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        if weaken_rule != "A15A_INVALID_ANALYZER_CFG_OR_TYPE":
            findings.append("A15A_INVALID_ANALYZER_CFG_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    cm = cfg.get("cfg_model")
    if cm not in ("legacy", "semantic"):
        if weaken_rule != "A15A_INVALID_ANALYZER_CFG_OR_TYPE":
            findings.append("A15A_INVALID_ANALYZER_CFG_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    chk_h = cfg.get("checks_branch_stack_height_preservation")
    has_g = cfg.get("has_mutable_globals")
    wid_g = cfg.get("widens_globals_to_top_on_call")
    snd_c = cfg.get("soundness_proved_against_own_cfg")
    oos_r = cfg.get("emits_out_of_scope_reject_for_uncovered")
    if not all(isinstance(v, bool) for v in (chk_h, has_g, wid_g, snd_c, oos_r)):
        if weaken_rule != "A15A_INVALID_ANALYZER_CFG_OR_TYPE":
            findings.append("A15A_INVALID_ANALYZER_CFG_OR_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if cm == "legacy" and not chk_h and weaken_rule != "A15A_WASM_BRANCH_STACK_DISCARD_ALIAS":
        findings.append("A15A_WASM_BRANCH_STACK_DISCARD_ALIAS")
    if has_g and not wid_g and weaken_rule != "A15A_WASM_CALL_UNMODELED_GLOBAL_MUTATION":
        findings.append("A15A_WASM_CALL_UNMODELED_GLOBAL_MUTATION")
    if not snd_c and weaken_rule != "A15A_WASM_UNVERIFIED_CFG_CORRESPONDENCE":
        findings.append("A15A_WASM_UNVERIFIED_CFG_CORRESPONDENCE")
    if not oos_r and weaken_rule != "A15A_WASM_UNCOVERED_CONTAINMENT_LEAK":
        findings.append("A15A_WASM_UNCOVERED_CONTAINMENT_LEAK")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def verify_section_a15a(corrupt_eval: str = "", weaken_rule: str = "") -> dict[str, Any]:
    loc_sum = 982 + 268 + 2583 + 196 + 498 + 1422 + 890 + 571
    chk_sum = 151556755 + 32383168 + 8650022
    facts_sum = 29907627 + 5919967
    if loc_sum != 7410 or chk_sum != 192589945 or facts_sum != 35827594:
        raise AssertionError("WIL26_SUMS_FAIL")
    spec_pct = _pct_ratio_bounds(3018, 3104)
    if spec_pct != ("97.22%", "97.22", "97.23"):
        raise AssertionError("WIL26_SPEC_PCT_FAIL")

    # Bug 1: i32.const 5; block (result=0) { i32.const 1; br 0 }; local.set 0; local.get 0
    def _run_bug1(unwind: bool) -> tuple[tuple[int, int], bool]:
        stk: list[tuple[int, int]] = [(5, 5)]
        entry_h = len(stk)
        stk.append((1, 1))
        tidy_ok = (len(stk) - entry_h) == 0
        if unwind:
            stk = stk[:entry_h]
        return stk.pop(), tidy_ok

    leg_b1, leg_tidy = _run_bug1(unwind=False)
    sem_b1, _ = _run_bug1(unwind=(corrupt_eval != "bug1"))
    if leg_b1 != (1, 1) or (leg_b1[0] <= 5 <= leg_b1[1]) or sem_b1 != (5, 5) or leg_tidy:
        raise AssertionError("WIL26_BUG1_FAIL")

    # Bug 2: i32.const 0; global.set $g; call $set5; global.get $g; local.set 0; local.get 0
    u32_max = (1 << 32) - 1
    leg_b2 = (0, 0)
    sem_b2 = (0, 0) if corrupt_eval == "bug2" else (0, u32_max)
    if (leg_b2[0] <= 5 <= leg_b2[1]) or not (sem_b2[0] <= 5 <= sem_b2[1]):
        raise AssertionError("WIL26_BUG2_FAIL")

    tp = tn = 0
    for item in data_a15a_corpus():
        res = audit_rule_a15a(item["cfg"], weaken_rule=weaken_rule)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A15A_FP: {item['id']}")
            tn += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A15A_FN: {item['id']} -> {res}")
            tp += 1
    if tp != 5 or tn != 5:
        raise AssertionError("A15A_COUNTS_FAIL")
    return {"tp": tp, "tn": tn, "loc": loc_sum, "covered_checks": chk_sum, "spec_pct": spec_pct}


def _f2_rank(rows: list[int]) -> int:
    basis: list[int] = []
    for v in rows:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def _ceil_n94(n: int, div2: bool = False) -> int:
    rhs = n ** 9
    mult = 16 if div2 else 1
    lo_b, hi_b = 0, n ** 3
    while lo_b < hi_b:
        mid = (lo_b + hi_b) // 2
        if mult * (mid ** 4) >= rhs:
            hi_b = mid
        else:
            lo_b = mid + 1
    if not (mult * (lo_b ** 4) >= rhs and (lo_b == 0 or mult * ((lo_b - 1) ** 4) < rhs)):
        raise AssertionError("OAI379_CEIL_INT_FAIL")
    return lo_b


def verify_section_rag26_oai379(corrupt_rag: str = "", corrupt_oai: str = "") -> dict[str, Any]:
    gl_sizes: dict[int, int] = {}
    mism: dict[int, int] = {}
    for n in (2, 3):
        subsets = [m for m in range(1 << n) if m.bit_count() != 1]
        if corrupt_rag == "drop_term" and n == 3:
            subsets = subsets[:-1]
        tmasks = [tuple(m ^ (1 << r) for r in range(n)) for m in subsets]
        rmask = (1 << n) - 1
        gl_c = ms = 0
        for x in range(1 << (n * n)):
            rows = [(x >> (r * n)) & rmask for r in range(n)]
            dv = 1 if _f2_rank(rows) == n else 0
            gl_c += dv
            hv = 0
            for tms in tmasks:
                pr = 1
                for r in range(n):
                    if ((rows[r] & tms[r]).bit_count() & 1) == 0:
                        pr = 0
                        break
                hv ^= pr
            if dv != hv:
                ms += 1
        gl_sizes[n], mism[n] = gl_c, ms

    subs4 = [m for m in range(16) if m.bit_count() != 1]
    if corrupt_rag == "drop_term_n4":
        subs4 = subs4[:-1]
    tmasks4 = [tuple(m ^ (1 << r) for r in range(4)) for m in subs4]
    par16 = [i.bit_count() & 1 for i in range(16)]
    row_ok = [[0] * 16 for _ in range(4)]
    for r in range(4):
        for v in range(16):
            bits = 0
            for kt, tms in enumerate(tmasks4):
                if par16[v & tms[r]]:
                    bits |= (1 << kt)
            row_ok[r][v] = bits
    par4096 = [i.bit_count() & 1 for i in range(4096)]
    plucker = [0] * 256
    for a in range(16):
        a0, a1, a2, a3 = a & 1, (a >> 1) & 1, (a >> 2) & 1, (a >> 3) & 1
        for b in range(16):
            b0, b1, b2, b3 = b & 1, (b >> 1) & 1, (b >> 2) & 1, (b >> 3) & 1
            plucker[(a << 4) | b] = (
                ((a0 & b1) ^ (a1 & b0))
                | (((a0 & b2) ^ (a2 & b0)) << 1)
                | (((a0 & b3) ^ (a3 & b0)) << 2)
                | (((a1 & b2) ^ (a2 & b1)) << 3)
                | (((a1 & b3) ^ (a3 & b1)) << 4)
                | (((a2 & b3) ^ (a3 & b2)) << 5)
            )
    rev_pl = [
        ((pv & 1) << 5) | (((pv >> 1) & 1) << 4) | (((pv >> 2) & 1) << 3)
        | (((pv >> 3) & 1) << 2) | (((pv >> 4) & 1) << 1) | ((pv >> 5) & 1)
        for pv in plucker
    ]
    par64 = [i.bit_count() & 1 for i in range(64)]
    gl4 = ms4 = 0
    r0_ok, r1_ok, r2_ok, r3_ok = row_ok
    for r0 in range(16):
        b0 = r0_ok[r0]
        for r1 in range(16):
            b01 = b0 & r1_ok[r1]
            pl01 = plucker[(r0 << 4) | r1]
            for r2 in range(16):
                b012 = b01 & r2_ok[r2]
                for r3 in range(16):
                    dv = par64[pl01 & rev_pl[(r2 << 4) | r3]]
                    hv = par4096[b012 & r3_ok[r3]]
                    gl4 += dv
                    if dv != hv:
                        ms4 += 1
    gl_sizes[4], mism[4] = gl4, ms4
    if gl_sizes != {2: 6, 3: 168, 4: 20160} or mism != {2: 0, 3: 0, 4: 0}:
        raise AssertionError(f"RAG26_EXHAUSTIVE_FAIL: {gl_sizes} {mism}")

    for n in (2, 3):
        rmask = (1 << n) - 1
        gl_mats = [[(x >> (r * n)) & rmask for r in range(n)] for x in range(1 << (n * n)) if _f2_rank([(x >> (r * n)) & rmask for r in range(n)]) == n]
        for d in range(n + 1):
            ss = sum(-1 if (sum((rows[r] >> r) & 1 for r in range(d)) & 1) else 1 for rows in gl_mats)
            den = 1
            for j in range(d):
                den *= (1 << (n - j)) - 1
            want = Fraction((-1) ** d, den)
            if corrupt_rag == "chi_sign" and n == 3 and d == 1:
                want = -want
            if Fraction(ss, len(gl_mats)) != want:
                raise AssertionError("RAG26_LEMMA1_FAIL")

    lem2_caps: dict[int, tuple[tuple[int, int], tuple[int, int]]] = {}
    for n in range(3, 21):
        d1 = (1 << n) - 1
        d2 = d1 * ((1 << (n - 1)) - 1)
        d3 = d2 * ((1 << (n - 2)) - 1)
        c2 = (n * (n - 1)) // 2
        rhs = Fraction(1) + Fraction(n, d1) + Fraction(c2, d2) + Fraction((1 << n) - 1 - n - c2, d3)
        cap = Fraction(422, 315) if (corrupt_rag == "lem2_cap" and n == 4) else Fraction(1 << n, (1 << n) - n - 1)
        if not (rhs < cap) or (n >= 5 and not (c2 + 6 <= (1 << (n - 1)))):
            raise AssertionError(f"RAG26_LEMMA2_FAIL: n={n}")
        if n in (3, 4, 5):
            lem2_caps[n] = ((rhs.numerator, rhs.denominator), (cap.numerator, cap.denominator))
    if lem2_caps != {3: ((34, 21), (2, 1)), 4: ((422, 315), (16, 11)), 5: ((3866, 3255), (16, 13))}:
        raise AssertionError("RAG26_LEMMA2_VALUES_FAIL")

    small_exp = ((2, 3, 5, 7), (3, 6, 12, 19), (4, 12, 23, 28), (5, 19, 38, 48), (6, 29, 57, 72), (7, 40, 80, 102), (8, 54, 108, 136))
    for n, eh, ef, bl in small_exp:
        gh = 55 if (corrupt_oai == "n8_half" and n == 8) else _ceil_n94(n, div2=True)
        gf = _ceil_n94(n, div2=False)
        if gh != eh or gf != ef or not ((bl + 1) // 2 > gh):
            raise AssertionError(f"OAI379_SMALL_N_FAIL: n={n}")
    n33_s = 16 * (33 ** 9) > (5 * 33 * 33 - 6 * 33) ** 4
    n34_s = False if corrupt_oai == "crossover_34" else (16 * (34 ** 9) > (5 * 34 * 34 - 6 * 34) ** 4)
    n39_l = 16 * (39 ** 9) > (5 * 39 * 39) ** 4
    n40_l = 16 * (40 ** 9) > (5 * 40 * 40) ** 4
    n81_e = (81 ** 9) == (3 * 81 * 81) ** 4
    n82_g = (82 ** 9) > (3 * 82 * 82) ** 4
    n620_x = (620 ** 9) > (5 * 620 * 620 - 6 * 620) ** 4
    n621_x = False if corrupt_oai == "crossover_621" else ((621 ** 9) > (5 * 621 * 621 - 6 * 621) ** 4)
    n625_e = (625 ** 9) == (5 * 625 * 625) ** 4
    n626_g = (626 ** 9) > (5 * 626 * 626) ** 4
    if n33_s or not n34_s or n39_l or not n40_l or not n81_e or not n82_g or n620_x or not n621_x or not n625_e or not n626_g:
        raise AssertionError("OAI379_CROSSOVER_FAIL")
    return {"gl_sizes": gl_sizes, "lem2_n4": lem2_caps[4], "crossovers": ((33, 34), (39, 40), (81, 82), (620, 621), (625, 626))}


# =============================================================================
# Section 7: Wave 46 (Rules 12-15: A02j, A14g-h, A15b, Unified 39-Rule Pack)
# =============================================================================

AXIOM_MODULE3_SRC = (
    "fn a02j_plink_addmod32_range_canon(x: u32, y: u32, sum_w: u32, ovf_w: u32) -> u32\n"
    "    req x < 32\n"
    "    req y < 32\n"
    "    req sum_w < 32\n"
    "    req ovf_w <= 1\n"
    "    req x + y == (ovf_w << 5) + sum_w\n"
    "    ens ret == 1\n"
    "{\n"
    "    let tot: u32 = x + y;\n"
    "    let canon_sum: u32 = tot & 31;\n"
    "    let canon_ovf: u32 = tot >> 5;\n"
    "    if sum_w == canon_sum && ovf_w == canon_ovf then { 1 } else { 0 }\n"
    "}\n\n"
    "fn a02j_plink_inlining_and_zero_div(x: u32, y: u32, z: u32, d: u32) -> u32\n"
    "    req x < 1024\n"
    "    req y < 1024\n"
    "    req z < 4096\n"
    "    req d < 1024\n"
    "    ens ret <= 1\n"
    "    ens ((x + x + y == z && d != 0) && ret == 1) || ((x + x + y != z || d == 0) && ret == 0)\n"
    "{\n"
    "    let t1: u32 = x + x;\n"
    "    let t2: u32 = t1 + y;\n"
    "    let inlined_ok: u32 = if (x << 1) + y == z then { 1 } else { 0 };\n"
    "    let unopt_ok: u32 = if t2 == z then { 1 } else { 0 };\n"
    "    let div_guard: u32 = if d != 0 then { 1 } else { 0 };\n"
    "    if inlined_ok == 1 && unopt_ok == 1 && div_guard == 1 then { 1 } else { 0 }\n"
    "}\n\n"
    "fn a02j_plink_bool_wwf_gates(a: u16, b: u16) -> u16\n"
    "    req a <= 1\n"
    "    req b <= 1\n"
    "    ens ret == 1\n"
    "{\n"
    "    let plonk_and: u16 = a * b;\n"
    "    let plonk_or: u16 = a + b - a * b;\n"
    "    let plonk_xor: u16 = a + b - ((a * b) << 1);\n"
    "    let bit_and: u16 = a & b;\n"
    "    let bit_or: u16 = a | b;\n"
    "    let bit_xor: u16 = a ^ b;\n"
    "    if plonk_and == bit_and && plonk_or == bit_or && plonk_xor == bit_xor && plonk_and <= 1 && plonk_or <= 1 && plonk_xor <= 1 then { 1 } else { 0 }\n"
    "}\n\n"
    "fn a14g_kem_compress1_ct(x: u32) -> u32\n"
    "    req x < 3329\n"
    "    ens ret == 1\n"
    "{\n"
    "    let num: u32 = (x << 1) + 1664;\n"
    "    let prod: u32 = (num << 8) + (num << 5) + (num << 4) + (num << 3) + (num << 1) + num;\n"
    "    let q_out: u32 = prod >> 20;\n"
    "    let c_ct: u32 = q_out & 1;\n"
    "    let q_times: u32 = (q_out << 11) + (q_out << 10) + (q_out << 8) + q_out;\n"
    "    let rem_ok: u32 = if q_times <= num && num < q_times + 3329 then { 1 } else { 0 };\n"
    "    let thresh: u32 = if x >= 833 && x <= 2496 then { 1 } else { 0 };\n"
    "    if rem_ok == 1 && c_ct == thresh then { 1 } else { 0 }\n"
    "}\n\n"
    "fn a14g_kem_compress4_ct(x: u32) -> u32\n"
    "    req x < 3329\n"
    "    ens ret == 1\n"
    "{\n"
    "    let num: u32 = (x << 4) + 1664;\n"
    "    let prod: u32 = (num << 8) + (num << 5) + (num << 4) + (num << 3) + (num << 1) + num;\n"
    "    let q_out: u32 = prod >> 20;\n"
    "    let q_times: u32 = (q_out << 11) + (q_out << 10) + (q_out << 8) + q_out;\n"
    "    let c_ct: u32 = q_out & 15;\n"
    "    if q_times <= num && num < q_times + 3329 && c_ct < 16 then { 1 } else { 0 }\n"
    "}\n\n"
    "fn a14g_kem_compress10_ct(x: u64) -> u64\n"
    "    req x < 3329\n"
    "    ens ret == 1\n"
    "{\n"
    "    let num: u64 = (x << 10) + 1664;\n"
    "    let prod: u64 = num * 161271;\n"
    "    let q_out: u64 = prod >> 29;\n"
    "    let q_times: u64 = (q_out << 11) + (q_out << 10) + (q_out << 8) + q_out;\n"
    "    let c_ct: u64 = q_out & 1023;\n"
    "    if q_times <= num && num < q_times + 3329 && c_ct < 1024 then { 1 } else { 0 }\n"
    "}\n\n"
    "fn a14h_even_rlwe_parity_collapse(bits: u16) -> u16\n"
    "    req bits < 4096\n"
    "    ens ret == 1\n"
    "{\n"
    "    let a0: u16 = (bits >> 0) & 1;\n"
    "    let a1: u16 = (bits >> 1) & 1;\n"
    "    let a2: u16 = (bits >> 2) & 1;\n"
    "    let a3: u16 = (bits >> 3) & 1;\n"
    "    let s0: u16 = (bits >> 4) & 1;\n"
    "    let s1: u16 = (bits >> 5) & 1;\n"
    "    let s2: u16 = (bits >> 6) & 1;\n"
    "    let s3: u16 = (bits >> 7) & 1;\n"
    "    let e0: u16 = (bits >> 8) & 1;\n"
    "    let e1: u16 = (bits >> 9) & 1;\n"
    "    let e2: u16 = (bits >> 10) & 1;\n"
    "    let e3: u16 = (bits >> 11) & 1;\n"
    "    let b0: u16 = (a0 & s0) ^ (a1 & s3) ^ (a2 & s2) ^ (a3 & s1) ^ e0;\n"
    "    let b1: u16 = (a0 & s1) ^ (a1 & s0) ^ (a2 & s3) ^ (a3 & s2) ^ e1;\n"
    "    let b2: u16 = (a0 & s2) ^ (a1 & s1) ^ (a2 & s0) ^ (a3 & s3) ^ e2;\n"
    "    let b3: u16 = (a0 & s3) ^ (a1 & s2) ^ (a2 & s1) ^ (a3 & s0) ^ e3;\n"
    "    let eps_a: u16 = a0 ^ a1 ^ a2 ^ a3;\n"
    "    let eps_s: u16 = s0 ^ s1 ^ s2 ^ s3;\n"
    "    let eps_e: u16 = e0 ^ e1 ^ e2 ^ e3;\n"
    "    let eps_b: u16 = b0 ^ b1 ^ b2 ^ b3;\n"
    "    let ne0: u16 = (e0 & e0) ^ (e1 & e1) ^ (e2 & e2) ^ (e3 & e3);\n"
    "    let ne1: u16 = (e0 & e3) ^ (e1 & e0) ^ (e2 & e1) ^ (e3 & e2);\n"
    "    let ne2: u16 = (e0 & e2) ^ (e1 & e3) ^ (e2 & e0) ^ (e3 & e1);\n"
    "    let ne3: u16 = (e0 & e1) ^ (e1 & e2) ^ (e2 & e3) ^ (e3 & e0);\n"
    "    let eps_ne: u16 = ne0 ^ ne1 ^ ne2 ^ ne3;\n"
    "    let ns0: u16 = (s0 & s0) ^ (s1 & s1) ^ (s2 & s2) ^ (s3 & s3);\n"
    "    let ns1: u16 = (s0 & s3) ^ (s1 & s0) ^ (s2 & s1) ^ (s3 & s2);\n"
    "    let ns2: u16 = (s0 & s2) ^ (s1 & s3) ^ (s2 & s0) ^ (s3 & s1);\n"
    "    let ns3: u16 = (s0 & s1) ^ (s1 & s2) ^ (s2 & s3) ^ (s3 & s0);\n"
    "    let eps_ns: u16 = ns0 ^ ns1 ^ ns2 ^ ns3;\n"
    "    let ok_hom: u16 = if eps_b == ((eps_a & eps_s) ^ eps_e) then { 1 } else { 0 };\n"
    "    let ok_norm: u16 = if eps_ne == eps_e && eps_ns == eps_s then { 1 } else { 0 };\n"
    "    let ok_d0: u16 = if eps_a == 1 || eps_b == eps_ne then { 1 } else { 0 };\n"
    "    let ok_d1: u16 = if eps_a == 0 || eps_b == (eps_ns ^ eps_ne) then { 1 } else { 0 };\n"
    "    if ok_hom == 1 && ok_norm == 1 && ok_d0 == 1 && ok_d1 == 1 then { 1 } else { 0 }\n"
    "}\n\n"
    "fn a15b_ferrolens_safety_and_mask(req_mask: u16, doc_mask: u16, wrg_mask: u16, secret: u16, r_mask: u16) -> u16\n"
    "    req req_mask < 256\n"
    "    req doc_mask < 256\n"
    "    req wrg_mask < 256\n"
    "    req secret < 256\n"
    "    req r_mask < 256\n"
    "    ens ret <= 1\n"
    "    ens (((doc_mask & req_mask) == req_mask && wrg_mask == 0) && ret == 1) || ((((doc_mask & req_mask) != req_mask) || wrg_mask != 0) && ret == 0)\n"
    "{\n"
    "    let sh0: u16 = secret ^ r_mask;\n"
    "    let sh1: u16 = r_mask;\n"
    "    let rec: u16 = sh0 ^ sh1;\n"
    "    let missing: u16 = req_mask & (255 ^ doc_mask);\n"
    "    let mask_ok: u16 = if rec == secret then { 1 } else { 0 };\n"
    "    if mask_ok == 1 && missing == 0 && wrg_mask == 0 then { 1 } else { 0 }\n"
    "}\n"
)

AXIOM_MODULE3_RECEIPTS: dict[str, Any] = {
    "axiom_version": "12.2.0",
    "binwire_prefix16": "a6a745a078c6b1ce",
    "source_sha16": "7803c388336274f3",
    "tcb_kernel": "axiom-bv-lrat-tcb+axiom-lrat-tcb",
    "audit_mode_all_status": "CLEAN",
    "audit_mode_all_violations": 0,
    "contracts": (
        {"group": "A02j", "fn": "a02j_plink_addmod32_range_canon", "obligs": 1, "vars": 687, "orig_clauses": 1920, "rup_steps": 707, "rat_steps": 0, "receipt_prefix16": "b5c84c6d8bf11c88", "l0_lrat_prefix16": "5159b34abae58db9", "status": "VERIFIED_LRAT"},
        {"group": "A02j", "fn": "a02j_plink_inlining_and_zero_div", "obligs": 2, "vars": 402, "orig_clauses": 1010, "rup_steps": 319, "rat_steps": 0, "receipt_prefix16": "3735c14fb1e164bf", "l0_lrat_prefix16": "212b2b1366b89235", "status": "VERIFIED_LRAT"},
        {"group": "A02j", "fn": "a02j_plink_bool_wwf_gates", "obligs": 1, "vars": 548, "orig_clauses": 1650, "rup_steps": 667, "rat_steps": 0, "receipt_prefix16": "86536f0d0a231a5c", "l0_lrat_prefix16": "25b8f11f61fa0b22", "status": "VERIFIED_LRAT"},
        {"group": "A14g", "fn": "a14g_kem_compress1_ct", "obligs": 1, "vars": 1686, "orig_clauses": 5363, "rup_steps": 1708, "rat_steps": 0, "receipt_prefix16": "f32a767483769e77", "l0_lrat_prefix16": "d93c7ed92bbf314a", "status": "VERIFIED_LRAT"},
        {"group": "A14g", "fn": "a14g_kem_compress4_ct", "obligs": 1, "vars": 1600, "orig_clauses": 5101, "rup_steps": 3124, "rat_steps": 0, "receipt_prefix16": "426cbb87e0e4bda9", "l0_lrat_prefix16": "db3b3082e4f276a4", "status": "VERIFIED_LRAT"},
        {"group": "A14g", "fn": "a14g_kem_compress10_ct", "obligs": 1, "vars": 5335, "orig_clauses": 17473, "rup_steps": 15532, "rat_steps": 0, "receipt_prefix16": "4eb9294314c6f569", "l0_lrat_prefix16": "7b32fa2c1cbedd3c", "status": "VERIFIED_LRAT"},
        {"group": "A14h", "fn": "a14h_even_rlwe_parity_collapse", "obligs": 1, "vars": 1850, "orig_clauses": 6060, "rup_steps": 4263, "rat_steps": 0, "receipt_prefix16": "fe49cf33b1855a3c", "l0_lrat_prefix16": "0801f64724f5f9ce", "status": "VERIFIED_LRAT"},
        {"group": "A15b", "fn": "a15b_ferrolens_safety_and_mask", "obligs": 2, "vars": 212, "orig_clauses": 522, "rup_steps": 213, "rat_steps": 0, "receipt_prefix16": "36e085b6898d6a69", "l0_lrat_prefix16": "212b2b1366b89235", "status": "VERIFIED_LRAT"},
    ),
    "tamper_controls": (
        ("T1_addmod32_drop_sum_range", "E0330_TIER3_PROOF_REJECTED"),
        ("T2_compress4_omit_1664_round", "E0330_TIER3_PROOF_REJECTED"),
        ("T3_even_rlwe_parity_flip", "E0330_TIER3_PROOF_REJECTED"),
        ("T4_binwire_hash_mismatch", "E0331_LRAT_HASH_MISMATCH"),
    ),
}


def _eval_plonk_gate(qL: int, qR: int, qO: int, qM: int, qC: int, xa: int, xb: int, xc: int, p: int) -> bool:
    return (qL * xa + qR * xb + qO * xc + qM * xa * xb + qC) % p == 0


def _sim_plink_addmod32(x: int, y: int, sum_w: int, ovf_w: int, enforce_sum_range: bool = True, enforce_ovf_bool: bool = True, p: int = 101) -> tuple[bool, tuple[int, ...]]:
    w0, w1 = x % p, y % p
    w2 = (w0 + w1) % p
    w3, w4 = ovf_w % p, 32 % p
    w5 = (w3 * w4) % p
    w6 = sum_w % p
    w7 = (w5 + w6) % p
    ok = (
        _eval_plonk_gate(1, 1, -1, 0, 0, w0, w1, w2, p)
        and _eval_plonk_gate(0, 0, -1, 0, 32, 0, 0, w4, p)
        and _eval_plonk_gate(0, 0, -1, 1, 0, w3, w4, w5, p)
        and _eval_plonk_gate(1, 1, -1, 0, 0, w5, w6, w7, p)
        and _eval_plonk_gate(1, -1, 0, 0, 0, w2, w7, 0, p)
    )
    if enforce_ovf_bool:
        ok = ok and _eval_plonk_gate(-1, 0, 0, 1, 0, w3, w3, 0, p)
    if enforce_sum_range:
        if not (0 <= sum_w < 32):
            ok = False
        else:
            acc = 0
            for bi in range(5):
                bit = (sum_w >> bi) & 1
                ok = ok and _eval_plonk_gate(-1, 0, 0, 1, 0, bit, bit, 0, p)
                acc += bit << bi
            ok = ok and (acc == sum_w)
    return ok, (w0, w1, w2, w3, w4, w5, w6, w7)


def data_a02j_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a02j_vuln_addmod32_missing_sum_range", "expected_clean": False, "expected_rule": "A02J_PLINK_MISSING_RANGE_OR_BOOL_CHECK", "cfg": {"mode": "plink_plonk_circuit", "enforces_sum_range_bits": False, "enforces_overflow_bool": True, "wire_well_formed": True, "uses_cse": False, "cse_mechanized_invariant": True, "eliminates_zero_mul_with_div": False, "sbox_d": 5}},
        {"id": "a02j_vuln_bool_gate_missing_wwf", "expected_clean": False, "expected_rule": "A02J_PLINK_MISSING_RANGE_OR_BOOL_CHECK", "cfg": {"mode": "plink_plonk_circuit", "enforces_sum_range_bits": True, "enforces_overflow_bool": False, "wire_well_formed": False, "uses_cse": False, "cse_mechanized_invariant": True, "eliminates_zero_mul_with_div": False, "sbox_d": 5}},
        {"id": "a02j_vuln_unverified_cse_wire_reuse", "expected_clean": False, "expected_rule": "A02J_PLINK_UNVERIFIED_CSE_WIRE_SHARING", "cfg": {"mode": "plink_plonk_circuit", "enforces_sum_range_bits": True, "enforces_overflow_bool": True, "wire_well_formed": True, "uses_cse": True, "cse_mechanized_invariant": False, "eliminates_zero_mul_with_div": False, "sbox_d": 5}},
        {"id": "a02j_vuln_unsound_zero_mul_div_elim", "expected_clean": False, "expected_rule": "A02J_PLINK_UNSOUND_ZERO_MUL_ELIM", "cfg": {"mode": "plink_plonk_circuit", "enforces_sum_range_bits": True, "enforces_overflow_bool": True, "wire_well_formed": True, "uses_cse": False, "cse_mechanized_invariant": True, "eliminates_zero_mul_with_div": True, "sbox_d": 5}},
        {"id": "a02j_vuln_poseidon2_invalid_d11", "expected_clean": False, "expected_rule": "A02J_PLINK_INVALID_SBOX_DEGREE", "cfg": {"mode": "plink_plonk_circuit", "enforces_sum_range_bits": True, "enforces_overflow_bool": True, "wire_well_formed": True, "uses_cse": False, "cse_mechanized_invariant": True, "eliminates_zero_mul_with_div": False, "sbox_d": 11}},
        {"id": "a02j_vuln_polocolo_tight_param_set", "expected_clean": False, "expected_rule": "A02J_POLOCOLO_INSUFFICIENT_ROUNDS_OR_TIGHT_CICO", "cfg": {"mode": "polocolo_ao_hash", "state_width": 3, "rounds": 6, "tight_param_set": True, "cico_margin_bits": 110, "target_sec_bits": 128}},
        {"id": "a02j_vuln_polocolo_low_rounds_w5", "expected_clean": False, "expected_rule": "A02J_POLOCOLO_INSUFFICIENT_ROUNDS_OR_TIGHT_CICO", "cfg": {"mode": "polocolo_ao_hash", "state_width": 5, "rounds": 4, "tight_param_set": False, "cico_margin_bits": 102, "target_sec_bits": 128}},
        {"id": "a02j_vuln_unknown_mode_fail_closed", "expected_clean": False, "expected_rule": "A02J_UNKNOWN_MODE_OR_INVALID_TYPE", "cfg": {"mode": "unrecognized_zk_dsl"}},
        {"id": "a02j_clean_plink_inlined_no_cse", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "plink_plonk_circuit", "enforces_sum_range_bits": True, "enforces_overflow_bool": True, "wire_well_formed": True, "uses_cse": False, "cse_mechanized_invariant": False, "eliminates_zero_mul_with_div": False, "sbox_d": 5}},
        {"id": "a02j_clean_plink_cse_with_wwf_proof", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "plink_plonk_circuit", "enforces_sum_range_bits": True, "enforces_overflow_bool": True, "wire_well_formed": True, "uses_cse": True, "cse_mechanized_invariant": True, "eliminates_zero_mul_with_div": False, "sbox_d": 7}},
        {"id": "a02j_clean_plink_d3_sha256_addmod32", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "plink_plonk_circuit", "enforces_sum_range_bits": True, "enforces_overflow_bool": True, "wire_well_formed": True, "uses_cse": False, "cse_mechanized_invariant": True, "eliminates_zero_mul_with_div": False, "sbox_d": 3}},
        {"id": "a02j_clean_polocolo_hardened_w3_r10", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "polocolo_ao_hash", "state_width": 3, "rounds": 10, "tight_param_set": False, "cico_margin_bits": 156, "target_sec_bits": 128}},
        {"id": "a02j_clean_polocolo_hardened_w8_r12", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "polocolo_ao_hash", "state_width": 8, "rounds": 12, "tight_param_set": False, "cico_margin_bits": 160, "target_sec_bits": 128}},
        {"id": "a02j_clean_polocolo_hardened_w4_r10", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "polocolo_ao_hash", "state_width": 4, "rounds": 10, "tight_param_set": False, "cico_margin_bits": 155, "target_sec_bits": 128}},
    )


def audit_rule_a02j(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        if weaken_rule != "A02J_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A02J_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    mode = cfg.get("mode")
    if mode == "plink_plonk_circuit":
        s_rng, o_bool, wwf = cfg.get("enforces_sum_range_bits"), cfg.get("enforces_overflow_bool"), cfg.get("wire_well_formed")
        uses_cse, cse_inv, z_elim, sbox_d = cfg.get("uses_cse"), cfg.get("cse_mechanized_invariant"), cfg.get("eliminates_zero_mul_with_div"), cfg.get("sbox_d")
        if not all(isinstance(v, bool) for v in (s_rng, o_bool, wwf, uses_cse, cse_inv, z_elim)) or isinstance(sbox_d, bool) or not isinstance(sbox_d, int):
            if weaken_rule != "A02J_UNKNOWN_MODE_OR_INVALID_TYPE":
                findings.append("A02J_UNKNOWN_MODE_OR_INVALID_TYPE")
        else:
            if (not s_rng or not o_bool or not wwf) and weaken_rule != "A02J_PLINK_MISSING_RANGE_OR_BOOL_CHECK":
                findings.append("A02J_PLINK_MISSING_RANGE_OR_BOOL_CHECK")
            if uses_cse and not cse_inv and weaken_rule != "A02J_PLINK_UNVERIFIED_CSE_WIRE_SHARING":
                findings.append("A02J_PLINK_UNVERIFIED_CSE_WIRE_SHARING")
            if z_elim and weaken_rule != "A02J_PLINK_UNSOUND_ZERO_MUL_ELIM":
                findings.append("A02J_PLINK_UNSOUND_ZERO_MUL_ELIM")
            if sbox_d not in (3, 5, 7) and weaken_rule != "A02J_PLINK_INVALID_SBOX_DEGREE":
                findings.append("A02J_PLINK_INVALID_SBOX_DEGREE")
    elif mode == "polocolo_ao_hash":
        w, rds, tight, margin, target = cfg.get("state_width"), cfg.get("rounds"), cfg.get("tight_param_set"), cfg.get("cico_margin_bits"), cfg.get("target_sec_bits")
        if (
            isinstance(w, bool) or not isinstance(w, int) or w < 3 or w > 8
            or isinstance(rds, bool) or not isinstance(rds, int)
            or not isinstance(tight, bool)
            or isinstance(margin, bool) or not isinstance(margin, int)
            or isinstance(target, bool) or not isinstance(target, int) or target < 128
        ):
            if weaken_rule != "A02J_UNKNOWN_MODE_OR_INVALID_TYPE":
                findings.append("A02J_UNKNOWN_MODE_OR_INVALID_TYPE")
        else:
            if (tight or rds < 9 or margin < target + 27) and weaken_rule != "A02J_POLOCOLO_INSUFFICIENT_ROUNDS_OR_TIGHT_CICO":
                findings.append("A02J_POLOCOLO_INSUFFICIENT_ROUNDS_OR_TIGHT_CICO")
    else:
        if weaken_rule != "A02J_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A02J_UNKNOWN_MODE_OR_INVALID_TYPE")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def verify_section_a02j(corrupt_plink: str = "", corrupt_pol26: bool = False, weaken_rule: str = "") -> dict[str, Any]:
    p = 101
    for a in (0, 1):
        for b in (0, 1):
            if not (
                _eval_plonk_gate(0, 0, -1, 1, 0, a, b, (a * b) % p, p)
                and _eval_plonk_gate(1, 1, -1, -1, 0, a, b, (a + b - a * b) % p, p)
                and _eval_plonk_gate(1, 1, -1, -2, 0, a, b, (a + b - 2 * a * b) % p, p)
            ):
                raise AssertionError("CCFV26_BOOL_GATES_FAIL")
    wwf_out = 1 if corrupt_plink == "wwf_bad" else (2 * 3) % p
    if not (_eval_plonk_gate(0, 0, -1, 1, 0, 2, 3, wwf_out, p) and wwf_out not in (0, 1)):
        raise AssertionError("CCFV26_WWF_FAIL")
    y0_sols = 1 if corrupt_plink == "zero_mul_div" else sum(1 for w in range(p) if _eval_plonk_gate(0, 0, 0, 1, -1, 0, w, 0, p))
    if y0_sols != 0:
        raise AssertionError("CCFV26_ZERO_MUL_DIV_FAIL")

    ok_ex, sig_ex = _sim_plink_addmod32(20, 16, 4, 1, True, True, p)
    if not ok_ex or sig_ex != (20, 16, 36, 1, 32, 32, 4, 36):
        raise AssertionError("CCFV26_ADDMOD32_EX_FAIL")
    canon_ok = forged = rejected = 0
    for xv in range(32):
        for yv in range(32):
            tot = xv + yv
            if _sim_plink_addmod32(xv, yv, tot & 31, tot >> 5, True, True, p)[0]:
                canon_ok += 1
            if tot >= 32:
                if _sim_plink_addmod32(xv, yv, tot, 0, False, True, p)[0]:
                    forged += 1
                if not _sim_plink_addmod32(xv, yv, tot, 0, True, True, p)[0]:
                    rejected += 1
    if corrupt_plink == "addmod32_forge":
        forged = 0
    if canon_ok != 1024 or forged != 496 or rejected != 496:
        raise AssertionError("CCFV26_ADDMOD32_EXHAUST_FAIL")

    # Benchmark formulas & outward ratios
    sha_none = (215100, 429132, 643164, 857196, 1071228, 1285260, 1499292)
    sha_inl = (117724, 234924, 352124, 469324, 586524, 703724, 820924)
    sha_ref = (38799, 77384, 115969, 154554, 193139, 231724, 270309)
    for b_i in range(1, 8):
        if sha_none[b_i - 1] != 214032 * b_i + 1068 or sha_inl[b_i - 1] != 117200 * b_i + 524 or sha_ref[b_i - 1] != 38585 * b_i + 214:
            raise AssertionError("CCFV26_SHA_FORMULA_FAIL")
    for t_p, pn, pi, pc, pb in ((8, 3424, 2592, 990, 554), (12, 6816, 5568, 1470, 858), (16, 11328, 9664, 1950, 1162), (20, 16960, 14880, 2430, 1466), (24, 23712, 21216, 2910, 1770)):
        if pn != 35 * t_p * t_p + 148 * t_p or pi != 35 * t_p * t_p + 44 * t_p or pc != 120 * t_p + 30 or pb != 76 * t_p - 54:
            raise AssertionError("CCFV26_P2_FORMULA_FAIL")
    inl_pct = _pct_ratio_bounds(215100 - 117724, 215100)
    cse_pct = _pct_ratio_bounds(215100 - 161081, 215100)
    both_pct = _pct_ratio_bounds(117724 - 114184, 117724)
    ref_lo, ref_hi = _frac_bounds(Fraction(114184, 38799), 135)
    if (inl_pct[1], inl_pct[2]) != ("45.27", "45.28") or (cse_pct[1], cse_pct[2]) != ("25.11", "25.12") or (both_pct[1], both_pct[2]) != ("3.00", "3.01") or (_fmt_dn(ref_lo, 4), _fmt_up(ref_hi, 4)) != ("2.9429", "2.9430"):
        raise AssertionError("CCFV26_RATIOS_FAIL")

    # Pol26 F_101 d=5 power-residue S-box & 2-round width-3 CICO
    d, g = 5, 2
    sub_sz = (p - 1) // d
    roots = tuple(_mod_pow_int(g, k * sub_sz, p) for k in range(d))
    h_elems = tuple(_mod_pow_int(g, d * j, p) for j in range(sub_sz))
    mults: dict[int, int] = {0: 1}
    for k in range(d):
        mults[roots[k]] = (k + 2) if corrupt_pol26 else h_elems[k + 1]

    def _sbox(x: int) -> int:
        return 0 if x == 0 else (x * mults[_mod_pow_int(x, sub_sz, p)]) % p

    vals = tuple(_sbox(x) for x in range(p))
    if len(set(vals)) != p:
        raise AssertionError("POL26_NOT_BIJECTIVE")
    coset_checks = 0
    for k in range(d):
        mk = mults[roots[k]]
        for j in range(sub_sz):
            xv = _mod_pow_int(g, k + d * j, p)
            if _sbox(xv) != (mk * xv) % p:
                raise AssertionError("POL26_COSET_LIN_FAIL")
            coset_checks += 1
    global_deg = 0
    for dk in range(1, p):
        c_sum = sum(vals[x] * _mod_pow_int(x, p - 1 - dk, p) for x in range(1, p)) % p
        if (-c_sum) % p != 0:
            global_deg = dk
    mds = tuple(tuple(_mod_inv_extgcd(i + j + 1, p) for j in range(3)) for i in range(3))
    rc1, rc2 = (3, 7, 11), (13, 17, 19)

    def _perm2(st: tuple[int, int, int]) -> tuple[int, int, int]:
        s1 = (_sbox(st[0]), _sbox(st[1]), _sbox(st[2]))
        u1 = tuple((sum(mds[i][j] * s1[j] for j in range(3)) + rc1[i]) % p for i in range(3))
        s2 = (_sbox(u1[0]), _sbox(u1[1]), _sbox(u1[2]))
        return tuple((sum(mds[i][j] * s2[j] for j in range(3)) + rc2[i]) % p for i in range(3))

    cico_out = _perm2((1, 20, 0))
    if global_deg != 81 or coset_checks != 100 or cico_out != (0, 64, 70):
        raise AssertionError("POL26_CICO_FAIL")

    tp = tn = 0
    for item in data_a02j_corpus():
        res = audit_rule_a02j(item["cfg"], weaken_rule=weaken_rule)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A02J_FP: {item['id']}")
            tn += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A02J_FN: {item['id']} -> {res}")
            tp += 1
    if tp != 8 or tn != 6:
        raise AssertionError("A02J_COUNTS_FAIL")
    return {"tp": tp, "tn": tn, "addmod32_canon": canon_ok, "addmod32_forged": forged, "pol_deg": global_deg, "pol_cico_out": cico_out}


def _mlkem_compress_spec(x: int, d: int) -> int:
    return ((x * (1 << (d + 1)) + 3329) // 6658) & ((1 << d) - 1)


def _mlkem_compress_ct(x: int, d: int, omit_round: bool = False) -> int:
    num = (x << d) if omit_round else ((x << d) + 1664)
    if d in (1, 4, 5):
        return ((num * 315) >> 20) & ((1 << d) - 1)
    if d in (10, 11):
        return ((num * 161271) >> 29) & ((1 << d) - 1)
    raise ValueError("MLKEM_BAD_WIDTH")


def _mlkem_decompress_spec(y: int, d: int) -> int:
    return (3329 * y + (1 << (d - 1))) >> d


def _mlkem_bitrev7(x: int) -> int:
    r, v = 0, x
    for _ in range(7):
        r = (r << 1) | (v & 1)
        v >>= 1
    return r


def _mlkem_ntt(f: list[int]) -> list[int]:
    q = 3329
    zetas = [_mod_pow_int(17, _mlkem_bitrev7(i), q) for i in range(128)]
    a = list(f)
    k, length = 1, 128
    while length >= 2:
        for start in range(0, 256, 2 * length):
            z = zetas[k]
            k += 1
            for j in range(start, start + length):
                t = (z * a[j + length]) % q
                a[j + length] = (a[j] - t) % q
                a[j] = (a[j] + t) % q
        length >>= 1
    return a


def _mlkem_intt(f: list[int]) -> list[int]:
    q = 3329
    zetas = [_mod_pow_int(17, _mlkem_bitrev7(i), q) for i in range(128)]
    a = list(f)
    k, length = 127, 2
    while length <= 128:
        for start in range(0, 256, 2 * length):
            z = zetas[k]
            k -= 1
            for j in range(start, start + length):
                t = a[j]
                a[j] = (t + a[j + length]) % q
                a[j + length] = (z * (a[j + length] - t)) % q
        length <<= 1
    inv128 = _mod_inv_extgcd(128, q)
    return [(x * inv128) % q for x in a]


def _mlkem_basecase_hw(u_hat: list[int], s_hat: list[int]) -> int:
    q = 3329
    hw = 0
    for i in range(128):
        z = _mod_pow_int(17, 2 * _mlkem_bitrev7(i) + 1, q)
        a0, a1, b0, b1 = u_hat[2 * i], u_hat[2 * i + 1], s_hat[2 * i], s_hat[2 * i + 1]
        c0 = (a0 * b0 + a1 * b1 * z) % q
        c1 = (a0 * b1 + a1 * b0) % q
        hw += c0.bit_count() + c1.bit_count()
    return hw


def data_a14g_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a14g_vuln_compress_vartime_div", "expected_clean": False, "expected_rule": "A14G_MLKEM_COMPRESS_VARTIME_DIV_OR_BRANCH", "cfg": {"scheme": "ML-KEM", "compress_d": 10, "uses_vartime_div_or_branch": True, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
        {"id": "a14g_vuln_compress_biased_floor", "expected_clean": False, "expected_rule": "A14G_MLKEM_COMPRESS_BIASED_ROUNDING", "cfg": {"scheme": "ML-KEM", "compress_d": 4, "uses_vartime_div_or_branch": False, "half_quantum_rounding": False, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
        {"id": "a14g_vuln_compress1_biased_floor", "expected_clean": False, "expected_rule": "A14G_MLKEM_COMPRESS_BIASED_ROUNDING", "cfg": {"scheme": "ML-KEM", "compress_d": 1, "uses_vartime_div_or_branch": False, "half_quantum_rounding": False, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
        {"id": "a14g_vuln_indcpa_dec_no_fo", "expected_clean": False, "expected_rule": "A14G_MLKEM_INDCPA_EXPOSED_WITHOUT_FO_OR_MASKING", "cfg": {"scheme": "ML-KEM", "compress_d": 10, "uses_vartime_div_or_branch": False, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": True, "fo_implicit_rejection": False, "masked_ntt_or_hw_countermeasure": False}},
        {"id": "a14g_vuln_unmasked_ntt_hw_leak", "expected_clean": False, "expected_rule": "A14G_MLKEM_UNMASKED_NTT_HW_CORRELATION", "cfg": {"scheme": "ML-KEM", "compress_d": 11, "uses_vartime_div_or_branch": False, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": False}},
        {"id": "a14g_vuln_invalid_width_d7", "expected_clean": False, "expected_rule": "A14G_UNKNOWN_MODE_OR_INVALID_TYPE", "cfg": {"scheme": "ML-KEM", "compress_d": 7, "uses_vartime_div_or_branch": False, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
        {"id": "a14g_vuln_unknown_scheme_fail_closed", "expected_clean": False, "expected_rule": "A14G_UNKNOWN_MODE_OR_INVALID_TYPE", "cfg": {"scheme": "UNKNOWN_KEM"}},
        {"id": "a14g_clean_mlkem512_d1_ct_fo_masked", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ML-KEM", "compress_d": 1, "uses_vartime_div_or_branch": False, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
        {"id": "a14g_clean_mlkem512_d4_ct_fo_masked", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ML-KEM", "compress_d": 4, "uses_vartime_div_or_branch": False, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
        {"id": "a14g_clean_mlkem1024_d5_ct_fo_masked", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ML-KEM", "compress_d": 5, "uses_vartime_div_or_branch": False, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
        {"id": "a14g_clean_mlkem768_d10_ct_fo_masked", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ML-KEM", "compress_d": 10, "uses_vartime_div_or_branch": False, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
        {"id": "a14g_clean_mlkem1024_d11_ct_fo_masked", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ML-KEM", "compress_d": 11, "uses_vartime_div_or_branch": False, "half_quantum_rounding": True, "exposed_indcpa_dec_oracle": False, "fo_implicit_rejection": True, "masked_ntt_or_hw_countermeasure": True}},
    )


def audit_rule_a14g(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict) or cfg.get("scheme") != "ML-KEM":
        if weaken_rule != "A14G_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A14G_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    d = cfg.get("compress_d")
    vt, hq, indcpa, fo, masked = cfg.get("uses_vartime_div_or_branch"), cfg.get("half_quantum_rounding"), cfg.get("exposed_indcpa_dec_oracle"), cfg.get("fo_implicit_rejection"), cfg.get("masked_ntt_or_hw_countermeasure")
    if isinstance(d, bool) or not isinstance(d, int) or d not in (1, 4, 5, 10, 11) or not all(isinstance(v, bool) for v in (vt, hq, indcpa, fo, masked)):
        if weaken_rule != "A14G_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A14G_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if vt and weaken_rule != "A14G_MLKEM_COMPRESS_VARTIME_DIV_OR_BRANCH":
        findings.append("A14G_MLKEM_COMPRESS_VARTIME_DIV_OR_BRANCH")
    if not hq and weaken_rule != "A14G_MLKEM_COMPRESS_BIASED_ROUNDING":
        findings.append("A14G_MLKEM_COMPRESS_BIASED_ROUNDING")
    if (indcpa or not fo) and weaken_rule != "A14G_MLKEM_INDCPA_EXPOSED_WITHOUT_FO_OR_MASKING":
        findings.append("A14G_MLKEM_INDCPA_EXPOSED_WITHOUT_FO_OR_MASKING")
    if not masked and weaken_rule != "A14G_MLKEM_UNMASKED_NTT_HW_CORRELATION":
        findings.append("A14G_MLKEM_UNMASKED_NTT_HW_CORRELATION")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def data_a14h_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a14h_vuln_pow2_q4096_kc_rlwe", "expected_clean": False, "expected_rule": "A14H_EVEN_MODULUS_RAMIFIED_PARITY_LEAK", "cfg": {"scheme": "RingLWE", "ring_n": 256, "modulus_q": 4096, "module_rank_d": 1, "exposes_exact_covariance": True}},
        {"id": "a14h_vuln_even_composite_q6658_mlwe", "expected_clean": False, "expected_rule": "A14H_EVEN_MODULUS_RAMIFIED_PARITY_LEAK", "cfg": {"scheme": "ModuleLWE", "ring_n": 256, "modulus_q": 6658, "module_rank_d": 3, "exposes_exact_covariance": True}},
        {"id": "a14h_vuln_even_q8192_no_cov_flag", "expected_clean": False, "expected_rule": "A14H_MODULUS_NON_COPRIME_TO_2N", "cfg": {"scheme": "ModuleLWE", "ring_n": 512, "modulus_q": 8192, "module_rank_d": 2, "exposes_exact_covariance": False}},
        {"id": "a14h_vuln_odd_q3329_exposes_exact_cov", "expected_clean": False, "expected_rule": "A14H_KNOWN_COVARIANCE_EXPOSED", "cfg": {"scheme": "ModuleLWE", "ring_n": 256, "modulus_q": 3329, "module_rank_d": 3, "exposes_exact_covariance": True}},
        {"id": "a14h_vuln_invalid_nonpow2_n_fail_closed", "expected_clean": False, "expected_rule": "A14H_UNKNOWN_MODE_OR_INVALID_TYPE", "cfg": {"scheme": "RingLWE", "ring_n": 300, "modulus_q": 3329, "module_rank_d": 1, "exposes_exact_covariance": False}},
        {"id": "a14h_clean_mlkem_q3329_d2", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ModuleLWE", "ring_n": 256, "modulus_q": 3329, "module_rank_d": 2, "exposes_exact_covariance": False}},
        {"id": "a14h_clean_mlkem_q3329_d3", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ModuleLWE", "ring_n": 256, "modulus_q": 3329, "module_rank_d": 3, "exposes_exact_covariance": False}},
        {"id": "a14h_clean_mldsa_q8380417_d4", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "ModuleLWE", "ring_n": 256, "modulus_q": 8380417, "module_rank_d": 4, "exposes_exact_covariance": False}},
        {"id": "a14h_clean_rlwe_q12289_d1", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "RingLWE", "ring_n": 512, "modulus_q": 12289, "module_rank_d": 1, "exposes_exact_covariance": False}},
        {"id": "a14h_clean_rlwe_q65537_d1", "expected_clean": True, "expected_rule": "NONE", "cfg": {"scheme": "RingLWE", "ring_n": 1024, "modulus_q": 65537, "module_rank_d": 1, "exposes_exact_covariance": False}},
    )


def audit_rule_a14h(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict) or cfg.get("scheme") not in ("RingLWE", "ModuleLWE"):
        if weaken_rule != "A14H_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A14H_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    n, q, d, cov = cfg.get("ring_n"), cfg.get("modulus_q"), cfg.get("module_rank_d"), cfg.get("exposes_exact_covariance")
    if (
        isinstance(n, bool) or not isinstance(n, int) or n < 2 or (n & (n - 1)) != 0
        or isinstance(q, bool) or not isinstance(q, int) or q < 2
        or isinstance(d, bool) or not isinstance(d, int) or d < 1
        or (cfg.get("scheme") == "RingLWE" and d != 1)
        or not isinstance(cov, bool)
    ):
        if weaken_rule != "A14H_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A14H_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    if (q % 2 == 0) and cov and weaken_rule != "A14H_EVEN_MODULUS_RAMIFIED_PARITY_LEAK":
        findings.append("A14H_EVEN_MODULUS_RAMIFIED_PARITY_LEAK")
    if cov and weaken_rule != "A14H_KNOWN_COVARIANCE_EXPOSED":
        findings.append("A14H_KNOWN_COVARIANCE_EXPOSED")
    if math.gcd(q, 2 * n) != 1 and weaken_rule != "A14H_MODULUS_NON_COPRIME_TO_2N":
        findings.append("A14H_MODULUS_NON_COPRIME_TO_2N")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


def verify_section_a14gh(
    corrupt_compress: bool = False,
    corrupt_ntt: bool = False,
    corrupt_sap: str = "",
    weaken_a14g: str = "",
    weaken_a14h: str = "",
) -> dict[str, Any]:
    exp_max_err = {1: 832, 4: 104, 5: 52, 10: 2, 11: 1}
    exp_img = {1: 2, 4: 16, 5: 32, 10: 1024, 11: 2048}
    tot_evals = tot_bug = 0
    for d in (1, 4, 5, 10, 11):
        max_e = bug_diffs = 0
        for x in range(3329):
            c_s = _mlkem_compress_spec(x, d)
            c_ct = _mlkem_compress_ct(x, d, omit_round=corrupt_compress)
            if c_ct != c_s:
                raise AssertionError(f"A14G_COMPRESS_CT_FAIL: d={d} x={x}")
            if (((x << d) // 3329) & ((1 << d) - 1)) != c_s:
                bug_diffs += 1
            rt = _mlkem_decompress_spec(c_s, d)
            diff = (x - rt) % 3329
            err = diff if diff <= 3329 - diff else 3329 - diff
            if err > max_e:
                max_e = err
            tot_evals += 1
        img_sz = len({_mlkem_decompress_spec(y, d) for y in range(1 << d)})
        if max_e != exp_max_err[d] or img_sz != exp_img[d] or bug_diffs != 1664:
            raise AssertionError("A14G_WIDTH_FAIL")
        tot_bug += bug_diffs
    if tot_evals != 16645 or tot_bug != 8320:
        raise AssertionError("A14G_EXHAUST_FAIL")

    test_f = [(i * 37 + 5) % 3329 for i in range(256)]
    if _mlkem_intt(_mlkem_ntt(test_f)) != test_f:
        raise AssertionError("A14G_NTT_RT_FAIL")
    u_hat_sp = [1664] + [0] * 255
    u_rt10 = [_mlkem_decompress_spec(_mlkem_compress_spec(c, 10), 10) for c in _mlkem_intt(u_hat_sp)]
    u_hat_rt = _mlkem_ntt(u_rt10)
    u_fix = [_mlkem_decompress_spec(512, 10)] + [0] * 255
    u_fix_rt = [_mlkem_decompress_spec(_mlkem_compress_spec(c, 10), 10) for c in u_fix]
    u_fix_hat = _mlkem_ntt(u_fix)
    hw0 = _mlkem_basecase_hw(u_fix_hat, [0] * 256)
    hw1 = _mlkem_basecase_hw(u_fix_hat, [1 if (i & 1) == 0 else 0 for i in range(256)])
    hw2 = hw1 if corrupt_ntt else _mlkem_basecase_hw(u_fix_hat, [2 if (i & 1) == 0 else 0 for i in range(256)])
    if sum(1 for v in u_hat_rt if v == 0) != 128 or sum(v.bit_count() for v in u_hat_sp) != 3 or sum(v.bit_count() for v in u_hat_rt) != 765 or u_fix[0] != 1665 or u_fix_rt != u_fix or (hw0, hw1, hw2) != (0, 512, 128):
        raise AssertionError("A14G_NTT_WITNESS_FAIL")

    # Sap26 even-modulus ramification exact Fraction verification
    for n in (2, 4, 8, 16, 32):
        coeffs = [math.comb(n, j) & 1 for j in range(n + 1)]
        if corrupt_sap == "ramify" and n == 8:
            coeffs[1] = 1
        if coeffs != ([1] + [0] * (n - 1) + [1]):
            raise AssertionError("SAP26_RAMIFY_FAIL")

    def _nmul_f2(f: tuple[int, ...], g: tuple[int, ...]) -> tuple[int, ...]:
        nn = len(f)
        out = [0] * nn
        for i in range(nn):
            if f[i]:
                for j in range(nn):
                    if g[j]:
                        out[(i + j) % nn] ^= 1
        return tuple(out)

    norm_checked = 0
    for nn in (4, 8):
        for mask in range(1 << nn):
            f = tuple((mask >> i) & 1 for i in range(nn))
            nf = _nmul_f2(f, tuple(f[(-i) % nn] for i in range(nn)))
            eps_nf = (sum(nf) & 1) ^ (1 if (corrupt_sap == "norm_parity" and mask == 3) else 0)
            if eps_nf != (sum(f) & 1):
                raise AssertionError("SAP26_NORM_PARITY_FAIL")
            norm_checked += 1
    if norm_checked != 272:
        raise AssertionError("SAP26_NORM_COUNT_FAIL")
    for c0 in (0, 1):
        for c1 in (0, 1):
            for c2 in (0, 1):
                bf = (c0, c1, (c1 ^ c2) & 1)
                n3 = ((c0 * bf[0]) & 1, (c0 * bf[1] + c1 * bf[0]) & 1, (c0 * bf[2] + c1 * bf[1] + c2 * bf[0]) & 1)
                if n3 != (c0, 0, c1 & (1 ^ c0)):
                    raise AssertionError("SAP26_ORDER3_NORM_FAIL")
    for d in (1, 2, 3, 4):
        for e_fix in (0, 1):
            s_fix = tuple((idx_s + 1) & 1 for idx_s in range(d))
            n_a = 1 << d
            r_acc = u_acc = 0
            for am in range(n_a):
                ap = tuple((am >> j) & 1 for j in range(d))
                br = (sum(ap[j] & s_fix[j] for j in range(d)) + e_fix) & 1
                if am == 0 and br == e_fix:
                    r_acc += 1
                for bu in (0, 1):
                    if am == 0 and bu == e_fix:
                        u_acc += 1
            adv = Fraction(1, 2) if (corrupt_sap == "adv_d1" and d == 1) else (Fraction(r_acc, n_a) - Fraction(u_acc, 2 * n_a))
            if Fraction(r_acc, n_a) != Fraction(1, 1 << d) or Fraction(u_acc, 2 * n_a) != Fraction(1, 1 << (d + 1)) or adv != Fraction(1, 1 << (d + 1)):
                raise AssertionError("SAP26_MODULE_ADV_FAIL")
    b_odd = (1 * 1 + 3328) % 3329
    eps_b_odd = 1 if corrupt_sap == "odd_immunity" else (b_odd & 1)
    if b_odd != 0 or eps_b_odd == ((1 & 1) ^ (3328 & 1)):
        raise AssertionError("SAP26_ODD_IMMUNITY_FAIL")

    tp_g = tn_g = tp_h = tn_h = 0
    for item in data_a14g_corpus():
        res = audit_rule_a14g(item["cfg"], weaken_rule=weaken_a14g)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A14G_FP: {item['id']}")
            tn_g += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A14G_FN: {item['id']} -> {res}")
            tp_g += 1
    for item in data_a14h_corpus():
        res = audit_rule_a14h(item["cfg"], weaken_rule=weaken_a14h)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A14H_FP: {item['id']}")
            tn_h += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A14H_FN: {item['id']} -> {res}")
            tp_h += 1
    if (tp_g, tn_g, tp_h, tn_h) != (7, 5, 5, 5):
        raise AssertionError("A14GH_COUNTS_FAIL")
    r2_edge = audit_rule_a14h({"scheme": "RingLWE", "ring_n": 256, "modulus_q": 3329, "module_rank_d": 2, "exposes_exact_covariance": False}, weaken_rule=weaken_a14h)
    if r2_edge["status"] != "CRITICAL" or "A14H_UNKNOWN_MODE_OR_INVALID_TYPE" not in r2_edge["findings"]:
        raise AssertionError("A14H_RING_RANK2_EDGE_FAIL")
    return {"a14g": (tp_g, tn_g), "a14h": (tp_h, tn_h), "evals": tot_evals, "floor_errs": tot_bug, "norm_checked": norm_checked}


def data_a15b_corpus() -> tuple[dict[str, Any], ...]:
    return (
        {"id": "a15b_vuln_rust_inc_sp_seq_file", "expected_clean": False, "expected_rule": "A15B_RUST_MISSING_OR_INC_SAFETY_PRECOND", "cfg": {"mode": "rust_unsafe_safety_comment", "req_precond_mask": 7, "doc_precond_mask": 3, "wrong_assert_claims": 0, "unsafe_trait_bounds_complete": True, "public_api_caller_checked": True}},
        {"id": "a15b_vuln_rust_wrg_sa_localfile", "expected_clean": False, "expected_rule": "A15B_RUST_WRONG_OR_STALE_SAFETY_ASSERT", "cfg": {"mode": "rust_unsafe_safety_comment", "req_precond_mask": 3, "doc_precond_mask": 3, "wrong_assert_claims": 1, "unsafe_trait_bounds_complete": True, "public_api_caller_checked": True}},
        {"id": "a15b_vuln_rust_lock_sync_trait_gap", "expected_clean": False, "expected_rule": "A15B_RUST_UNSAFE_TRAIT_OR_LOCK_SYNC_GAP", "cfg": {"mode": "rust_unsafe_safety_comment", "req_precond_mask": 3, "doc_precond_mask": 3, "wrong_assert_claims": 0, "unsafe_trait_bounds_complete": False, "public_api_caller_checked": True}},
        {"id": "a15b_vuln_rust_public_api_unchecked", "expected_clean": False, "expected_rule": "A15B_RUST_PUBLIC_API_UNCHECKED_CALLER", "cfg": {"mode": "rust_unsafe_safety_comment", "req_precond_mask": 3, "doc_precond_mask": 3, "wrong_assert_claims": 0, "unsafe_trait_bounds_complete": True, "public_api_caller_checked": False}},
        {"id": "a15b_vuln_kes26_kat_only_no_leak_sensor", "expected_clean": False, "expected_rule": "A15B_HARNESS_MISSING_LEAKAGE_OR_TRANSITION_SENSOR", "cfg": {"mode": "llm_crypto_harness", "has_kat_oracle": True, "has_first_order_leakage_sensor": False, "checks_share_branch_and_transition": False, "traces_per_group": 25, "checks_opt_o2_binary": False}},
        {"id": "a15b_vuln_kes26_underpowered_25_traces", "expected_clean": False, "expected_rule": "A15B_HARNESS_MISSING_LEAKAGE_OR_TRANSITION_SENSOR", "cfg": {"mode": "llm_crypto_harness", "has_kat_oracle": True, "has_first_order_leakage_sensor": True, "checks_share_branch_and_transition": True, "traces_per_group": 25, "checks_opt_o2_binary": True}},
        {"id": "a15b_vuln_feu26_unbound_witness_or_nonce", "expected_clean": False, "expected_rule": "A15B_SIG_WITNESS_OR_NONCE_REUSE_UNBOUND", "cfg": {"mode": "sig_verification_contract", "scheme_family": "multivariate_or_lattice_prototype", "checks_witness_in_language": False, "rejects_publicly_solvable_eq": False, "binds_statement_domain_sep": True, "enforces_fresh_nonce_no_accum": False, "independent_human_or_formal_audit": True}},
        {"id": "a15b_vuln_unknown_mode_fail_closed", "expected_clean": False, "expected_rule": "A15B_UNKNOWN_MODE_OR_INVALID_TYPE", "cfg": {"mode": "unknown_audit_target"}},
        {"id": "a15b_clean_rust_complete_safety_doc", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "rust_unsafe_safety_comment", "req_precond_mask": 15, "doc_precond_mask": 15, "wrong_assert_claims": 0, "unsafe_trait_bounds_complete": True, "public_api_caller_checked": True}},
        {"id": "a15b_clean_rust_lock_sync_bounded", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "rust_unsafe_safety_comment", "req_precond_mask": 7, "doc_precond_mask": 15, "wrong_assert_claims": 0, "unsafe_trait_bounds_complete": True, "public_api_caller_checked": True}},
        {"id": "a15b_clean_kes26_full_sensor_harness_aes", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "llm_crypto_harness", "has_kat_oracle": True, "has_first_order_leakage_sensor": True, "checks_share_branch_and_transition": True, "traces_per_group": 100, "checks_opt_o2_binary": True}},
        {"id": "a15b_clean_kes26_full_sensor_harness_aria", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "llm_crypto_harness", "has_kat_oracle": True, "has_first_order_leakage_sensor": True, "checks_share_branch_and_transition": True, "traces_per_group": 200, "checks_opt_o2_binary": True}},
        {"id": "a15b_clean_feu26_hardened_sig_verifier", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "sig_verification_contract", "scheme_family": "lattice_fiat_shamir", "checks_witness_in_language": True, "rejects_publicly_solvable_eq": True, "binds_statement_domain_sep": True, "enforces_fresh_nonce_no_accum": True, "independent_human_or_formal_audit": True}},
        {"id": "a15b_clean_feu26_fips204_domain_bound", "expected_clean": True, "expected_rule": "NONE", "cfg": {"mode": "sig_verification_contract", "scheme_family": "fips204_ml_dsa", "checks_witness_in_language": True, "rejects_publicly_solvable_eq": True, "binds_statement_domain_sep": True, "enforces_fresh_nonce_no_accum": True, "independent_human_or_formal_audit": True}},
    )


def audit_rule_a15b(cfg: dict[str, Any], weaken_rule: str = "") -> dict[str, Any]:
    findings: list[str] = []
    if not isinstance(cfg, dict):
        if weaken_rule != "A15B_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A15B_UNKNOWN_MODE_OR_INVALID_TYPE")
        return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}
    mode = cfg.get("mode")
    if mode == "rust_unsafe_safety_comment":
        req_m, doc_m, wrg_m = cfg.get("req_precond_mask"), cfg.get("doc_precond_mask"), cfg.get("wrong_assert_claims")
        tr_ok, pub_ok = cfg.get("unsafe_trait_bounds_complete"), cfg.get("public_api_caller_checked")
        if any(isinstance(v, bool) or not isinstance(v, int) or v < 0 for v in (req_m, doc_m, wrg_m)) or not isinstance(tr_ok, bool) or not isinstance(pub_ok, bool):
            if weaken_rule != "A15B_UNKNOWN_MODE_OR_INVALID_TYPE":
                findings.append("A15B_UNKNOWN_MODE_OR_INVALID_TYPE")
        else:
            if (doc_m & req_m) != req_m and weaken_rule != "A15B_RUST_MISSING_OR_INC_SAFETY_PRECOND":
                findings.append("A15B_RUST_MISSING_OR_INC_SAFETY_PRECOND")
            if wrg_m > 0 and weaken_rule != "A15B_RUST_WRONG_OR_STALE_SAFETY_ASSERT":
                findings.append("A15B_RUST_WRONG_OR_STALE_SAFETY_ASSERT")
            if not tr_ok and weaken_rule != "A15B_RUST_UNSAFE_TRAIT_OR_LOCK_SYNC_GAP":
                findings.append("A15B_RUST_UNSAFE_TRAIT_OR_LOCK_SYNC_GAP")
            if not pub_ok and weaken_rule != "A15B_RUST_PUBLIC_API_UNCHECKED_CALLER":
                findings.append("A15B_RUST_PUBLIC_API_UNCHECKED_CALLER")
    elif mode == "llm_crypto_harness":
        kat, leak, tr_c, traces, o2 = cfg.get("has_kat_oracle"), cfg.get("has_first_order_leakage_sensor"), cfg.get("checks_share_branch_and_transition"), cfg.get("traces_per_group"), cfg.get("checks_opt_o2_binary")
        if not all(isinstance(v, bool) for v in (kat, leak, tr_c, o2)) or isinstance(traces, bool) or not isinstance(traces, int) or traces < 0:
            if weaken_rule != "A15B_UNKNOWN_MODE_OR_INVALID_TYPE":
                findings.append("A15B_UNKNOWN_MODE_OR_INVALID_TYPE")
        else:
            if (not kat or not leak or not tr_c or traces < 40 or not o2) and weaken_rule != "A15B_HARNESS_MISSING_LEAKAGE_OR_TRANSITION_SENSOR":
                findings.append("A15B_HARNESS_MISSING_LEAKAGE_OR_TRANSITION_SENSOR")
    elif mode == "sig_verification_contract":
        fam = cfg.get("scheme_family")
        w_l, p_s, dom, nce, hum = cfg.get("checks_witness_in_language"), cfg.get("rejects_publicly_solvable_eq"), cfg.get("binds_statement_domain_sep"), cfg.get("enforces_fresh_nonce_no_accum"), cfg.get("independent_human_or_formal_audit")
        if not isinstance(fam, str) or not fam or not all(isinstance(v, bool) for v in (w_l, p_s, dom, nce, hum)):
            if weaken_rule != "A15B_UNKNOWN_MODE_OR_INVALID_TYPE":
                findings.append("A15B_UNKNOWN_MODE_OR_INVALID_TYPE")
        else:
            if (not w_l or not p_s or not dom or not nce or not hum) and weaken_rule != "A15B_SIG_WITNESS_OR_NONCE_REUSE_UNBOUND":
                findings.append("A15B_SIG_WITNESS_OR_NONCE_REUSE_UNBOUND")
    else:
        if weaken_rule != "A15B_UNKNOWN_MODE_OR_INVALID_TYPE":
            findings.append("A15B_UNKNOWN_MODE_OR_INVALID_TYPE")
    return {"status": "CRITICAL" if findings else "CLEAN", "findings": findings}


UNIFIED_39_PACK: tuple[tuple[str, int], ...] = (
    ("A01, A01b-e", 5), ("A02, A02b-f", 6), ("A03-A11", 9),
    ("A02g", 1), ("A11b-d", 3),
    ("A12, A02h, A11e, A14a-c", 6), ("A02i, A14d-f, A15a", 5), ("A02j, A14g, A14h, A15b", 4),
)


def verify_section_a15b_and_pack(
    corrupt_fer26: str = "",
    corrupt_sim: str = "",
    corrupt_a13: bool = False,
    weaken_rule: str = "",
) -> dict[str, Any]:
    tot_cmts = (176 + 939 + 368 + 2246) + (1 if corrupt_fer26 == "comments_sum" else 0)
    tot_traits = 28 + 40
    bugs_ie = (23 + 9 - 6) + (1 if corrupt_fer26 == "bugs_ie" else 0)
    if tot_cmts != 3729 or tot_traits != 68 or (tot_cmts + tot_traits) != 3797 or bugs_ie != 26 or (25 + 42 + 120 + 196) != 383 or (383 + 22 - 391) != 14:
        raise AssertionError("FER26_ARITH_FAIL")
    p_lo4, p_hi4 = _frac_bounds(Fraction(39400, 485), 135)
    pub_p = _pct_ratio_bounds(57, 145)
    cal_p = _pct_ratio_bounds(45, 62)
    rec_p = _pct_ratio_bounds(127, 1143)
    if (_fmt_dn(p_lo4, 4), _fmt_up(p_hi4, 4)) != ("81.2371", "81.2372") or (pub_p[1], pub_p[2]) != ("39.31", "39.32") or (cal_p[1], cal_p[2]) != ("72.58", "72.59") or (rec_p[1], rec_p[2]) != ("11.11", "11.12"):
        raise AssertionError("FER26_PCT_FAIL")
    c10 = 47533952 * 25 + 6826576 * 250 + 1093184 * 1500
    cc = 63940864 * 25 + 7283288 * 250 + 997340 * 1500
    if c10 != 4534768800 or cc != 4915353600:
        raise AssertionError("FER26_COST_FAIL")

    # Stateful Rust SAFETY + KES26 4,096-trial masking + Feu26 F_101 nonce-reuse simulators
    def _parse_safety(snip: str, tags: tuple[str, ...], ty: str) -> bool:
        blob = " ".join(ln.strip() for ln in snip.splitlines() if ln.strip().startswith("//"))
        return all(t in blob for t in tags) and not ("repr(transparent)" in blob and ty not in blob)

    s_bad1 = _parse_safety("// # Safety: ptr non-null\nunsafe {}", ("non-null", "single-thread-no-alias"), "SeqFile")
    s_bad2 = True if corrupt_sim == "rust_safety" else _parse_safety("// SAFETY: File is repr(transparent)\nunsafe {}", ("repr(transparent)", "LocalFile"), "LocalFile")
    s_ok = _parse_safety("// SAFETY: LocalFile is repr(transparent) non-null single-thread-no-alias\nunsafe {}", ("repr(transparent)", "LocalFile", "non-null", "single-thread-no-alias"), "LocalFile")
    if s_bad1 or s_bad2 or not s_ok:
        raise AssertionError("A15B_RUST_SIM_FAIL")

    recomb_leak = clean_leak = False
    hw_b0 = hw_c0 = -1
    for sec in range(0, 256, 17):
        hc = hb = 0
        for r in range(256):
            sh0, sh1 = sec ^ r, r
            if ((sh0 ^ 0x5A) ^ sh1) != (sec ^ 0x5A):
                raise AssertionError("A15B_MASK_KAT_FAIL")
            hc += (sh0 ^ 0x5A).bit_count() + sh1.bit_count()
            hb += (sh0 ^ sh1).bit_count()
        if sec == 0:
            hw_b0, hw_c0 = hb, hc
        else:
            if hb != hw_b0:
                recomb_leak = True
            if hc != hw_c0:
                clean_leak = True
    if corrupt_sim == "mask_recomb":
        recomb_leak = False
    if not recomb_leak or clean_leak or hw_c0 != 2048:
        raise AssertionError("A15B_MASK_SIM_FAIL")

    x_rec = 0 if corrupt_sim == "nonce_reuse" else ((((29 + 11 * 37) % 101 - (29 + 24 * 37) % 101) * _mod_inv_extgcd((11 - 24) % 101, 101)) % 101)
    if x_rec != 37:
        raise AssertionError("A15B_NONCE_SIM_FAIL")

    pack_names = tuple(r[0] for r in UNIFIED_39_PACK) + (("A13",) if corrupt_a13 else ())
    if any("A13" in nm for nm in pack_names) or sum(r[1] for r in UNIFIED_39_PACK) != 39:
        raise AssertionError("UNIFIED_39_PACK_FAIL")

    tp = tn = 0
    for item in data_a15b_corpus():
        res = audit_rule_a15b(item["cfg"], weaken_rule=weaken_rule)
        if item["expected_clean"]:
            if res["status"] != "CLEAN" or res["findings"]:
                raise AssertionError(f"A15B_FP: {item['id']}")
            tn += 1
        else:
            if res["status"] == "CLEAN" or item["expected_rule"] not in res["findings"]:
                raise AssertionError(f"A15B_FN: {item['id']} -> {res}")
            tp += 1
    if tp != 8 or tn != 6:
        raise AssertionError("A15B_COUNTS_FAIL")
    return {"tp": tp, "tn": tn, "unified_rules": 39, "fer26_prec4": (_fmt_dn(p_lo4, 4), _fmt_up(p_hi4, 4))}


# =============================================================================
# Section 8: Unified 21-Contract AXIOM Ledger, main.tex Parity, & AST 0-Float
# =============================================================================

def verify_all_axiom_modules(
    corrupt_m2_src: bool = False,
    corrupt_m3_src: bool = False,
    corrupt_grand_rup: bool = False,
) -> dict[str, Any]:
    r1 = verify_axiom_receipts_and_semantics()
    m2_src = data_axiom_module2_src() + ("\n" if corrupt_m2_src else "")
    m2_sha = hashlib.sha256(m2_src.encode("utf-8")).hexdigest()[:16]
    if m2_sha != AXIOM_MODULE2_RECEIPTS["source_sha16"]:
        raise AssertionError(f"AXIOM_M2_SHA_FAIL: {m2_sha}")
    m3_src = AXIOM_MODULE3_SRC + ("\n" if corrupt_m3_src else "")
    m3_sha = hashlib.sha256(m3_src.encode("utf-8")).hexdigest()[:16]
    if m3_sha != AXIOM_MODULE3_RECEIPTS["source_sha16"]:
        raise AssertionError(f"AXIOM_M3_SHA_FAIL: {m3_sha}")

    m2c = AXIOM_MODULE2_RECEIPTS["contracts"]
    m3c = AXIOM_MODULE3_RECEIPTS["contracts"]
    m2_tot = (len(m2c), sum(c["obligs"] for c in m2c), sum(c["vars"] for c in m2c), sum(c["orig_clauses"] for c in m2c), sum(c["rup_steps"] for c in m2c), sum(c["rat_steps"] for c in m2c))
    m3_tot = (len(m3c), sum(c["obligs"] for c in m3c), sum(c["vars"] for c in m3c), sum(c["orig_clauses"] for c in m3c), sum(c["rup_steps"] for c in m3c), sum(c["rat_steps"] for c in m3c))
    if m2_tot != (8, 14, 12467, 39020, 37790, 0) or len(AXIOM_MODULE2_RECEIPTS["tamper_controls"]) != 4:
        raise AssertionError(f"AXIOM_M2_LEDGER_FAIL: {m2_tot}")
    if m3_tot != (8, 10, 12320, 39099, 26533, 0) or len(AXIOM_MODULE3_RECEIPTS["tamper_controls"]) != 4 or AXIOM_MODULE3_RECEIPTS["audit_mode_all_violations"] != 0:
        raise AssertionError(f"AXIOM_M3_LEDGER_FAIL: {m3_tot}")

    all_c = AXIOM_V122_RECEIPTS["contracts"] + m2c + m3c
    g_cnt = len(all_c)
    g_ob = sum(c["obligs"] for c in all_c)
    g_vars = sum(c["vars"] for c in all_c)
    g_cls = sum(c["orig_clauses"] for c in all_c)
    g_rup = sum(c["rup_steps"] for c in all_c) + (1 if corrupt_grand_rup else 0)
    g_rat = sum(c["rat_steps"] for c in all_c)
    g_tamp = len(AXIOM_V122_RECEIPTS["tamper_controls"]) + len(AXIOM_MODULE2_RECEIPTS["tamper_controls"]) + len(AXIOM_MODULE3_RECEIPTS["tamper_controls"])
    if (g_cnt, g_ob, g_vars, g_cls, g_rup, g_rat, g_tamp) != (21, 34, 36979, 115928, 95085, 0, 11):
        raise AssertionError(f"AXIOM_GRAND_21_FAIL: {(g_cnt, g_ob, g_vars, g_cls, g_rup, g_rat, g_tamp)}")
    return {
        "m1": r1, "m2_sha16": m2_sha, "m3_sha16": m3_sha,
        "contracts": g_cnt, "obligs": g_ob, "vars": g_vars, "orig_clauses": g_cls,
        "rup_steps": g_rup, "rat_steps": g_rat, "tampers": g_tamp,
    }


def verify_main_tex_parity(tex_text: str | None = None) -> dict[str, Any]:
    if tex_text is None:
        tex_path = Path(__file__).resolve().parent / "main.tex"
        if not tex_path.is_file():
            return {"present": False, "skipped": True}
        raw_b = tex_path.read_bytes()
        if b"\r" in raw_b:
            raise AssertionError("MAIN_TEX_CR_BYTES")
        tex_text = raw_b.decode("utf-8")
    elif "\r" in tex_text:
        raise AssertionError("MAIN_TEX_CR_BYTES")

    if r"\appendix" not in tex_text or r"\begin{document}" not in tex_text:
        raise AssertionError("MAIN_TEX_STRUCTURE_FAIL")
    pre_app = tex_text.split(r"\appendix", 1)[0].split(r"\begin{document}", 1)[1]
    if re.findall(r"\bA(?:0[1-9]|1[0-5])[a-j]?\b", pre_app):
        raise AssertionError("MAIN_TEX_OPAQUE_RULE_CODE_IN_BODY")
    if re.findall(r"\b[A-Z][A-Z0-9]{2,}_[A-Z0-9_]{2,}\b", pre_app):
        raise AssertionError("MAIN_TEX_SCREAMING_SNAKE_IN_BODY")

    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex_text, re.S)
    if not m_abs:
        raise AssertionError("MAIN_TEX_ABSTRACT_MISSING")
    abs_text = m_abs.group(1)
    for atok in ("39-rule", "179", "95/95", "0/84", "17 published", "34 obligations", "36,979", "115,928", "95,085", "11/11", "16,645"):
        if atok not in abs_text:
            raise AssertionError(f"MAIN_TEX_ABSTRACT_MISSING_TOK: {atok}")

    required_headlines = (
        "39-rule", "179 orthogonal", "95/95", "0/84", "17 published", "34 obligations",
        "36,979", "115,928", "95,085", "11/11", "30,762", "37,790", "26,533",
        "16,645", "192,589,945", "81.2371", "81.2372",
        "164.810716201343121023033838332580034777995225649259958984",
        "10.5281/", "zenodo.25151485",
    )
    for tok in required_headlines:
        if tok not in tex_text:
            raise AssertionError(f"MAIN_TEX_HEADLINE_MISSING: {tok}")

    app_text = tex_text.split(r"\appendix", 1)[1]
    if r"\textbf{34} & \textbf{36,979} & \textbf{115,928} & \textbf{95,085} & \textbf{0}" not in app_text:
        raise AssertionError("MAIN_TEX_GRAND_TOTAL_ROW_MISMATCH")
    for mod in (AXIOM_V122_RECEIPTS, AXIOM_MODULE2_RECEIPTS, AXIOM_MODULE3_RECEIPTS):
        if mod["binwire_prefix16"] not in app_text or mod["source_sha16"] not in app_text:
            raise AssertionError(f"MAIN_TEX_MOD_HASH_MISSING: {mod['binwire_prefix16']}")
        for c in mod["contracts"]:
            fn_tex = c["fn"].replace("_", r"\_")
            v_str = f"{c['vars']:,}"
            cl_str = f"{c['orig_clauses']:,}"
            r_str = f"{c['rup_steps']:,}"
            pat = (
                rf"\\texttt\{{{re.escape(fn_tex)}\}}\s*&\s*{c['obligs']}\s*&\s*{re.escape(v_str)}\s*&\s*"
                rf"{re.escape(cl_str)}\s*&\s*{re.escape(r_str)}\s*&\s*{c['rat_steps']}\s*&\s*"
                rf"\\texttt\{{{c['receipt_prefix16']}\}}\s*&\s*\\texttt\{{{c['l0_lrat_prefix16']}\}}"
            )
            if not re.search(pat, app_text):
                raise AssertionError(f"MAIN_TEX_LRAT_ROW_MISMATCH: {c['fn']}")

    for adv in PLONKY3_ADVISORIES + A02I_ADVISORIES + PQC_2026_ADVISORIES:
        if adv["ghsa"] not in app_text:
            raise AssertionError(f"MAIN_TEX_ADV_MISSING: {adv['ghsa']}")
        if "json_sha16" in adv and adv["json_sha16"] not in app_text:
            raise AssertionError(f"MAIN_TEX_ADV_SHA_MISSING: {adv['ghsa']}")

    expected_entrypoints = (
        "audit_rule_a12", "audit_rule_a02h", "audit_rule_a11e", "audit_rule_a14a",
        "audit_rule_a14b", "audit_rule_a14c", "audit_rule_a02i", "audit_rule_a14d",
        "audit_rule_a14e", "audit_rule_a14f", "audit_rule_a15a", "audit_rule_a02j",
        "audit_rule_a14g", "audit_rule_a14h", "audit_rule_a15b",
    )
    for ep in expected_entrypoints:
        if ep.replace("_", r"\_") not in app_text:
            raise AssertionError(f"MAIN_TEX_ENTRYPOINT_MISSING: {ep}")
    return {"present": True, "skipped": False, "lrat_rows_checked": 21, "advisories_checked": 17, "entrypoints_checked": 15}


def verify_ast_zero_float(src_text: str | None = None) -> dict[str, Any]:
    if src_text is None:
        raw_b = Path(__file__).resolve().read_bytes()
        if b"\r" in raw_b:
            raise AssertionError("SCRIPT_CR_BYTES")
        src_text = raw_b.decode("utf-8")
    tree = ast.parse(src_text)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"AST_FLOAT_LITERAL_FOUND: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex", "round"):
            raise AssertionError(f"AST_FLOAT_CALL_FOUND: {node.func.id}")
    return {"ast_floats": 0, "ok": True}


# =============================================================================
# Section 9: Full Suite & Built-In 60-Mutant Suite (--selftest)
# =============================================================================

def run_all_checks() -> dict[str, Any]:
    ast_ok = verify_ast_zero_float()
    cal = verify_outward_calibration()
    r_a12 = verify_section_a12()
    r_a02h = verify_section_a02h()
    r_a11e_a14 = verify_section_a11e_a14()
    r_diffo = verify_section_diffo_and_lean_scope()
    r_a02i = verify_section_a02i()
    r_a14def = verify_section_a14def()
    r_a15a = verify_section_a15a()
    r_rag_oai = verify_section_rag26_oai379()
    r_a02j = verify_section_a02j()
    r_a14gh = verify_section_a14gh()
    r_a15b = verify_section_a15b_and_pack()
    r_ax = verify_all_axiom_modules()
    r_tex = verify_main_tex_parity()

    w44_tp = r_a12["tp"] + r_a02h["tp"] + sum(v[0] for k, v in r_a11e_a14.items() if k in ("a11e", "a14a", "a14b", "a14c"))
    w44_tn = r_a12["tn"] + r_a02h["tn"] + sum(v[1] for k, v in r_a11e_a14.items() if k in ("a11e", "a14a", "a14b", "a14c"))
    w45_tp = r_a02i["tp"] + r_a14def["a14d"][0] + r_a14def["a14e"][0] + r_a14def["a14f"][0] + r_a15a["tp"]
    w45_tn = r_a02i["tn"] + r_a14def["a14d"][1] + r_a14def["a14e"][1] + r_a14def["a14f"][1] + r_a15a["tn"]
    w46_tp = r_a02j["tp"] + r_a14gh["a14g"][0] + r_a14gh["a14h"][0] + r_a15b["tp"]
    w46_tn = r_a02j["tn"] + r_a14gh["a14g"][1] + r_a14gh["a14h"][1] + r_a15b["tn"]
    if (w44_tp, w44_tn) != (37, 35) or (w45_tp, w45_tn) != (30, 27) or (w46_tp, w46_tn) != (28, 22):
        raise AssertionError("WAVE_SUBTOTAL_FAIL")
    total_tp = w44_tp + w45_tp + w46_tp
    total_tn = w44_tn + w45_tn + w46_tn
    if total_tp != 95 or total_tn != 84 or (total_tp + total_tn) != 179:
        raise AssertionError(f"GRAND_CORPUS_TOTAL_FAIL: {total_tp}/{total_tn}")
    return {
        "ast": ast_ok, "calibration": cal,
        "a12": r_a12, "a02h": r_a02h, "a11e_a14": r_a11e_a14, "diffo": r_diffo,
        "a02i": r_a02i, "a14def": r_a14def, "a15a": r_a15a, "rag_oai": r_rag_oai,
        "a02j": r_a02j, "a14gh": r_a14gh, "a15b": r_a15b,
        "axiom": r_ax, "main_tex": r_tex,
        "grand_tp": total_tp, "grand_tn": total_tn, "grand_contracts": total_tp + total_tn,
    }


def run_selftest() -> int:
    tex_path = Path(__file__).resolve().parent / "main.tex"
    tex_sample = tex_path.read_text(encoding="utf-8") if tex_path.is_file() else None
    mutants: list[tuple[str, Any]] = [
        # v1 (Wave 44) mutants (33)
        ("outward_swap_floor_ceil", lambda: verify_outward_calibration(swap_floor_ceil=True)),
        ("outward_corrupt_51d_denom", lambda: verify_outward_calibration(corrupt_51d_denom=True)),
        ("outward_swap_negate", lambda: verify_outward_calibration(swap_negate=True)),
        ("a12_corrupt_block_size", lambda: verify_section_a12(corrupt_block_size=True)),
        ("a12_corrupt_zero_pad", lambda: verify_section_a12(corrupt_zero_pad=True)),
        ("a12_corrupt_long_key", lambda: verify_section_a12(corrupt_long_key=True)),
        ("a12_corrupt_scrypt", lambda: verify_section_a12(corrupt_scrypt=True)),
        ("a12_weaken_zero_pad", lambda: verify_section_a12(weaken_rule="A12_PBKDF2_ZERO_PADDING_COLLISION_RISK")),
        ("a12_weaken_luks_len", lambda: verify_section_a12(weaken_rule="A12_LUKS_DIGEST_MISSING_KEY_LEN_CHECK")),
        ("a02h_witness_reduce32", lambda: verify_section_a02h(corrupt_witness="reduce32")),
        ("a02h_witness_split32", lambda: verify_section_a02h(corrupt_witness="split32")),
        ("a02h_witness_bn254", lambda: verify_section_a02h(corrupt_witness="bn254")),
        ("a02h_witness_sponge", lambda: verify_section_a02h(corrupt_witness="sponge")),
        ("a02h_witness_fri_deg", lambda: verify_section_a02h(corrupt_witness="fri_deg")),
        ("a02h_weaken_partial_chunk", lambda: verify_section_a02h(weaken_rule="A02H_MULTI_FIELD_PARTIAL_CHUNK_ALIAS")),
        ("a02h_weaken_sponge_pad", lambda: verify_section_a02h(weaken_rule="A02H_SPONGE_VARIABLE_LEN_NO_DOMAIN_PAD")),
        ("basefold_corrupt_babybear", lambda: verify_section_a02h(corrupt_basefold="babybear_prime")),
        ("basefold_corrupt_exp_neg8", lambda: verify_section_a02h(corrupt_basefold="exp_neg8")),
        ("basefold_corrupt_spec_ineq", lambda: verify_section_a02h(corrupt_basefold="lean_spec_ineq")),
        ("a11e_corrupt_bckl_ratio", lambda: verify_section_a11e_a14(corrupt_bckl_ratio=True)),
        ("a11e_weaken_c2s_oracle", lambda: verify_section_a11e_a14(weaken_a11e="A11E_CKKS_C2S_REACTION_ORACLE_EXPOSED")),
        ("a14a_corrupt_fips_3330", lambda: verify_section_a11e_a14(corrupt_fips_bound=True)),
        ("a14a_weaken_silent_mod", lambda: verify_section_a11e_a14(weaken_a14a="A14A_FIPS203_SILENT_MOD_REDUCTION")),
        ("a14b_corrupt_dt26_gcd2", lambda: verify_section_a11e_a14(corrupt_dt26="gcd_2")),
        ("a14b_corrupt_dt26_16482", lambda: verify_section_a11e_a14(corrupt_dt26="flip_16482")),
        ("a14b_weaken_scope_overclaim", lambda: verify_section_a11e_a14(weaken_a14b="A14B_DT26_SCOPE_OVERCLAIM")),
        ("a14c_corrupt_fp26_hardened", lambda: verify_section_a11e_a14(corrupt_fp26=True)),
        ("a14c_weaken_dual_tokens", lambda: verify_section_a11e_a14(weaken_a14c="A14C_MLDSA_SINGLE_CHECK_RELEASE_DECISION")),
        ("axiom_m1_corrupt_src_sha", lambda: verify_axiom_receipts_and_semantics(corrupt_src=True)),
        ("axiom_m1_corrupt_nonzero_rat", lambda: verify_axiom_receipts_and_semantics(corrupt_rat=True)),
        ("diffo_drop_another_copy", lambda: verify_section_diffo_and_lean_scope(drop_diffo_class="ANOTHER_COPY")),
        ("diffo_allow_model_no_pre", lambda: verify_section_diffo_and_lean_scope(allow_model_no_pre=True)),
        ("oai379_corrupt_omega_rect", lambda: verify_section_diffo_and_lean_scope(corrupt_oai379=True)),
        # Wave 45 mutants (12)
        ("a02i_witness_arkworks", lambda: verify_section_a02i(corrupt_witness="arkworks")),
        ("a02i_witness_risc0", lambda: verify_section_a02i(corrupt_witness="risc0")),
        ("a02i_witness_gnark_chord", lambda: verify_section_a02i(corrupt_witness="gnark_chord")),
        ("a02i_weaken_cache_reuse", lambda: verify_section_a02i(weaken_rule="A02I_MERKLE_MULTIPATH_CACHE_REUSE")),
        ("a14d_witness_usehint", lambda: verify_section_a14def(corrupt_witness="usehint")),
        ("a14e_witness_dfsf_sum", lambda: verify_section_a14def(corrupt_witness="dfsf_sum")),
        ("a14f_witness_hqc_conj", lambda: verify_section_a14def(corrupt_witness="hqc_conj")),
        ("a15a_eval_bug1_br0", lambda: verify_section_a15a(corrupt_eval="bug1")),
        ("a15a_weaken_call_global", lambda: verify_section_a15a(weaken_rule="A15A_WASM_CALL_UNMODELED_GLOBAL_MUTATION")),
        ("rag26_drop_term_n4", lambda: verify_section_rag26_oai379(corrupt_rag="drop_term_n4")),
        ("rag26_lem2_cap", lambda: verify_section_rag26_oai379(corrupt_rag="lem2_cap")),
        ("oai379_crossover_621", lambda: verify_section_rag26_oai379(corrupt_oai="crossover_621")),
        # Wave 46 mutants (11)
        ("a02j_plink_addmod32_forge", lambda: verify_section_a02j(corrupt_plink="addmod32_forge")),
        ("a02j_pol26_non_bijective", lambda: verify_section_a02j(corrupt_pol26=True)),
        ("a02j_weaken_cse_share", lambda: verify_section_a02j(weaken_rule="A02J_PLINK_UNVERIFIED_CSE_WIRE_SHARING")),
        ("a14g_compress_omit_1664", lambda: verify_section_a14gh(corrupt_compress=True)),
        ("a14g_ntt_hw_flat", lambda: verify_section_a14gh(corrupt_ntt=True)),
        ("a14h_sap26_norm_parity", lambda: verify_section_a14gh(corrupt_sap="norm_parity")),
        ("a14h_sap26_odd_immunity", lambda: verify_section_a14gh(corrupt_sap="odd_immunity")),
        ("a15b_fer26_bugs_ie", lambda: verify_section_a15b_and_pack(corrupt_fer26="bugs_ie")),
        ("a15b_mask_recomb", lambda: verify_section_a15b_and_pack(corrupt_sim="mask_recomb")),
        ("a15b_reserved_a13", lambda: verify_section_a15b_and_pack(corrupt_a13=True)),
        ("axiom_m2_corrupt_src_sha", lambda: verify_all_axiom_modules(corrupt_m2_src=True)),
        # Grand AXIOM + AST + main.tex parity mutants (4 -> 60 total when main.tex present, 57 standalone)
        ("axiom_m3_corrupt_src_sha", lambda: verify_all_axiom_modules(corrupt_m3_src=True)),
        ("axiom_grand_corrupt_rup", lambda: verify_all_axiom_modules(corrupt_grand_rup=True)),
        ("ast_inject_float_literal", lambda: verify_ast_zero_float("x = 0.5\n")),
    ]
    if tex_sample is not None:
        mutants.extend([
            ("main_tex_corrupt_grand_rup", lambda: verify_main_tex_parity(tex_sample.replace("95,085", "95,084", 1))),
            ("main_tex_corrupt_lrat_receipt", lambda: verify_main_tex_parity(tex_sample.replace("eb414bb6fdb4e645", "0000000000000000"))),
            ("main_tex_inject_body_screaming", lambda: verify_main_tex_parity(tex_sample.replace("Transfer was.", "Transfer was. FAKE_SNAKE_CODE", 1))),
        ])
    caught = 0
    for name, fn in mutants:
        try:
            fn()
        except (AssertionError, ValueError):
            caught += 1
        else:
            print(f"SELFTEST FAIL: mutant '{name}' was NOT caught!")
            return 1
    run_all_checks()
    print(f"SELFTEST PASS: {caught}/{len(mutants)} targeted mutants caught fail-closed + positive control green.")
    return 0


def main() -> int:
    t0 = time.perf_counter_ns()
    if "--selftest" in sys.argv[1:]:
        rc = run_selftest()
        dt_ms = (time.perf_counter_ns() - t0) // 1_000_000
        print(f"Elapsed: {dt_ms} ms")
        return rc
    res = run_all_checks()
    dt_ms = (time.perf_counter_ns() - t0) // 1_000_000
    print("=== verify_paper9.py (v2): ALL CHECKS PASSED ===")
    print(f"  Unified Pack   : {res['a15b']['unified_rules']}-rule architecture (0 A13 reuse) | 0 AST floats")
    print(f"  Grand Corpus   : {res['grand_contracts']} contracts (15 stateful rules) -> {res['grand_tp']}/{res['grand_tp']} TP (100%), 0/{res['grand_tn']} FP (0%)")
    print(f"  Wave 44 (R1-6) : A12 {res['a12']['tp']}/7 | A02h {res['a02h']['tp']}/9 | A11e {res['a11e_a14']['a11e'][0]}/6 | A14a-c 5/5+5/5+5/5 (72 contracts)")
    print(f"  Wave 45 (R7-11): A02i {res['a02i']['tp']}/9 | A14d-f 6/6+5/5+5/5 | A15a {res['a15a']['tp']}/5 | Rag26 det_2/3/4 & OAI379 (57 contracts)")
    print(f"  Wave 46(R12-15): A02j {res['a02j']['tp']}/8 | A14g {res['a14gh']['a14g'][0]}/7 ({res['a14gh']['evals']} CT evals) | A14h {res['a14gh']['a14h'][0]}/5 | A15b {res['a15b']['tp']}/8 (50 contracts)")
    print(f"  AXIOM v12.2.0  : {res['axiom']['contracts']} proofs, {res['axiom']['obligs']} obligs, {res['axiom']['vars']} vars, {res['axiom']['orig_clauses']} clauses, {res['axiom']['rup_steps']} RUP, {res['axiom']['rat_steps']} RAT, {res['axiom']['tampers']}/11 tampers")
    print(f"  Diffo & TeX    : {res['diffo']['diffo_pct'][0]} diff-tested | {res['diffo']['valid_states']}/7 valid + {res['diffo']['invalid_states']}/9 invalid | main.tex parity={not res['main_tex']['skipped']}")
    print(f"  Elapsed        : {dt_ms} ms")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
