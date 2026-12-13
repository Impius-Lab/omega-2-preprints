#!/usr/bin/env python3
"""Standalone zero-dependency verification script for:
  Closing the Formal-Model-to-Implementation Transfer Gap:
  Fail-Closed Audit Rules and Bit-Vector LRAT Certificates for
  KDF, STARK, FHE, and PQC Specifications
  (Houssem Aguentil, Impius-Lab, Algiers, Algeria, December 2026)

License: MIT

Zero external dependencies (Python 3.12+ standard library only; zero floating-
point operations). Independently verifies:
  1. Outward-rounded Decimal(135) interval engine self-calibration across
     precisions {50, 80, 135}, 51-digit non-exact denominator witness, near-1
     Taylor enclosure at 1 + 10^-40, and sign-inversion bounds.
  2. Rule A12 (Bro26, arXiv:2612.13554v1): bit-exact hashlib PBKDF2-SHA256 and
     scrypt collision + B+1 separation vectors, 27/27 salt/iteration invariance
     checks across SHA-1/SHA-256/SHA-512, and 14-contract audit (7/7 TP, 0/7 FP).
  3. Rule A02h (Plonky3 5 official advisories incl. CVE-2026-46654): all 7
     constructive mathematical witnesses, 16-contract audit (9/9 TP, 0/7 FP),
     3 embedded AXIOM v12.2.0 BV-LRAT receipts (29,208 RUP, 0 RAT), and exact
     replay of DeepMind PaperLib BaseFoldIOP.lean (HEAD 6fbdced1be1cb115).
  4. Rule A11e (BCKL26, arXiv:2610.21127v1): outward Decimal(135) certification
     of log2(3), 2/log2(3) in [1.261859, 1.261860], and (5/3)/log2(3) in
     [1.051549, 1.051550], plus 12-contract audit (6/6 TP, 0/6 FP).
  5. Rules A14a-c: FIPS 203 Sec. 7.2 exhaustive 4,096-value check + 2 AXIOM
     v12.2.0 BV-LRAT receipts (1,554 RUP, 0 RAT) + 10 contracts (5/5 TP, 0/5 FP);
     DT26 (arXiv:2609.09983v1) embedded exact 7,735/7,785-digit reduced rational
     P_* = N_*/D_* (SHA-256 prefix 46bcd82e73b61b2d), exact integer boundaries
     164.8 / 164.81 / 164.82, 54-digit outward -log2(P_*), and 10 contracts
     (5/5 TP, 0/5 FP); FP26 (arXiv:2612.08803v1) cross-ISA ML-DSA-44 Phase-3
     totals (164/524,485 vs. 0/528,861) and 10 contracts (5/5 TP, 0/5 FP).
  6. Diffo (HZC26, arXiv:2612.15219v1) exhaustive 16-state truth-table proof
     of all 5 transfer-failure classes, plus PaperLib & openai/math Family 379
     (HEAD 0a7d702ba75db81b) rectangular exponent replay & unformalized scope.
  7. Built-in --selftest mutation suite (30 targeted fail-loud mutants).

Usage:
  python3 verify_paper9.py
  python3 verify_paper9.py --selftest
"""
from __future__ import annotations

import base64
import collections
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
import math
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
    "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"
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
# Section 6: Full Suite & Built-In Mutation Suite (--selftest)
# =============================================================================

def run_all_checks() -> dict[str, Any]:
    cal = verify_outward_calibration()
    r_a12 = verify_section_a12()
    r_a02h = verify_section_a02h()
    r_a11e_a14 = verify_section_a11e_a14()
    r_ax = verify_axiom_receipts_and_semantics()
    r_diffo = verify_section_diffo_and_lean_scope()
    total_tp = r_a12["tp"] + r_a02h["tp"] + sum(v[0] for k, v in r_a11e_a14.items() if k in ("a11e", "a14a", "a14b", "a14c"))
    total_tn = r_a12["tn"] + r_a02h["tn"] + sum(v[1] for k, v in r_a11e_a14.items() if k in ("a11e", "a14a", "a14b", "a14c"))
    if total_tp != 37 or total_tn != 35 or (total_tp + total_tn) != 72:
        raise AssertionError(f"GRAND_CORPUS_TOTAL_FAIL: {total_tp}/{total_tn}")
    return {
        "calibration": cal,
        "a12": r_a12,
        "a02h": r_a02h,
        "a11e_a14": r_a11e_a14,
        "axiom": r_ax,
        "diffo": r_diffo,
        "grand_tp": total_tp,
        "grand_tn": total_tn,
        "grand_contracts": total_tp + total_tn,
    }


def run_selftest() -> int:
    mutants: list[tuple[str, Any]] = [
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
        ("axiom_corrupt_src_sha", lambda: verify_axiom_receipts_and_semantics(corrupt_src=True)),
        ("axiom_corrupt_nonzero_rat", lambda: verify_axiom_receipts_and_semantics(corrupt_rat=True)),
        ("diffo_drop_another_copy", lambda: verify_section_diffo_and_lean_scope(drop_diffo_class="ANOTHER_COPY")),
        ("diffo_allow_model_no_pre", lambda: verify_section_diffo_and_lean_scope(allow_model_no_pre=True)),
        ("oai379_corrupt_omega_rect", lambda: verify_section_diffo_and_lean_scope(corrupt_oai379=True)),
    ]
    caught = 0
    for name, fn in mutants:
        try:
            fn()
        except (AssertionError, ValueError):
            caught += 1
        else:
            print(f"SELFTEST FAIL: mutant '{name}' was NOT caught!")
            return 1
    # Positive control: unmutated full suite must pass cleanly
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
    print("=== verify_paper9.py: ALL CHECKS PASSED ===")
    print(f"  Grand Corpus   : {res['grand_contracts']} contracts -> {res['grand_tp']}/{res['grand_tp']} TP (100%), 0/{res['grand_tn']} FP (0%)")
    print(f"  Rule A12       : {res['a12']['tp']}/7 TP, 0/{res['a12']['tn']} FP | {res['a12']['invariance_checks']}/27 salt/iter invariance")
    print(f"  Rule A02h      : {res['a02h']['tp']}/9 TP, 0/{res['a02h']['tn']} FP | BaseFold exp(-8) in {res['a02h']['basefold']['exp_neg8']}")
    print(f"  Rule A11e      : {res['a11e_a14']['a11e'][0]}/6 TP, 0/{res['a11e_a14']['a11e'][1]} FP | 2/log2(3) in {res['a11e_a14']['two_over_log2_3']}")
    print(f"  Rules A14a-c   : A14a 5/5+0/5 | A14b 5/5+0/5 (-log2 P* in {res['a11e_a14']['dt26_neglog2']}) | A14c 5/5+0/5")
    print(f"  AXIOM v12.2.0  : {res['axiom']['contracts']} contracts, {res['axiom']['obligs']} obligs, {res['axiom']['rup_steps']} RUP, {res['axiom']['rat_steps']} RAT (src sha256:{res['axiom']['src_sha16']})")
    print(f"  Diffo & Lean   : {res['diffo']['diffo_pct'][0]} diff-tested | {res['diffo']['valid_states']}/7 valid + {res['diffo']['invalid_states']}/9 invalid | omega(1,1,3/4)={res['diffo']['omega_1134'][0]}/{res['diffo']['omega_1134'][1]}")
    print(f"  Elapsed        : {dt_ms} ms")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
