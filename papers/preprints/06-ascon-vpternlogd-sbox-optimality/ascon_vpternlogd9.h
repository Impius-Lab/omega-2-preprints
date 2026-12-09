/*
 * ascon_vpternlogd9.h — Exact 9-gate, depth-3, unchained NIST SP 800-232 Ascon
 * 5-bit S-box using AVX-512 ternary logic (VPTERNLOGD/VPTERNLOGQ) with a
 * portable C99 bitsliced uint64_t implementation.
 *
 * Author: Houssem Aguentil (Impius-Lab, Algiers, Algeria, 2aghous94@gmail.com)
 * License: MIT
 *
 * Optimality: Proved exact (VPTERNLOGD(Ascon) = 9; r = 8 is UNSAT across all
 * 36 canonical read-output-slot DAG partitions with LRAT proof certificates).
 *
 * State-word convention (NIST SP 800-232, Section 3.3):
 *   x0 is the most significant bit-slice of each 5-bit S-box column, and x4 is
 *   the least significant bit-slice:
 *     column = (x0 << 4) | (x1 << 3) | (x2 << 2) | (x3 << 1) | x4.
 *
 * Schedule (3 balanced layers of 3 parallel gates, zero output chaining):
 *   Layer 1: t0 = x0 ^ x1 ^ x4              (imm8 = 0x96 on (x4, x1, x0))
 *            t1 = x3 ^ x4                   (imm8 = 0x3C on (x4, x3, x0))
 *            t3 = x1 ^ x2                   (imm8 = 0x66 on (x3, x2, x1))
 *   Layer 2: t2 = t0 ^ x2 ^ (x1 & x2)       (imm8 = 0x9A on (x2, x1, t0))
 *            y2 = ~t3 ^ x4 ^ (x3 & x4)      (imm8 = 0x65 on (x4, x3, t3))
 *            y3 = t3 ^ t1 ^ x0 ^ (x0 & t1)  (imm8 = 0x56 on (x0, t1, t3))
 *   Layer 3: y0 = t1 ^ t2 ^ x1 ^ (x1 & t2)  (imm8 = 0x36 on (x1, t1, t2))
 *            y1 = t2 ^ x3 ^ (x3 & t3)       (imm8 = 0x9C on (x3, t2, t3))
 *            y4 = t1 ^ (x1 & t2)            (imm8 = 0x6C on (x1, t1, t2))
 */

#ifndef ASCON_VPTERNLOGD9_H
#define ASCON_VPTERNLOGD9_H

#include <stdint.h>

/* Portable bitwise ternary helper matching Intel SDM VPTERNLOGD semantics:
 * index = (a_bit << 2) | (b_bit << 1) | c_bit; result_bit = (imm8 >> index) & 1. */
static inline uint64_t ascon_tern64(uint64_t a, uint64_t b, uint64_t c, uint8_t imm8) {
    uint64_t na = ~a, nb = ~b, nc = ~c;
    uint64_t out = 0;
    if (imm8 & 0x01u) out |= na & nb & nc;
    if (imm8 & 0x02u) out |= na & nb &  c;
    if (imm8 & 0x04u) out |= na &  b & nc;
    if (imm8 & 0x08u) out |= na &  b &  c;
    if (imm8 & 0x10u) out |=  a & nb & nc;
    if (imm8 & 0x20u) out |=  a & nb &  c;
    if (imm8 & 0x40u) out |=  a &  b & nc;
    if (imm8 & 0x80u) out |=  a &  b &  c;
    return out;
}

/* Portable C99 bitsliced 64-lane Ascon S-box using the exact 9-gate topology. */
static inline void ascon_sbox_vpt9_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3, uint64_t *x4
) {
    const uint64_t w0 = *x4;
    const uint64_t w1 = *x3;
    const uint64_t w2 = *x2;
    const uint64_t w3 = *x1;
    const uint64_t w4 = *x0;

    /* Layer 1 (depth 1): 3 parallel internal gates */
    const uint64_t t0 = ascon_tern64(w0, w3, w4, 0x96u);
    const uint64_t t1 = ascon_tern64(w0, w1, w4, 0x3Cu);
    const uint64_t t3 = ascon_tern64(w1, w2, w3, 0x66u);

    /* Layer 2 (depth 2): 1 internal gate + 2 outputs */
    const uint64_t t2 = ascon_tern64(w2, w3, t0, 0x9Au);
    const uint64_t y2 = ascon_tern64(w0, w1, t3, 0x65u);
    const uint64_t y3 = ascon_tern64(w4, t1, t3, 0x56u);

    /* Layer 3 (depth 3): 3 remaining outputs */
    const uint64_t y0 = ascon_tern64(w3, t1, t2, 0x36u);
    const uint64_t y1 = ascon_tern64(w1, t2, t3, 0x9Cu);
    const uint64_t y4 = ascon_tern64(w3, t1, t2, 0x6Cu);

    *x0 = y0;
    *x1 = y1;
    *x2 = y2;
    *x3 = y3;
    *x4 = y4;
}

#if defined(__AVX512F__)
#include <immintrin.h>

/*
 * AVX-512 512-lane bitsliced Ascon S-box (8 parallel 320-bit Ascon states per
 * call, or 512 single-bit lanes). Compiles to 9 bitwise vector instructions
 * (7 VPTERNLOGD + 2 VPXORD, or 9 VPTERNLOGD when forced) with depth 3 and
 * 9 live ZMM registers (5 inputs + 4 temporaries, zero stack spills).
 */
static inline void ascon_sbox_vpt9_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3, __m512i *x4
) {
    const __m512i w0 = *x4;
    const __m512i w1 = *x3;
    const __m512i w2 = *x2;
    const __m512i w3 = *x1;
    const __m512i w4 = *x0;

    /* Layer 1 (depth 1) */
    const __m512i t0 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x96);
    const __m512i t1 = _mm512_ternarylogic_epi32(w0, w1, w4, 0x3C);
    const __m512i t3 = _mm512_ternarylogic_epi32(w1, w2, w3, 0x66);

    /* Layer 2 (depth 2) */
    const __m512i t2 = _mm512_ternarylogic_epi32(w2, w3, t0, 0x9A);
    const __m512i y2 = _mm512_ternarylogic_epi32(w0, w1, t3, 0x65);
    const __m512i y3 = _mm512_ternarylogic_epi32(w4, t1, t3, 0x56);

    /* Layer 3 (depth 3) */
    const __m512i y0 = _mm512_ternarylogic_epi32(w3, t1, t2, 0x36);
    const __m512i y1 = _mm512_ternarylogic_epi32(w1, t2, t3, 0x9C);
    const __m512i y4 = _mm512_ternarylogic_epi32(w3, t1, t2, 0x6C);

    *x0 = y0;
    *x1 = y1;
    *x2 = y2;
    *x3 = y3;
    *x4 = y4;
}
#endif /* defined(__AVX512F__) */

#endif /* ASCON_VPTERNLOGD9_H */
