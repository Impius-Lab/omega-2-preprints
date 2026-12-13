/*
 * aes66_vpternlogd.h -- Flat 66-gate, depth-20 FIPS-197 AES 8-bit S-box
 * using AVX-512 ternary logic (VPTERNLOGD/VPTERNLOGQ) with a portable C99
 * 64-lane bitsliced uint64_t implementation.
 *
 * Author: Houssem Aguentil (Impius-Lab, Algiers, Algeria, 2aghous94@gmail.com)
 * License: MIT
 *
 * Properties:
 *   - 66 VPTERNLOGD gates (16 top + 13 mul/sq + 12 inv16_9out + 25 bottom),
 *     wire-DAG and functional depth 20, 11/66 <= 2-input gates (16.67%).
 *   - 256/256 bit-exact against FIPS 197 (GF(2^8)/(x^8+x^4+x^3+x+1) + 0x63),
 *     certified by BV-LRAT equivalence proof (9,376 RUP steps, 0 RAT).
 *   - Cuts 47 operations (-41.59%) vs the 113-gate Boyar-Peralta (2010)
 *     baseline and requires AVX-512F only (no GFNI silicon).
 *
 * Bit-plane convention (LSB-first, matching FIPS 197 byte polynomial basis):
 *   b0 holds bit 0 (constant term 1) and b7 holds bit 7 (term x^7):
 *     byte = (b7 << 7) | (b6 << 6) | ... | (b1 << 1) | b0.
 */

#ifndef AES66_VPTERNLOGD_H
#define AES66_VPTERNLOGD_H

#include <stdint.h>

/* Portable bitwise ternary helper matching Intel SDM VPTERNLOGD semantics:
 * index = (a_bit << 2) | (b_bit << 1) | c_bit; result_bit = (imm8 >> index) & 1. */
static inline uint64_t aes66_tern64(uint64_t a, uint64_t b, uint64_t c, uint8_t imm8) {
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

/* Portable C99 bitsliced 64-lane FIPS-197 AES S-box (66 gates, depth 20). */
static inline void aes66_sbox_vpt66_u64(
    uint64_t *b0, uint64_t *b1, uint64_t *b2, uint64_t *b3,
    uint64_t *b4, uint64_t *b5, uint64_t *b6, uint64_t *b7
) {
    const uint64_t w0 = *b0;
    const uint64_t w1 = *b1;
    const uint64_t w2 = *b2;
    const uint64_t w3 = *b3;
    const uint64_t w4 = *b4;
    const uint64_t w5 = *b5;
    const uint64_t w6 = *b6;
    const uint64_t w7 = *b7;

    /* Stage 1: Top linear / composite basis change (16 gates) */
    const uint64_t w8 = aes66_tern64(w0, w5, w6, 0x96u);
    const uint64_t w9 = aes66_tern64(w1, w2, w5, 0x96u);
    const uint64_t w10 = aes66_tern64(w0, w1, w4, 0x96u);
    const uint64_t w11 = aes66_tern64(w0, w3, w9, 0x66u);
    const uint64_t w12 = aes66_tern64(w0, w6, w9, 0x66u);
    const uint64_t w13 = aes66_tern64(w0, w3, w9, 0x96u);
    const uint64_t w14 = aes66_tern64(w3, w8, w9, 0x96u);
    const uint64_t w15 = aes66_tern64(w2, w4, w8, 0x96u);
    const uint64_t w16 = aes66_tern64(w3, w7, w10, 0x96u);
    const uint64_t w17 = aes66_tern64(w0, w1, w16, 0x5Au);
    const uint64_t w18 = aes66_tern64(w0, w14, w16, 0x66u);
    const uint64_t w19 = aes66_tern64(w2, w7, w14, 0x96u);
    const uint64_t w20 = aes66_tern64(w4, w12, w16, 0x96u);
    const uint64_t w21 = aes66_tern64(w0, w8, w16, 0x96u);
    const uint64_t w22 = aes66_tern64(w2, w8, w16, 0x96u);
    const uint64_t w23 = aes66_tern64(w4, w7, w11, 0x96u);

    /* Stage 2: GF(2^4) fused multiply-square-scale (13 gates) */
    const uint64_t w24 = aes66_tern64(w9, w14, w19, 0x6Au);
    const uint64_t w25 = aes66_tern64(w16, w18, w20, 0x78u);
    const uint64_t w26 = aes66_tern64(w0, w2, w23, 0x6Cu);
    const uint64_t w27 = aes66_tern64(w16, w19, w26, 0x6Au);
    const uint64_t w28 = aes66_tern64(w15, w17, w26, 0x6Au);
    const uint64_t w29 = aes66_tern64(w8, w12, w14, 0x6Au);
    const uint64_t w30 = aes66_tern64(w1, w6, w11, 0x78u);
    const uint64_t w31 = aes66_tern64(w10, w15, w21, 0x6Cu);
    const uint64_t w32 = aes66_tern64(w3, w13, w22, 0x78u);
    const uint64_t w33 = aes66_tern64(w24, w27, w29, 0x96u);
    const uint64_t w34 = aes66_tern64(w24, w28, w30, 0x96u);
    const uint64_t w35 = aes66_tern64(w25, w27, w31, 0x96u);
    const uint64_t w36 = aes66_tern64(w25, w28, w32, 0x96u);

    /* Stage 3: GF(2^4) normal-basis inversion bundle inv16_9out (12 gates) */
    const uint64_t w37 = aes66_tern64(w33, w34, w36, 0x1Cu);
    const uint64_t w38 = aes66_tern64(w33, w35, w37, 0x6Au);
    const uint64_t w39 = aes66_tern64(w33, w36, w38, 0xD2u);
    const uint64_t w40 = aes66_tern64(w34, w36, w38, 0xD8u);
    const uint64_t w41 = aes66_tern64(w34, w39, w40, 0xD6u);
    const uint64_t w42 = aes66_tern64(w35, w36, w39, 0x9Cu);
    const uint64_t w43 = aes66_tern64(w35, w40, w42, 0xD2u);
    const uint64_t w44 = aes66_tern64(w38, w42, w43, 0x66u);
    const uint64_t w45 = aes66_tern64(w38, w41, w42, 0x3Cu);
    const uint64_t w46 = aes66_tern64(w38, w42, w43, 0x3Cu);
    const uint64_t w47 = aes66_tern64(w41, w42, w43, 0x5Au);
    const uint64_t w48 = aes66_tern64(w42, w44, w45, 0x66u);

    /* Stage 4: Fused inverse reconstruction and FIPS-197 affine layer + 0x63 (25 gates) */
    const uint64_t w49 = aes66_tern64(w0, w9, w44, 0x88u);
    const uint64_t w50 = aes66_tern64(w15, w46, w49, 0x6Au);
    const uint64_t w51 = aes66_tern64(w0, w10, w38, 0x88u);
    const uint64_t w52 = aes66_tern64(w20, w45, w51, 0x6Au);
    const uint64_t w53 = aes66_tern64(w19, w48, w52, 0x6Au);
    const uint64_t w54 = aes66_tern64(w22, w41, w51, 0x6Au);
    const uint64_t w55 = aes66_tern64(w23, w47, w53, 0x6Au);
    const uint64_t w56 = aes66_tern64(w6, w43, w54, 0x6Au);
    const uint64_t w57 = aes66_tern64(w8, w42, w55, 0x6Au);
    const uint64_t w58 = aes66_tern64(w16, w48, w56, 0x6Au);
    const uint64_t w59 = aes66_tern64(w0, w47, w58, 0x6Au);
    const uint64_t w60 = aes66_tern64(w18, w45, w59, 0x6Au);
    const uint64_t w61 = aes66_tern64(w14, w44, w56, 0x6Au);
    const uint64_t w62 = aes66_tern64(w57, w59, w61, 0x69u);
    const uint64_t w63 = aes66_tern64(w21, w38, w60, 0x6Au);
    const uint64_t w64 = aes66_tern64(w12, w42, w63, 0x95u);
    const uint64_t w65 = aes66_tern64(w49, w52, w63, 0x69u);
    const uint64_t w66 = aes66_tern64(w55, w56, w63, 0x96u);
    const uint64_t w67 = aes66_tern64(w13, w41, w60, 0x6Au);
    const uint64_t w68 = aes66_tern64(w17, w46, w64, 0x95u);
    const uint64_t w69 = aes66_tern64(w58, w67, w68, 0x69u);
    const uint64_t w70 = aes66_tern64(w11, w43, w57, 0x6Au);
    const uint64_t w71 = aes66_tern64(w63, w67, w70, 0x96u);
    const uint64_t w72 = aes66_tern64(w50, w53, w63, 0x96u);
    const uint64_t w73 = aes66_tern64(w54, w62, w72, 0x69u);

    *b0 = w69;
    *b1 = w64;
    *b2 = w73;
    *b3 = w55;
    *b4 = w71;
    *b5 = w65;
    *b6 = w62;
    *b7 = w66;
}

/* Convenience single-byte scalar FIPS-197 AES S-box wrapper. */
static inline uint8_t aes66_sbox_vpt66_u8(uint8_t x) {
    uint64_t b0 = (uint64_t)((x >> 0) & 1u);
    uint64_t b1 = (uint64_t)((x >> 1) & 1u);
    uint64_t b2 = (uint64_t)((x >> 2) & 1u);
    uint64_t b3 = (uint64_t)((x >> 3) & 1u);
    uint64_t b4 = (uint64_t)((x >> 4) & 1u);
    uint64_t b5 = (uint64_t)((x >> 5) & 1u);
    uint64_t b6 = (uint64_t)((x >> 6) & 1u);
    uint64_t b7 = (uint64_t)((x >> 7) & 1u);
    aes66_sbox_vpt66_u64(&b0, &b1, &b2, &b3, &b4, &b5, &b6, &b7);
    return (uint8_t)(
        ((b0 & 1u) << 0) | ((b1 & 1u) << 1) | ((b2 & 1u) << 2) | ((b3 & 1u) << 3) |
        ((b4 & 1u) << 4) | ((b5 & 1u) << 5) | ((b6 & 1u) << 6) | ((b7 & 1u) << 7)
    );
}

#if defined(__AVX512F__)
#include <immintrin.h>

/* AVX-512 512-lane bitsliced FIPS-197 AES S-box (66 VPTERNLOGD gates, depth 20). */
static inline void aes66_sbox_vpt66_avx512(
    __m512i *b0, __m512i *b1, __m512i *b2, __m512i *b3,
    __m512i *b4, __m512i *b5, __m512i *b6, __m512i *b7
) {
    const __m512i w0 = *b0;
    const __m512i w1 = *b1;
    const __m512i w2 = *b2;
    const __m512i w3 = *b3;
    const __m512i w4 = *b4;
    const __m512i w5 = *b5;
    const __m512i w6 = *b6;
    const __m512i w7 = *b7;

    /* Stage 1: Top linear / composite basis change (16 gates) */
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w5, w6, 0x96);
    const __m512i w9 = _mm512_ternarylogic_epi32(w1, w2, w5, 0x96);
    const __m512i w10 = _mm512_ternarylogic_epi32(w0, w1, w4, 0x96);
    const __m512i w11 = _mm512_ternarylogic_epi32(w0, w3, w9, 0x66);
    const __m512i w12 = _mm512_ternarylogic_epi32(w0, w6, w9, 0x66);
    const __m512i w13 = _mm512_ternarylogic_epi32(w0, w3, w9, 0x96);
    const __m512i w14 = _mm512_ternarylogic_epi32(w3, w8, w9, 0x96);
    const __m512i w15 = _mm512_ternarylogic_epi32(w2, w4, w8, 0x96);
    const __m512i w16 = _mm512_ternarylogic_epi32(w3, w7, w10, 0x96);
    const __m512i w17 = _mm512_ternarylogic_epi32(w0, w1, w16, 0x5A);
    const __m512i w18 = _mm512_ternarylogic_epi32(w0, w14, w16, 0x66);
    const __m512i w19 = _mm512_ternarylogic_epi32(w2, w7, w14, 0x96);
    const __m512i w20 = _mm512_ternarylogic_epi32(w4, w12, w16, 0x96);
    const __m512i w21 = _mm512_ternarylogic_epi32(w0, w8, w16, 0x96);
    const __m512i w22 = _mm512_ternarylogic_epi32(w2, w8, w16, 0x96);
    const __m512i w23 = _mm512_ternarylogic_epi32(w4, w7, w11, 0x96);

    /* Stage 2: GF(2^4) fused multiply-square-scale (13 gates) */
    const __m512i w24 = _mm512_ternarylogic_epi32(w9, w14, w19, 0x6A);
    const __m512i w25 = _mm512_ternarylogic_epi32(w16, w18, w20, 0x78);
    const __m512i w26 = _mm512_ternarylogic_epi32(w0, w2, w23, 0x6C);
    const __m512i w27 = _mm512_ternarylogic_epi32(w16, w19, w26, 0x6A);
    const __m512i w28 = _mm512_ternarylogic_epi32(w15, w17, w26, 0x6A);
    const __m512i w29 = _mm512_ternarylogic_epi32(w8, w12, w14, 0x6A);
    const __m512i w30 = _mm512_ternarylogic_epi32(w1, w6, w11, 0x78);
    const __m512i w31 = _mm512_ternarylogic_epi32(w10, w15, w21, 0x6C);
    const __m512i w32 = _mm512_ternarylogic_epi32(w3, w13, w22, 0x78);
    const __m512i w33 = _mm512_ternarylogic_epi32(w24, w27, w29, 0x96);
    const __m512i w34 = _mm512_ternarylogic_epi32(w24, w28, w30, 0x96);
    const __m512i w35 = _mm512_ternarylogic_epi32(w25, w27, w31, 0x96);
    const __m512i w36 = _mm512_ternarylogic_epi32(w25, w28, w32, 0x96);

    /* Stage 3: GF(2^4) normal-basis inversion bundle inv16_9out (12 gates) */
    const __m512i w37 = _mm512_ternarylogic_epi32(w33, w34, w36, 0x1C);
    const __m512i w38 = _mm512_ternarylogic_epi32(w33, w35, w37, 0x6A);
    const __m512i w39 = _mm512_ternarylogic_epi32(w33, w36, w38, 0xD2);
    const __m512i w40 = _mm512_ternarylogic_epi32(w34, w36, w38, 0xD8);
    const __m512i w41 = _mm512_ternarylogic_epi32(w34, w39, w40, 0xD6);
    const __m512i w42 = _mm512_ternarylogic_epi32(w35, w36, w39, 0x9C);
    const __m512i w43 = _mm512_ternarylogic_epi32(w35, w40, w42, 0xD2);
    const __m512i w44 = _mm512_ternarylogic_epi32(w38, w42, w43, 0x66);
    const __m512i w45 = _mm512_ternarylogic_epi32(w38, w41, w42, 0x3C);
    const __m512i w46 = _mm512_ternarylogic_epi32(w38, w42, w43, 0x3C);
    const __m512i w47 = _mm512_ternarylogic_epi32(w41, w42, w43, 0x5A);
    const __m512i w48 = _mm512_ternarylogic_epi32(w42, w44, w45, 0x66);

    /* Stage 4: Fused inverse reconstruction and FIPS-197 affine layer + 0x63 (25 gates) */
    const __m512i w49 = _mm512_ternarylogic_epi32(w0, w9, w44, 0x88);
    const __m512i w50 = _mm512_ternarylogic_epi32(w15, w46, w49, 0x6A);
    const __m512i w51 = _mm512_ternarylogic_epi32(w0, w10, w38, 0x88);
    const __m512i w52 = _mm512_ternarylogic_epi32(w20, w45, w51, 0x6A);
    const __m512i w53 = _mm512_ternarylogic_epi32(w19, w48, w52, 0x6A);
    const __m512i w54 = _mm512_ternarylogic_epi32(w22, w41, w51, 0x6A);
    const __m512i w55 = _mm512_ternarylogic_epi32(w23, w47, w53, 0x6A);
    const __m512i w56 = _mm512_ternarylogic_epi32(w6, w43, w54, 0x6A);
    const __m512i w57 = _mm512_ternarylogic_epi32(w8, w42, w55, 0x6A);
    const __m512i w58 = _mm512_ternarylogic_epi32(w16, w48, w56, 0x6A);
    const __m512i w59 = _mm512_ternarylogic_epi32(w0, w47, w58, 0x6A);
    const __m512i w60 = _mm512_ternarylogic_epi32(w18, w45, w59, 0x6A);
    const __m512i w61 = _mm512_ternarylogic_epi32(w14, w44, w56, 0x6A);
    const __m512i w62 = _mm512_ternarylogic_epi32(w57, w59, w61, 0x69);
    const __m512i w63 = _mm512_ternarylogic_epi32(w21, w38, w60, 0x6A);
    const __m512i w64 = _mm512_ternarylogic_epi32(w12, w42, w63, 0x95);
    const __m512i w65 = _mm512_ternarylogic_epi32(w49, w52, w63, 0x69);
    const __m512i w66 = _mm512_ternarylogic_epi32(w55, w56, w63, 0x96);
    const __m512i w67 = _mm512_ternarylogic_epi32(w13, w41, w60, 0x6A);
    const __m512i w68 = _mm512_ternarylogic_epi32(w17, w46, w64, 0x95);
    const __m512i w69 = _mm512_ternarylogic_epi32(w58, w67, w68, 0x69);
    const __m512i w70 = _mm512_ternarylogic_epi32(w11, w43, w57, 0x6A);
    const __m512i w71 = _mm512_ternarylogic_epi32(w63, w67, w70, 0x96);
    const __m512i w72 = _mm512_ternarylogic_epi32(w50, w53, w63, 0x96);
    const __m512i w73 = _mm512_ternarylogic_epi32(w54, w62, w72, 0x69);

    *b0 = w69;
    *b1 = w64;
    *b2 = w73;
    *b3 = w55;
    *b4 = w71;
    *b5 = w65;
    *b6 = w62;
    *b7 = w66;
}
#endif /* defined(__AVX512F__) */

#endif /* AES66_VPTERNLOGD_H */
