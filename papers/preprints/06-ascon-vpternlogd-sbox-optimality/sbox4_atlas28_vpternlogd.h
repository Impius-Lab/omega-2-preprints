/*
 * sbox4_atlas28_vpternlogd.h -- Exact optimal VPTERNLOGD implementations for
 * all 28 distinct (30 named) 4-bit symmetric-cipher S-boxes, with portable
 * C99 64-lane bitsliced uint64_t and AVX-512 512-lane kernels.
 *
 * Author: Houssem Aguentil (Impius-Lab, Algiers, Algeria, 2aghous94@gmail.com)
 * License: MIT
 *
 * Exact histogram across 28 distinct (30 named) 4-bit S-boxes:
 *   VPT = 4 (3 boxes): PROST, Piccolo, SKINNY-4
 *   VPT = 5 (1 box)  : LBlock S0
 *   VPT = 6 (5 boxes): GIFT, Luffa v2, Midori Sb0 (alias MANTIS), NOEKEON, RECTANGLE
 *   VPT = 7 (16 boxes): GF16_NB_inv, GF16_poly_inv, Midori Sb1, PRESENT (alias LED),
 *                       PRINCE, QARMA s0/s1/s2, Serpent S0/S1/S2/S4/S5/S6,
 *                       SPONGENT, TWINE
 *   VPT = 8 (3 boxes): KLEIN, Serpent S3, Serpent S7
 *
 * Bit-slice convention (MSB-to-LSB, matching ascon_vpternlogd9.h):
 *   x0 is the most significant bit-slice and x3 is the least significant:
 *     nibble = (x0 << 3) | (x1 << 2) | (x2 << 1) | x3.
 */

#ifndef SBOX4_ATLAS28_VPTERNLOGD_H
#define SBOX4_ATLAS28_VPTERNLOGD_H

#include <stdint.h>

/* Portable bitwise ternary helper matching Intel SDM VPTERNLOGD semantics:
 * index = (a_bit << 2) | (b_bit << 1) | c_bit; result_bit = (imm8 >> index) & 1. */
static inline uint64_t sbox4_tern64(uint64_t a, uint64_t b, uint64_t c, uint8_t imm8) {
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

/* PROST: VPT = 4, depth = 3, LUT = {0,4,8,F,1,5,E,9,2,7,A,C,B,D,6,3} */
static inline void sbox4_prost_vpt4_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w1, w2, w3, 0x78u);
    const uint64_t w5 = sbox4_tern64(w0, w1, w2, 0x78u);
    const uint64_t w6 = sbox4_tern64(w3, w4, w5, 0x78u);
    const uint64_t w7 = sbox4_tern64(w2, w5, w6, 0x78u);
    *x0 = w4;
    *x1 = w5;
    *x2 = w6;
    *x3 = w7;
}

/* Piccolo: VPT = 4, depth = 2, LUT = {E,4,B,2,3,8,0,9,1,A,7,F,6,C,5,D} */
static inline void sbox4_piccolo_vpt4_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w1, w2, w3, 0xA9u);
    const uint64_t w5 = sbox4_tern64(w0, w2, w3, 0xE1u);
    const uint64_t w6 = sbox4_tern64(w1, w2, w5, 0x36u);
    const uint64_t w7 = sbox4_tern64(w1, w4, w5, 0xE1u);
    *x0 = w5;
    *x1 = w4;
    *x2 = w6;
    *x3 = w7;
}

/* SKINNY4: VPT = 4, depth = 2, LUT = {C,6,9,0,1,A,2,B,3,8,5,D,4,E,7,F} */
static inline void sbox4_skinny4_vpt4_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w2, w3, 0xE1u);
    const uint64_t w5 = sbox4_tern64(w1, w2, w4, 0xC9u);
    const uint64_t w6 = sbox4_tern64(w1, w2, w3, 0xA9u);
    const uint64_t w7 = sbox4_tern64(w1, w4, w6, 0xE1u);
    *x0 = w4;
    *x1 = w6;
    *x2 = w5;
    *x3 = w7;
}

/* LBlock_S0: VPT = 5, depth = 4, LUT = {E,9,F,0,D,4,A,B,1,2,8,3,7,6,C,5} */
static inline void sbox4_lblock_s0_vpt5_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w1, w2, w3, 0xB4u);
    const uint64_t w5 = sbox4_tern64(w0, w3, w4, 0x96u);
    const uint64_t w6 = sbox4_tern64(w0, w3, w4, 0x1Bu);
    const uint64_t w7 = sbox4_tern64(w2, w4, w5, 0x39u);
    const uint64_t w8 = sbox4_tern64(w2, w6, w7, 0x78u);
    *x0 = w6;
    *x1 = w8;
    *x2 = w7;
    *x3 = w5;
}

/* GIFT: VPT = 6, depth = 3, LUT = {1,A,4,C,6,F,3,9,2,D,B,7,5,0,8,E} */
static inline void sbox4_gift_vpt6_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w2, 0x56u);
    const uint64_t w5 = sbox4_tern64(w0, w1, w2, 0x6Cu);
    const uint64_t w6 = sbox4_tern64(w3, w4, w5, 0x96u);
    const uint64_t w7 = sbox4_tern64(w4, w5, w6, 0x99u);
    const uint64_t w8 = sbox4_tern64(w0, w3, w5, 0x78u);
    const uint64_t w9 = sbox4_tern64(w4, w6, w8, 0x78u);
    *x0 = w8;
    *x1 = w9;
    *x2 = w6;
    *x3 = w7;
}

/* Luffa_v2: VPT = 6, depth = 4, LUT = {D,E,0,1,5,A,7,6,B,3,9,C,F,8,2,4} */
static inline void sbox4_luffa_v2_vpt6_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0x56u);
    const uint64_t w5 = sbox4_tern64(w0, w2, w3, 0x36u);
    const uint64_t w6 = sbox4_tern64(w1, w4, w5, 0x2Du);
    const uint64_t w7 = sbox4_tern64(w0, w5, w6, 0x4Eu);
    const uint64_t w8 = sbox4_tern64(w0, w5, w6, 0x96u);
    const uint64_t w9 = sbox4_tern64(w4, w6, w8, 0xE1u);
    *x0 = w6;
    *x1 = w8;
    *x2 = w9;
    *x3 = w7;
}

/* Midori0: VPT = 6, depth = 2, LUT = {C,A,D,3,E,B,F,7,8,9,1,5,0,2,4,6} */
static inline void sbox4_midori_sb0_vpt6_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w2, w3, 0x72u);
    const uint64_t w5 = sbox4_tern64(w0, w2, w3, 0x9Au);
    const uint64_t w6 = sbox4_tern64(w1, w4, w5, 0x1Du);
    const uint64_t w7 = sbox4_tern64(w1, w4, w5, 0x71u);
    const uint64_t w8 = sbox4_tern64(w1, w4, w5, 0xD4u);
    const uint64_t w9 = sbox4_tern64(w0, w2, w5, 0xE4u);
    *x0 = w6;
    *x1 = w7;
    *x2 = w9;
    *x3 = w8;
}

/* NOEKEON: VPT = 6, depth = 5, LUT = {7,A,2,C,4,8,F,0,5,9,1,E,3,D,B,6} */
static inline void sbox4_noekeon_vpt6_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w1, w2, w3, 0xDEu);
    const uint64_t w5 = sbox4_tern64(w0, w1, w4, 0x5Au);
    const uint64_t w6 = sbox4_tern64(w2, w3, w5, 0x69u);
    const uint64_t w7 = sbox4_tern64(w0, w1, w2, 0x78u);
    const uint64_t w8 = sbox4_tern64(w5, w6, w7, 0xB4u);
    const uint64_t w9 = sbox4_tern64(w3, w6, w8, 0x78u);
    *x0 = w7;
    *x1 = w6;
    *x2 = w8;
    *x3 = w9;
}

/* RECTANGLE: VPT = 6, depth = 3, LUT = {6,5,C,A,1,E,7,9,B,0,3,D,8,F,4,2} */
static inline void sbox4_rectangle_vpt6_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w2, 0x96u);
    const uint64_t w5 = sbox4_tern64(w0, w1, w3, 0x56u);
    const uint64_t w6 = sbox4_tern64(w2, w4, w5, 0x39u);
    const uint64_t w7 = sbox4_tern64(w1, w3, w4, 0x95u);
    const uint64_t w8 = sbox4_tern64(w1, w2, w5, 0x96u);
    const uint64_t w9 = sbox4_tern64(w5, w6, w8, 0x78u);
    *x0 = w9;
    *x1 = w6;
    *x2 = w7;
    *x3 = w8;
}

/* GF16_NB_inv: VPT = 7, depth = 5, LUT = {0,4,C,8,1,A,E,D,3,B,5,9,2,7,6,F} */
static inline void sbox4_gf16_nb_inv_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0x1Cu);
    const uint64_t w5 = sbox4_tern64(w0, w2, w4, 0x6Au);
    const uint64_t w6 = sbox4_tern64(w0, w3, w5, 0xD2u);
    const uint64_t w7 = sbox4_tern64(w1, w3, w5, 0xD8u);
    const uint64_t w8 = sbox4_tern64(w1, w6, w7, 0xD6u);
    const uint64_t w9 = sbox4_tern64(w2, w3, w6, 0x9Cu);
    const uint64_t w10 = sbox4_tern64(w2, w7, w9, 0xD2u);
    *x0 = w8;
    *x1 = w5;
    *x2 = w10;
    *x3 = w9;
}

/* GF16_poly_inv: VPT = 7, depth = 7, LUT = {0,1,9,E,D,B,7,6,F,2,C,5,A,4,3,8} */
static inline void sbox4_gf16_poly_inv_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w1, w2, w3, 0xD2u);
    const uint64_t w5 = sbox4_tern64(w0, w2, w4, 0x1Eu);
    const uint64_t w6 = sbox4_tern64(w2, w3, w5, 0x78u);
    const uint64_t w7 = sbox4_tern64(w3, w4, w6, 0x96u);
    const uint64_t w8 = sbox4_tern64(w5, w6, w7, 0xC6u);
    const uint64_t w9 = sbox4_tern64(w4, w7, w8, 0xB4u);
    const uint64_t w10 = sbox4_tern64(w4, w5, w9, 0xC6u);
    *x0 = w7;
    *x1 = w8;
    *x2 = w9;
    *x3 = w10;
}

/* Midori_Sb1: VPT = 7, depth = 6, LUT = {1,0,5,3,E,2,F,7,D,A,9,B,C,8,4,6} */
static inline void sbox4_midori_sb1_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w2, w3, 0x8Cu);
    const uint64_t w5 = sbox4_tern64(w1, w3, w4, 0x6Eu);
    const uint64_t w6 = sbox4_tern64(w0, w1, w5, 0xC6u);
    const uint64_t w7 = sbox4_tern64(w0, w2, w6, 0x8Eu);
    const uint64_t w8 = sbox4_tern64(w0, w4, w6, 0x27u);
    const uint64_t w9 = sbox4_tern64(w2, w5, w8, 0x3Eu);
    const uint64_t w10 = sbox4_tern64(w0, w3, w9, 0xA1u);
    *x0 = w5;
    *x1 = w7;
    *x2 = w10;
    *x3 = w8;
}

/* PRESENT: VPT = 7, depth = 3, LUT = {C,5,6,B,9,0,A,D,3,E,F,8,4,7,1,2} */
static inline void sbox4_present_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w1, w2, w3, 0xA6u);
    const uint64_t w5 = sbox4_tern64(w1, w2, w3, 0xE8u);
    const uint64_t w6 = sbox4_tern64(w1, w2, w3, 0x72u);
    const uint64_t w7 = sbox4_tern64(w0, w5, w6, 0x6Au);
    const uint64_t w8 = sbox4_tern64(w0, w5, w6, 0xA9u);
    const uint64_t w9 = sbox4_tern64(w0, w3, w4, 0x5Au);
    const uint64_t w10 = sbox4_tern64(w4, w7, w8, 0x87u);
    *x0 = w8;
    *x1 = w10;
    *x2 = w7;
    *x3 = w9;
}

/* PRINCE: VPT = 7, depth = 5, LUT = {B,F,3,2,A,C,9,1,6,7,8,0,E,5,D,4} */
static inline void sbox4_prince_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0x16u);
    const uint64_t w5 = sbox4_tern64(w0, w2, w4, 0xADu);
    const uint64_t w6 = sbox4_tern64(w1, w3, w4, 0xC2u);
    const uint64_t w7 = sbox4_tern64(w1, w2, w5, 0x42u);
    const uint64_t w8 = sbox4_tern64(w2, w3, w6, 0xE6u);
    const uint64_t w9 = sbox4_tern64(w4, w7, w8, 0x96u);
    const uint64_t w10 = sbox4_tern64(w2, w6, w9, 0x1Bu);
    *x0 = w5;
    *x1 = w8;
    *x2 = w10;
    *x3 = w9;
}

/* QARMA_s0: VPT = 7, depth = 4, LUT = {0,E,2,A,9,F,8,B,6,4,3,7,D,C,1,5} */
static inline void sbox4_qarma_s0_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0xACu);
    const uint64_t w5 = sbox4_tern64(w0, w1, w3, 0x74u);
    const uint64_t w6 = sbox4_tern64(w2, w4, w5, 0x74u);
    const uint64_t w7 = sbox4_tern64(w2, w4, w5, 0xB2u);
    const uint64_t w8 = sbox4_tern64(w0, w1, w3, 0xB2u);
    const uint64_t w9 = sbox4_tern64(w3, w5, w6, 0x1Cu);
    const uint64_t w10 = sbox4_tern64(w2, w6, w9, 0x8Eu);
    *x0 = w7;
    *x1 = w8;
    *x2 = w10;
    *x3 = w6;
}

/* QARMA_s1: VPT = 7, depth = 4, LUT = {A,D,E,6,F,7,3,5,9,8,0,C,B,1,2,4} */
static inline void sbox4_qarma_s1_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0x9Au);
    const uint64_t w5 = sbox4_tern64(w1, w2, w4, 0x4Eu);
    const uint64_t w6 = sbox4_tern64(w2, w3, w4, 0xDEu);
    const uint64_t w7 = sbox4_tern64(w0, w2, w6, 0x5Du);
    const uint64_t w8 = sbox4_tern64(w0, w1, w6, 0x86u);
    const uint64_t w9 = sbox4_tern64(w1, w2, w8, 0x2Bu);
    const uint64_t w10 = sbox4_tern64(w0, w3, w8, 0xB2u);
    *x0 = w9;
    *x1 = w10;
    *x2 = w7;
    *x3 = w5;
}

/* QARMA_s2: VPT = 7, depth = 6, LUT = {B,6,8,F,C,0,9,E,3,7,4,5,D,2,1,A} */
static inline void sbox4_qarma_s2_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0x98u);
    const uint64_t w5 = sbox4_tern64(w1, w2, w4, 0x26u);
    const uint64_t w6 = sbox4_tern64(w0, w4, w5, 0x9Au);
    const uint64_t w7 = sbox4_tern64(w1, w3, w6, 0xF8u);
    const uint64_t w8 = sbox4_tern64(w0, w5, w7, 0x61u);
    const uint64_t w9 = sbox4_tern64(w3, w4, w8, 0x93u);
    const uint64_t w10 = sbox4_tern64(w0, w2, w7, 0x29u);
    *x0 = w9;
    *x1 = w6;
    *x2 = w8;
    *x3 = w10;
}

/* SERPENT0: VPT = 7, depth = 6, LUT = {3,8,F,1,A,6,5,B,E,D,4,2,7,0,9,C} */
static inline void sbox4_serpent_s0_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0xD4u);
    const uint64_t w5 = sbox4_tern64(w0, w1, w3, 0x36u);
    const uint64_t w6 = sbox4_tern64(w2, w4, w5, 0xE2u);
    const uint64_t w7 = sbox4_tern64(w0, w3, w6, 0x69u);
    const uint64_t w8 = sbox4_tern64(w2, w5, w7, 0x3Cu);
    const uint64_t w9 = sbox4_tern64(w4, w7, w8, 0x96u);
    const uint64_t w10 = sbox4_tern64(w5, w7, w9, 0xE1u);
    *x0 = w8;
    *x1 = w10;
    *x2 = w7;
    *x3 = w9;
}

/* SERPENT_S1: VPT = 7, depth = 6, LUT = {F,C,2,7,9,0,5,A,1,B,E,8,6,D,3,4} */
static inline void sbox4_serpent_s1_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w2, 0xA6u);
    const uint64_t w5 = sbox4_tern64(w0, w3, w4, 0x99u);
    const uint64_t w6 = sbox4_tern64(w0, w1, w3, 0xD4u);
    const uint64_t w7 = sbox4_tern64(w0, w1, w5, 0x9Eu);
    const uint64_t w8 = sbox4_tern64(w2, w6, w7, 0x56u);
    const uint64_t w9 = sbox4_tern64(w2, w6, w8, 0x96u);
    const uint64_t w10 = sbox4_tern64(w4, w8, w9, 0x4Bu);
    *x0 = w8;
    *x1 = w5;
    *x2 = w9;
    *x3 = w10;
}

/* SERPENT_S2: VPT = 7, depth = 5, LUT = {8,6,7,9,3,C,A,F,D,1,E,4,0,B,5,2} */
static inline void sbox4_serpent_s2_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w2, w3, 0x6Au);
    const uint64_t w5 = sbox4_tern64(w1, w2, w4, 0x96u);
    const uint64_t w6 = sbox4_tern64(w0, w1, w4, 0x36u);
    const uint64_t w7 = sbox4_tern64(w0, w2, w3, 0xACu);
    const uint64_t w8 = sbox4_tern64(w4, w6, w7, 0x1Eu);
    const uint64_t w9 = sbox4_tern64(w6, w7, w8, 0x93u);
    const uint64_t w10 = sbox4_tern64(w4, w6, w9, 0xB4u);
    *x0 = w9;
    *x1 = w10;
    *x2 = w8;
    *x3 = w5;
}

/* SERPENT_S4: VPT = 7, depth = 4, LUT = {1,F,8,3,C,0,B,6,2,5,4,A,9,E,7,D} */
static inline void sbox4_serpent_s4_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0x96u);
    const uint64_t w5 = sbox4_tern64(w2, w3, w4, 0x86u);
    const uint64_t w6 = sbox4_tern64(w1, w3, w5, 0x56u);
    const uint64_t w7 = sbox4_tern64(w1, w2, w4, 0x6Cu);
    const uint64_t w8 = sbox4_tern64(w0, w3, w7, 0x59u);
    const uint64_t w9 = sbox4_tern64(w1, w4, w8, 0xC9u);
    const uint64_t w10 = sbox4_tern64(w4, w5, w7, 0x46u);
    *x0 = w9;
    *x1 = w10;
    *x2 = w6;
    *x3 = w8;
}

/* SERPENT_S5: VPT = 7, depth = 4, LUT = {F,5,2,B,4,A,9,C,0,3,E,8,D,6,7,1} */
static inline void sbox4_serpent_s5_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w3, 0x96u);
    const uint64_t w5 = sbox4_tern64(w0, w2, w4, 0xD6u);
    const uint64_t w6 = sbox4_tern64(w0, w3, w5, 0x65u);
    const uint64_t w7 = sbox4_tern64(w2, w3, w4, 0x78u);
    const uint64_t w8 = sbox4_tern64(w0, w1, w7, 0x59u);
    const uint64_t w9 = sbox4_tern64(w4, w5, w7, 0x1Bu);
    const uint64_t w10 = sbox4_tern64(w3, w4, w8, 0x36u);
    *x0 = w6;
    *x1 = w9;
    *x2 = w10;
    *x3 = w8;
}

/* SERPENT_S6: VPT = 7, depth = 4, LUT = {7,2,C,5,8,4,6,B,E,9,1,F,D,3,A,0} */
static inline void sbox4_serpent_s6_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w2, 0x96u);
    const uint64_t w5 = sbox4_tern64(w2, w3, w4, 0xD2u);
    const uint64_t w6 = sbox4_tern64(w0, w3, w4, 0x4Eu);
    const uint64_t w7 = sbox4_tern64(w1, w5, w6, 0x39u);
    const uint64_t w8 = sbox4_tern64(w4, w5, w6, 0x87u);
    const uint64_t w9 = sbox4_tern64(w6, w7, w8, 0xB4u);
    const uint64_t w10 = sbox4_tern64(w0, w3, w4, 0x65u);
    *x0 = w9;
    *x1 = w8;
    *x2 = w10;
    *x3 = w7;
}

/* SPONGENT: VPT = 7, depth = 4, LUT = {E,D,B,0,2,1,4,F,7,A,8,5,9,C,3,6} */
static inline void sbox4_spongent_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w1, w2, w3, 0xBCu);
    const uint64_t w5 = sbox4_tern64(w0, w3, w4, 0x95u);
    const uint64_t w6 = sbox4_tern64(w1, w3, w5, 0x36u);
    const uint64_t w7 = sbox4_tern64(w0, w1, w2, 0x78u);
    const uint64_t w8 = sbox4_tern64(w3, w5, w7, 0x65u);
    const uint64_t w9 = sbox4_tern64(w1, w3, w7, 0x96u);
    const uint64_t w10 = sbox4_tern64(w6, w8, w9, 0xE1u);
    *x0 = w10;
    *x1 = w5;
    *x2 = w8;
    *x3 = w9;
}

/* TWINE: VPT = 7, depth = 3, LUT = {C,0,F,A,2,B,9,5,8,3,D,7,1,E,6,4} */
static inline void sbox4_twine_vpt7_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w2, w3, 0x68u);
    const uint64_t w5 = sbox4_tern64(w1, w2, w3, 0xB6u);
    const uint64_t w6 = sbox4_tern64(w3, w4, w5, 0x9Au);
    const uint64_t w7 = sbox4_tern64(w0, w1, w4, 0xA6u);
    const uint64_t w8 = sbox4_tern64(w0, w3, w5, 0x9Eu);
    const uint64_t w9 = sbox4_tern64(w0, w2, w8, 0x57u);
    const uint64_t w10 = sbox4_tern64(w1, w4, w8, 0xE1u);
    *x0 = w9;
    *x1 = w10;
    *x2 = w6;
    *x3 = w7;
}

/* KLEIN: VPT = 8, depth = 5, LUT = {7,4,A,9,1,F,B,0,C,3,2,6,8,E,D,5} */
static inline void sbox4_klein_vpt8_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w2, 0x6Cu);
    const uint64_t w5 = sbox4_tern64(w0, w1, w2, 0x24u);
    const uint64_t w6 = sbox4_tern64(w0, w3, w5, 0x94u);
    const uint64_t w7 = sbox4_tern64(w2, w3, w6, 0x78u);
    const uint64_t w8 = sbox4_tern64(w1, w6, w7, 0x63u);
    const uint64_t w9 = sbox4_tern64(w3, w4, w6, 0xACu);
    const uint64_t w10 = sbox4_tern64(w4, w7, w8, 0x92u);
    const uint64_t w11 = sbox4_tern64(w0, w7, w8, 0x96u);
    *x0 = w9;
    *x1 = w11;
    *x2 = w10;
    *x3 = w8;
}

/* SERPENT_S3: VPT = 8, depth = 4, LUT = {0,F,B,8,C,9,6,3,D,1,2,4,A,7,5,E} */
static inline void sbox4_serpent_s3_vpt8_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w2, w3, 0x38u);
    const uint64_t w5 = sbox4_tern64(w0, w1, w3, 0xA8u);
    const uint64_t w6 = sbox4_tern64(w1, w4, w5, 0x36u);
    const uint64_t w7 = sbox4_tern64(w0, w1, w3, 0x3Au);
    const uint64_t w8 = sbox4_tern64(w2, w5, w7, 0x36u);
    const uint64_t w9 = sbox4_tern64(w0, w4, w8, 0x96u);
    const uint64_t w10 = sbox4_tern64(w6, w7, w9, 0x9Cu);
    const uint64_t w11 = sbox4_tern64(w1, w7, w8, 0x9Au);
    *x0 = w11;
    *x1 = w9;
    *x2 = w6;
    *x3 = w10;
}

/* SERPENT_S7: VPT = 8, depth = 4, LUT = {1,D,F,0,E,8,2,B,7,4,C,A,9,3,5,6} */
static inline void sbox4_serpent_s7_vpt8_u64(
    uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3
) {
    const uint64_t w0 = *x3;
    const uint64_t w1 = *x2;
    const uint64_t w2 = *x1;
    const uint64_t w3 = *x0;
    const uint64_t w4 = sbox4_tern64(w0, w1, w2, 0x46u);
    const uint64_t w5 = sbox4_tern64(w0, w3, w4, 0x9Au);
    const uint64_t w6 = sbox4_tern64(w0, w1, w2, 0x9Cu);
    const uint64_t w7 = sbox4_tern64(w0, w3, w6, 0x1Cu);
    const uint64_t w8 = sbox4_tern64(w1, w2, w7, 0x56u);
    const uint64_t w9 = sbox4_tern64(w4, w6, w7, 0xCEu);
    const uint64_t w10 = sbox4_tern64(w2, w3, w9, 0x9Au);
    const uint64_t w11 = sbox4_tern64(w5, w7, w9, 0x69u);
    *x0 = w5;
    *x1 = w10;
    *x2 = w8;
    *x3 = w11;
}

/* Specification-identical named cipher aliases (MANTIS == Midori Sb0, LED == PRESENT) */
static inline void sbox4_mantis_vpt6_u64(uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3) {
    sbox4_midori_sb0_vpt6_u64(x0, x1, x2, x3);
}
static inline void sbox4_led_vpt7_u64(uint64_t *x0, uint64_t *x1, uint64_t *x2, uint64_t *x3) {
    sbox4_present_vpt7_u64(x0, x1, x2, x3);
}

#if defined(__AVX512F__)
#include <immintrin.h>

/* PROST AVX-512 512-lane kernel: VPT = 4, depth = 3 */
static inline void sbox4_prost_vpt4_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w1, w2, w3, 0x78);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x78);
    const __m512i w6 = _mm512_ternarylogic_epi32(w3, w4, w5, 0x78);
    const __m512i w7 = _mm512_ternarylogic_epi32(w2, w5, w6, 0x78);
    *x0 = w4;
    *x1 = w5;
    *x2 = w6;
    *x3 = w7;
}

/* Piccolo AVX-512 512-lane kernel: VPT = 4, depth = 2 */
static inline void sbox4_piccolo_vpt4_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xA9);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w2, w3, 0xE1);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w2, w5, 0x36);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w4, w5, 0xE1);
    *x0 = w5;
    *x1 = w4;
    *x2 = w6;
    *x3 = w7;
}

/* SKINNY4 AVX-512 512-lane kernel: VPT = 4, depth = 2 */
static inline void sbox4_skinny4_vpt4_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w2, w3, 0xE1);
    const __m512i w5 = _mm512_ternarylogic_epi32(w1, w2, w4, 0xC9);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xA9);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w4, w6, 0xE1);
    *x0 = w4;
    *x1 = w6;
    *x2 = w5;
    *x3 = w7;
}

/* LBlock_S0 AVX-512 512-lane kernel: VPT = 5, depth = 4 */
static inline void sbox4_lblock_s0_vpt5_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xB4);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x96);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x1B);
    const __m512i w7 = _mm512_ternarylogic_epi32(w2, w4, w5, 0x39);
    const __m512i w8 = _mm512_ternarylogic_epi32(w2, w6, w7, 0x78);
    *x0 = w6;
    *x1 = w8;
    *x2 = w7;
    *x3 = w5;
}

/* GIFT AVX-512 512-lane kernel: VPT = 6, depth = 3 */
static inline void sbox4_gift_vpt6_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x56);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x6C);
    const __m512i w6 = _mm512_ternarylogic_epi32(w3, w4, w5, 0x96);
    const __m512i w7 = _mm512_ternarylogic_epi32(w4, w5, w6, 0x99);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w3, w5, 0x78);
    const __m512i w9 = _mm512_ternarylogic_epi32(w4, w6, w8, 0x78);
    *x0 = w8;
    *x1 = w9;
    *x2 = w6;
    *x3 = w7;
}

/* Luffa_v2 AVX-512 512-lane kernel: VPT = 6, depth = 4 */
static inline void sbox4_luffa_v2_vpt6_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x56);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w2, w3, 0x36);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w4, w5, 0x2D);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w5, w6, 0x4E);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w5, w6, 0x96);
    const __m512i w9 = _mm512_ternarylogic_epi32(w4, w6, w8, 0xE1);
    *x0 = w6;
    *x1 = w8;
    *x2 = w9;
    *x3 = w7;
}

/* Midori0 AVX-512 512-lane kernel: VPT = 6, depth = 2 */
static inline void sbox4_midori_sb0_vpt6_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w2, w3, 0x72);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w2, w3, 0x9A);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w4, w5, 0x1D);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w4, w5, 0x71);
    const __m512i w8 = _mm512_ternarylogic_epi32(w1, w4, w5, 0xD4);
    const __m512i w9 = _mm512_ternarylogic_epi32(w0, w2, w5, 0xE4);
    *x0 = w6;
    *x1 = w7;
    *x2 = w9;
    *x3 = w8;
}

/* NOEKEON AVX-512 512-lane kernel: VPT = 6, depth = 5 */
static inline void sbox4_noekeon_vpt6_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xDE);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w1, w4, 0x5A);
    const __m512i w6 = _mm512_ternarylogic_epi32(w2, w3, w5, 0x69);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x78);
    const __m512i w8 = _mm512_ternarylogic_epi32(w5, w6, w7, 0xB4);
    const __m512i w9 = _mm512_ternarylogic_epi32(w3, w6, w8, 0x78);
    *x0 = w7;
    *x1 = w6;
    *x2 = w8;
    *x3 = w9;
}

/* RECTANGLE AVX-512 512-lane kernel: VPT = 6, depth = 3 */
static inline void sbox4_rectangle_vpt6_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x96);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x56);
    const __m512i w6 = _mm512_ternarylogic_epi32(w2, w4, w5, 0x39);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w3, w4, 0x95);
    const __m512i w8 = _mm512_ternarylogic_epi32(w1, w2, w5, 0x96);
    const __m512i w9 = _mm512_ternarylogic_epi32(w5, w6, w8, 0x78);
    *x0 = w9;
    *x1 = w6;
    *x2 = w7;
    *x3 = w8;
}

/* GF16_NB_inv AVX-512 512-lane kernel: VPT = 7, depth = 5 */
static inline void sbox4_gf16_nb_inv_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x1C);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w2, w4, 0x6A);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w3, w5, 0xD2);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w3, w5, 0xD8);
    const __m512i w8 = _mm512_ternarylogic_epi32(w1, w6, w7, 0xD6);
    const __m512i w9 = _mm512_ternarylogic_epi32(w2, w3, w6, 0x9C);
    const __m512i w10 = _mm512_ternarylogic_epi32(w2, w7, w9, 0xD2);
    *x0 = w8;
    *x1 = w5;
    *x2 = w10;
    *x3 = w9;
}

/* GF16_poly_inv AVX-512 512-lane kernel: VPT = 7, depth = 7 */
static inline void sbox4_gf16_poly_inv_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xD2);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w2, w4, 0x1E);
    const __m512i w6 = _mm512_ternarylogic_epi32(w2, w3, w5, 0x78);
    const __m512i w7 = _mm512_ternarylogic_epi32(w3, w4, w6, 0x96);
    const __m512i w8 = _mm512_ternarylogic_epi32(w5, w6, w7, 0xC6);
    const __m512i w9 = _mm512_ternarylogic_epi32(w4, w7, w8, 0xB4);
    const __m512i w10 = _mm512_ternarylogic_epi32(w4, w5, w9, 0xC6);
    *x0 = w7;
    *x1 = w8;
    *x2 = w9;
    *x3 = w10;
}

/* Midori_Sb1 AVX-512 512-lane kernel: VPT = 7, depth = 6 */
static inline void sbox4_midori_sb1_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w2, w3, 0x8C);
    const __m512i w5 = _mm512_ternarylogic_epi32(w1, w3, w4, 0x6E);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w1, w5, 0xC6);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w2, w6, 0x8E);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w4, w6, 0x27);
    const __m512i w9 = _mm512_ternarylogic_epi32(w2, w5, w8, 0x3E);
    const __m512i w10 = _mm512_ternarylogic_epi32(w0, w3, w9, 0xA1);
    *x0 = w5;
    *x1 = w7;
    *x2 = w10;
    *x3 = w8;
}

/* PRESENT AVX-512 512-lane kernel: VPT = 7, depth = 3 */
static inline void sbox4_present_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xA6);
    const __m512i w5 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xE8);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w2, w3, 0x72);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w5, w6, 0x6A);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w5, w6, 0xA9);
    const __m512i w9 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x5A);
    const __m512i w10 = _mm512_ternarylogic_epi32(w4, w7, w8, 0x87);
    *x0 = w8;
    *x1 = w10;
    *x2 = w7;
    *x3 = w9;
}

/* PRINCE AVX-512 512-lane kernel: VPT = 7, depth = 5 */
static inline void sbox4_prince_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x16);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w2, w4, 0xAD);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w3, w4, 0xC2);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w2, w5, 0x42);
    const __m512i w8 = _mm512_ternarylogic_epi32(w2, w3, w6, 0xE6);
    const __m512i w9 = _mm512_ternarylogic_epi32(w4, w7, w8, 0x96);
    const __m512i w10 = _mm512_ternarylogic_epi32(w2, w6, w9, 0x1B);
    *x0 = w5;
    *x1 = w8;
    *x2 = w10;
    *x3 = w9;
}

/* QARMA_s0 AVX-512 512-lane kernel: VPT = 7, depth = 4 */
static inline void sbox4_qarma_s0_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0xAC);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x74);
    const __m512i w6 = _mm512_ternarylogic_epi32(w2, w4, w5, 0x74);
    const __m512i w7 = _mm512_ternarylogic_epi32(w2, w4, w5, 0xB2);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w1, w3, 0xB2);
    const __m512i w9 = _mm512_ternarylogic_epi32(w3, w5, w6, 0x1C);
    const __m512i w10 = _mm512_ternarylogic_epi32(w2, w6, w9, 0x8E);
    *x0 = w7;
    *x1 = w8;
    *x2 = w10;
    *x3 = w6;
}

/* QARMA_s1 AVX-512 512-lane kernel: VPT = 7, depth = 4 */
static inline void sbox4_qarma_s1_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x9A);
    const __m512i w5 = _mm512_ternarylogic_epi32(w1, w2, w4, 0x4E);
    const __m512i w6 = _mm512_ternarylogic_epi32(w2, w3, w4, 0xDE);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w2, w6, 0x5D);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w1, w6, 0x86);
    const __m512i w9 = _mm512_ternarylogic_epi32(w1, w2, w8, 0x2B);
    const __m512i w10 = _mm512_ternarylogic_epi32(w0, w3, w8, 0xB2);
    *x0 = w9;
    *x1 = w10;
    *x2 = w7;
    *x3 = w5;
}

/* QARMA_s2 AVX-512 512-lane kernel: VPT = 7, depth = 6 */
static inline void sbox4_qarma_s2_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x98);
    const __m512i w5 = _mm512_ternarylogic_epi32(w1, w2, w4, 0x26);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w4, w5, 0x9A);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w3, w6, 0xF8);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w5, w7, 0x61);
    const __m512i w9 = _mm512_ternarylogic_epi32(w3, w4, w8, 0x93);
    const __m512i w10 = _mm512_ternarylogic_epi32(w0, w2, w7, 0x29);
    *x0 = w9;
    *x1 = w6;
    *x2 = w8;
    *x3 = w10;
}

/* SERPENT0 AVX-512 512-lane kernel: VPT = 7, depth = 6 */
static inline void sbox4_serpent_s0_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0xD4);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x36);
    const __m512i w6 = _mm512_ternarylogic_epi32(w2, w4, w5, 0xE2);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w3, w6, 0x69);
    const __m512i w8 = _mm512_ternarylogic_epi32(w2, w5, w7, 0x3C);
    const __m512i w9 = _mm512_ternarylogic_epi32(w4, w7, w8, 0x96);
    const __m512i w10 = _mm512_ternarylogic_epi32(w5, w7, w9, 0xE1);
    *x0 = w8;
    *x1 = w10;
    *x2 = w7;
    *x3 = w9;
}

/* SERPENT_S1 AVX-512 512-lane kernel: VPT = 7, depth = 6 */
static inline void sbox4_serpent_s1_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w2, 0xA6);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x99);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w1, w3, 0xD4);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w1, w5, 0x9E);
    const __m512i w8 = _mm512_ternarylogic_epi32(w2, w6, w7, 0x56);
    const __m512i w9 = _mm512_ternarylogic_epi32(w2, w6, w8, 0x96);
    const __m512i w10 = _mm512_ternarylogic_epi32(w4, w8, w9, 0x4B);
    *x0 = w8;
    *x1 = w5;
    *x2 = w9;
    *x3 = w10;
}

/* SERPENT_S2 AVX-512 512-lane kernel: VPT = 7, depth = 5 */
static inline void sbox4_serpent_s2_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w2, w3, 0x6A);
    const __m512i w5 = _mm512_ternarylogic_epi32(w1, w2, w4, 0x96);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w1, w4, 0x36);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w2, w3, 0xAC);
    const __m512i w8 = _mm512_ternarylogic_epi32(w4, w6, w7, 0x1E);
    const __m512i w9 = _mm512_ternarylogic_epi32(w6, w7, w8, 0x93);
    const __m512i w10 = _mm512_ternarylogic_epi32(w4, w6, w9, 0xB4);
    *x0 = w9;
    *x1 = w10;
    *x2 = w8;
    *x3 = w5;
}

/* SERPENT_S4 AVX-512 512-lane kernel: VPT = 7, depth = 4 */
static inline void sbox4_serpent_s4_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x96);
    const __m512i w5 = _mm512_ternarylogic_epi32(w2, w3, w4, 0x86);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w3, w5, 0x56);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w2, w4, 0x6C);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w3, w7, 0x59);
    const __m512i w9 = _mm512_ternarylogic_epi32(w1, w4, w8, 0xC9);
    const __m512i w10 = _mm512_ternarylogic_epi32(w4, w5, w7, 0x46);
    *x0 = w9;
    *x1 = w10;
    *x2 = w6;
    *x3 = w8;
}

/* SERPENT_S5 AVX-512 512-lane kernel: VPT = 7, depth = 4 */
static inline void sbox4_serpent_s5_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x96);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w2, w4, 0xD6);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w3, w5, 0x65);
    const __m512i w7 = _mm512_ternarylogic_epi32(w2, w3, w4, 0x78);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w1, w7, 0x59);
    const __m512i w9 = _mm512_ternarylogic_epi32(w4, w5, w7, 0x1B);
    const __m512i w10 = _mm512_ternarylogic_epi32(w3, w4, w8, 0x36);
    *x0 = w6;
    *x1 = w9;
    *x2 = w10;
    *x3 = w8;
}

/* SERPENT_S6 AVX-512 512-lane kernel: VPT = 7, depth = 4 */
static inline void sbox4_serpent_s6_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x96);
    const __m512i w5 = _mm512_ternarylogic_epi32(w2, w3, w4, 0xD2);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x4E);
    const __m512i w7 = _mm512_ternarylogic_epi32(w1, w5, w6, 0x39);
    const __m512i w8 = _mm512_ternarylogic_epi32(w4, w5, w6, 0x87);
    const __m512i w9 = _mm512_ternarylogic_epi32(w6, w7, w8, 0xB4);
    const __m512i w10 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x65);
    *x0 = w9;
    *x1 = w8;
    *x2 = w10;
    *x3 = w7;
}

/* SPONGENT AVX-512 512-lane kernel: VPT = 7, depth = 4 */
static inline void sbox4_spongent_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xBC);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x95);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w3, w5, 0x36);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x78);
    const __m512i w8 = _mm512_ternarylogic_epi32(w3, w5, w7, 0x65);
    const __m512i w9 = _mm512_ternarylogic_epi32(w1, w3, w7, 0x96);
    const __m512i w10 = _mm512_ternarylogic_epi32(w6, w8, w9, 0xE1);
    *x0 = w10;
    *x1 = w5;
    *x2 = w8;
    *x3 = w9;
}

/* TWINE AVX-512 512-lane kernel: VPT = 7, depth = 3 */
static inline void sbox4_twine_vpt7_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w2, w3, 0x68);
    const __m512i w5 = _mm512_ternarylogic_epi32(w1, w2, w3, 0xB6);
    const __m512i w6 = _mm512_ternarylogic_epi32(w3, w4, w5, 0x9A);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w1, w4, 0xA6);
    const __m512i w8 = _mm512_ternarylogic_epi32(w0, w3, w5, 0x9E);
    const __m512i w9 = _mm512_ternarylogic_epi32(w0, w2, w8, 0x57);
    const __m512i w10 = _mm512_ternarylogic_epi32(w1, w4, w8, 0xE1);
    *x0 = w9;
    *x1 = w10;
    *x2 = w6;
    *x3 = w7;
}

/* KLEIN AVX-512 512-lane kernel: VPT = 8, depth = 5 */
static inline void sbox4_klein_vpt8_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x6C);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x24);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w3, w5, 0x94);
    const __m512i w7 = _mm512_ternarylogic_epi32(w2, w3, w6, 0x78);
    const __m512i w8 = _mm512_ternarylogic_epi32(w1, w6, w7, 0x63);
    const __m512i w9 = _mm512_ternarylogic_epi32(w3, w4, w6, 0xAC);
    const __m512i w10 = _mm512_ternarylogic_epi32(w4, w7, w8, 0x92);
    const __m512i w11 = _mm512_ternarylogic_epi32(w0, w7, w8, 0x96);
    *x0 = w9;
    *x1 = w11;
    *x2 = w10;
    *x3 = w8;
}

/* SERPENT_S3 AVX-512 512-lane kernel: VPT = 8, depth = 4 */
static inline void sbox4_serpent_s3_vpt8_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w2, w3, 0x38);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w1, w3, 0xA8);
    const __m512i w6 = _mm512_ternarylogic_epi32(w1, w4, w5, 0x36);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w1, w3, 0x3A);
    const __m512i w8 = _mm512_ternarylogic_epi32(w2, w5, w7, 0x36);
    const __m512i w9 = _mm512_ternarylogic_epi32(w0, w4, w8, 0x96);
    const __m512i w10 = _mm512_ternarylogic_epi32(w6, w7, w9, 0x9C);
    const __m512i w11 = _mm512_ternarylogic_epi32(w1, w7, w8, 0x9A);
    *x0 = w11;
    *x1 = w9;
    *x2 = w6;
    *x3 = w10;
}

/* SERPENT_S7 AVX-512 512-lane kernel: VPT = 8, depth = 4 */
static inline void sbox4_serpent_s7_vpt8_avx512(
    __m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3
) {
    const __m512i w0 = *x3;
    const __m512i w1 = *x2;
    const __m512i w2 = *x1;
    const __m512i w3 = *x0;
    const __m512i w4 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x46);
    const __m512i w5 = _mm512_ternarylogic_epi32(w0, w3, w4, 0x9A);
    const __m512i w6 = _mm512_ternarylogic_epi32(w0, w1, w2, 0x9C);
    const __m512i w7 = _mm512_ternarylogic_epi32(w0, w3, w6, 0x1C);
    const __m512i w8 = _mm512_ternarylogic_epi32(w1, w2, w7, 0x56);
    const __m512i w9 = _mm512_ternarylogic_epi32(w4, w6, w7, 0xCE);
    const __m512i w10 = _mm512_ternarylogic_epi32(w2, w3, w9, 0x9A);
    const __m512i w11 = _mm512_ternarylogic_epi32(w5, w7, w9, 0x69);
    *x0 = w5;
    *x1 = w10;
    *x2 = w8;
    *x3 = w11;
}

/* AVX-512 named cipher aliases (MANTIS == Midori Sb0, LED == PRESENT) */
static inline void sbox4_mantis_vpt6_avx512(__m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3) {
    sbox4_midori_sb0_vpt6_avx512(x0, x1, x2, x3);
}
static inline void sbox4_led_vpt7_avx512(__m512i *x0, __m512i *x1, __m512i *x2, __m512i *x3) {
    sbox4_present_vpt7_avx512(x0, x1, x2, x3);
}
#endif /* defined(__AVX512F__) */

#endif /* SBOX4_ATLAS28_VPTERNLOGD_H */
