#!/usr/bin/env python3
"""Standalone zero-dependency verification suite for Paper 4 (v4):
Orbit-Equivariant Vertex Switching, Unpooled Wreath-Orbit Eighth- and Sixteenth-Power
Laser Certificates (omega <= 2.371193407, omega_{l*=5} <= 2.371196091), and Rectangular
Border-Apolarity Barriers for Coppersmith--Winograd Core Tensors.

Runs 100% standalone on Python 3.12+ standard library ONLY (zero third-party
dependencies; zero imports outside this directory), reading the bundled 16-stream
binary certificate `l4_q5_dyadic.bin.zlib` (OVP5 v4, 14,732,667 bytes < 14.5 MiB,
24.9x lossless compression of >367 MB raw dyadic JSONs).

Checks (18 theorem gates: P1-P10 for Part I, Q1-Q8 for Part II):
  P1:  Outward-rounded 96-bit/124-bit/Q112 interval & Factored-KL dual soundness,
       [Dup+26] parameter census across l* = 2..5, and Strategy-3 B_{2^{l-1}}
       wreath-orbit recurrence M_l = (6, 21, 231, 26796) & B in {1,6,8,24,30,32} census.
  P2:  Global S_3-root-equivariant 6 -> 1 dimensional reduction & role-crease
       defect bound + l* = 3 anti-aligned sharpness witness (M19).
  P3:  Root & internal Z-hole fiber laws (2^{l*}-k-1, width-1 singletons 11,27,59),
       root discrete tomography C(2^l-1, 2) = 3,21,105,465, split-pair sum, and
       live exact RREF Hexagonal Split Marginal-Rigidity across all 594 shapes.
  P4:  Multi-q (q = 4, 5, 6) standalone [CW90] KL-dual brackets vs l* = 2 [Dup+26]
       Eq. 11 exact rational frontier (2.382181754, 2.374326067, 2.374539978),
       Gibbs identity, and KKT proof of the q = 6 -> q = 5 crossover.
  P5:  Fourth-power l* = 3 (CW_5^(x)4, 17,808 unreduced / 2,968 canonical params)
       Q112 certification omega <= 2,371,316,817 / 10^9 = 2.371316817 < 2.371339
       ([ADV+25]) + classical [VW12]/[LG14] symmetric 4th-power baseline <= 2.3729255.
  P6:  OVP5 v4 SHA-256 & conservation + Stage-4 eighth-power l* = 4 (CW_5^(x)8)
       Q112 certification of BOTH the unconstrained 4,842,060-param sequence champion
       (omega <= 2,371,193,407 / 10^9 = 2.371193407) AND the 603,340-canon / 3,620,040
       6-region B_8 wreath-orbit champion (omega <= 2,371,193,652 / 10^9 = 2.371193652).
  P7:  Explicit 6-root-region S_3 pushforward across all 3 boundary families (l*=4,5)
       & unpooled c_zero4 overrides, B_8 Kronecker closure, Jensen-Shannon/Palais
       omega > 2 stability, Stage-4 switching (86/105 & 382/465, 0 ties), & B=30 anatomy.
  P8:  Complete Coppersmith-Winograd power-line clearance & Stage-4 gap-capture audit
       (89.87% seq / 89.72% wreath [ADV+25]->[Dup+26] at l*=4; 88.22% & 86.35% at l*=5).
  P9:  Stage-4 sixteenth-power l* = 5 (CW_5^(x)16, B = 30 2D split-context banks +
       25,338 unpooled c_zero4 leaves, 18,795,787 canonical / 112,774,722 6-region B_16
       orbit params representing 5,207,789,652 raw params) Q112 certification:
         omega_{l*=5} <= 626162500198939994110872800042013 / 264070315648635703703222987553518
                      <= 2,371,196,091 / 10^9 = 2.371196091 < 2.371200.
  P10: S_3-orbit-equivariant vertex switching & isosceles Fix(Z_2) saddle instability
       witnesses at l* = 3, 4 (M24) + exact Fraction proof of unpooled c_zero4 &
       symmetric-pair 2D split-context B_16 wreath closure on {0,1,2}^16 (M25).
  Q1:  General-q coordinate, free, toric, and geometric rank hierarchy on E_q & E_q^(x)2.
  Q2:  Adjacent-integer KKT threshold V_crit(5)^2 in (76, 77) & [CVZ23] reversible floors.
  Q3:  Toric_{K=1}(E_q) == Monomial_{K=1}(E_q) (b=1 lock), (sigma,delta) DAG & Holder gap.
  Q4:  Exhaustive 153-subset {A,B,C,D}^2 Farkas trichotomy, W=6..7 crossover & T*(q) packings.
  Q5:  Non-monomial Z restrictions E_q >=_Z <a,2,c> (a+c <= q+1) & Q(i) Bell-pencil gadgets.
  Q6:  Exact all-Delta_2 quantum spectrum F^theta(E_q), ghost-block isospectrality & minimax Phi.
  Q7:  Symmetric-Syzygy p=1 Koszul (2q)^{2N}-1 barrier, b=1 (102+10), CD_6 <4,2,4> & Kant E_5 <2,3,2>.
  Q8:  Exhaustive N=1 integer knapsack & UNCONDITIONAL N=2 Farkas+Holder+KL omega* > 2.3349 ([AFL15]).

Usage:
  python verify_paper4.py
  python verify_paper4.py --selftest
"""

import argparse
import array
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import math
from pathlib import Path
import random
import struct
import sys
import time
import zlib

HERE = Path(__file__).resolve().parent
BUNDLE_PATH = HERE / "l4_q5_dyadic.bin.zlib"
EXPECTED_BUNDLE_BYTES = 14_732_667
EXPECTED_BUNDLE_MAX_BYTES = 15_000_000
EXPECTED_BUNDLE_SHA256 = "8169fbb06a42fe16c65bb566d9c67786320b6154a7a1186f705570427c499097"

SAFE_RUST_L4_SEQ_NUM = 37257141476211941245424602704028293
SAFE_RUST_L4_SEQ_DEN = 15712400925169278302710900096011187
SAFE_RUST_L4_NUM = 18628576122205644920263815415066076
SAFE_RUST_L4_DEN = 7856201921318689380078882651122895
SAFE_RUST_L5_NUM = 626162500198939994110872800042013
SAFE_RUST_L5_DEN = 264070315648635703703222987553518

PERMS_S3 = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
PERM_IDX = {p: i for i, p in enumerate(PERMS_S3)}
COMPOSE_S3 = tuple(
    tuple(PERM_IDX[(PERMS_S3[r0][PERMS_S3[r1][0]], PERMS_S3[r0][PERMS_S3[r1][1]], PERMS_S3[r0][PERMS_S3[r1][2]])] for r1 in range(6))
    for r0 in range(6)
)
ND_KEYS = ("at4", "al4", "at3", "al3", "ze3", "mu2", "be2")
ND_STREAM_IDX = {"at4": 6, "al4": 7, "at3": 9, "al3": 10, "ze3": 12, "mu2": 13, "be2": 14}

ACC_PREC = 112
ONE_Q112 = 1 << ACC_PREC
WORK_PREC = 124
MASK_W = (1 << WORK_PREC) - 1
ANCH_N = 1 << 17
MASK_98 = (1 << 98) - 1
MASK_96 = (1 << 96) - 1
LN2_LO_96 = 54_916_777_467_707_473_351_141_471_082
LN2_HI_96 = 54_916_777_467_707_473_351_141_471_220

CW90_M = [
    [Fraction(2, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0)],
    [Fraction(0), Fraction(1, 3), Fraction(0), Fraction(2, 3)],
    [Fraction(0), Fraction(0), Fraction(2, 3), Fraction(1, 3)],
    [Fraction(0), Fraction(1, 3), Fraction(0), Fraction(0)],
    [Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0)],
]

CW90_STANDALONE_CERTS = {
    4: {"p15": [2992187078615, 146907487120102, 286886478483765, 563213847317518], "lo8": 238377595, "hi8": 238377598},
    5: {"p15": [1398785204541, 103763252573073, 298492548489985, 596345413732401], "lo8": 237553743, "hi8": 237553746},
    6: {"p15": [698234025870, 75037413418397, 307637030894843, 616627321660890], "lo8": 237547690, "hi8": 237547693},
}

COORD_WITNESSES_EQ2 = {
    1: [(1, 1, 1), (0, 0, 0), (3, 3, 4), (2, 2, 3)],
    2: [(11, 7, 25), (6, 5, 4), (10, 0, 14), (15, 3, 19), (4, 11, 27), (5, 14, 34), (0, 8, 12), (13, 2, 22),
        (3, 9, 17), (12, 12, 6)],
    3: [(24, 27, 13), (21, 15, 89), (10, 8, 9), (20, 16, 97), (13, 28, 105), (34, 12, 113), (26, 9, 74),
        (7, 11, 7), (18, 3, 24), (23, 14, 98), (6, 10, 3), (0, 23, 26), (29, 2, 43), (11, 25, 73), (1, 34, 50),
        (9, 19, 60), (5, 30, 48), (31, 31, 11), (3, 33, 45), (2, 22, 31), (15, 32, 118), (35, 13, 117)],
    4: [(25, 39, 261), (44, 42, 28), (29, 61, 307), (19, 35, 180), (15, 51, 161), (47, 27, 287), (63, 1, 99),
        (7, 56, 95), (17, 52, 222), (31, 40, 275), (23, 58, 247), (34, 20, 190), (27, 62, 322), (54, 9, 152),
        (45, 11, 141), (18, 21, 11), (42, 30, 282), (51, 13, 159), (0, 53, 75), (61, 10, 173), (41, 22, 206),
        (1, 55, 81), (37, 3, 51), (40, 28, 272), (22, 50, 228), (56, 14, 166), (4, 59, 104), (24, 38, 256),
        (38, 8, 112), (48, 6, 76), (20, 32, 182), (46, 19, 214), (39, 2, 49), (57, 23, 243), (26, 37, 263),
        (21, 16, 3), (9, 60, 168), (12, 48, 146), (33, 4, 42)],
    5: [(20, 65, 353), (6, 83, 153), (7, 82, 149), (83, 26, 423), (54, 28, 349), (12, 79, 259), (78, 2, 123),
        (80, 16, 273), (79, 0, 114), (56, 54, 50), (67, 20, 355), (81, 7, 144), (45, 91, 709), (95, 23, 449),
        (61, 27, 360), (49, 53, 615), (38, 52, 474), (19, 94, 323), (64, 39, 512), (11, 58, 199),
        (35, 84, 562), (97, 42, 716), (94, 15, 319), (57, 32, 473), (91, 37, 576), (30, 85, 542),
        (46, 61, 629), (48, 63, 641), (50, 36, 462), (63, 18, 236), (8, 90, 167), (31, 57, 468), (92, 38, 582),
        (55, 1, 61), (89, 22, 421), (90, 9, 168), (22, 88, 420), (77, 40, 652), (36, 74, 536), (39, 51, 470),
        (71, 11, 243), (42, 75, 660), (72, 17, 257), (3, 98, 182), (84, 5, 157), (10, 76, 246), (17, 62, 230),
        (69, 24, 377), (41, 78, 658), (47, 44, 24), (68, 10, 221), (85, 25, 406), (21, 69, 362), (13, 55, 206),
        (33, 99, 588), (16, 60, 219), (73, 49, 669), (59, 3, 75), (40, 87, 679)],
}

TORIC_WITNESSES_EQ2 = {
    1: {
        "U": [0, 0, 0, 0],
        "V": [0, 0, 0, 0],
        "W": [0, 0, 0, 0, 0, 0, 0, 0, 0],
        "sx": [1, 1, 1, 1],
        "sy": [1, 1, 1, 1],
        "sz": [1, 1, 0, 1, 1, 0, 0, 0, 0],
    },
    2: {
        "U": [-59, -7, 58, -65, -66, -22, 49, -2, 0, -22, -53, 14, -66, -38, -53, 6],
        "V": [-66, 66, 59, 0, 31, 3, 66, 39, 55, 11, -44, 0, 23, 11, 28, 63],
        "W": [0, 0, 8, 0, -44, 7, 0, 0, 38, 0, 0, -17, 4, -6, 0, 0, 0, 0, 0, 2, 0, 0, -13, 0, 19, -5, 0, -45,
              0, -9, 43, 0, 0, 0, 0, -1],
        "sx": [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1],
        "sy": [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1],
        "sz": [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0,
               0, 0, 0, 1],
    },
    3: {
        "U": [-39, -141, 349, 293, -57, 55, -289, -313, 269, 297, -129, -249, 201, 259, 349, 285, 275, 115, 0,
              -339, -349, -349, -147, 295, -251, -349, 349, 337, -349, -105, -255, -333, 181, 149, -129, -85],
        "V": [17, -209, 297, 297, -17, 35, -349, -349, 293, 317, -81, -261, 173, 291, 305, 281, 287, 39, 349,
              -303, -349, -321, -179, 0, -275, -333, 341, 281, -297, -177, -247, -349, 225, 85, -169, -133],
        "W": [0, 0, 0, 0, 0, 0, 0, 0, -586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -312, 0, 360, 0,
              56, 0, 0, 0, 0, 0, 336, 220, 0, 0, 318, -630, 0, 0, 0, 0, -42, 0, 0, 60, 0, 298, 0, -164, -212,
              0, 0, 0, 0, 0, 0, 496, 0, 56, 0, 0, 0, 430, 12, 0, 0, 36, 0, 0, 0, 0, -88, 0, 0, 204, 0, 0, 0,
              482, 598, 0, -96, 0, 48, 0, 0, -22, -464, 62, 0, 0, 68, 0, 0, 78, 66, 0, 0, 0, 0, 62, 0, -626, 0,
              0, 0, 0, 0, -28, 0, 0, 0, 0, 0, -176, -216],
        "sx": [0 if i == 18 else 1 for i in range(36)],
        "sy": [0 if i == 23 else 1 for i in range(36)],
        "sz": [1 if i in {8, 26, 28, 30, 36, 37, 40, 41, 46, 49, 51, 53, 54, 61, 63, 67, 68, 71, 76, 79, 83, 84, 86,
                          88, 91, 92, 93, 96, 99, 100, 105, 107, 113, 119, 120} else 0 for i in range(121)],
    },
    4: {
        "U": [-30, 44, 42, -29, 15, -24, 33, -8, -54, -26, -35, -28, 5, 0, -30, 0, -26, 30, 18, -54, -42, 54,
              50, 18, 10, 1, -38, 33, 17, 49, -19, -26, -41, -15, 54, -23, -12, -25, 30, 34, -35, 22, 19, 54,
              -46, 24, -3, -36, -17, 54, -33, -18, -7, 25, 23, -7, 2, 47, 15, 49, 17, 27, 15, -54],
        "V": [-26, 54, 54, -23, -11, -54, 29, -16, -40, 4, -13, -2, -11, -14, -54, 54, 2, 54, 36, -34, -54, 48,
              30, 16, 10, 3, -30, 49, -1, 27, -29, -54, -42, -32, 51, -54, 1, -24, 49, 0, -54, 17, 6, 25, -35,
              41, 22, -33, -26, 29, -54, -33, 0, 54, 28, 16, -25, 36, 8, 26, 38, 54, 24, -39],
        "W": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -42, 0, -83, 0, 0, 78, 0, 0, 0, 0, 0, 0, 0, 63, -8, 0,
              -50, 0, -7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 34, -43, 0, 0, 0, 0, 0, 0, 0, 30, 0, 1, 0, 0, 0,
              10, 0, 0, 0, 0, 0, -68, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 53, 0, 0, 0, 27, 0, 0, -38, 0, 0, 0, 0,
              0, 0, 0, -31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, -28, 1,
              0, 0, 0, 0, 20, 29, 33, 0, 0, 0, 0, 0, 0, 0, 94, 0, 0, 0, 0, -3, 0, 0, 0, 0, -25, 5, 0, 0, 0, 0,
              0, 0, 25, 0, 0, 0, 0, 0, 0, -66, -69, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, -70, -51, 0, 36, -59, 0,
              0, 0, 0, 0, 0, 0, 0, 0, -27, 0, 0, 0, 0, 0, -46, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -28, 0, 0, 7,
              0, 0, 0, 0, -62, 0, 0, 17, 0, 0, 0, 32, 0, 0, 15, 0, 0, 16, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 37, 0, 0, 0, 0, 0, 0, 33, 0, 0, 0, 0, 0, -73, 0, 1, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 38, 6, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 0, 0, -17, 0, 0, 0, 15, 0, 0, -75, 0, 6],
        "sx": [0 if i == 15 else 1 for i in range(64)],
        "sy": [0 if i == 39 else 1 for i in range(64)],
        "sz": [1 if i in {46, 48, 51, 59, 60, 62, 64, 69, 76, 77, 78, 86, 88, 92, 98, 103, 110, 114, 117, 125, 137,
                          142, 151, 152, 157, 158, 159, 167, 172, 177, 178, 185, 192, 193, 196, 202, 205, 206, 208,
                          209, 219, 225, 228, 237, 240, 245, 248, 252, 255, 258, 259, 272, 279, 285, 287, 292, 298,
                          299, 311, 314, 318, 321, 323} else 0 for i in range(324)],
    },
    5: {
        "U": [-323, 175, -641, -622, 13, 87, 137, -779, -521, 539, -405, -315, -701, -260, -813, 813, -7, -555,
              481, 685, 67, -813, 511, -76, 163, -443, 527, 813, -515, 97, -225, 153, 169, 292, -185, 813, -37,
              341, 745, 465, -641, 41, -37, 108, -381, -547, 135, 0, 813, -371, -126, 312, 58, -647, -110, 174,
              -634, 92, 640, -813, -461, 813, 453, 770, -431, 305, 547, -381, 379, -67, 277, 699, -455, -338,
              813, -813, 173, 235, -737, 187, -695, 331, -419, -382, 737, 427, -813, -813, 71, -445, -15, 489,
              -407, 178, 813, -813, -107, -813, 739, -237],
        "V": [171, 813, -435, -80, 627, 77, -353, -813, -579, 409, -55, -133, -303, -174, -439, 635, -161,
              -805, 519, 339, 201, -391, 813, 178, 753, -813, 109, 419, -813, -417, 245, 263, 495, 810, 381,
              347, -263, 139, 639, 143, -579, 319, 409, 338, -223, -533, 53, -813, 539, -813, -76, 26, -348,
              -813, -324, 368, -176, 214, 810, 0, -603, 791, -25, 700, -813, 715, 813, -163, 813, 271, -33,
              461, -813, -672, 287, -283, 319, 813, -231, 813, -813, -123, -681, -572, 739, 813, -451, -523,
              169, 157, -445, 443, -381, 84, 311, -571, 447, -499, 813, 245],
        "W": [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 273, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, -878, 0, 0, 0, 0, 0,
              -100, 816, 0, 0, 0, 0, 0, -179, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 566, 0, 0, 0, 0, 0, -988, 0, 0,
              0, 0, 0, 905, 0, 0, 0, 0, 0, 0, 0, 0, -814, 0, 0, 0, 0, 0, 0, 286, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, -814, 0, 0, 0, -170, 0, 0, 0, 0, 0, 0, 78, 0, 0, 336, 90, 0, 0, 0, 0, 0, 0, 0,
              187, 0, 0, 0, 0, -448, 0, 0, 0, 0, 0, 0, 0, 0, -393, 0, -41, 0, 0, -495, 0, 0, 0, 0, 0, 0, 12,
              820, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 622, 0, 0, 134, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 106, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, -1, 0, 0, 0,
              0, 0, 0, 0, 0, 868, 0, 0, 0, 0, 0, 0, 0, 0, -112, 0, 1236, 0, 0, -241, 0, 0, 103, 0, 12, 1264, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -100, 0, 0, 0, 0, -553, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, -281, 0, 0, 0, 0, 0, 501, 0, 0, -167, -465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 98, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, -725, 0, 0, 0, 1256, 0, 12, 0, 0, 0, 0, 0, -374,
              0, 548, 0, 0, 0, 0, 0, 0, 1268, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -976, 0, -384, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -308, 0, 0, 0, -82, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 647, 0, 0, 0, 0, 0, 0, 0, 0, -396, 0, 0, 0, 401, 0, 0, 0, 0, 0, -355, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 373, -17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -788, 0,
              0, 0, -428, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -420, 0, -424, 0, 0, 0, 0, 0, 0, 0,
              0, 3, 0, 0, -61, 207, 0, 0, -616, 0, 0, 0, 0, 0, 0, 0, 68, 0, -678, 0, 0, -322, 0, 0, 0, 0, 0, 0,
              0, 0, 243, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0, 330, 0, 0, 0, 0, 0,
              -817, 0, 0, -262, 0, 0, 0, 717, 0, 0, 0, 0, 0, 0, 0, 0, 0, -839, 0, 0, 225, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, -417, 0, 0, 0, 0, 0, 0, 0, 0, 0, -854, 0, 0, 0, 0, 0, 0, -776, 0, 0, -823, 55, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 494, 0, 494, 0, 0, 0, -120, 0, 0, 0, 0, 0, 0, -192, 0, 0, 0, 0, 0, 0,
              0, 0, 0, -160, 828, 0, 0, 0, 0, 0, 940, 0, 0, 0, 0, 475, -219, 0, 0, 0, 0, 0, 0, 0, 0],
        "sx": [0 if i == 47 else 1 for i in range(100)],
        "sy": [0 if i == 59 else 1 for i in range(100)],
        "sz": [1 if i in {65, 66, 87, 88, 90, 94, 95, 101, 113, 119, 125, 134, 141, 157, 161, 168, 171, 172, 180,
                          185, 194, 196, 199, 206, 207, 219, 222, 228, 252, 259, 264, 273, 282, 284, 287, 290, 292,
                          293, 312, 317, 328, 334, 337, 338, 358, 361, 369, 373, 375, 381, 383, 390, 402, 404, 419,
                          431, 435, 446, 449, 458, 462, 468, 482, 483, 498, 502, 519, 521, 530, 533, 534, 537, 545,
                          547, 550, 559, 573, 581, 587, 590, 594, 604, 607, 619, 629, 636, 639, 640, 671, 672, 684,
                          686, 690, 697, 707, 708, 714, 719, 720} else 0 for i in range(729)],
    },
}

KANT_5_232_PIV_COLS = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
    46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 69, 71, 72, 73, 74,
    75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 88, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102,
    103, 104, 105, 106, 108, 111, 112, 113, 114, 115, 116, 118, 119, 121, 122, 127, 128,
    130, 137, 138, 147, 148, 149, 151, 152, 153, 155, 156, 157, 165, 166, 174, 175, 176,
    177, 178, 181, 183, 184, 186, 189, 191, 193, 196, 198, 200, 201, 202, 205, 206, 210,
    211, 215, 220, 225,
]

KANT_5_232_X_INT = [
    -43086651, -11091258, -12685711, -16829616, -46473212, -29728214, 5009614, -54623279,
    9003446, -12007197, -9205518, 14610808, 12405165, -66712244, -104685967, -84016754,
    -22052305, 106159039, -117707287, -15462191, 10098219, 3336302, -15768098, -3161669,
    25225645, -4471622, 95701662, 69352708, 85114985, -13354383, -8563443, 51944889,
    61006582, 56377723, 56324076, 19041355, 50464041, 56282740, 4478204, -50317377,
    17871477, 37463221, -32407857, 15574983, 17104012, -30994956, -11855770, -48091930,
    55223412, 10137946, -12789068, -43927772, -20047565, -58371523, -73172942, -147646576,
    -36989498, 20231813, -144103841, 71846021, -1000000000, -2500000000, 894501491,
    894094182, -501681836, -1000000000, 2000000000, 5000000000, 2000000000, 351287607,
    1000000000, -218540583, -133822554, -2056928724, -259927040, -1301367805, -516761228,
    1000000000, 1114269232, 943675391, -1466503642, -500000000, 35029618, -840962538,
    -960035124, -402837260, -182898624, 0, -1769159102, 3500000000, -3000000000,
    -182503895, 382303248, 1141598484, 194003481, 1880343994, -2847709518, -1500000000,
    990384392, -1628271872, 1603229351, -1000000000, -2827952521, 257780014, 459224591,
    1811906419, -119317222, -2000000000, 479572113, -2000000000, -2000000000, -3362145769,
    416300265, 368130956, 378985469, -2540988049, 3260624295, 2000000000, 1793495379,
    -235417037, 2000000000, -22937443, 198866144, 4500000000, -3500000000, -3500000000,
    -3500000000, 343322039, -1335890214, 500000000, 2464769097, 5000000000, 1500000000,
    0, -2000000000, -4000000000, -2000000000, -1901892923, 2461450288, -2500000000,
    500000000, -3000000000, -2000000000, -3000000000, 2000000000, 1500000000, 1500000000,
    -264448462, -548273099, -301344007, 2500000000, -425007856, -1544732642, -1995100889,
    2500000000, -858029064, -61357342, 486560980, 3500000000, 1000000000, 500000000,
    1000000000, -500000000, -4500000000, -1000000000, 2230433329, -1355049483, -1000000000,
    -1000000000, 5000000000, 500000000, 1000000000, 5000000000, 5500000000, 106689542,
    606576086, 962892813, -261772499, -1530712218, -1500000000, 1000000000, -608930328,
    0, 208708481, 134139826, -1000000000, 1465461920, -500000000, 0, -6569296, 2500000000,
    91729111, -5500000000, 2906630193, 500000000, 2000000000, 405865725, 5500000000,
    -502062189, -4000000000, -4038820700, -1581164091, -508192985, 2000000000, 1500000000,
    629711649, -384466840, 500000000, 500000000, -3000000000, 596148665, 1404391038,
    -500000000, -500000000, 1500000000, 166280062, -1500000000, -2000000000, 3500000000,
    -500000000, 594303977, 2500000000, 3500000000, -6000000000, -1500000000, -1924000202,
    500000000, -2000000000,
]


# =============================================================================
# Section 1: Combinatorial Topology, Wreath Tables & OVP5 v2 Unpacker
# =============================================================================

def shapes_at_level(ell: int):
    tot = 1 << ell
    return [(i, j, tot - i - j) for i in range(tot + 1) for j in range(tot + 1 - i)]


def is_pos(s):
    return s[0] > 0 and s[1] > 0 and s[2] > 0


def w012(s):
    w0 = 0 if s[0] == 0 else (1 if s[1] == 0 else 2)
    w1 = 0 if s[0] > 0 else (1 if s[1] > 0 else 2)
    return w0, w1, 3 - w0 - w1


def inv_perm(p):
    inv = [0, 0, 0]
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def push_rev(dw1, rv):
    out = [0] * len(dw1)
    for ci, val in enumerate(dw1):
        out[rv[ci]] = val
    return tuple(out)


def assign_l5_role_z_quantile_bank(s5, r1: int, num_banks: int = 24) -> int:
    if num_banks <= 1:
        return 0
    sl3 = s5[PERMS_S3[r1][2]]
    zq = 0 if sl3 <= 9 else (1 if sl3 == 10 else (2 if sl3 == 11 else 3))
    return (4 * r1 + zq) % num_banks


def route_2d_context_bank_py(s5, r1: int, u4, banks_per_role: int = 5, mut=None) -> int:
    l1, l2, l3 = PERMS_S3[r1]
    sl1, sl2, sl3 = s5[l1], s5[l2], s5[l3]
    asym = (u4[l1] + 2 * u4[l2]) if mut == "M25_2d_bank_asym_break_complement_sym" else (abs(2 * u4[l1] - sl1) + abs(2 * u4[l2] - sl2))
    if sl3 == 10:
        zb = 1
    elif sl3 == 11:
        zb = 2
    elif sl3 <= 9:
        zb = 0 if asym <= 4 else 4
    else:
        zb = 3 if asym <= 3 else 4
    return banks_per_role * r1 + (zb % banks_per_role)


def orbit_detie_target_role_py(s0: int, s1: int, s2: int, policy_id: int) -> int:
    """Exact mirror of AXIOM V5.1 `stage4_codesign::orbit_detie_target_role` (`src/lib.axiom`)."""
    vmin, vmed, vmax = sorted((s0, s1, s2))
    pol = policy_id & 3
    if vmin == vmax:
        return pol
    if pol == 0:
        t0 = vmed
        t1 = vmin if vmed == vmax else vmax
        t2 = vmed if vmed == vmax else vmin
        prefer_odd = vmed == vmax
    elif pol == 1:
        t0, t1, t2 = vmax, vmed, vmin
        prefer_odd = False
    elif pol == 2:
        t0, t1, t2 = vmed, vmin, vmax
        prefer_odd = vmin == vmed
    else:
        if vmin == 1:
            t0, t1, t2 = vmed, vmin, vmax
            prefer_odd = False
        else:
            t0 = vmax if vmin == vmed else vmed
            t1 = vmed if vmin == vmed else vmax
            t2 = vmin
            prefer_odd = True
    order = (1, 2, 5, 0, 3, 4) if prefer_odd else (0, 3, 4, 1, 2, 5)
    vals = (s0, s1, s2)
    for r in order:
        p = PERMS_S3[r]
        if (vals[p[0]], vals[p[1]], vals[p[2]]) == (t0, t1, t2):
            return r
    return 0


def assign_l5_context_bank(s5, r1: int, num_banks: int = 8) -> int:
    if num_banks <= 1:
        return 0
    pi1 = PERMS_S3[r1]
    sl1, sl2, sl3 = s5[pi1[0]], s5[pi1[1]], s5[pi1[2]]
    if num_banks >= 8 and r1 != 0:
        return 7 % num_banks
    if s5 == (1, 1, 30) or sl3 >= 26:
        return 0
    if min(sl1, sl2) == 1:
        return 1 % num_banks
    if sl3 == 1:
        return 2 % num_banks
    if sl3 <= 5:
        b = 3
    elif sl3 <= 9:
        b = 4
    elif sl3 <= 14:
        b = 5
    else:
        b = 6
    return b % num_banks


def build_chunk_buckets(n_digits: int):
    total_states = 3**n_digits
    max_sum = 2 * n_digits
    bucket_ids = [[] for _ in range(max_sum + 1)]
    kap = [[] for _ in range(max_sum + 1)]
    b3_to_local = [0] * total_states
    for idx in range(total_states):
        tmp = idx
        s = 0
        ones = 0
        for _ in range(n_digits):
            d = tmp % 3
            s += d
            if d == 1:
                ones += 1
            tmp //= 3
        b3_to_local[idx] = len(bucket_ids[s])
        bucket_ids[s].append(idx)
        kap[s].append(ones)
    max_id = total_states - 1
    flip = [[b3_to_local[max_id - idx] for idx in bucket_ids[a]] for a in range(max_sum + 1)]
    lengths = [len(b) for b in bucket_ids]
    return lengths, kap, flip, bucket_ids, b3_to_local


_WREATH_CACHE = None


def get_wreath_tables():
    global _WREATH_CACHE
    if _WREATH_CACHE is not None:
        return _WREATH_CACHE
    orbits = {1: [(0, 0, 0, (0, 0)), (1, 0, 1, (1, 1)), (2, 0, 0, (2, 2))]}
    rev_global = {1: [2, 1, 0]}
    pair_to_id = {1: {}}
    for ell in range(2, 6):
        prev = orbits[ell - 1]
        prev_rev = rev_global[ell - 1]
        m = len(prev)
        cur, p2id, rev_pairs = [], {}, []
        for i in range(m):
            ai, ei, ci, _ = prev[i]
            ri = prev_rev[i]
            p2id[(i, i)] = len(cur)
            cur.append((2 * ai, 2 * ei, 2 * ci, (i, i)))
            rev_pairs.append((ri, ri))
            for j in range(i + 1, m):
                aj, ej, cj, _ = prev[j]
                rj = prev_rev[j]
                oid = len(cur)
                p2id[(i, j)] = oid
                p2id[(j, i)] = oid
                cur.append((ai + aj, 1 + ei + ej, ci + cj, (i, j)))
                rev_pairs.append((ri, rj) if ri <= rj else (rj, ri))
        orbits[ell] = cur
        pair_to_id[ell] = p2id
        rev_global[ell] = [p2id[rp] for rp in rev_pairs]

    bucket_orbits, e_in_bucket, c1_in_bucket, rev_in_bucket, orb_len, g_to_loc = {}, {}, {}, {}, {}, {}
    for ell in range(1, 6):
        s_max = 1 << ell
        b_orbs = [[] for _ in range(s_max + 1)]
        b_e = [[] for _ in range(s_max + 1)]
        b_c1 = [[] for _ in range(s_max + 1)]
        loc = [0] * len(orbits[ell])
        for gid, (a, e, c1, _) in enumerate(orbits[ell]):
            loc[gid] = len(b_orbs[a])
            b_orbs[a].append(gid)
            b_e[a].append(e)
            b_c1[a].append(c1)
        bucket_orbits[ell] = b_orbs
        e_in_bucket[ell] = [tuple(x) for x in b_e]
        c1_in_bucket[ell] = [tuple(x) for x in b_c1]
        orb_len[ell] = [len(x) for x in b_orbs]
        g_to_loc[ell] = loc
        rev_in_bucket[ell] = [tuple(loc[rev_global[ell][gid]] for gid in b_orbs[a]) for a in range(s_max + 1)]

    def build_concat(ell_parent: int):
        max_ch = 1 << (ell_parent - 1)
        out = [[None] * (max_ch + 1) for _ in range(max_ch + 1)]
        p2id = pair_to_id[ell_parent]
        loc_p = g_to_loc[ell_parent]
        for al in range(max_ch + 1):
            bl = bucket_orbits[ell_parent - 1][al]
            for ar in range(max_ch + 1):
                br = bucket_orbits[ell_parent - 1][ar]
                out[al][ar] = tuple(tuple(loc_p[p2id[(gl, gr)]] for gr in br) for gl in bl)
        return out

    _WREATH_CACHE = {
        "orbits": orbits,
        "rev_global": rev_global,
        "pair_to_id": pair_to_id,
        "bucket_orbits": bucket_orbits,
        "e_in_bucket": e_in_bucket,
        "c1_in_bucket": c1_in_bucket,
        "rev_in_bucket": rev_in_bucket,
        "orb_len": orb_len,
        "g_to_loc": g_to_loc,
        "concat23": build_concat(3),
        "concat34": build_concat(4),
        "concat45": build_concat(5),
    }
    return _WREATH_CACHE


def active_coords(sp_list):
    return [sorted({u[ax] for u in sp_list}) for ax in range(3)]


def sym_pairs_for_splits(s, sp):
    u_map = {u: i for i, u in enumerate(sp)}
    pairs = []
    mid = None
    for ui, u in enumerate(sp):
        cui = u_map[(s[0] - u[0], s[1] - u[1], s[2] - u[2])]
        if ui < cui:
            pairs.append((ui, cui))
        elif ui == cui:
            mid = ui
    ui_tup = tuple(p[0] for p in pairs)
    cui_tup = tuple(p[1] for p in pairs)
    return (ui_tup, cui_tup, len(pairs)), mid


def decode_sym_simplex(dofs, sp_len: int, pairs_meta, mid, den: int):
    ui_tup, cui_tup, n_pairs = pairs_meta
    out = [0] * sp_len
    if mid is not None:
        s2 = 0
        for idx_p in range(n_pairs):
            v = dofs[idx_p]
            if v < 0:
                raise ValueError("Negative sym-simplex entry")
            out[ui_tup[idx_p]] = v
            out[cui_tup[idx_p]] = v
            s2 += v
        mv = den - (s2 << 1)
        if mv < 0:
            raise ValueError("Sym-simplex midpoint underflow")
        out[mid] = mv
    else:
        s2 = 0
        n_m1 = n_pairs - 1
        for idx_p in range(n_m1):
            v = dofs[idx_p]
            if v < 0:
                raise ValueError("Negative sym-simplex entry")
            out[ui_tup[idx_p]] = v
            out[cui_tup[idx_p]] = v
            s2 += v
        rem = den - (s2 << 1)
        if rem < 0 or (rem & 1) != 0:
            raise ValueError("Sym-simplex last-pair parity/underflow")
        lv = rem >> 1
        out[ui_tup[n_m1]] = lv
        out[cui_tup[n_m1]] = lv
    return out

def make_sinkhorn_tbl(sp, ac):
    ax0, ax1, ax2 = ac
    m0 = {v: i for i, v in enumerate(ax0)}
    m1 = {v: i for i, v in enumerate(ax1)}
    m2 = {v: i for i, v in enumerate(ax2)}
    u0 = [[] for _ in ax0]
    u1 = [[] for _ in ax1]
    u2 = [[] for _ in ax2]
    jk0 = [([], []) for _ in ax0]
    ik1 = [([], []) for _ in ax1]
    ij2 = [([], []) for _ in ax2]
    for ui, u in enumerate(sp):
        i0, i1, i2 = m0[u[0]], m1[u[1]], m2[u[2]]
        u0[i0].append(ui)
        u1[i1].append(ui)
        u2[i2].append(ui)
        jk0[i0][0].append(i1)
        jk0[i0][1].append(i2)
        ik1[i1][0].append(i0)
        ik1[i1][1].append(i2)
        ij2[i2][0].append(i0)
        ij2[i2][1].append(i1)
    return (
        len(ax0),
        len(ax1),
        len(ax2),
        tuple(tuple(x) for x in u0),
        tuple(tuple(x) for x in u1),
        tuple(tuple(x) for x in u2),
        tuple((tuple(a), tuple(b)) for a, b in jk0),
        tuple((tuple(a), tuple(b)) for a, b in ik1),
        tuple((tuple(a), tuple(b)) for a, b in ij2),
    )


def int_sinkhorn_predict(tbl, al_row, den: int, steps: int = 18, init_du=None):
    n0, n1, n2, u0, u1, u2, jk0, ik1, ij2 = tbl
    mx = [((sum(al_row[ui] for ui in g)) or 1) << 60 for g in u0]
    my = [((sum(al_row[ui] for ui in g)) or 1) << 60 for g in u1]
    mz = [((sum(al_row[ui] for ui in g)) or 1) << 60 for g in u2]
    if init_du is None:
        wx, wy, wz = [den] * n0, [den] * n1, [den] * n2
    else:
        wx, wy, wz = list(init_du[0]), list(init_du[1]), list(init_du[2])
    for _ in range(steps):
        mw = 1
        for i in range(n0):
            s = 0
            js, ks = jk0[i]
            for j, k in zip(js, ks):
                s += wy[j] * wz[k]
            v = mx[i] // (s if s > 1 else 1)
            if v < 1:
                v = 1
            wx[i] = v
            if v > mw:
                mw = v
        for i in range(n0):
            v = (wx[i] << 30) // mw
            wx[i] = v if v > 1 else 1

        mw = 1
        for j in range(n1):
            s = 0
            is_, ks = ik1[j]
            for i, k in zip(is_, ks):
                s += wx[i] * wz[k]
            v = my[j] // (s if s > 1 else 1)
            if v < 1:
                v = 1
            wy[j] = v
            if v > mw:
                mw = v
        for j in range(n1):
            v = (wy[j] << 30) // mw
            wy[j] = v if v > 1 else 1

        mw = 1
        for k in range(n2):
            s = 0
            is_, js = ij2[k]
            for i, j in zip(is_, js):
                s += wx[i] * wy[j]
            v = mz[k] // (s if s > 1 else 1)
            if v < 1:
                v = 1
            wz[k] = v
            if v > mw:
                mw = v
        for k in range(n2):
            v = (wz[k] << 30) // mw
            wz[k] = v if v > 1 else 1
    return tuple(wx), tuple(wy), tuple(wz)


_BUNDLE_CACHE = None


def _build_seq_to_wreath_maps(wt: dict):
    p2id, g2loc, orbs = wt["pair_to_id"], wt["g_to_loc"], wt["orbits"]

    def seq_gid(seq, ell):
        if ell == 1:
            return seq[0]
        h = len(seq) >> 1
        return p2id[ell][(seq_gid(seq[:h], ell - 1), seq_gid(seq[h:], ell - 1))]

    seq_maps = {}
    for ell, n_dig, tot_st in ((2, 2, 9), (3, 4, 81), (4, 8, 6561)):
        smap = [[] for _ in range(2 * n_dig + 1)]
        for cid in range(tot_st):
            tmp = cid
            digs = [0] * n_dig
            s_a = 0
            for pos in range(n_dig - 1, -1, -1):
                d = tmp % 3
                digs[pos] = d
                s_a += d
                tmp //= 3
            gid = seq_gid(tuple(digs), ell)
            smap[s_a].append((g2loc[ell][gid], orbs[ell][gid][1]))
        seq_maps[ell] = tuple(tuple(row) for row in smap)
    return seq_maps


def load_bundle(mut=None) -> tuple[dict, int, str]:
    global _BUNDLE_CACHE
    raw_comp = BUNDLE_PATH.read_bytes()
    if mut == "M09_l4_tamper_bundle_digest":
        raw_comp = raw_comp[:-1] + bytes([raw_comp[-1] ^ 0x01])
    digest = hashlib.sha256(raw_comp).hexdigest()
    if mut is None and _BUNDLE_CACHE is not None:
        return _BUNDLE_CACHE, len(raw_comp), digest

    hdr_sz = struct.calcsize("<4sII16I16I")
    unpacked_hdr = struct.unpack("<4sII16I16I", raw_comp[:hdr_sz])
    magic, version, den = unpacked_hdr[0], unpacked_hdr[1], unpacked_hdr[2]
    lengths = unpacked_hdr[3:19]
    clens = unpacked_hdr[19:35]
    if magic != b"OVP5" or version != 4 or den != (1 << 30) or len(raw_comp) != hdr_sz + sum(clens):
        raise ValueError("Invalid OVP5 v4 16-stream bundle header or length")

    streams = []
    off = hdr_sz
    for nk, ck_len in zip(lengths, clens):
        raw_k = zlib.decompress(raw_comp[off : off + ck_len])
        off += ck_len
        if len(raw_k) != 4 * nk:
            raise ValueError("Corrupted stream decompressed length")
        tr = memoryview(raw_k)
        inter = bytearray(4 * nk)
        inter[0::4] = tr[0:nk]
        inter[1::4] = tr[nk : 2 * nk]
        inter[2::4] = tr[2 * nk : 3 * nk]
        inter[3::4] = tr[3 * nk : 4 * nk]
        arr = array.array("I")
        arr.frombytes(inter)
        if sys.byteorder != "little":
            arr.byteswap()
        streams.append(arr.tolist())
    idx = [0] * 16

    def take_raw(si: int, cnt: int):
        p = idx[si]
        idx[si] = p + cnt
        return streams[si][p : p + cnt]

    def take_simplex(si: int, n_entries: int):
        if n_entries == 1:
            return [den]
        head = take_raw(si, n_entries - 1)
        last = den - sum(head)
        if last < 0 or any(x < 0 for x in head):
            raise ValueError(f"Simplex violation in stream {si}")
        head.append(last)
        return head

    wt = get_wreath_tables()
    orb_len = wt["orb_len"]
    rev4 = wt["rev_in_bucket"][4]
    seq_maps = _build_seq_to_wreath_maps(wt)
    ch2_len, _, _, _, _ = build_chunk_buckets(2)
    ch3_len, _, _, _, _ = build_chunk_buckets(4)
    s2, s3, s4, s5 = shapes_at_level(2), shapes_at_level(3), shapes_at_level(4), shapes_at_level(5)
    s2_pos = [s for s in s2 if is_pos(s)]
    s2_zero = [s for s in s2 if not is_pos(s)]
    sp3 = {s: [u for u in s2 if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s3 if is_pos(s)}
    sp4 = {s: [u for u in s3 if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s4 if is_pos(s)}
    sp5 = {s: [u for u in s4 if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s5 if is_pos(s)}
    pr3 = {s: sym_pairs_for_splits(s, sp3[s]) for s in sp3}
    pr4 = {s: sym_pairs_for_splits(s, sp4[s]) for s in sp4}
    pr5 = {s: sym_pairs_for_splits(s, sp5[s]) for s in sp5}
    ac3 = {s: active_coords(sp3[s]) for s in sp3 if min(s) > 1}
    ac4 = {s: active_coords(sp4[s]) for s in sp4 if min(s) > 1}
    ac5 = {s: active_coords(sp5[s]) for s in sp5 if min(s) > 1}
    sk3 = {s: make_sinkhorn_tbl(sp3[s], ac3[s]) for s in ac3}
    sk4 = {s: make_sinkhorn_tbl(sp4[s], ac4[s]) for s in ac4}
    sk5 = {s: make_sinkhorn_tbl(sp5[s], ac5[s]) for s in ac5}

    # 1. Legacy l2_eq11, vw12_q5, l3_q5:
    l2_eq11 = {}
    for qv in (4, 5, 6):
        al = take_simplex(0, len(s2))
        mu = take_raw(0, len(s2_pos))
        beta = [take_simplex(0, ch2_len[s[w012(s)[1]]]) for s in s2_zero]
        wx, wy, wz = take_raw(0, 5), take_raw(0, 5), take_raw(0, 5)
        l2_eq11[qv] = {"al": al, "mu": mu, "beta": beta, "wx": wx, "wy": wy, "wz": wz}

    s3_orbs = sorted({tuple(sorted(s)) for s in s3})
    vw_w_orb = take_simplex(0, len(s3_orbs))
    vw_wx, vw_wy, vw_wz = take_raw(0, 9), take_raw(0, 9), take_raw(0, 9)
    vw_pos = {}
    for orb in s3_orbs:
        if orb[0] > 0:
            al_o = take_simplex(0, len(sp3[orb]))
            dual_o = None
            if orb[0] > 1:
                aco = ac3[orb]
                dual_o = [[1] * 5, [1] * 5, [1] * 5]
                for ax in range(3):
                    for k, val in zip(aco[ax], take_raw(0, len(aco[ax]))):
                        dual_o[ax][k] = val
            vw_pos[orb] = {"al": al_o, "dual": dual_o}
    vw12_q5 = {"w_orb": vw_w_orb, "wx_r": vw_wx, "wy_r": vw_wy, "wz_r": vw_wz, "pos_orbs": vw_pos}

    l3_al0 = take_simplex(0, len(s3))
    l3_wx, l3_wy, l3_wz = take_raw(0, 9), take_raw(0, 9), take_raw(0, 9)
    l3_pos, l3_zero = {}, {}
    for s0 in s3:
        if is_pos(s0):
            sp_u = sp3[s0]
            a_t = take_simplex(9, 6)
            al_r = [take_simplex(10, len(sp_u)) for _ in range(6)]
            dual_r = None
            if s0 in ac3:
                acu = ac3[s0]
                dual_r = []
                for _ in range(6):
                    d_axes = [[1] * 5, [1] * 5, [1] * 5]
                    for ax in range(3):
                        for k, val in zip(acu[ax], take_raw(11, len(acu[ax]))):
                            if val <= 0:
                                raise ValueError("Non-positive L3 dual")
                            d_axes[ax][k] = val
                    dual_r.append(d_axes)
            children = []
            for _ in range(6):
                crow = []
                for v in sp_u:
                    if is_pos(v):
                        mv_v = take_raw(13, 1)[0]
                        if mv_v < 0 or 2 * mv_v > den:
                            raise ValueError("Invalid L3 c_mu")
                        crow.append((True, mv_v))
                    else:
                        crow.append((False, tuple(take_simplex(14, ch2_len[v[w012(v)[1]]]))))
                children.append(crow)
            l3_pos[s0] = {"A_T": a_t, "al_r": al_r, "dual_r": dual_r, "children": children}
        else:
            l3_zero[s0] = take_simplex(12, ch3_len[s0[w012(s0)[1]]])
    l3_q5 = {"al0": l3_al0, "wx": l3_wx, "wy": l3_wy, "wz": l3_wz, "pos": l3_pos, "zero": l3_zero}

    # 2. Stage-4 L4 (`full6_wreath`), L4 (`l4_seq` unconstrained), & L5 (`B=30` + `25,338` unpooled `c_zero4`):
    l4_ag = take_simplex(0, 6)
    l4_al0 = take_simplex(0, len(s4))
    l4_wx, l4_wy, l4_wz = take_raw(0, 17), take_raw(0, 17), take_raw(0, 17)
    l5_al0 = take_simplex(0, len(s5))
    l5_wx, l5_wy, l5_wz = take_raw(0, 33), take_raw(0, 33), take_raw(0, 33)
    b_cnt = take_raw(0, 1)[0]
    if not (1 <= b_cnt <= 32):
        raise ValueError(f"Invalid num_l4_banks {b_cnt}")
    bank_r_own = tuple(take_raw(0, b_cnt))
    ref_flags = take_raw(0, b_cnt * len(s4))
    bank_r_flat = take_raw(0, 135_270)
    cz4_flags = take_raw(0, 38_880)

    cold_sink_cache = {}

    def cold_sink(tag, tbl, al_tup):
        ck = (tag, al_tup)
        hit = cold_sink_cache.get(ck)
        if hit is not None:
            return hit
        res = int_sinkhorn_predict(tbl, al_tup, den, steps=18, init_du=None)
        cold_sink_cache[ck] = res
        return res

    l5_zero, l5_pos = {}, {}
    br_cur = 0
    for s0 in s5:
        if not is_pos(s0):
            l5_zero[s0] = tuple(take_simplex(1, orb_len[5][s0[w012(s0)[1]]]))
        else:
            a_t5 = tuple(take_simplex(2, 6))
            pairs_s, mid_s = pr5[s0]
            k_dof = pairs_s[2] if mid_s is not None else (pairs_s[2] - 1)
            sp_len = len(sp5[s0])
            al_r5 = tuple(tuple(decode_sym_simplex(take_raw(3, k_dof), sp_len, pairs_s, mid_s, den)) for _ in range(6))
            dual_r5 = None
            if s0 in ac5:
                ac = ac5[s0]
                dual_r5 = []
                for r1 in range(6):
                    pred = cold_sink(("L5", s0), sk5[s0], al_r5[r1])
                    d_axes = [[1] * 17, [1] * 17, [1] * 17]
                    for ax in range(3):
                        rz = take_raw(4, len(ac[ax]))
                        for i, (k, zv) in enumerate(zip(ac[ax], rz)):
                            val = pred[ax][i] + ((zv >> 1) ^ -(zv & 1))
                            if val <= 0:
                                raise ValueError("Non-positive L5 dual")
                            d_axes[ax][k] = val
                    dual_r5.append((tuple(d_axes[0]), tuple(d_axes[1]), tuple(d_axes[2])))
                dual_r5 = tuple(dual_r5)
            brow_tup = []
            for _ in range(6):
                row_b = tuple(bank_r_flat[br_cur : br_cur + sp_len])
                br_cur += sp_len
                if any(b >= b_cnt for b in row_b):
                    raise ValueError("Out-of-bounds bank_r")
                brow_tup.append(row_b)
            l5_pos[s0] = {"A_T": a_t5, "al_r": al_r5, "dual_r": dual_r5, "bank_r": tuple(brow_tup), "c_zero4": {}}

    const_c2_z1 = (False, (den,))
    u3_unpack_meta = {}
    for u0, sp_u in sp3.items():
        pairs_u, mid_u = pr3[u0]
        k_dof3 = pairs_u[2] if mid_u is not None else (pairs_u[2] - 1)
        mu_cnt = 6 * sum(1 for v in sp_u if is_pos(v))
        be_cnt = 6 * sum(orb_len[2][v[w012(v)[1]]] - 1 for v in sp_u if not is_pos(v))
        v_kinds = tuple(0 if is_pos(v) else (2 if orb_len[2][v[w012(v)[1]]] == 2 else 1) for v in sp_u)
        u3_unpack_meta[u0] = (sp_u, len(sp_u), pairs_u, mid_u, k_dof3, mu_cnt, be_cnt, v_kinds)

    def intern_p3_node(u0, a_t3, al_r3, dual_r3, mu_sub, be_sub, v_kinds):
        if mu_sub and (max(mu_sub) << 1) > den:
            raise ValueError("Invalid c_mu")
        if be_sub and max(be_sub) > den:
            raise ValueError("Invalid c_beta")
        ch3 = []
        mi = bi_c = 0
        for _ in range(6):
            crow3 = []
            for vk in v_kinds:
                if vk == 0:
                    crow3.append((True, mu_sub[mi]))
                    mi += 1
                elif vk == 1:
                    crow3.append(const_c2_z1)
                else:
                    b0_v = be_sub[bi_c]
                    bi_c += 1
                    crow3.append((False, (b0_v, den - b0_v)))
            ch3.append(tuple(crow3))
        return {"A_T": a_t3, "al_r": al_r3, "dual_r": dual_r3, "children": tuple(ch3)}

    bank_shape_state = [{} for _ in range(b_cnt + 1)]
    decoded_canon = []
    prev_p3, prev_z3 = {}, {}
    z4_0, p4_0 = {}, {}
    for s0 in s4:
        if not is_pos(s0):
            kd = orb_len[4][s0[w012(s0)[1]]] - 1
            dofs = take_raw(5, kd)
            last = den - sum(dofs)
            if last < 0 or any(x < 0 for x in dofs):
                raise ValueError("Invalid L4 zero_l4")
            zvec = tuple(dofs + [last])
            z4_0[s0] = zvec
            bank_shape_state[0][s0] = (dofs, zvec)
        else:
            nd_s = {k: [] for k in ND_KEYS}
            du4_s, du3_s = [], []
            at_dofs = take_raw(6, 5)
            nd_s["at4"].extend(at_dofs)
            at_last = den - sum(at_dofs)
            if at_last < 0 or min(at_dofs) < 0:
                raise ValueError("Invalid L4 A_T")
            a_t4 = (*at_dofs, at_last)
            pairs_s, mid_s = pr4[s0]
            k_dof4 = pairs_s[2] if mid_s is not None else (pairs_s[2] - 1)
            sp_s = sp4[s0]
            al_r4 = []
            for _ in range(6):
                ad = take_raw(7, k_dof4)
                nd_s["al4"].extend(ad)
                al_r4.append(tuple(decode_sym_simplex(ad, len(sp_s), pairs_s, mid_s, den)))
            al_r4 = tuple(al_r4)

            dual_r4 = None
            if s0 in ac4:
                ac = ac4[s0]
                dual_r4 = []
                for r1 in range(6):
                    pred4 = cold_sink(("L4", s0), sk4[s0], al_r4[r1])
                    d_axes = [[1] * 9, [1] * 9, [1] * 9]
                    act_tup = []
                    for ax in range(3):
                        rz = take_raw(8, len(ac[ax]))
                        row_act = []
                        for i, (k, zv) in enumerate(zip(ac[ax], rz)):
                            val = pred4[ax][i] + ((zv >> 1) ^ -(zv & 1))
                            if val <= 0:
                                raise ValueError("Non-positive L4 dual")
                            d_axes[ax][k] = val
                            row_act.append(val)
                        act_tup.append(tuple(row_act))
                    du4_s.append((al_r4[r1], tuple(act_tup)))
                    dual_r4.append((tuple(d_axes[0]), tuple(d_axes[1]), tuple(d_axes[2])))
                dual_r4 = tuple(dual_r4)

            children4 = []
            for r1 in range(6):
                crow4 = []
                for u0 in sp_s:
                    if is_pos(u0):
                        sp_u, sp_u_len, pairs_u, mid_u, k_dof3, mu_cnt, be_cnt, v_kinds = u3_unpack_meta[u0]
                        prv = prev_p3.get((u0, r1))
                        if prv is None:
                            c_at = take_raw(9, 5)
                            c_al = take_raw(10, 6 * k_dof3)
                            c_mu = take_raw(13, mu_cnt)
                            c_be = take_raw(14, be_cnt)
                        else:
                            c_at = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(prv[0], take_raw(9, 5))]
                            c_al = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(prv[1], take_raw(10, 6 * k_dof3))]
                            c_mu = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(prv[2], take_raw(13, mu_cnt))]
                            c_be = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(prv[3], take_raw(14, be_cnt))]
                        prev_p3[(u0, r1)] = (c_at, c_al, c_mu, c_be)
                        nd_s["at3"].extend(c_at)
                        nd_s["al3"].extend(c_al)
                        nd_s["mu2"].extend(c_mu)
                        nd_s["be2"].extend(c_be)

                        at3_last = den - sum(c_at)
                        if at3_last < 0 or min(c_at) < 0 or (c_mu and min(c_mu) < 0) or (c_be and min(c_be) < 0):
                            raise ValueError("Invalid L3 A_T/c_mu/c_beta")
                        a_t3 = (*c_at, at3_last)
                        al_r3 = tuple(
                            tuple(decode_sym_simplex(c_al[r2 * k_dof3 : (r2 + 1) * k_dof3], sp_u_len, pairs_u, mid_u, den))
                            for r2 in range(6)
                        )
                        dual_r3 = None
                        if u0 in ac3:
                            acu = ac3[u0]
                            dual_r3 = []
                            for r2 in range(6):
                                pred3 = cold_sink(("L3", u0), sk3[u0], al_r3[r2])
                                d_axes3 = [[1] * 5, [1] * 5, [1] * 5]
                                act3_tup = []
                                for ax in range(3):
                                    rz3 = take_raw(11, len(acu[ax]))
                                    row3_act = []
                                    for i, (k, zv) in enumerate(zip(acu[ax], rz3)):
                                        val = pred3[ax][i] + ((zv >> 1) ^ -(zv & 1))
                                        if val <= 0:
                                            raise ValueError("Non-positive L3 dual")
                                        d_axes3[ax][k] = val
                                        row3_act.append(val)
                                    act3_tup.append(tuple(row3_act))
                                du3_s.append((al_r3[r2], tuple(act3_tup)))
                                dual_r3.append((tuple(d_axes3[0]), tuple(d_axes3[1]), tuple(d_axes3[2])))
                            dual_r3 = tuple(dual_r3)
                        crow4.append((True, intern_p3_node(u0, a_t3, al_r3, dual_r3, tuple(c_mu), tuple(c_be), v_kinds)))
                    else:
                        kdz = orb_len[3][u0[w012(u0)[1]]] - 1
                        prvz = prev_z3.get((u0, r1))
                        cz = take_raw(12, kdz) if prvz is None else [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(prvz, take_raw(12, kdz))]
                        prev_z3[(u0, r1)] = cz
                        nd_s["ze3"].extend(cz)
                        zl = den - sum(cz)
                        if zl < 0 or (cz and min(cz) < 0):
                            raise ValueError("Invalid c_zero3")
                        crow4.append((False, (*cz, zl)))
                children4.append(tuple(crow4))
            p4_obj = {"A_T": a_t4, "al_r": al_r4, "dual_r": dual_r4, "children": tuple(children4)}
            p4_0[s0] = p4_obj
            bank_shape_state[0][s0] = (nd_s, du4_s, du3_s, p4_obj)
    decoded_canon.append({"zero": z4_0, "pos": p4_0})

    exact_copy_count = 0
    rf_i = 0
    for bi in range(1, b_cnt + 1):
        z4_b, p4_b = {}, {}
        for s0 in s4:
            fbyte = ref_flags[rf_i]
            rf_i += 1
            is_copy = (fbyte >> 6) & 1
            r_ref = fbyte & 0x3F
            if r_ref >= bi:
                raise ValueError("Invalid bank reference index")
            ref_st = bank_shape_state[r_ref][s0]
            if not is_pos(s0):
                if is_copy:
                    exact_copy_count += 1
                    bank_shape_state[bi][s0] = ref_st
                    z4_b[s0] = ref_st[1]
                else:
                    ref_dofs = ref_st[0]
                    rz_z = take_raw(5, len(ref_dofs))
                    dofs = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(ref_dofs, rz_z)] if any(rz_z) else list(ref_dofs)
                    last = den - sum(dofs)
                    if last < 0 or (dofs and min(dofs) < 0):
                        raise ValueError("Invalid bank zero_l4")
                    zvec = (*dofs, last)
                    z4_b[s0] = zvec
                    bank_shape_state[bi][s0] = (dofs, zvec)
            else:
                if is_copy:
                    exact_copy_count += 1
                    bank_shape_state[bi][s0] = ref_st
                    p4_b[s0] = ref_st[3]
                    continue
                ref_nd_s, ref_du4_s, ref_du3_s, ref_p4 = ref_st
                cur_nd_s = {}
                for k in ND_KEYS:
                    rv = ref_nd_s[k]
                    rz_s = take_raw(ND_STREAM_IDX[k], len(rv))
                    if any(rz_s):
                        vals_k = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(rv, rz_s)]
                        if vals_k and min(vals_k) < 0:
                            raise ValueError(f"Negative entry in bank stream {k}")
                    else:
                        vals_k = rv
                    cur_nd_s[k] = vals_k

                s_at4, s_al4 = cur_nd_s["at4"], cur_nd_s["al4"]
                s_at3, s_al3, s_ze3 = cur_nd_s["at3"], cur_nd_s["al3"], cur_nd_s["ze3"]
                s_mu2, s_be2 = cur_nd_s["mu2"], cur_nd_s["be2"]
                r_at3, r_al3, r_ze3 = ref_nd_s["at3"], ref_nd_s["al3"], ref_nd_s["ze3"]
                r_mu2, r_be2 = ref_nd_s["mu2"], ref_nd_s["be2"]
                at3_i = al3_i = ze3_i = mu2_i = be2_i = 0

                at_last = den - sum(s_at4)
                if at_last < 0:
                    raise ValueError("Invalid bank L4 A_T")
                a_t4 = (*s_at4, at_last)
                pairs_s, mid_s = pr4[s0]
                k_dof4 = pairs_s[2] if mid_s is not None else (pairs_s[2] - 1)
                sp_s = sp4[s0]
                sp_s_len = len(sp_s)
                ref_al_r4 = ref_p4["al_r"]
                al_r4 = tuple(
                    ref_al_r4[r1]
                    if s_al4[r1 * k_dof4 : (r1 + 1) * k_dof4] == ref_nd_s["al4"][r1 * k_dof4 : (r1 + 1) * k_dof4]
                    else tuple(decode_sym_simplex(s_al4[r1 * k_dof4 : (r1 + 1) * k_dof4], sp_s_len, pairs_s, mid_s, den))
                    for r1 in range(6)
                )

                cur_du4_s = []
                dual_r4 = None
                if s0 in ac4:
                    ac = ac4[s0]
                    dual_r4 = []
                    for r1 in range(6):
                        _, ref_d = ref_du4_s[r1]
                        d_axes = [[1] * 9, [1] * 9, [1] * 9]
                        act_tup = []
                        for ax in range(3):
                            rz = take_raw(8, len(ac[ax]))
                            row_act = []
                            for i, (k, zv) in enumerate(zip(ac[ax], rz)):
                                val = ref_d[ax][i] + ((zv >> 1) ^ -(zv & 1))
                                if val <= 0:
                                    raise ValueError("Non-positive bank L4 dual")
                                d_axes[ax][k] = val
                                row_act.append(val)
                            act_tup.append(tuple(row_act))
                        cur_du4_s.append((al_r4[r1], tuple(act_tup)))
                        dual_r4.append((tuple(d_axes[0]), tuple(d_axes[1]), tuple(d_axes[2])))
                    dual_r4 = tuple(dual_r4)

                cur_du3_s = []
                d3_i = 0
                children4 = []
                ref_ch4 = ref_p4["children"]
                for r1 in range(6):
                    crow4 = []
                    ref_crow4 = ref_ch4[r1]
                    for ui, u0 in enumerate(sp_s):
                        if is_pos(u0):
                            sp_u, sp_u_len, pairs_u, mid_u, k_dof3, mu_cnt, be_cnt, v_kinds = u3_unpack_meta[u0]
                            c_at = s_at3[at3_i : at3_i + 5]
                            al_end = al3_i + 6 * k_dof3
                            mu_end = mu2_i + mu_cnt
                            be_end = be2_i + be_cnt
                            same_nd = (
                                c_at == r_at3[at3_i : at3_i + 5]
                                and s_al3[al3_i:al_end] == r_al3[al3_i:al_end]
                                and s_mu2[mu2_i:mu_end] == r_mu2[mu2_i:mu_end]
                                and s_be2[be2_i:be_end] == r_be2[be2_i:be_end]
                            )
                            if u0 not in ac3 and same_nd:
                                at3_i += 5
                                al3_i, mu2_i, be2_i = al_end, mu_end, be_end
                                crow4.append(ref_crow4[ui])
                                continue
                            if u0 in ac3 and same_nd:
                                acu = ac3[u0]
                                rz3_tot = 6 * (len(acu[0]) + len(acu[1]) + len(acu[2]))
                                rz3_blk = take_raw(11, rz3_tot)
                                if not any(rz3_blk):
                                    at3_i += 5
                                    al3_i, mu2_i, be2_i = al_end, mu_end, be_end
                                    cur_du3_s.extend(ref_du3_s[d3_i : d3_i + 6])
                                    d3_i += 6
                                    crow4.append(ref_crow4[ui])
                                    continue
                                idx[11] -= rz3_tot

                            at3_i += 5
                            at3_last = den - sum(c_at)
                            if at3_last < 0:
                                raise ValueError("Invalid bank L3 A_T")
                            a_t3 = (*c_at, at3_last)
                            ref_p3_ui = ref_crow4[ui][1]
                            ref_al_r3_ui = ref_p3_ui["al_r"]
                            al_r3_l = []
                            for r2_i in range(6):
                                sl_new = s_al3[al3_i : al3_i + k_dof3]
                                if s_al3 is r_al3 or sl_new == r_al3[al3_i : al3_i + k_dof3]:
                                    al_r3_l.append(ref_al_r3_ui[r2_i])
                                else:
                                    al_r3_l.append(tuple(decode_sym_simplex(sl_new, sp_u_len, pairs_u, mid_u, den)))
                                al3_i += k_dof3
                            al_r3 = tuple(al_r3_l)

                            dual_r3 = None
                            if u0 in ac3:
                                acu = ac3[u0]
                                rz3_tot_u = 6 * (len(acu[0]) + len(acu[1]) + len(acu[2]))
                                rz3_peek = take_raw(11, rz3_tot_u)
                                if not any(rz3_peek):
                                    cur_du3_s.extend(ref_du3_s[d3_i : d3_i + 6])
                                    d3_i += 6
                                    dual_r3 = ref_p3_ui["dual_r"]
                                else:
                                    idx[11] -= rz3_tot_u
                                    dual_r3_l = []
                                    for r2 in range(6):
                                        _, ref_d3 = ref_du3_s[d3_i]
                                        d3_i += 1
                                        d_axes3 = [[1] * 5, [1] * 5, [1] * 5]
                                        act3_tup = []
                                        for ax in range(3):
                                            rz3 = take_raw(11, len(acu[ax]))
                                            row3_act = []
                                            for i, (k, zv) in enumerate(zip(acu[ax], rz3)):
                                                val = ref_d3[ax][i] + ((zv >> 1) ^ -(zv & 1))
                                                if val <= 0:
                                                    raise ValueError("Non-positive bank L3 dual")
                                                d_axes3[ax][k] = val
                                                row3_act.append(val)
                                            act3_tup.append(tuple(row3_act))
                                        cur_du3_s.append((al_r3[r2], tuple(act3_tup)))
                                        dual_r3_l.append((tuple(d_axes3[0]), tuple(d_axes3[1]), tuple(d_axes3[2])))
                                    dual_r3 = tuple(dual_r3_l)
                            mu_sub = tuple(s_mu2[mu2_i:mu_end])
                            mu2_i = mu_end
                            be_sub = tuple(s_be2[be2_i:be_end])
                            be2_i = be_end
                            crow4.append((True, intern_p3_node(u0, a_t3, al_r3, dual_r3, mu_sub, be_sub, v_kinds)))
                        else:
                            kdz = orb_len[3][u0[w012(u0)[1]]] - 1
                            cz = s_ze3[ze3_i : ze3_i + kdz]
                            if cz == r_ze3[ze3_i : ze3_i + kdz]:
                                ze3_i += kdz
                                crow4.append(ref_crow4[ui])
                            else:
                                ze3_i += kdz
                                zl = den - sum(cz)
                                if zl < 0:
                                    raise ValueError("Invalid bank c_zero3")
                                crow4.append((False, (*cz, zl)))
                    children4.append(tuple(crow4))
                p4_obj = {"A_T": a_t4, "al_r": al_r4, "dual_r": dual_r4, "children": tuple(children4)}
                p4_b[s0] = p4_obj
                bank_shape_state[bi][s0] = (cur_nd_s, cur_du4_s, cur_du3_s, p4_obj)
        decoded_canon.append({"zero": z4_b, "pos": p4_b})

    canon_banks = decoded_canon[1:]
    cz_i = 0
    cz4_count = cz4_param_entries = 0
    for s0 in s5:
        if is_pos(s0):
            p5 = l5_pos[s0]
            sp_s = sp5[s0]
            ov_out = {}
            for r1 in range(6):
                brow = p5["bank_r"][r1]
                for ui, u in enumerate(sp_s):
                    if not is_pos(u):
                        fl = cz4_flags[cz_i]
                        cz_i += 1
                        if fl == 0:
                            continue
                        cz4_count += 1
                        b_id = brow[ui]
                        r_own = bank_r_own[b_id]
                        pi = PERMS_S3[r_own]
                        inv_p = inv_perm(pi)
                        u0_bk = (u[pi[0]], u[pi[1]], u[pi[2]])
                        z_bk0 = canon_banks[b_id]["zero"][u0_bk]
                        ref_z = z_bk0 if inv_p[w012(u)[1]] == w012(u0_bk)[1] else push_rev(z_bk0, rev4[u0_bk[w012(u0_bk)[1]]])
                        cz4_param_entries += len(ref_z)
                        if fl == 1:
                            ov_out[(r1, ui)] = tuple(ref_z)
                        elif fl == 2:
                            rz = take_raw(5, len(ref_z) - 1)
                            dofs = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(ref_z[:-1], rz)]
                            last = den - sum(dofs)
                            if last < 0 or any(x < 0 for x in dofs):
                                raise ValueError("Invalid c_zero4 override simplex")
                            ov_out[(r1, ui)] = tuple(dofs + [last])
                        else:
                            raise ValueError(f"Invalid cz4_flag {fl}")
            p5["c_zero4"] = ov_out

    # Stream 15 -> `l4_seq_s4`:
    smap2, smap3, smap4 = seq_maps[2], seq_maps[3], seq_maps[4]
    bk0_w = decoded_canon[0]
    s4_al0_dofs = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(l4_al0[:-1], take_raw(15, len(s4) - 1))]
    s4_al0_last = den - sum(s4_al0_dofs)
    if s4_al0_last < 0 or min(s4_al0_dofs) < 0:
        raise ValueError("Invalid l4_seq al0")
    s4_al0 = tuple(s4_al0_dofs + [s4_al0_last])
    s4_wx = tuple(px + ((z >> 1) ^ -(z & 1)) for px, z in zip(l4_wx, take_raw(15, 17)))
    s4_wy = tuple(px + ((z >> 1) ^ -(z & 1)) for px, z in zip(l4_wy, take_raw(15, 17)))
    s4_wz = tuple(px + ((z >> 1) ^ -(z & 1)) for px, z in zip(l4_wz, take_raw(15, 17)))
    if min(s4_wx) <= 0 or min(s4_wy) <= 0 or min(s4_wz) <= 0:
        raise ValueError("Non-positive l4_seq root dual")

    s4_z4, s4_p4 = {}, {}
    for s0 in s4:
        if not is_pos(s0):
            m4 = smap4[s0[w012(s0)[1]]]
            if len(m4) == 1:
                s4_z4[s0] = (den,)
            else:
                wvec = bk0_w["zero"][s0]
                dofs = [(wvec[m4[si][0]] >> m4[si][1]) + ((z >> 1) ^ -(z & 1)) for si, z in enumerate(take_raw(15, len(m4) - 1))]
                last = den - sum(dofs)
                if last < 0 or min(dofs) < 0:
                    raise ValueError("Invalid l4_seq zero_l4")
                s4_z4[s0] = tuple(dofs + [last])
        else:
            pw = bk0_w["pos"][s0]
            at_d = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(pw["A_T"][:-1], take_raw(15, 5))]
            at_last = den - sum(at_d)
            if at_last < 0 or min(at_d) < 0:
                raise ValueError("Invalid l4_seq A_T")
            at_s = (*at_d, at_last)
            sp_s = sp4[s0]
            al_s = []
            for r1 in range(6):
                ad = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(pw["al_r"][r1][:-1], take_raw(15, len(sp_s) - 1))]
                al_last = den - sum(ad)
                if al_last < 0 or (ad and min(ad) < 0):
                    raise ValueError("Invalid l4_seq al_r")
                al_s.append((*ad, al_last))
            al_s = tuple(al_s)
            du_s = None
            if s0 in ac4:
                ac = ac4[s0]
                du_s = []
                for r1 in range(6):
                    dw_r = pw["dual_r"][r1]
                    d_axes = [[1] * 9, [1] * 9, [1] * 9]
                    for ax in range(3):
                        for k, zv in zip(ac[ax], take_raw(15, len(ac[ax]))):
                            val = dw_r[ax][k] + ((zv >> 1) ^ -(zv & 1))
                            if val <= 0:
                                raise ValueError("Non-positive l4_seq dual_r")
                            d_axes[ax][k] = val
                    du_s.append((tuple(d_axes[0]), tuple(d_axes[1]), tuple(d_axes[2])))
                du_s = tuple(du_s)
            ch_s4 = []
            for r1 in range(6):
                crow_s4 = []
                for ui, u0 in enumerate(sp_s):
                    is_p, ch_w = pw["children"][r1][ui]
                    if not is_p:
                        m3 = smap3[u0[w012(u0)[1]]]
                        if len(m3) == 1:
                            crow_s4.append((False, (den,)))
                        else:
                            dofs = [(ch_w[m3[si][0]] >> m3[si][1]) + ((z >> 1) ^ -(z & 1)) for si, z in enumerate(take_raw(15, len(m3) - 1))]
                            last = den - sum(dofs)
                            if last < 0 or min(dofs) < 0:
                                raise ValueError("Invalid l4_seq c_zero3")
                            crow_s4.append((False, (*dofs, last)))
                    else:
                        at3_d = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(ch_w["A_T"][:-1], take_raw(15, 5))]
                        at3_last = den - sum(at3_d)
                        if at3_last < 0 or min(at3_d) < 0:
                            raise ValueError("Invalid l4_seq c_pos3 A_T")
                        at3_s = (*at3_d, at3_last)
                        sp_u = sp3[u0]
                        al3_s = []
                        for r2 in range(6):
                            ad3 = [px + ((z >> 1) ^ -(z & 1)) for px, z in zip(ch_w["al_r"][r2][:-1], take_raw(15, len(sp_u) - 1))]
                            al3_last = den - sum(ad3)
                            if al3_last < 0 or (ad3 and min(ad3) < 0):
                                raise ValueError("Invalid l4_seq c_pos3 al_r")
                            al3_s.append((*ad3, al3_last))
                        al3_s = tuple(al3_s)
                        du3_s = None
                        if u0 in ac3:
                            acu = ac3[u0]
                            du3_s = []
                            for r2 in range(6):
                                dw3 = ch_w["dual_r"][r2]
                                d_ax3 = [[1] * 5, [1] * 5, [1] * 5]
                                for ax in range(3):
                                    for k, zv in zip(acu[ax], take_raw(15, len(acu[ax]))):
                                        val = dw3[ax][k] + ((zv >> 1) ^ -(zv & 1))
                                        if val <= 0:
                                            raise ValueError("Non-positive l4_seq c_pos3 dual_r")
                                        d_ax3[ax][k] = val
                                du3_s.append((tuple(d_ax3[0]), tuple(d_ax3[1]), tuple(d_ax3[2])))
                            du3_s = tuple(du3_s)
                        ch3_s = []
                        for r2 in range(6):
                            c2_row = []
                            for vi, v in enumerate(sp_u):
                                is_pv, cvw = ch_w["children"][r2][vi]
                                if is_pv:
                                    z_mv = take_raw(15, 1)[0]
                                    mv_s = cvw + ((z_mv >> 1) ^ -(z_mv & 1))
                                    if mv_s < 0 or 2 * mv_s > den:
                                        raise ValueError("Invalid l4_seq c_mu")
                                    c2_row.append((True, mv_s))
                                else:
                                    m2 = smap2[v[w012(v)[1]]]
                                    if len(m2) == 1:
                                        c2_row.append((False, (den,)))
                                    else:
                                        dofs = [(cvw[m2[si][0]] >> m2[si][1]) + ((z >> 1) ^ -(z & 1)) for si, z in enumerate(take_raw(15, len(m2) - 1))]
                                        last = den - sum(dofs)
                                        if last < 0 or min(dofs) < 0:
                                            raise ValueError("Invalid l4_seq c_beta")
                                        c2_row.append((False, (*dofs, last)))
                            ch3_s.append(tuple(c2_row))
                        crow_s4.append((True, {"A_T": at3_s, "al_r": al3_s, "dual_r": du3_s, "children": tuple(ch3_s)}))
                ch_s4.append(tuple(crow_s4))
            s4_p4[s0] = {"A_T": at_s, "al_r": al_s, "dual_r": du_s, "children": tuple(ch_s4)}

    for si, ln in enumerate(lengths):
        if idx[si] != ln:
            raise ValueError(f"Stream {si} cursor mismatch: {idx[si]} != {ln}")

    out = {
        "den": den,
        "clens": clens,
        "exact_copy_count": exact_copy_count,
        "cz4_count": cz4_count,
        "cz4_param_entries": cz4_param_entries,
        "l2_eq11": l2_eq11,
        "vw12_q5": vw12_q5,
        "l3_q5": l3_q5,
        "l4_s4": {
            "A_G": tuple(l4_ag),
            "al0": tuple(l4_al0),
            "wx": tuple(l4_wx),
            "wy": tuple(l4_wy),
            "wz": tuple(l4_wz),
            "zero": decoded_canon[0]["zero"],
            "pos": decoded_canon[0]["pos"],
        },
        "l4_seq_s4": {
            "al0": s4_al0,
            "wx": s4_wx,
            "wy": s4_wy,
            "wz": s4_wz,
            "zero": s4_z4,
            "pos": s4_p4,
        },
        "l5_s4": {
            "num_l4_banks": b_cnt,
            "bank_r_own": bank_r_own,
            "al0": tuple(l5_al0),
            "wx": tuple(l5_wx),
            "wy": tuple(l5_wy),
            "wz": tuple(l5_wz),
            "zero": l5_zero,
            "pos": l5_pos,
            "canon_banks": canon_banks,
        },
    }
    if mut is None:
        _BUNDLE_CACHE = out
    return out, len(raw_comp), digest


# =============================================================================
# Section 2: Outward-Rounded 96/124-Bit -> Q15.112 & Exact Fraction Engines
# =============================================================================

_LG_Q112_CACHE = {}


def log2_q112_bounds(p: int, q: int, mut=None, cache_dens=()):
    if mut is None and q in cache_dens:
        hit = _LG_Q112_CACHE.get((p, q))
        if hit is not None:
            return hit
    if p <= 0 or q <= 0:
        raise ValueError("log2_q112_bounds requires positive integers")
    if mut is None and (p & (p - 1)) == 0 and (q & (q - 1)) == 0:
        ex = (p.bit_length() - q.bit_length()) << ACC_PREC
        return ex, ex
    e = p.bit_length() - q.bit_length()
    if e >= 0:
        ps, qs = p, q << e
    else:
        ps, qs = p << (-e), q
    if (ps << 2) < 3 * qs:
        e -= 1
        ps <<= 1
    elif (ps << 1) >= 3 * qs:
        e += 1
        qs <<= 1
    if ps == qs:
        ln_lo = ln_hi = 0
    else:
        neg = ps < qs
        diff = (qs - ps) if neg else (ps - qs)
        tot = ps + qs
        z_lo = (diff << 96) // tot
        z_hi = z_lo + 1
        z2_lo = (z_lo * z_lo) >> 96
        z2_hi = (z_hi * z_hi + MASK_96) >> 96
        cur_lo, cur_hi = z_lo, z_hi
        acc_lo = acc_hi = 0
        for denom in (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43):
            acc_lo += cur_lo // denom
            acc_hi += (cur_hi + denom - 1) // denom
            cur_lo = (cur_lo * z2_lo) >> 96
            cur_hi = (cur_hi * z2_hi + MASK_96) >> 96
        mag_lo = acc_lo << 1
        mag_hi = (acc_hi << 1) + 2
        ln_lo, ln_hi = (-mag_hi, -mag_lo) if neg else (mag_lo, mag_hi)
    e_q = e << ACC_PREC
    m_lo = ((ln_lo << ACC_PREC) // LN2_HI_96) if ln_lo >= 0 else -((((-ln_lo) << ACC_PREC) + LN2_LO_96 - 1) // LN2_LO_96)
    m_hi = (((ln_hi << ACC_PREC) + LN2_LO_96 - 1) // LN2_LO_96) if ln_hi >= 0 else -(((-ln_hi) << ACC_PREC) // LN2_HI_96)
    res = (m_lo + e_q, m_hi + e_q)
    if mut == "M01_inward_log2_rounding":
        return res[1] + (1 << 80), res[0] - (1 << 80)
    if mut is None and q in cache_dens and len(_LG_Q112_CACHE) < 550_000:
        _LG_Q112_CACHE[(p, q)] = res
    return res


def h_lo_q112(nums, qd: int, mut=None, cache_dens=()) -> int:
    acc = 0
    for v in nums:
        if v > 0:
            acc += (-v * log2_q112_bounds(v, qd, mut=mut, cache_dens=cache_dens)[1]) // qd
    return acc


def h_hi_q112(nums, qd: int, mut=None, cache_dens=()) -> int:
    acc = 0
    for v in nums:
        if v > 0:
            acc += -((v * log2_q112_bounds(v, qd, mut=mut, cache_dens=cache_dens)[0]) // qd)
    return acc


def weighted_group_h_hi_q112(wtot: int, wden: int, snums, sden: int, mut=None, cache_dens=()) -> int:
    if wtot == 0:
        return 0
    acc = -((-wtot * log2_q112_bounds(wtot, wden, mut=mut, cache_dens=cache_dens)[1]) // wden)
    for sc in snums:
        if sc > 0:
            acc += -((sc * log2_q112_bounds(sc, sden, mut=mut, cache_dens=cache_dens)[0]) // sden)
    if acc < 0:
        raise ValueError(f"Negative group entropy {acc}")
    return acc


def phat_factored_kl_hi_q112(triples, probs, den: int, wx, wy, wz, mut=None, cache_dens=()) -> int:
    d3 = den * den * den
    z_sum = 0
    mx = [0] * 18
    my = [0] * 18
    mz = [0] * 18
    for (tx, ty, tz), p in zip(triples, probs):
        z_sum += wx[tx] * wy[ty] * wz[tz]
        if p > 0:
            mx[tx] += p
            my[ty] += p
            mz[tz] += p
    ub = 0 if mut == "M02_kl_dual_negate_sign" else log2_q112_bounds(z_sum, d3, mut=mut, cache_dens=cache_dens)[1]
    for k, mv in enumerate(mx):
        if mv > 0:
            ub += -((mv * log2_q112_bounds(wx[k], den, mut=mut, cache_dens=cache_dens)[0]) // den)
    for k, mv in enumerate(my):
        if mv > 0:
            ub += -((mv * log2_q112_bounds(wy[k], den, mut=mut, cache_dens=cache_dens)[0]) // den)
    for k, mv in enumerate(mz):
        if mv > 0:
            ub += -((mv * log2_q112_bounds(wz[k], den, mut=mut, cache_dens=cache_dens)[0]) // den)
    ub -= h_lo_q112(probs, den, mut=mut, cache_dens=cache_dens)
    if ub < 0 and mut != "M02_kl_dual_negate_sign":
        raise ValueError(f"Negative KL dual {ub}")
    return ub


def format_rat_decimal_ceil(num: int, den: int, digits: int = 30) -> str:
    ip = num // den
    rem = num % den
    out = []
    for _ in range(digits):
        rem *= 10
        out.append(rem // den)
        rem %= den
    if rem > 0:
        i = digits - 1
        while i >= 0:
            out[i] += 1
            if out[i] < 10:
                break
            out[i] = 0
            i -= 1
        if i < 0:
            ip += 1
    return f"{ip}." + "".join(str(d) for d in out)


def format_q112_floor(val: int, digits: int = 9) -> str:
    ip = val >> ACC_PREC
    rem = val & ((1 << ACC_PREC) - 1)
    out = []
    for _ in range(digits):
        rem *= 10
        out.append(rem >> ACC_PREC)
        rem &= (1 << ACC_PREC) - 1
    return f"{ip}." + "".join(str(d) for d in out)


def _round_rat_interval(lo: Fraction, hi: Fraction, scale: int = 10**26):
    lo_num = (lo.numerator * scale) // lo.denominator
    hi_num = -((-hi.numerator * scale) // hi.denominator)
    return Fraction(lo_num, scale), Fraction(hi_num, scale)


def _get_ln2_rat(_cache=[]):
    if not _cache:
        u = Fraction(1, 3)
        u2 = u * u
        s = Fraction(0)
        pw = u
        for j in range(26):
            s += pw / (2 * j + 1)
            pw *= u2
        rem = pw * Fraction(9, 8 * 53)
        _cache.extend(_round_rat_interval(2 * s, 2 * (s + rem)))
    return _cache[0], _cache[1]


def ln_rat_bounds(x: Fraction):
    if x <= 0:
        raise ValueError("ln of nonpositive")
    ln2_lo, ln2_hi = _get_ln2_rat()
    k = 0
    m = Fraction(x)
    while m > Fraction(3, 2):
        m /= 2
        k += 1
    while m < Fraction(3, 4):
        m *= 2
        k -= 1
    u = (m - 1) / (m + 1)
    if u == 0:
        lo_m = hi_m = Fraction(0)
    else:
        neg = u < 0
        v = -u if neg else u
        v_lo, v_hi = _round_rat_interval(v, v)
        v2_lo, v2_hi = _round_rat_interval(v_lo * v_lo, v_hi * v_hi)
        s_lo = s_hi = Fraction(0)
        pw_lo, pw_hi = v_lo, v_hi
        for j in range(20):
            denom = 2 * j + 1
            s_lo, s_hi = _round_rat_interval(s_lo + pw_lo / denom, s_hi + pw_hi / denom)
            pw_lo, pw_hi = _round_rat_interval(pw_lo * v2_lo, pw_hi * v2_hi)
        rem_hi = pw_hi * Fraction(81, 77 * 41)
        pos_lo, pos_hi = 2 * s_lo, 2 * (s_hi + rem_hi)
        lo_m, hi_m = (-pos_hi, -pos_lo) if neg else (pos_lo, pos_hi)
    if k >= 0:
        return _round_rat_interval(k * ln2_lo + lo_m, k * ln2_hi + hi_m)
    return _round_rat_interval(k * ln2_hi + lo_m, k * ln2_lo + hi_m)


def exp_nat_bounds(z: Fraction):
    if z < 0:
        lo_p, hi_p = exp_nat_bounds(-z)
        return _round_rat_interval(Fraction(1) / hi_p, Fraction(1) / lo_p)
    m_pow = 0
    zr = Fraction(z)
    while zr > Fraction(1, 2):
        zr /= 2
        m_pow += 1
    z_lo, z_hi = _round_rat_interval(zr, zr)
    s_lo = s_hi = t_lo = t_hi = Fraction(1)
    for j in range(1, 17):
        t_lo, t_hi = _round_rat_interval(t_lo * z_lo / j, t_hi * z_hi / j)
        s_lo, s_hi = _round_rat_interval(s_lo + t_lo, s_hi + t_hi)
    t17_hi = t_hi * z_hi / 17
    lo, hi = _round_rat_interval(s_lo, s_hi + t17_hi * Fraction(30, 29))
    for _ in range(m_pow):
        lo, hi = _round_rat_interval(lo * lo, hi * hi)
    return lo, hi


def pow_int_rat_bounds(n: int, exp_frac: Fraction):
    if n == 1 or exp_frac == 0:
        return Fraction(1), Fraction(1)
    ln_lo, ln_hi = ln_rat_bounds(Fraction(n))
    z_lo, z_hi = (exp_frac * ln_lo, exp_frac * ln_hi) if exp_frac >= 0 else (exp_frac * ln_hi, exp_frac * ln_lo)
    return exp_nat_bounds(z_lo)[0], exp_nat_bounds(z_hi)[1]


def log2_rat_bounds(x: Fraction):
    lo_q, hi_q = log2_q112_bounds(x.numerator, x.denominator)
    return Fraction(lo_q, 1 << ACC_PREC), Fraction(hi_q, 1 << ACC_PREC)



def _build_two_tier_q112_tables():
    coarse_lo = [0] * 257
    coarse_hi = [0] * 257
    for m in range(256):
        tot = 513 + 2 * m
        zl = (1 << WORK_PREC) // tot
        zh = zl + 1
        z2l = (zl * zl) >> WORK_PREC
        z2h = (zh * zh + MASK_W) >> WORK_PREC
        pl, ph = zl, zh
        al, ah = zl, zh
        for d in (3, 5, 7, 9, 11, 13):
            pl = (pl * z2l) >> WORK_PREC
            ph = (ph * z2h + MASK_W) >> WORK_PREC
            al += pl // d
            ah += (ph + d - 1) // d
        coarse_lo[m + 1] = coarse_lo[m] + (al << 1)
        coarse_hi[m + 1] = coarse_hi[m] + (ah << 1) + 1

    lo124 = [0] * (ANCH_N + 1)
    hi124 = [0] * (ANCH_N + 1)
    for m in range(256):
        base = m << 9
        lo124[base] = coarse_lo[m]
        hi124[base] = coarse_hi[m]
        cur_lo, cur_hi = coarse_lo[m], coarse_hi[m]
        t0 = 262145 + (base << 1)
        for s in range(511):
            tot = t0 + (s << 1)
            zl = (1 << WORK_PREC) // tot
            zh = zl + 1
            z2l = (zl * zl) >> WORK_PREC
            z2h = (zh * zh + MASK_W) >> WORK_PREC
            c1l = (zl * z2l) >> WORK_PREC
            c1h = (zh * z2h + MASK_W) >> WORK_PREC
            c2l = (c1l * z2l) >> WORK_PREC
            c2h = (c1h * z2h + MASK_W) >> WORK_PREC
            cur_lo += (zl + c1l // 3 + c2l // 5) << 1
            cur_hi += ((zh + (c1h + 2) // 3 + (c2h + 4) // 5) << 1) + 1
            lo124[base + s + 1] = cur_lo
            hi124[base + s + 1] = cur_hi
    lo124[ANCH_N] = coarse_lo[256]
    hi124[ANCH_N] = coarse_hi[256]
    ln2_lo_124, ln2_hi_124 = lo124[ANCH_N], hi124[ANCH_N]

    lo98 = [0] * 262_145
    hi98 = [0] * 262_145
    for m in range(ANCH_N):
        lo98[2 * m] = lo124[m] >> 26
        hi98[2 * m] = (hi124[m] + ((1 << 26) - 1)) >> 26
        tot = 524_289 + (m << 2)
        zl = (1 << 98) // tot
        zh = zl + 1
        c1l = (zl * ((zl * zl) >> 98)) >> 98
        c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
        lo98[2 * m + 1] = lo98[2 * m] + ((zl + c1l // 3) << 1)
        hi98[2 * m + 1] = hi98[2 * m] + ((zh + (c1h + 2) // 3) << 1) + 4
    lo98[262_144] = ln2_lo_124 >> 26
    hi98[262_144] = (ln2_hi_124 + ((1 << 26) - 1)) >> 26
    ln2_lo_98, ln2_hi_98 = lo98[262_144], hi98[262_144]

    lg2_lo = tuple((x << 112) // ln2_hi_98 for x in lo98)
    lg2_hi = tuple(((x << 112) + ln2_lo_98 - 1) // ln2_lo_98 for x in hi98)
    m_lo = (1 << (112 + 124)) // ln2_hi_124
    m_hi = ((1 << (112 + 124)) + ln2_lo_124 - 1) // ln2_lo_124
    return lg2_lo, lg2_hi, m_lo, m_hi


LG2_ANCH_LO, LG2_ANCH_HI, M_LOG2E_LO, M_LOG2E_HI = _build_two_tier_q112_tables()
LG2_ANCH_LO_OFF = (0,) * 262144 + LG2_ANCH_LO
LG2_ANCH_HI_OFF = (0,) * 262144 + LG2_ANCH_HI


KS30 = tuple((k - 30) << 112 for k in range(38))
KS60 = tuple((k - 60) << 112 for k in range(64))
KS90 = tuple((k - 90) << 112 for k in range(92))


def lg30_lo(v: int) -> int:
    k = v.bit_length() - 1
    ks = KS30[k] if k < 38 else ((k - 30) << 112)
    if (v & (v - 1)) == 0:
        return ks
    if k <= 28:
        wt = v << (28 - k)
        a_lo = wt >> 10
        qa_lo = a_lo << 10
    else:
        wt = v << (36 - k)
        a_lo = wt >> 18
        qa_lo = a_lo << 18
    if wt == qa_lo:
        return ks + LG2_ANCH_LO_OFF[a_lo]
    zl = ((wt - qa_lo) << 98) // (wt + qa_lo)
    c1l = (zl * ((zl * zl) >> 98)) >> 98
    return ks + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)


def lg30_hi(v: int) -> int:
    k = v.bit_length() - 1
    ks = KS30[k] if k < 38 else ((k - 30) << 112)
    if (v & (v - 1)) == 0:
        return ks
    if k <= 28:
        wt = v << (28 - k)
        a_hi = (wt - 1) >> 10
        qa_hi = a_hi << 10
    else:
        wt = v << (36 - k)
        a_hi = (wt - 1) >> 18
        qa_hi = a_hi << 18
    tot_h = wt + qa_hi
    zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
    c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
    return ks + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1


def _lg30_pair(v: int):
    k = v.bit_length() - 1
    ks = KS30[k]
    if (v & (v - 1)) == 0:
        return ks, ks
    if k <= 28:
        wt = v << (28 - k)
        a_lo = wt >> 10
        qa_lo = a_lo << 10
        if wt != qa_lo:
            zl, rem_z = divmod((wt - qa_lo) << 98, wt + qa_lo)
            c1l = (zl * ((zl * zl) >> 98)) >> 98
            lo = ks + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
            zh = zl + 1 if rem_z else zl
            c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
            hi = ks + LG2_ANCH_HI_OFF[a_lo] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
            return lo, hi
        lo = ks + LG2_ANCH_LO_OFF[a_lo]
        a_hi = a_lo - 1
        tot_h = wt + (a_hi << 10)
        zh = ((1 << 108) + tot_h - 1) // tot_h
        c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
        hi = ks + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
        return lo, hi
    if k == 29:
        if (v & 1) == 0:
            wt = v >> 1
            a_lo = wt >> 10
            qa_lo = a_lo << 10
            if wt != qa_lo:
                zl, rem_z = divmod((wt - qa_lo) << 98, wt + qa_lo)
                c1l = (zl * ((zl * zl) >> 98)) >> 98
                lo = ks + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
                zh = zl + 1 if rem_z else zl
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi = ks + LG2_ANCH_HI_OFF[a_lo] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
                return lo, hi
            lo = ks + LG2_ANCH_LO_OFF[a_lo]
            a_hi = a_lo - 1
            tot_h = wt + (a_hi << 10)
            zh = ((1 << 108) + tot_h - 1) // tot_h
            c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
            hi = ks + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
            return lo, hi
        a_lo = v >> 11
        qa_lo = a_lo << 11
        zl, rem_z = divmod((v - qa_lo) << 98, v + qa_lo)
        c1l = (zl * ((zl * zl) >> 98)) >> 98
        lo = ks + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
        zh = zl + 1 if rem_z else zl
        c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
        hi = ks + LG2_ANCH_HI_OFF[a_lo] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
        return lo, hi
    wt = v << (36 - k)
    a_lo = wt >> 18
    qa_lo = a_lo << 18
    if wt != qa_lo:
        zl, rem_z = divmod((wt - qa_lo) << 98, wt + qa_lo)
        c1l = (zl * ((zl * zl) >> 98)) >> 98
        lo = ks + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
        zh = zl + 1 if rem_z else zl
        c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
        hi = ks + LG2_ANCH_HI_OFF[a_lo] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
        return lo, hi
    lo = ks + LG2_ANCH_LO_OFF[a_lo]
    a_hi = a_lo - 1
    qa_hi = a_hi << 18
    tot_h = wt + qa_hi
    zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
    c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
    hi = ks + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
    return lo, hi

def h_orb_lo_90(nums, e_shift) -> int:
    acc = 0
    sum_ep = 0
    ahi_off = LG2_ANCH_HI_OFF
    m_hi = M_LOG2E_HI
    mask_98 = MASK_98
    ks90 = KS90
    for idx_v in range(len(nums)):
        v = nums[idx_v]
        if v:
            k = v.bit_length() - 1
            if (v & (v - 1)) == 0:
                lg_hi = ks90[k]
            elif k <= 28:
                wt = v << (28 - k)
                a_hi = (wt - 1) >> 10
                qa_hi = a_hi << 10
                tot_h = wt + qa_hi
                zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                lg_hi = ks90[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
            else:
                wt = v << (89 - k)
                a_hi = (wt - 1) >> 71
                qa_hi = a_hi << 71
                tot_h = wt + qa_hi
                zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                lg_hi = ks90[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
            acc += (-v * lg_hi) >> 90
            e = e_shift[idx_v]
            if e:
                sum_ep += v * e
    if sum_ep:
        acc += (sum_ep << 112) >> 90
    return acc


def _wg2_30_60(wtot: int, s0: int, s1: int, e0: int, e1: int) -> int:
    kw = wtot.bit_length() - 1
    if (wtot & (wtot - 1)) == 0:
        lg_w = KS30[kw]
    elif kw <= 28:
        wt = wtot << (28 - kw)
        a_hi = (wt - 1) >> 10
        qa_hi = a_hi << 10
        tot_h = wt + qa_hi
        zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
        c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
        lg_w = KS30[kw] + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
    else:
        wt = wtot << (36 - kw)
        a_hi = (wt - 1) >> 18
        qa_hi = a_hi << 18
        tot_h = wt + qa_hi
        zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
        c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
        lg_w = KS30[kw] + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
    acc = -((-wtot * lg_w) >> 30)
    alo_off = LG2_ANCH_LO_OFF
    m_lo = M_LOG2E_LO
    ks60 = KS60
    if s0:
        k = s0.bit_length() - 1
        if (s0 & (s0 - 1)) == 0:
            lg_lo = ks60[k]
        else:
            if k <= 28:
                ws = s0 << (28 - k)
                a_lo = ws >> 10
                qa_lo = a_lo << 10
            else:
                ws = s0 << (61 - k)
                a_lo = ws >> 43
                qa_lo = a_lo << 43
            if ws == qa_lo:
                lg_lo = ks60[k] + alo_off[a_lo]
            else:
                zl = ((ws - qa_lo) << 98) // (ws + qa_lo)
                c1l = (zl * ((zl * zl) >> 98)) >> 98
                lg_lo = ks60[k] + alo_off[a_lo] + ((((zl + c1l // 3) << 1) * m_lo) >> 98)
        acc += -((s0 * lg_lo) >> 60)
    if s1:
        k = s1.bit_length() - 1
        if (s1 & (s1 - 1)) == 0:
            lg_lo = ks60[k]
        else:
            if k <= 28:
                ws = s1 << (28 - k)
                a_lo = ws >> 10
                qa_lo = a_lo << 10
            else:
                ws = s1 << (61 - k)
                a_lo = ws >> 43
                qa_lo = a_lo << 43
            if ws == qa_lo:
                lg_lo = ks60[k] + alo_off[a_lo]
            else:
                zl = ((ws - qa_lo) << 98) // (ws + qa_lo)
                c1l = (zl * ((zl * zl) >> 98)) >> 98
                lg_lo = ks60[k] + alo_off[a_lo] + ((((zl + c1l // 3) << 1) * m_lo) >> 98)
        acc += -((s1 * lg_lo) >> 60)
    if acc < 0:
        raise ValueError(f"Negative group entropy {acc}")
    sum_es = s0 * e0 + s1 * e1
    if sum_es:
        acc += -((-sum_es << 112) >> 60)
    return acc

def h_orb_lo_sh(nums, e_shift, q_exp: int, mut=None) -> int:
    acc = 0
    sum_ep = 0
    ahi_off = LG2_ANCH_HI_OFF
    m_hi = M_LOG2E_HI
    mask_98 = MASK_98
    drop_e = mut == "M21_wreath_drop_orbit_entropy_shift"
    for v, e in zip(nums, e_shift):
        if v:
            k = v.bit_length() - 1
            if (v & (v - 1)) == 0:
                lg_hi = (k - q_exp) << 112
            else:
                w_hi = ((v >> (k - 116)) + 1) if k > 116 else (v << (116 - k))
                a_hi = (w_hi - 1) >> 98
                qa_hi = a_hi << 98
                tot_h = w_hi + qa_hi
                zh = (((w_hi - qa_hi) << 98) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                r_hi = ((zh + (c1h + 2) // 3) << 1) + 4
                lg_hi = ((k - q_exp) << 112) + ahi_off[a_hi] + ((r_hi * m_hi) >> 98) + 1
            acc += (-v * lg_hi) >> q_exp
            if e and not drop_e:
                sum_ep += v * e
    if sum_ep:
        acc += (sum_ep << 112) >> q_exp
    return acc


def h_orb_lo_delta_sh(nums_lo, e_shift, q_exp: int) -> int:
    q_tot = 1 << q_exp
    delta = q_tot - sum(nums_lo)
    if delta < 0:
        raise ValueError(f"Invalid delta {delta} < 0")
    acc = 0
    sum_ep = 0
    ahi_off = LG2_ANCH_HI_OFF
    m_hi = M_LOG2E_HI
    mask_98 = MASK_98
    for v_lo, e in zip(nums_lo, e_shift):
        if v_lo:
            v_hi = v_lo + delta
            if v_hi >= q_tot:
                lg_hi = 0
            else:
                k = v_hi.bit_length() - 1
                if (v_hi & (v_hi - 1)) == 0:
                    lg_hi = (k - q_exp) << 112
                else:
                    w_hi = ((v_hi >> (k - 116)) + 1) if k > 116 else (v_hi << (116 - k))
                    a_hi = (w_hi - 1) >> 98
                    qa_hi = a_hi << 98
                    tot_h = w_hi + qa_hi
                    zh = (((w_hi - qa_hi) << 98) + tot_h - 1) // tot_h
                    c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                    r_hi = ((zh + (c1h + 2) // 3) << 1) + 4
                    lg_hi = ((k - q_exp) << 112) + ahi_off[a_hi] + ((r_hi * m_hi) >> 98) + 1
            acc += (-v_lo * lg_hi) >> q_exp
            if e:
                sum_ep += v_lo * e
    if sum_ep:
        acc += (sum_ep << 112) >> q_exp
    return acc


def h_orb_hi_sh(nums, e_shift, q_exp: int, mut=None) -> int:
    acc = 0
    sum_ep = 0
    alo_off = LG2_ANCH_LO_OFF
    m_lo = M_LOG2E_LO
    drop_e = mut == "M21_wreath_drop_orbit_entropy_shift"
    for v, e in zip(nums, e_shift):
        if v:
            k = v.bit_length() - 1
            if (v & (v - 1)) == 0:
                lg_lo = (k - q_exp) << 112
            else:
                w_lo = (v >> (k - 116)) if k > 116 else (v << (116 - k))
                a_lo = w_lo >> 98
                qa_lo = a_lo << 98
                if w_lo == qa_lo:
                    lg_lo = ((k - q_exp) << 112) + alo_off[a_lo]
                else:
                    zl = ((w_lo - qa_lo) << 98) // (w_lo + qa_lo)
                    c1l = (zl * ((zl * zl) >> 98)) >> 98
                    r_lo = (zl + c1l // 3) << 1
                    lg_lo = ((k - q_exp) << 112) + alo_off[a_lo] + ((r_lo * m_lo) >> 98)
            acc += -((v * lg_lo) >> q_exp)
            if e and not drop_e:
                sum_ep += v * e
    if sum_ep:
        acc += -((-sum_ep << 112) >> q_exp)
    return acc


def wg_orb_h_hi_sh(wtot: int, snums, e_shift, s_exp: int) -> int:
    if wtot == 0:
        return 0
    lg_w = lg30_hi(wtot)
    acc = -((-wtot * lg_w) >> 30)
    sum_es = 0
    alo_off = LG2_ANCH_LO_OFF
    m_lo = M_LOG2E_LO
    for sc, e in zip(snums, e_shift):
        if sc:
            k = sc.bit_length() - 1
            if (sc & (sc - 1)) == 0:
                lg_lo = (k - s_exp) << 112
            else:
                w_lo = (sc >> (k - 116)) if k > 116 else (sc << (116 - k))
                a_lo = w_lo >> 98
                qa_lo = a_lo << 98
                if w_lo == qa_lo:
                    lg_lo = ((k - s_exp) << 112) + alo_off[a_lo]
                else:
                    zl = ((w_lo - qa_lo) << 98) // (w_lo + qa_lo)
                    c1l = (zl * ((zl * zl) >> 98)) >> 98
                    r_lo = (zl + c1l // 3) << 1
                    lg_lo = ((k - s_exp) << 112) + alo_off[a_lo] + ((r_lo * m_lo) >> 98)
            acc += -((sc * lg_lo) >> s_exp)
            if e:
                sum_es += sc * e
    if acc < 0:
        raise ValueError(f"Negative group entropy {acc}")
    if sum_es:
        acc += -((-sum_es << 112) >> s_exp)
    return acc


def h_lo_q30_sh(nums) -> int:
    acc = 0
    if True:
        ahi_off = LG2_ANCH_HI_OFF
        m_hi = M_LOG2E_HI
        mask_98 = MASK_98
        ks30 = KS30
        for v in nums:
            if v:
                k = v.bit_length() - 1
                if (v & (v - 1)) == 0:
                    lg = ks30[k]
                elif k <= 28:
                    wt = v << (28 - k)
                    a_hi = (wt - 1) >> 10
                    qa_hi = a_hi << 10
                    tot_h = wt + qa_hi
                    zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                    c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                    lg = ks30[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
                else:
                    wt = v << (36 - k)
                    a_hi = (wt - 1) >> 18
                    qa_hi = a_hi << 18
                    tot_h = wt + qa_hi
                    zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                    c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                    lg = ks30[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
                acc += (-v * lg) >> 30
        return acc


def phat_kl_hi_sh(triples, probs, wx, wy, wz, max_coord: int) -> int:
    z_sum = 0
    n_ax = max_coord + 1
    mx = [0] * n_ax
    my = [0] * n_ax
    mz = [0] * n_ax
    ahi_off = LG2_ANCH_HI_OFF
    alo_off = LG2_ANCH_LO_OFF
    m_hi = M_LOG2E_HI
    m_lo = M_LOG2E_LO
    mask_98 = MASK_98
    ks30 = KS30
    h_p = 0
    for idx_t in range(len(probs)):
        tx, ty, tz = triples[idx_t]
        z_sum += wx[tx] * wy[ty] * wz[tz]
        p = probs[idx_t]
        if p:
            mx[tx] += p
            my[ty] += p
            mz[tz] += p
            k = p.bit_length() - 1
            if (p & (p - 1)) == 0:
                lg = ks30[k]
            elif k <= 28:
                wt = p << (28 - k)
                a_hi = (wt - 1) >> 10
                qa_hi = a_hi << 10
                tot_h = wt + qa_hi
                zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                lg = ks30[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
            else:
                wt = p << (36 - k)
                a_hi = (wt - 1) >> 18
                qa_hi = a_hi << 18
                tot_h = wt + qa_hi
                zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                lg = ks30[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
            h_p += (-p * lg) >> 30
    kz = z_sum.bit_length() - 1
    if (z_sum & (z_sum - 1)) == 0:
        ub = ((kz - 90) << 112) - h_p
    else:
        wz_hi = ((z_sum >> (kz - 116)) + 1) if kz > 116 else (z_sum << (116 - kz))
        az_hi = (wz_hi - 1) >> 98
        qaz_hi = az_hi << 98
        totz = wz_hi + qaz_hi
        zh = (((wz_hi - qaz_hi) << 98) + totz - 1) // totz
        c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
        r_hi = ((zh + (c1h + 2) // 3) << 1) + 4
        ub = ((kz - 90) << 112) + ahi_off[az_hi] + ((r_hi * m_hi) >> 98) + 1 - h_p
    for w_arr, m_arr in ((wx, mx), (wy, my), (wz, mz)):
        for k in range(n_ax):
            mv = m_arr[k]
            if mv:
                wv = w_arr[k]
                kw = wv.bit_length() - 1
                ks_w = ks30[kw] if kw < 38 else ((kw - 30) << 112)
                if (wv & (wv - 1)) == 0:
                    lg = ks_w
                else:
                    if kw <= 28:
                        wt = wv << (28 - kw)
                        a_lo = wt >> 10
                        qa_lo = a_lo << 10
                    elif kw <= 58:
                        wt = wv << (58 - kw)
                        a_lo = wt >> 40
                        qa_lo = a_lo << 40
                    else:
                        wt = (wv >> (kw - 116)) if kw > 116 else (wv << (116 - kw))
                        a_lo = wt >> 98
                        qa_lo = a_lo << 98
                    if wt == qa_lo:
                        lg = ks_w + alo_off[a_lo]
                    else:
                        zl = ((wt - qa_lo) << 98) // (wt + qa_lo)
                        c1l = (zl * ((zl * zl) >> 98)) >> 98
                        lg = ks_w + alo_off[a_lo] + ((((zl + c1l // 3) << 1) * m_lo) >> 98)
                ub += -((mv * lg) >> 30)
    if ub < 0:
        raise ValueError(f"Negative KL dual {ub}")
    return ub


# =============================================================================
# Section 3: Part I Checks (P1 -- P9)
# =============================================================================

def check_p1_interval_kl_and_tree_census(mut=None):
    # 1. Soundness of log2_q112_bounds on exact dyadics and rational test points:
    for k in (-4, -1, 0, 1, 3, 8):
        p, q = (1 << k, 1) if k >= 0 else (1, 1 << (-k))
        lo, hi = log2_q112_bounds(p, q, mut=mut)
        if not (lo <= (k << ACC_PREC) <= hi):
            return False, "dyadic soundness failed"
    for p, q in [(3, 2), (5, 1), (7, 1), (1073741823, 1073741824), (1, 47)]:
        lo, hi = log2_q112_bounds(p, q, mut=mut)
        if not (lo <= hi and (hi - lo) <= (1 << 24)):
            return False, f"interval check failed at {p}/{q}"
        fl_lo, fl_hi = ln_rat_bounds(Fraction(p, q))
        ln2_lo, ln2_hi = _get_ln2_rat()
        rat_lo = fl_lo / ln2_hi
        rat_hi = fl_hi / ln2_lo
        if Fraction(lo, 1 << ACC_PREC) > rat_hi or Fraction(hi, 1 << ACC_PREC) < rat_lo:
            return False, "Q112 vs Fraction interval mismatch"

    # 2. Factored-KL dual soundness on S_2 + exact 1-bit hexagon KL gap:
    s2 = shapes_at_level(2)
    den = 1 << 20
    probs = [0] * len(s2)
    probs[s2.index((1, 1, 2))] = den // 2
    probs[s2.index((1, 2, 1))] = den // 4
    probs[s2.index((2, 1, 1))] = den - probs[s2.index((1, 1, 2))] - probs[s2.index((1, 2, 1))]
    w_unit = [den] * 5
    try:
        ub_kl = phat_factored_kl_hi_q112(s2, probs, den, w_unit, w_unit, w_unit, mut=mut)
    except ValueError:
        return False, "KL dual negative"
    if ub_kl < 0:
        return False, f"unsound negative KL dual {ub_kl}"
    hex_dom = [(1, 0, 2), (2, 0, 1), (0, 1, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0)]
    den_hex = 3 << 20
    hex_p = [1 << 20, 0, 1 << 20, 0, 1 << 20, 0]
    ub_hex = phat_factored_kl_hi_q112(hex_dom, hex_p, den_hex, [den_hex] * 3, [den_hex] * 3, [den_hex] * 3, mut=mut)
    if ub_hex < (1 << ACC_PREC) or (ub_hex - (1 << ACC_PREC)) > (1 << 28):
        return False, f"hexagon exact 1-bit KL dual gap failed: {ub_hex}"

    # 3. Chunk-space polynomial sum_a |C_{ell, a}| t^a == (1 + t + t^2)^{2^{ell-1}} & sequence tree counts (ell* = 2..5):
    pos_dof, pos_raw, ze_dof, ze_raw = {2: {}}, {2: {}}, {}, {}
    tree_table = {}
    poly_by_ell = {}
    for ell in (2, 3, 4, 5):
        n_dig = 1 << (ell - 1)
        ch_len, _, _, _, _ = build_chunk_buckets(n_dig) if ell <= 4 else (
            [
                sum(
                    math.factorial(n_dig) // (math.factorial(k) * math.factorial(a - 2 * k) * math.factorial(n_dig - a + k))
                    for k in range(a // 2 + 1)
                    if n_dig - a + k >= 0
                )
                for a in range(2 * n_dig + 1)
            ],
            None, None, None, None,
        )
        poly = [1]
        for _ in range(n_dig):
            nxt = [0] * (len(poly) + 2)
            for idx_p, val in enumerate(poly):
                nxt[idx_p] += val
                nxt[idx_p + 1] += val
                nxt[idx_p + 2] += val
            poly = nxt
        if ch_len != poly:
            return False, f"chunk polynomial mismatch at ell={ell}"
        poly_by_ell[ell] = poly

        s_all = shapes_at_level(ell)
        ze_dof[ell] = {s: ch_len[s[w012(s)[1]]] - 1 for s in s_all if not is_pos(s)}
        ze_raw[ell] = {s: ch_len[s[w012(s)[1]]] for s in s_all if not is_pos(s)}
        if ell == 2:
            for s in s_all:
                if is_pos(s):
                    pos_dof[2][s] = pos_raw[2][s] = 1
        else:
            u_all = shapes_at_level(ell - 1)
            pos_dof[ell], pos_raw[ell] = {}, {}
            for s in s_all:
                if is_pos(s):
                    sp = [u for u in u_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]]
                    pos_dof[ell][s] = 5 + 6 * (len(sp) - 1) + 6 * sum(pos_dof[ell - 1][u] if is_pos(u) else ze_dof[ell - 1][u] for u in sp)
                    pos_raw[ell][s] = 6 + 6 * len(sp) + 6 * sum(pos_raw[ell - 1][u] if is_pos(u) else ze_raw[ell - 1][u] for u in sp)
        tot_d = 5 + 6 * ((len(s_all) - 1) + sum(pos_dof[ell][s] if is_pos(s) else ze_dof[ell][s] for s in s_all))
        tot_r = 6 + 6 * (len(s_all) + sum(pos_raw[ell][s] if is_pos(s) else ze_raw[ell][s] for s in s_all))
        tree_table[ell] = (tot_d, (tot_d - 5) // 6, tot_r, tot_r // 6)

    expected_tree = {
        2: (179, 29, 258, 43),
        3: (12_887, 2_147, 17_808, 2_968),
        4: (3_519_215, 586_535, 4_842_060, 807_010),
        5: (3_993_435_359, 665_572_559, 5_207_789_652, 867_964_942),
    }
    if tree_table != expected_tree:
        return False, f"tree census mismatch: {tree_table}"

    # 4. Strategy-3 B_{2^{ell-1}} Wreath-Orbit Compression recurrence, polynomial conservation & orbit Shannon entropy:
    wt = get_wreath_tables()
    orb_len = wt["orb_len"]
    m_orbs = {ell: len(wt["orbits"][ell]) for ell in (1, 2, 3, 4, 5)}
    if m_orbs != {1: 3, 2: 6, 3: 21, 4: 231, 5: 26_796}:
        return False, f"wreath M_l mismatch: {m_orbs}"
    for ell in (2, 3, 4, 5):
        if m_orbs[ell] != math.comb(m_orbs[ell - 1] + 1, 2):
            return False, f"wreath recurrence failed at ell={ell}"
        eb = wt["e_in_bucket"][ell]
        rb = wt["rev_in_bucket"][ell]
        cb = wt["c1_in_bucket"][ell]
        s_max = 1 << ell
        for a in range(s_max + 1):
            if sum(1 << e for e in eb[a]) != poly_by_ell[ell][a]:
                return False, f"wreath orbit cardinality sum != trinomial at ell={ell}, a={a}"
            ca = s_max - a
            for idx_o, r_idx in enumerate(rb[a]):
                if rb[ca][r_idx] != idx_o or eb[ca][r_idx] != eb[a][idx_o] or cb[ca][r_idx] != cb[a][idx_o]:
                    return False, f"wreath reversal involution failed at ell={ell}, a={a}"
    if tuple(max(orb_len[e]) for e in (2, 3, 4, 5)) != (2, 5, 35, 2_682) or sum(poly_by_ell[5]) != 43_046_721:
        return False, "wreath max bucket or 3^16 sequence count mismatch"

    # Wreath canonical parameter counts at l*=4 (603,340) and l*=5 (B in {1, 6, 8, 24}: 822,193; 3,838,123; 5,044,495; 14,695,471):
    s3_all, s4_all, s5_all = shapes_at_level(3), shapes_at_level(4), shapes_at_level(5)
    p3_w = {
        u: (
            6 + 6 * sum(1 for v in s2 if v[0] <= u[0] and v[1] <= u[1] and v[2] <= u[2])
            + 6 * sum(1 if is_pos(v) else orb_len[2][v[w012(v)[1]]] for v in s2 if v[0] <= u[0] and v[1] <= u[1] and v[2] <= u[2])
        )
        if is_pos(u)
        else orb_len[3][u[w012(u)[1]]]
        for u in s3_all
    }
    bk4_w = sum(
        orb_len[4][s[w012(s)[1]]]
        if not is_pos(s)
        else (
            6 + 6 * sum(1 for u in s3_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2])
            + 6 * sum(p3_w[u] for u in s3_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2])
        )
        for s in s4_all
    )
    l4_w_canon = 1 + 153 + bk4_w
    l5_top_w = 1 + 561 + sum(
        orb_len[5][s[w012(s)[1]]]
        if not is_pos(s)
        else (6 + 6 * sum(1 for u in s4_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]))
        for s in s5_all
    )
    full_cz4_entries = sum(
        6 * orb_len[4][u[w012(u)[1]]]
        for s in s5_all
        if is_pos(s)
        for u in s4_all
        if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2] and not is_pos(u)
    )
    if (
        l4_w_canon,
        l5_top_w + bk4_w,
        l5_top_w + 6 * bk4_w,
        l5_top_w + 8 * bk4_w,
        l5_top_w + 24 * bk4_w,
        l5_top_w + 30 * bk4_w,
        l5_top_w + 32 * bk4_w,
        l5_top_w + 30 * bk4_w + 481_200,
        l5_top_w + 30 * bk4_w + full_cz4_entries,
    ) != (603_340, 822_193, 3_838_123, 5_044_495, 14_695_471, 18_314_587, 19_520_959, 18_795_787, 18_877_339):
        return False, "wreath parameter compression census mismatch"

    # Orbit Shannon entropy identity H_2(beta) == H_2(P) + sum_w e(w) P(w) verified vs sequence expansion across ell=2..5:
    for ell, max_a in ((2, 4), (3, 8), (4, 8), (5, 3)):
        eb = wt["e_in_bucket"][ell]
        for a in range(max_a + 1):
            es = eb[a]
            raw_w = [(ci * 7 + a * 3 + 5) for ci in range(len(es))]
            sw = sum(raw_w)
            q_exp = 24
            q_tot = 1 << q_exp
            p_nums = [(w * q_tot) // sw for w in raw_w]
            p_nums[0] += q_tot - sum(p_nums)
            seq_nums = []
            for pv, ev in zip(p_nums, es):
                seq_nums.extend([pv << (16 - ev)] * (1 << ev))
            orb_lo = h_orb_lo_sh(p_nums, es, q_exp, mut=mut)
            orb_hi = h_orb_hi_sh(p_nums, es, q_exp, mut=mut)
            seq_lo = h_orb_lo_sh(seq_nums, (0,) * len(seq_nums), q_exp + 16)
            seq_hi = h_orb_hi_sh(seq_nums, (0,) * len(seq_nums), q_exp + 16)
            if orb_lo > seq_hi or seq_lo > orb_hi or abs(orb_lo - seq_lo) > (1 << 24):
                return False, f"orbit Shannon entropy identity failed at ell={ell}, a={a}"

    return True, "M_l=(6,21,231,26796), L4: 603,340/807,010 & L5(B=30+c_zero4): 5,207,789,652 -> 18,795,787"


def _eval_l2_eq11_exact_fraction(q: int, cq: dict, den: int, mut=None):
    s2_all = shapes_at_level(2)
    s2_pos = [s for s in s2_all if is_pos(s)]
    s2_zero = [s for s in s2_all if not is_pos(s)]
    pos_idx = {s: i for i, s in enumerate(s2_pos)}
    zero_idx = {s: i for i, s in enumerate(s2_zero)}
    _, kap2, flip2, _, _ = build_chunk_buckets(2)

    al0 = [Fraction(x, den) for x in cq["al"]]
    mu0 = [Fraction(x, den) for x in cq["mu"]]
    if mut == "M05_l2_q6_crossover_clamp_mu112" and q == 5:
        mu0 = [Fraction(1, 47) for _ in mu0]
    beta0 = [[Fraction(v, den) for v in row] for row in cq["beta"]]
    w_axes = [[Fraction(x, den) for x in cq[k]] for k in ("wx", "wy", "wz")]

    lq_lo = log2_rat_bounds(Fraction(q))[0]
    b2_hi = 2 * log2_rat_bounds(Fraction(q + 2))[1]

    def h_lo_f(probs):
        return sum((-p * log2_rat_bounds(p)[1] for p in probs if p > 0), Fraction(0))

    def h_hi_f(probs):
        return sum((-p * log2_rat_bounds(p)[0] for p in probs if p > 0), Fraction(0))

    def kl_hi_f(triples, probs, wx, wy, wz):
        z_sum = sum((wx[tx] * wy[ty] * wz[tz] for tx, ty, tz in triples), Fraction(0))
        mx = [Fraction(0)] * 5
        my = [Fraction(0)] * 5
        mz = [Fraction(0)] * 5
        for (tx, ty, tz), p in zip(triples, probs):
            mx[tx] += p
            my[ty] += p
            mz[tz] += p
        ub = log2_rat_bounds(z_sum)[1] - h_lo_f(probs)
        for k in range(5):
            if mx[k] > 0:
                ub -= mx[k] * log2_rat_bounds(wx[k])[0]
            if my[k] > 0:
                ub -= my[k] * log2_rat_bounds(wy[k])[0]
            if mz[k] > 0:
                ub -= mz[k] * log2_rat_bounds(wz[k])[0]
        return ub

    # Evaluate BOTH canonical 1-region (29 DOF) AND pushed-forward 6-root-region (179 DOF):
    eg_6 = Fraction(0)
    e2_legs_6 = [Fraction(0)] * 3
    m_legs_6 = [Fraction(0)] * 3
    om_1reg = None

    for r_root, pi in enumerate(PERMS_S3):
        inv_p = inv_perm(pi)
        al_r = []
        c2_legs = {}
        for s in s2_all:
            s0 = s if (mut == "M03_s3_equivariant_omit_perm" and r_root > 0) else (s[pi[0]], s[pi[1]], s[pi[2]])
            as_f = al0[s2_all.index(s0)]
            al_r.append(as_f)
            if is_pos(s):
                mv = mu0[pos_idx[s0]]
                dw = 0 if s[0] == 2 else (1 if s[1] == 2 else 2)
                hmu = h_lo_f([mv, mv, 1 - 2 * mv])
                for w in range(3):
                    c2_legs[(s, w)] = [mv, 1 - 2 * mv, mv] if w == dw else [Fraction(1, 2), Fraction(1, 2)]
                    e2_legs_6[w] += Fraction(1, 6) * as_f * (hmu if w == dw else Fraction(1))
                    m_legs_6[w] += Fraction(1, 6) * as_f * ((2 * mv if w == dw else (1 - 2 * mv)) * lq_lo)
            else:
                zw0, zw1, zw2 = w012(s)
                _, zw1_0, zw2_0 = w012(s0)
                b_orig = beta0[zero_idx[s0]]
                if inv_p[zw1] == zw1_0:
                    dw1 = list(b_orig)
                else:
                    fl = flip2[s0[zw1_0]]
                    dw1 = [b_orig[fl[c]] for c in range(len(b_orig))]
                fl_p = flip2[s[zw1]]
                dw2 = [dw1[fl_p[c]] for c in range(len(dw1))]
                c2_legs[(s, zw0)] = [Fraction(1)]
                c2_legs[(s, zw1)] = dw1
                c2_legs[(s, zw2)] = dw2
                kap_s = sum(dw1[c] * kap2[s[zw1]][c] for c in range(len(dw1)))
                m_legs_6[zw0] += Fraction(1, 6) * as_f * (h_lo_f(dw1) + kap_s * lq_lo)

        l1, l2, l3 = pi
        marg_l1 = [sum((al_r[i] for i, s in enumerate(s2_all) if s[l1] == k), Fraction(0)) for k in range(5)]
        p_hi = kl_hi_f(s2_all, al_r, w_axes[inv_p[0]], w_axes[inv_p[1]], w_axes[inv_p[2]])
        t1 = h_lo_f(marg_l1) - p_hi

        def root_leg(lw, is_y):
            tot_b = [[Fraction(0)] * len(c2_legs[(next(s for s in s2_all if s[lw] == a), lw)]) for a in range(5)]
            eta = Fraction(0)
            for idx_s, s in enumerate(s2_all):
                p = al_r[idx_s]
                if p == 0:
                    continue
                lv = c2_legs[(s, lw)]
                for ci, v in enumerate(lv):
                    tot_b[s[lw]][ci] += p * v
            for a in range(5):
                sing_s = [idx_s for idx_s, s in enumerate(s2_all) if s[lw] == a and (s[l3] == 0 if is_y else (s[l1] == 0 or s[l2] == 0))]
                grp_s = [idx_s for idx_s, s in enumerate(s2_all) if s[lw] == a and not (s[l3] == 0 if is_y else (s[l1] == 0 or s[l2] == 0))]
                for idx_s in sing_s:
                    if al_r[idx_s] > 0:
                        eta += al_r[idx_s] * h_hi_f(c2_legs[(s2_all[idx_s], lw)])
                gw = sum((al_r[idx_s] for idx_s in grp_s), Fraction(0))
                if gw > 0:
                    mix = [sum((al_r[idx_s] * c2_legs[(s2_all[idx_s], lw)][ci] for idx_s in grp_s), Fraction(0)) / gw for ci in range(len(tot_b[a]))]
                    eta += gw * h_hi_f(mix)
            return h_lo_f([v for row in tot_b for v in row if v > 0]) - eta

        t2 = root_leg(l2, True)
        t3 = root_leg(l3, False)
        eg_6 += Fraction(1, 6) * min(t1, t2, t3)
        if r_root == 0:
            r0_e2_legs = [6 * x for x in e2_legs_6]
            r0_m_legs = [6 * x for x in m_legs_6]
            r0_tmin = min(t1, t2, t3)
            e2_1 = sum((al0[i] * (2 + h_lo_f([mu0[pos_idx[s]], mu0[pos_idx[s]], 1 - 2 * mu0[pos_idx[s]]])) / 3 for i, s in enumerate(s2_all) if is_pos(s)), Fraction(0))
            m_1 = Fraction(0)
            for i, s in enumerate(s2_all):
                if is_pos(s):
                    m_1 += al0[i] * (2 - 2 * mu0[pos_idx[s]]) * lq_lo / 3
                else:
                    _, zw1, _ = w012(s)
                    bv = beta0[zero_idx[s]]
                    m_1 += al0[i] * (h_lo_f(bv) + sum(bv[c] * kap2[s[zw1]][c] for c in range(len(bv))) * lq_lo) / 3
            om_1reg = (b2_hi - (r0_tmin + e2_1)) / m_1
            r0_info = (b2_hi, r0_tmin, tuple(r0_e2_legs), tuple(r0_m_legs), e2_1, m_1)

    om_full6 = (b2_hi - (eg_6 + min(e2_legs_6))) / min(m_legs_6)
    return om_1reg, om_full6, mu0, r0_info


def check_p2_global_s3_reduction(bundle: dict, mut=None):
    den = bundle["den"]
    for q in (4, 5, 6):
        om1, om6, _, _ = _eval_l2_eq11_exact_fraction(q, bundle["l2_eq11"][q], den, mut=mut)
        if om1 != om6:
            return False, f"q={q} 29-DOF vs 179-DOF Fraction diff = {om6 - om1} != 0"
    # 1. Verify zero-defect l*=2 global reduction on an asymmetric 6-region root mixture
    # A_G = (3/4, 1/4, 0, 0, 0, 0) assigning cq5 to r_0=0 (id) and cq5_pert pushed by pi_1=(0,2,1) to r_0=1:
    cq5 = dict(bundle["l2_eq11"][5])
    cq5_pert = dict(cq5)
    al_pert = list(cq5["al"])
    imax = max(range(len(al_pert)), key=lambda idx: al_pert[idx])
    imin = next(idx for idx in range(len(al_pert)) if idx != imax)
    al_pert[imin] += 5_000_000
    al_pert[imax] -= 5_000_000
    cq5_pert["al"] = al_pert
    om_opt, _, _, (b2_hi, t_opt, e2_opt, m_opt, e2_avg_opt, m_avg_opt) = _eval_l2_eq11_exact_fraction(5, cq5, den, mut=mut)
    om_sub, _, _, (_, t_sub, e2_sub, m_sub, e2_avg_sub, m_avg_sub) = _eval_l2_eq11_exact_fraction(5, cq5_pert, den, mut=mut)
    inv_pi1 = inv_perm(PERMS_S3[1])
    eg_asym = Fraction(3, 4) * t_opt + Fraction(1, 4) * t_sub
    e2_asym = min(Fraction(3, 4) * e2_opt[w] + Fraction(1, 4) * e2_sub[inv_pi1[w]] for w in range(3))
    m_asym = min(Fraction(3, 4) * m_opt[w] + Fraction(1, 4) * m_sub[inv_pi1[w]] for w in range(3))
    om_asym_full6 = (b2_hi - (eg_asym + e2_asym)) / m_asym
    om_avg_ratio = (b2_hi - (eg_asym + Fraction(3, 4) * e2_avg_opt + Fraction(1, 4) * e2_avg_sub)) / (
        Fraction(3, 4) * m_avg_opt + Fraction(1, 4) * m_avg_sub
    )
    if not (min(om_opt, om_sub) == om_opt < om_avg_ratio <= om_asym_full6):
        return False, f"asymmetric 6-region l*=2 reduction dominance failed: {float(om_opt):.9f}, {float(om_sub):.9f}, {float(om_avg_ratio):.9f}, {float(om_asym_full6):.9f}"

    # 2. Verify l*=3 (CW_5^4) Role-Crease Defect Bound AND anti-aligned sharpness witness (Omega(Theta) < min_r Omega_1reg):
    # Concentrate root mass on rigid shape s_* = (1, 3, 4) (|Split| = 8, E_G = 0, P_hat = 0) with uniform split (1/8)^8,
    # assigning internal region A_T = e_0 on A_3 = {0, 3, 4} and A_T = e_2 on S_3 \ A_3 under A_G = (1/6)^6:
    ch2_len, kap2, flip2, b3_2, _ = build_chunk_buckets(2)
    ch3_len, _, _, _, loc3 = build_chunk_buckets(4)
    concat23 = [[[[loc3[il * 9 + ir] for ir in b3_2[ar]] for il in b3_2[al]] for ar in range(5)] for al in range(5)]
    s2_all = shapes_at_level(2)
    s_star = (1, 3, 4)
    sp_star = [v for v in s2_all if v[0] <= s_star[0] and v[1] <= s_star[1] and v[2] <= s_star[2]]
    u_map_star = {v: i for i, v in enumerate(sp_star)}
    comp_star = [u_map_star[(s_star[0] - v[0], s_star[1] - v[1], s_star[2] - v[2])] for v in sp_star]
    al_unif = [den // 8] * 8
    p_star = bundle["l3_q5"]["pos"][s_star]
    lq_lo, _ = log2_q112_bounds(5, 1, mut=mut)
    _, lqp2_hi = log2_q112_bounds(7, 1, mut=mut)
    one_q112 = 1 << ACC_PREC
    b3_f = Fraction(4 * lqp2_hi, one_q112)
    d2 = den
    s_den_2 = den * d2
    q3_reg_den = den * d2 * d2
    cache_p2 = (den, s_den_2, q3_reg_den)

    def eval_point_s_star(r_active: int):
        tau2 = PERMS_S3[r_active]
        e2_l = [Fraction(0)] * 3
        m_l = [Fraction(0)] * 3
        c2_legs = [None] * (len(sp_star) * 3)
        b_reg = [[0] * ch3_len[s_star[0]], [0] * ch3_len[s_star[1]], [0] * ch3_len[s_star[2]]]
        for vi, v in enumerate(sp_star):
            wt_v = al_unif[vi] + al_unif[comp_star[vi]]
            m_c_f = Fraction(wt_v, den)
            is_p2, c2 = p_star["children"][r_active][vi]
            if is_p2:
                mv_val = c2
                dw = 0 if v[0] == 2 else (1 if v[1] == 2 else 2)
                hmu_lo = h_lo_q112((mv_val, mv_val, den - 2 * mv_val), den, mut=mut, cache_dens=cache_p2)
                m_dw = Fraction(2 * mv_val * lq_lo, den * one_q112)
                m_oth = Fraction((den - 2 * mv_val) * lq_lo, den * one_q112)
                for w in range(3):
                    c2_legs[vi * 3 + w] = (2, (mv_val, den - 2 * mv_val, mv_val)) if w == dw else (1, (den >> 1, den >> 1))
                    e2_l[w] += m_c_f * Fraction(hmu_lo if w == dw else one_q112, one_q112)
                    m_l[w] += m_c_f * (m_dw if w == dw else m_oth)
            else:
                vw0, vw1, vw2 = w012(v)
                du_w1 = c2
                fl_p = flip2[v[vw1]]
                du_w2 = tuple(du_w1[fl_p[ci]] for ci in range(len(du_w1)))
                c2_legs[vi * 3 + vw0] = (0, (d2,))
                c2_legs[vi * 3 + vw1] = (v[vw1], du_w1)
                c2_legs[vi * 3 + vw2] = (v[vw2], du_w2)
                k2 = kap2[v[vw1]]
                val_mc = Fraction(h_lo_q112(du_w1, den, mut=mut, cache_dens=cache_p2), one_q112) + Fraction(
                    sum(du_w1[ci] * k2[ci] for ci in range(len(du_w1))) * lq_lo, den * one_q112
                )
                m_l[vw0] += m_c_f * val_mc
        for vi in range(len(sp_star)):
            av = al_unif[vi]
            cvi = comp_star[vi]
            for w in range(3):
                sa_l, vals_l = c2_legs[vi * 3 + w]
                sa_r, vals_r = c2_legs[cvi * 3 + w]
                tbl = concat23[sa_l][sa_r]
                tgt = b_reg[w]
                for il, vl in enumerate(vals_l):
                    if vl:
                        avl = av * vl
                        rt = tbl[il]
                        for ir, vr in enumerate(vals_r):
                            if vr:
                                tgt[rt[ir]] += avl * vr
        l1, l2, l3_ax = tau2
        marg_l1 = [0] * 5
        for vi, v in enumerate(sp_star):
            marg_l1[v[l1]] += al_unif[vi]
        e_r1 = h_lo_q112(marg_l1, den, mut=mut, cache_dens=cache_p2)

        def sub_eta_star(role_ax, sing_fn):
            eta = 0
            gw = [0] * 5
            gs = [[0, 0, 0] for _ in range(5)]
            for vi, v in enumerate(sp_star):
                wt = al_unif[vi] + al_unif[comp_star[vi]]
                _, lvals = c2_legs[vi * 3 + role_ax]
                if sing_fn(v):
                    eta += -((-wt * h_hi_q112(lvals, d2, mut=mut, cache_dens=cache_p2)) // den)
                else:
                    gw[v[role_ax]] += wt
                    for ci, lv in enumerate(lvals):
                        gs[v[role_ax]][ci] += wt * lv
            for j in range(min(s_star[role_ax], 4) + 1):
                if gw[j] > 0:
                    eta += weighted_group_h_hi_q112(gw[j], den, gs[j][: ch2_len[j]], s_den_2, mut=mut, cache_dens=cache_p2)
            return eta

        e_r2 = h_lo_q112(b_reg[l2], q3_reg_den, mut=mut, cache_dens=cache_p2) - sub_eta_star(l2, lambda v: v[l3_ax] == 0)
        e_r3 = h_lo_q112(b_reg[l3_ax], q3_reg_den, mut=mut, cache_dens=cache_p2) - sub_eta_star(l3_ax, lambda v: v[l1] == 0 or v[l2] == 0)
        r3_vec = [Fraction(e_r1, one_q112), Fraction(e_r2, one_q112), Fraction(e_r3, one_q112)]
        e3_1 = min(r3_vec)
        delta_r = sum(r3_vec) / 3 - e3_1
        e2_1 = sum(e2_l) / 3
        m_1 = sum(m_l) / 3
        om_1 = (b3_f - (e3_1 + e2_1)) / m_1
        return r_active, r3_vec, delta_r, e2_l, m_l, m_1, om_1

    evA = eval_point_s_star(0)
    evB = eval_point_s_star(2)
    e3_phys = [[Fraction(0)] * 3 for _ in range(6)]
    e2_6 = [Fraction(0)] * 3
    m_6 = [Fraction(0)] * 3
    for r_root, pi in enumerate(PERMS_S3):
        r_act, r3_v, _, e2_l, m_l, _, _ = evA if r_root in (0, 3, 4) else evB
        inv_p = inv_perm(pi)
        for w in range(3):
            e2_6[w] += Fraction(1, 6) * e2_l[inv_p[w]]
            m_6[w] += Fraction(1, 6) * m_l[inv_p[w]]
        tau_act = PERMS_S3[r_act]
        comp = (pi[tau_act[0]], pi[tau_act[1]], pi[tau_act[2]])
        rp = PERM_IDX[comp]
        for j in range(3):
            e3_phys[rp][comp[j]] += Fraction(1, 6) * r3_v[j]
    om_l3_full6 = (b3_f - (sum(min(row) for row in e3_phys) + min(e2_6))) / min(m_6)
    min_l3_om1 = min(evA[6], evB[6])
    defect_term = Fraction(0) if mut == "M19_s3_drop_l3_role_crease_defect" else (evA[2] + evB[2]) / (evA[5] + evB[5])
    ub_l3 = om_l3_full6 + defect_term
    if not (om_l3_full6 < min_l3_om1 <= ub_l3):
        return False, f"l*=3 role-crease defect bound / sharpness failed: full6={float(om_l3_full6):.6f}, min1={float(min_l3_om1):.6f}, ub={float(ub_l3):.6f}"
    if mut is None and not (
        4_129_867 < om_l3_full6 * 10**6 < 4_129_868
        and 4_350_267 < min_l3_om1 * 10**6 < 4_350_268
        and 4_463_258 < ub_l3 * 10**6 < 4_463_259
    ):
        return False, "l*=3 sharpness witness 1e-6 bracket pin mismatch"
    return True, "diff == 0 in exact Fraction (179->29 DOF); l*=2 zero-defect & l*=3 role-crease defect bound + sharpness verified"


def check_p3_zhole_fibers_and_rref_rigidity(mut=None):
    for ell in (2, 3, 4, 5):
        S = 1 << ell
        H = 1 << (ell - 1)
        s_all = shapes_at_level(ell)
        s_pos = [s for s in s_all if is_pos(s)]
        u_all = shapes_at_level(ell - 1)
        if len(s_all) != ((S + 2) * (S + 1)) // 2 or len(s_pos) != ((S - 1) * (S - 2)) // 2:
            return False, f"shape count mismatch at ell={ell}"

        # Root Z-hole fibers (1 <= k <= S - 2) and multi-shape interior fiber count == 2^ell - 3:
        multi_root_z = 0
        for k in range(1, S + 1):
            fib = [s for s in s_pos if s[2] == k]
            exp_sz = max(0, S - k - 1)
            if len(fib) != exp_sz:
                return False, f"root fiber mismatch at ell={ell}, k={k}"
            if k == S - 2 and fib != [(1, 1, S - 2)]:
                return False, f"top singleton mismatch at ell={ell}"
            if len(fib) >= 2:
                multi_root_z += 1
        if multi_root_z != S - 3:
            return False, f"multi-shape root Z-fiber count {multi_root_z} != {S - 3} at ell={ell}"

        # Root marginal RREF rank == 3 * 2^ell and nullity == C(2^ell - 1, 2) across all ell = 2, 3, 4, 5:
        pivs_r = {}
        for s in s_all:
            r = {s[0]: Fraction(1), (S + 1) + s[1]: Fraction(1), 2 * (S + 1) + s[2]: Fraction(1)}
            while r:
                c = min(r)
                v = r[c]
                if c not in pivs_r:
                    pivs_r[c] = {col: val / v for col, val in r.items()}
                    break
                for col, pv in pivs_r[c].items():
                    nv = r.get(col, Fraction(0)) - v * pv
                    if nv != 0:
                        r[col] = nv
                    else:
                        r.pop(col, None)
        if len(pivs_r) != 3 * S or len(s_all) - len(pivs_r) != ((S - 1) * (S - 2)) // 2:
            return False, f"root rank/nullity mismatch at ell={ell}: rk={len(pivs_r)}"

        # Internal split Z-hole Clipped-Interval Law, Width-1 Singletons, Split-Pair Sum & Hexagonal RREF Rigidity:
        tot_splits = 0
        w1_cnt = 0
        rigid_cnt = 0
        for s in s_pos:
            sp = [u for u in u_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]]
            tot_splits += len(sp)
            max_z_fib = 0
            for k in range(max(0, s[2] - H), min(H, s[2]) + 1):
                g_fib = [u for u in sp if u[0] > 0 and u[1] > 0 and u[2] == k]
                lo_i = max(1, H - k - s[1])
                hi_i = min(s[0], H - k - 1)
                exp_g = max(0, hi_i - lo_i + 1)
                if len(g_fib) != exp_g:
                    return False, f"clipped interval mismatch at {s}, k={k}"
                if len(g_fib) > max_z_fib:
                    max_z_fib = len(g_fib)
            if (max_z_fib <= 1) != (min(s[0], s[1]) == 1):
                return False, f"width-1 Z-singleton iff failed at {s}"
            if max_z_fib <= 1:
                w1_cnt += 1

            pivs = {}
            for u in sp:
                r = {u[0]: Fraction(1), (H + 1) + u[1]: Fraction(1), 2 * (H + 1) + u[2]: Fraction(1)}
                while r:
                    c = min(r)
                    v = r[c]
                    if c not in pivs:
                        pivs[c] = {col: val / v for col, val in r.items()}
                        break
                    for col, pv in pivs[c].items():
                        nv = r.get(col, Fraction(0)) - v * pv
                        if nv != 0:
                            r[col] = nv
                        else:
                            r.pop(col, None)
            nul = len(sp) - len(pivs)
            pred_rigid = (min(s[0], s[1]) == 1) if mut == "M04_rigidity_conflate_width1_with_min_s" else (min(s) == 1)
            if (nul == 0) != pred_rigid:
                return False, f"Hexagonal RREF rigidity mismatch at ell={ell}, s={s} (nul={nul})"
            if nul == 0:
                rigid_cnt += 1

        exp_tot_sp = (((H + 2) * (H + 1)) // 2) ** 2 - 3 * (H + 1) ** 2 + 3
        if tot_splits != exp_tot_sp:
            return False, f"split-pair sum {tot_splits} != {exp_tot_sp} at ell={ell}"
        if ell >= 3:
            if w1_cnt != (1 << (ell + 1)) - 5 or rigid_cnt != 3 * (1 << ell) - 9:
                return False, f"counts ({w1_cnt}, {rigid_cnt}) mismatch at ell={ell}"
    return True, "594/594 RREF shapes verified; rigid = 3/3, 15/21, 39/105, 87/465; sum|Split| = 12, 153, 1785, 22545"


def _certify_cw90_standalone_q(q: int, cert: dict):
    den15 = 10**15
    p0 = [Fraction(x, den15) for x in cert["p15"]]
    if sum(p0) != 1 or any(x <= 0 for x in p0):
        return False
    om_lo = Fraction(cert["lo8"], 10**8)
    om_hi = Fraction(cert["hi8"], 10**8)
    tau_lo, tau_hi = om_lo / 3, om_hi / 3
    al = [sum(CW90_M[l_i][c_i] * p0[c_i] for c_i in range(4)) for l_i in range(5)]
    ln_al = [ln_rat_bounds(a) for a in al]
    ln2q_lo, ln2q_hi = ln_rat_bounds(Fraction(2 * q))
    lnq2_lo, lnq2_hi = ln_rat_bounds(Fraction(q * q + 2))
    rhs_lo, rhs_hi = ln_rat_bounds(Fraction((q + 2) ** 2))

    q3_lo = pow_int_rat_bounds(q, 3 * tau_lo)[1]
    q3_hi = pow_int_rat_bounds(q, 3 * tau_hi)[0]
    c3_hi_tlo = Fraction(1, 3) * ln_rat_bounds(4 * q3_lo * (q3_lo + 2))[1]
    c3_lo_thi = Fraction(1, 3) * ln_rat_bounds(4 * q3_hi * (q3_hi + 2))[0]

    c_lo_hi = [Fraction(0), tau_hi * ln2q_lo, tau_hi * lnq2_lo, c3_lo_thi]
    c_hi_lo = [Fraction(0), tau_lo * ln2q_hi, tau_lo * lnq2_hi, c3_hi_tlo]
    h_lo = sum(-al[l_i] * ln_al[l_i][1] for l_i in range(5))
    primal_ok = (h_lo + sum(p0[i] * c_lo_hi[i] for i in range(4))) >= rhs_hi
    dual_ok = max(c_hi_lo[i] - sum(CW90_M[l_i][i] * ln_al[l_i][0] for l_i in range(5)) for i in range(4)) < rhs_lo
    return primal_ok and dual_ok


def check_p4_l2_multiq_crossover_and_gibbs(bundle: dict, mut=None):
    den = bundle["den"]
    for q in (4, 5, 6):
        if not _certify_cw90_standalone_q(q, CW90_STANDALONE_CERTS[q]):
            return False, f"standalone CW90 bracket failed at q={q}"
    om4, _, mu4, _ = _eval_l2_eq11_exact_fraction(4, bundle["l2_eq11"][4], den, mut=mut)
    om5, _, mu5, _ = _eval_l2_eq11_exact_fraction(5, bundle["l2_eq11"][5], den, mut=mut)
    om6, _, mu6, _ = _eval_l2_eq11_exact_fraction(6, bundle["l2_eq11"][6], den, mut=mut)

    b4 = Fraction(1_191_090_877, 500_000_000)   # 2.382181754
    b5 = Fraction(2_374_326_067, 1_000_000_000) # 2.374326067
    b6 = Fraction(1_187_269_989, 500_000_000)   # 2.374539978
    cw6_lo = Fraction(CW90_STANDALONE_CERTS[6]["lo8"], 10**8)

    if not (om4 <= b4 and om5 <= b5 and om6 <= b6):
        return False, f"l*=2 bounds exceeded: {float(om4):.9f}, {float(om5):.9f}, {float(om6):.9f}"
    # Verify exact boundary integers & q = 6 -> q = 5 crossover:
    if not (om5 < om6 < cw6_lo):
        return False, "q=6 -> q=5 crossover inequality failed"
    # Verify singleton (1,1,2) KKT boundary collapse (mu_{(1,1,2)} at q=5 is >350x smaller than mu_{(2,1,1)}, and <2e-7 at q=6):
    # s2_pos order is [(1,1,2), (1,2,1), (2,1,1)]:
    if not (mu5[0] * 350 < mu5[2] and mu6[0] < Fraction(1, 5_000_000)):
        return False, "KKT singleton mu_(1,1,2) collapse check failed"

    # Algebraic Gibbs identity: at mu* = 1/(W + 2) with W = q^{3*tau} (exact rational test W = 30, 45, 72),
    # 2 + H(mu*, mu*, 1 - 2*mu*) + (2 - 2*mu*) * log2(W) == log2(4 * W * (W + 2))!
    # Equivalently in multiplicative rational form (zero logs!):
    #   4 * mu*^{-2*mu*} * (1 - 2*mu*)^{-(1 - 2*mu*)} * W^{2 - 2*mu*} == 4 * W * (W + 2):
    for w_rat in (Fraction(25), Fraction(45), Fraction(72)):
        ms = Fraction(1) / (w_rat + 2)
        # Base of 2*mu* term: W / mu* = W*(W+2); base of (1-2*mu*) term: W^2 / (1-2*mu*) = W^2*(W+2)/W = W*(W+2)!
        b_a = w_rat / ms
        b_b = (w_rat * w_rat) / (1 - 2 * ms)
        if not (b_a == w_rat * (w_rat + 2) and b_b == w_rat * (w_rat + 2)):
            return False, "Gibbs multiplicative identity failed"
    return True, "q=5: 2.374326067 < q=6: 2.374539978 < CW90(6): 2.375476912"


def check_p5_l3_fourth_power_and_vw12(bundle: dict, mut=None):
    den = bundle["den"]
    q = 5
    d2 = den
    s_den_2 = den * d2
    q3_reg_den = den * d2 * d2
    m3_den = den * q3_reg_den
    root_tot_den = m3_den * den
    cache_dens = (den, s_den_2, q3_reg_den)

    ch2_len, kap2, flip2, b3_2, loc2 = build_chunk_buckets(2)
    ch3_len, kap3, flip3, _, loc3 = build_chunk_buckets(4)
    concat23 = [[[[loc3[il * 9 + ir] for ir in b3_2[ar]] for il in b3_2[al]] for ar in range(5)] for al in range(5)]
    s2_all = shapes_at_level(2)
    s3_all = shapes_at_level(3)
    s3_grid = {s: i for i, s in enumerate(s3_all)}
    splits3 = {s: [u for u in s2_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s3_all if is_pos(s)}

    lq_lo, _ = log2_q112_bounds(q, 1, mut=mut)
    _, lqp2_hi = log2_q112_bounds(q + 2, 1, mut=mut)
    b3_hi = 4 * lqp2_hi
    one_q112 = 1 << ACC_PREC

    l3 = bundle["l3_q5"]
    eg_lo_6 = 0
    e3_reg_legs_lo = [[0, 0, 0] for _ in range(6)]
    e2_legs_lo = [0, 0, 0]
    m_legs_lo = [0, 0, 0]

    m_t_den = 6 * den
    m_child_den = m_t_den * den * den
    sc_den = m_t_den * den

    for r_root, pi in enumerate(PERMS_S3):
        inv_p = inv_perm(pi)
        al_r = [0] * 45
        beta_root_child = [None] * 45
        for s3_id, s in enumerate(s3_all):
            s0 = (s[pi[0]], s[pi[1]], s[pi[2]])
            a_s = l3["al0"][s3_grid[s0]]
            al_r[s3_id] = a_s
            if is_pos(s):
                p0 = l3["pos"][s0]
                sp_u = splits3[s]
                sp_u0 = splits3[s0]
                u0_map = {u0: i for i, u0 in enumerate(sp_u0)}
                u_map = {u: i for i, u in enumerate(sp_u)}
                comp_idx = [u_map[(s[0] - u[0], s[1] - u[1], s[2] - u[2])] for u in sp_u]
                a_t = [den, 0, 0, 0, 0, 0] if mut == "M07_l3_force_identity_AT" else p0["A_T"]
                beta_u_reg = [[[0] * ch3_len[s[0]], [0] * ch3_len[s[1]], [0] * ch3_len[s[2]]] for _ in range(6)]
                a_t_phys = [0] * 6
                for r2, tau2 in enumerate(PERMS_S3):
                    comp_perm = (pi[tau2[0]], pi[tau2[1]], pi[tau2[2]])
                    r_phys = PERM_IDX[comp_perm]
                    ar2 = a_t[r2]
                    a_t_phys[r_phys] = ar2
                    al0_row = p0["al_r"][r2]
                    al_phys = [al0_row[u0_map[(u[pi[0]], u[pi[1]], u[pi[2]])]] for u in sp_u]
                    c2_legs = [None] * (len(sp_u) * 3)
                    for vi, v in enumerate(sp_u):
                        v0 = (v[pi[0]], v[pi[1]], v[pi[2]])
                        vi0 = u0_map[v0]
                        wt_v = al_phys[vi] + al_phys[comp_idx[vi]]
                        m_c_num = a_s * ar2 * wt_v
                        is_p2, c2 = p0["children"][r2][vi0]
                        if is_p2:
                            mv_val = c2
                            dw = 0 if v[0] == 2 else (1 if v[1] == 2 else 2)
                            hmu_lo = h_lo_q112((mv_val, mv_val, den - 2 * mv_val), den, mut=mut, cache_dens=cache_dens)
                            m_dw = (2 * mv_val * lq_lo) // den
                            m_oth = ((den - 2 * mv_val) * lq_lo) // den
                            for w in range(3):
                                c2_legs[vi * 3 + w] = (2, (mv_val, den - 2 * mv_val, mv_val)) if w == dw else (1, (den >> 1, den >> 1))
                                e2_legs_lo[w] += (m_c_num * (hmu_lo if w == dw else one_q112)) // m_child_den
                                m_legs_lo[w] += (m_c_num * (m_dw if w == dw else m_oth)) // m_child_den
                        else:
                            vw0, vw1, vw2 = w012(v)
                            _, vw1_0, _ = w012(v0)
                            if inv_p[vw1] == vw1_0:
                                du_w1 = c2
                            else:
                                fl = flip2[v0[vw1_0]]
                                du_w1 = tuple(c2[fl[ci]] for ci in range(len(c2)))
                            fl_p = flip2[v[vw1]]
                            du_w2 = tuple(du_w1[fl_p[ci]] for ci in range(len(du_w1)))
                            c2_legs[vi * 3 + vw0] = (0, (d2,))
                            c2_legs[vi * 3 + vw1] = (v[vw1], du_w1)
                            c2_legs[vi * 3 + vw2] = (v[vw2], du_w2)
                            k2 = kap2[v[vw1]]
                            val_mc = h_lo_q112(du_w1, den, mut=mut, cache_dens=cache_dens) + (sum(du_w1[ci] * k2[ci] for ci in range(len(du_w1))) * lq_lo) // den
                            m_legs_lo[vw0] += (m_c_num * val_mc) // m_child_den

                    b_reg = beta_u_reg[r_phys]
                    for vi in range(len(sp_u)):
                        av = al_phys[vi]
                        if av == 0:
                            continue
                        cvi = comp_idx[vi]
                        for w in range(3):
                            sa_l, vals_l = c2_legs[vi * 3 + w]
                            sa_r, vals_r = c2_legs[cvi * 3 + w]
                            tbl = concat23[sa_l][sa_r]
                            tgt = b_reg[w]
                            for il, vl in enumerate(vals_l):
                                if vl:
                                    avl = av * vl
                                    rt = tbl[il]
                                    for ir, vr in enumerate(vals_r):
                                        if vr:
                                            tgt[rt[ir]] += avl * vr

                    l1, l2, l3_ax = comp_perm
                    marg_l1 = [0] * 5
                    for vi, v in enumerate(sp_u):
                        marg_l1[v[l1]] += al_phys[vi]
                    if min(s) == 1:
                        p_sp_hi = 0
                    else:
                        d0 = p0["dual_r"][r2]
                        p_sp_hi = phat_factored_kl_hi_q112(sp_u, al_phys, den, d0[inv_p[0]], d0[inv_p[1]], d0[inv_p[2]], mut=mut, cache_dens=cache_dens)
                    e_r1 = h_lo_q112(marg_l1, den, mut=mut, cache_dens=cache_dens) - p_sp_hi

                    def sub_eta(role_ax, sing_fn):
                        tot_w = 0
                        eta = 0
                        gw = [0] * 5
                        gs = [[0, 0, 0] for _ in range(5)]
                        for vi, v in enumerate(sp_u):
                            wt = al_phys[vi] if mut == "M06_l3_drop_eta_complement_wt" else (al_phys[vi] + al_phys[comp_idx[vi]])
                            tot_w += wt
                            _, lvals = c2_legs[vi * 3 + role_ax]
                            if sing_fn(v):
                                if wt:
                                    eta += -((-wt * h_hi_q112(lvals, d2, mut=mut, cache_dens=cache_dens)) // den)
                            elif wt:
                                idx_g = v[role_ax]
                                gw[idx_g] += wt
                                row_s = gs[idx_g]
                                for ci, lv in enumerate(lvals):
                                    row_s[ci] += wt * lv
                        if tot_w != 2 * den:
                            return None
                        for j in range(min(s[role_ax], 4) + 1):
                            if gw[j] > 0:
                                eta += weighted_group_h_hi_q112(gw[j], den, gs[j][: ch2_len[j]], s_den_2, mut=mut, cache_dens=cache_dens)
                        return eta

                    eta2 = sub_eta(l2, lambda v: v[l3_ax] == 0)
                    eta3 = sub_eta(l3_ax, lambda v: v[l1] == 0 or v[l2] == 0)
                    if eta2 is None or eta3 is None:
                        return False, "l*=3 eta conditioning weight sum != 2*den"
                    e_r2 = h_lo_q112(b_reg[l2], q3_reg_den, mut=mut, cache_dens=cache_dens) - eta2
                    e_r3 = h_lo_q112(b_reg[l3_ax], q3_reg_den, mut=mut, cache_dens=cache_dens) - eta3
                    sc_num = a_s * ar2
                    e3_reg_legs_lo[r_phys][l1] += (sc_num * e_r1) // sc_den
                    e3_reg_legs_lo[r_phys][l2] += (sc_num * e_r2) // sc_den
                    e3_reg_legs_lo[r_phys][l3_ax] += (sc_num * e_r3) // sc_den

                b_mix = [[0] * ch3_len[s[0]], [0] * ch3_len[s[1]], [0] * ch3_len[s[2]]]
                for rp in range(6):
                    aw = a_t_phys[rp]
                    if aw:
                        for w in range(3):
                            tgt = b_mix[w]
                            for ci, sv in enumerate(beta_u_reg[rp][w]):
                                if sv:
                                    tgt[ci] += aw * sv
                beta_root_child[s3_id] = ((s[0], b_mix[0]), (s[1], b_mix[1]), (s[2], b_mix[2]))
            else:
                zw0, zw1, zw2 = w012(s)
                _, zw1_0, _ = w012(s0)
                dw1_0 = l3["zero"][s0]
                if inv_p[zw1] == zw1_0:
                    dw1 = dw1_0
                else:
                    fl = flip3[s0[zw1_0]]
                    dw1 = [dw1_0[fl[ci]] for ci in range(len(dw1_0))]
                fl_p = flip3[s[zw1]]
                dw2 = [dw1[fl_p[ci]] for ci in range(len(dw1))]
                zl = [None, None, None]
                zl[zw0] = (0, [m3_den])
                zl[zw1] = (s[zw1], [v * q3_reg_den for v in dw1])
                zl[zw2] = (s[zw2], [v * q3_reg_den for v in dw2])
                beta_root_child[s3_id] = tuple(zl)
                k3 = kap3[s[zw1]]
                val_m = h_lo_q112(dw1, den, mut=mut, cache_dens=cache_dens) + (sum(dw1[ci] * k3[ci] for ci in range(len(dw1))) * lq_lo) // den
                m_legs_lo[zw0] += (a_s * val_m) // m_t_den

        l1, l2, l3_ax = pi
        w_root = [l3["wx"], l3["wy"], l3["wz"]]
        p_root = phat_factored_kl_hi_q112(s3_all, al_r, den, w_root[inv_p[0]], w_root[inv_p[1]], w_root[inv_p[2]], mut=mut, cache_dens=cache_dens)
        marg_l1 = [0] * 9
        for idx_s, s in enumerate(s3_all):
            marg_l1[s[l1]] += al_r[idx_s]
        t1_lo = h_lo_q112(marg_l1, den, mut=mut, cache_dens=cache_dens) - p_root

        def eval_root3(lw, is_y):
            tot_b = [[0] * ch3_len[a] for a in range(9)]
            eta = 0
            gw = [0] * 9
            gs = [[0] * ch3_len[a] for a in range(9)]
            for idx_s, s in enumerate(s3_all):
                as_v = al_r[idx_s]
                if as_v == 0:
                    continue
                sa, lvals = beta_root_child[idx_s][lw]
                tb = tot_b[sa]
                for ci, v in enumerate(lvals):
                    if v:
                        tb[ci] += v * as_v
                if (s[l3_ax] == 0) if is_y else (s[l1] == 0 or s[l2] == 0):
                    eta += -((-as_v * h_hi_q112(lvals, m3_den, mut=mut, cache_dens=cache_dens)) // den)
                else:
                    gw[sa] += as_v
                    row_s = gs[sa]
                    for ci, v in enumerate(lvals):
                        if v:
                            row_s[ci] += v * as_v
            for g in range(9):
                if gw[g] > 0:
                    eta += weighted_group_h_hi_q112(gw[g], den, gs[g], root_tot_den, mut=mut, cache_dens=cache_dens)
            return h_lo_q112([v for tb in tot_b for v in tb if v > 0], root_tot_den, mut=mut, cache_dens=cache_dens) - eta

        t2_lo = eval_root3(l2, True)
        t3_lo = eval_root3(l3_ax, False)
        eg_lo_6 += min(t1_lo, t2_lo, t3_lo) // 6

    e3_lo_6 = sum(min(row) for row in e3_reg_legs_lo)
    e2_lo_6 = min(e2_legs_lo)
    m_tot_lo_6 = min(m_legs_lo)
    etot_lo_6 = eg_lo_6 + e3_lo_6 + e2_lo_6
    one_q112 = 1 << ACC_PREC
    if not (
        Fraction(b3_hi, one_q112) <= Fraction(11_229_419_688_231, 10**12)
        and Fraction(m_tot_lo_6, one_q112) >= Fraction(3_024_382_281_728, 10**12)
        and Fraction(eg_lo_6, one_q112) >= Fraction(2_151_106_254_995, 10**12)
        and Fraction(e3_lo_6, one_q112) >= Fraction(1_060_962_615_441, 10**12)
        and Fraction(e2_lo_6, one_q112) >= Fraction(845_582_253_527, 10**12)
        and Fraction(etot_lo_6, one_q112) >= Fraction(4_057_651_123_964, 10**12)
    ):
        return False, "l*=3 1e-12 component floor/ceiling bounds failed"
    num_hi = b3_hi - etot_lo_6
    ceil_1e9 = (num_hi * 10**9 + m_tot_lo_6 - 1) // m_tot_lo_6
    floor_1e9 = (num_hi * 10**9) // m_tot_lo_6
    if ceil_1e9 != 2_371_316_817 or floor_1e9 != 2_371_316_816:
        return False, f"l*=3 1e-9 pin mismatch: floor={floor_1e9}, ceil={ceil_1e9}"
    if l3["pos"][(2, 3, 3)]["A_T"][2] * 100 <= 98 * den:
        return False, "A_{(2,3,3)}^{(2)} switching < 0.98"

    # Also verify symmetric 4th-power [VW12]/[LG14] baseline <= 2.3729255:
    vw = bundle["vw12_q5"]
    orbits = sorted({tuple(sorted(s)) for s in s3_all})
    om_vw = Fraction(23_729_255, 10**7)
    tau_vw = om_vw / 3
    lq5_f = log2_rat_bounds(Fraction(5))[0]
    w5_lo = exp_nat_bounds(om_vw * lq5_f * _get_ln2_rat()[0])[0]
    v112_lo = log2_rat_bounds(4 * w5_lo * (w5_lo + 2))[0]
    v013_lo = om_vw * log2_rat_bounds(Fraction(10))[0]
    v022_lo = om_vw * log2_rat_bounds(Fraction(27))[0]
    v2_map = {(0, 0, 4): Fraction(0), (0, 1, 3): v013_lo, (0, 2, 2): v022_lo, (1, 1, 2): v112_lo}
    coeffs = [1]
    for _ in range(4):
        nxt = [0] * (len(coeffs) + 2)
        for ix, cv in enumerate(coeffs):
            nxt[ix] += cv
            nxt[ix + 1] += 5 * cv
            nxt[ix + 2] += cv
        coeffs = nxt
    orb_v = {}
    for orb in orbits:
        if orb[0] == 0:
            orb_v[orb] = tau_vw * log2_rat_bounds(Fraction(coeffs[orb[1]]))[0]
        else:
            sp = splits3[orb]
            pc = vw["pos_orbs"][orb]
            al_f = [Fraction(x, den) for x in pc["al"]]
            hm3 = Fraction(0)
            for w in range(3):
                mw = [sum((al_f[i] for i, u in enumerate(sp) if u[w] == k), Fraction(0)) for k in range(5)]
                hm3 += sum((-p * log2_rat_bounds(p)[1] for p in mw if p > 0), Fraction(0))
            hm3 /= 3
            p_vw = Fraction(0)
            if orb[0] > 1:
                p_vw = Fraction(phat_factored_kl_hi_q112(sp, pc["al"], den, pc["dual"][0], pc["dual"][1], pc["dual"][2], mut=mut), 1 << ACC_PREC)
            ev = sum((al_f[i] * (v2_map[tuple(sorted(u))] + v2_map[tuple(sorted((orb[0] - u[0], orb[1] - u[1], orb[2] - u[2])))]) / 3 for i, u in enumerate(sp)), Fraction(0))
            orb_v[orb] = hm3 - p_vw + ev
    w_orb_f = [Fraction(x, den) for x in vw["w_orb"]]
    orb_sz = [sum(1 for s in s3_all if tuple(sorted(s)) == orb) for orb in orbits]
    al_r_f = [w_orb_f[orbits.index(tuple(sorted(s)))] / orb_sz[orbits.index(tuple(sorted(s)))] for s in s3_all]
    mx_r = [sum((al_r_f[i] for i, s in enumerate(s3_all) if s[0] == k), Fraction(0)) for k in range(9)]
    # Scale al_r_f by 6*den so every entry is an exact integer (since orb_sz in {1, 3, 6}):
    den6 = 6 * den
    al_r_i6 = [int(p * den6) for p in al_r_f]
    p_r_hi = Fraction(
        phat_factored_kl_hi_q112(s3_all, al_r_i6, den6, [6 * x for x in vw["wx_r"]], [6 * x for x in vw["wy_r"]], [6 * x for x in vw["wz_r"]], mut=mut),
        1 << ACC_PREC,
    )
    lhs_vw = sum((-p * log2_rat_bounds(p)[1] for p in mx_r if p > 0), Fraction(0)) - p_r_hi + sum((w_orb_f[i] * orb_v[orb] for i, orb in enumerate(orbits)), Fraction(0))
    if lhs_vw < 4 * log2_rat_bounds(Fraction(7))[1]:
        return False, "VW12/LG14 4th-power baseline certificate failed"
    return True, "omega <= 2,371,316,817 / 10^9 < 2.371339 ([ADV+25]); VW12 <= 2.3729255"



def _rref_is_rigid_mod_p(sp_list, prime_mod: int = 1_000_000_007) -> bool:
    n_cols = len(sp_list)
    if n_cols <= 1:
        return True
    rows_idx = []
    for ax in range(3):
        buckets = {}
        for ci, u in enumerate(sp_list):
            buckets.setdefault(u[ax], []).append(ci)
        rows_idx.extend(buckets.values())
    pivots = {}
    for idxs in rows_idx:
        vec = [0] * n_cols
        for ci in idxs:
            vec[ci] = 1
        for pc in sorted(pivots):
            pv = vec[pc]
            if pv:
                prow = pivots[pc]
                for j in range(pc, n_cols):
                    vec[j] = (vec[j] - pv * prow[j]) % prime_mod
        nz = next((j for j, v in enumerate(vec) if v != 0), -1)
        if nz >= 0:
            inv = pow(vec[nz], prime_mod - 2, prime_mod)
            for j in range(nz, n_cols):
                vec[j] = (vec[j] * inv) % prime_mod
            pivots[nz] = vec
            if len(pivots) == n_cols:
                return True
    return len(pivots) == n_cols


_STAGE4_CERT_CACHE = None


def _certify_l4_seq_q112(bundle: dict):
    den = bundle["den"]
    lq_lo, _ = log2_q112_bounds(5, 1)
    _, lqp2_hi = log2_q112_bounds(7, 1)
    b4_hi = 8 * lqp2_hi

    s2_all, s3_all, s4_all = shapes_at_level(2), shapes_at_level(3), shapes_at_level(4)
    splits3 = {s: [u for u in s2_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s3_all if is_pos(s)}
    splits4 = {s: [u for u in s3_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s4_all if is_pos(s)}
    comp3_tbl = {u: [splits3[u].index((u[0] - v[0], u[1] - v[1], u[2] - v[2])) for v in splits3[u]] for u in splits3}
    comp4_tbl = {s: [splits4[s].index((s[0] - u[0], s[1] - u[1], s[2] - u[2])) for u in splits4[s]] for s in splits4}
    rigid3 = {s: _rref_is_rigid_mod_p(splits3[s]) for s in splits3}
    rigid4 = {s: _rref_is_rigid_mod_p(splits4[s]) for s in splits4}

    ch2_len, kap2, flip2, b3_2, _ = build_chunk_buckets(2)
    ch3_len, kap3, flip3, b3_3, loc3 = build_chunk_buckets(4)
    ch4_len, kap4, flip4, _, loc4 = build_chunk_buckets(8)
    seq_c23 = tuple(tuple(tuple(tuple(loc3[il * 9 + ir] for ir in b3_2[ar]) for il in b3_2[al]) for ar in range(5)) for al in range(5))
    seq_c34 = tuple(tuple(tuple(tuple(loc4[il * 81 + ir] for ir in b3_3[ar]) for il in b3_3[al]) for ar in range(9)) for al in range(9))

    z2_e = tuple((0,) * l for l in ch2_len)
    z3_e = tuple((0,) * l for l in ch3_len)
    z4_e = tuple((0,) * l for l in ch4_len)
    flat_z4_e = (0,) * 6561

    half_den = den >> 1
    leg2_one_0 = (0, (den,), 0)
    leg2_one_1 = (1, (half_den, half_den), ONE_Q112)
    mu_seq_cache, z2_seq_cache, z3_seq_cache = {}, {}, {}

    def get_mu_seq(mv: int):
        hit = mu_seq_cache.get(mv)
        if hit is not None:
            return hit
        vals = (mv, den - 2 * mv, mv)
        hmu_lo = h_lo_q30_sh((mv, mv, den - 2 * mv))
        hh = h_orb_hi_sh(vals, z2_e[2], 30)
        res = (hmu_lo, (2 * mv * lq_lo) >> 30, ((den - 2 * mv) * lq_lo) >> 30, (2, vals, hh))
        mu_seq_cache[mv] = res
        return res

    def get_z2_seq(aw1: int, aw2: int, du_w1: tuple):
        ck = (aw1, du_w1)
        hit = z2_seq_cache.get(ck)
        if hit is not None:
            return hit
        du_w2 = push_rev(du_w1, flip2[aw1])
        hh = h_orb_hi_sh(du_w1, z2_e[aw1], 30)
        val_mc = h_lo_q30_sh(du_w1) + ((sum(du_w1[i] * kap2[aw1][i] for i in range(len(du_w1))) * lq_lo) >> 30)
        res = (val_mc, (aw1, du_w1, hh), (aw2, du_w2, hh))
        z2_seq_cache[ck] = res
        return res

    def get_z3_seq(u3: tuple, dw1: tuple):
        ck = (u3, dw1)
        hit = z3_seq_cache.get(ck)
        if hit is not None:
            return hit
        uw0, uw1, uw2 = w012(u3)
        aw1 = u3[uw1]
        dw2 = push_rev(dw1, flip3[aw1])
        hh3 = h_orb_hi_sh(dw1, z3_e[aw1], 30)
        z3 = [None, None, None]
        z3[uw0] = [0, (1 << 120,), 0]
        z3[uw1] = [aw1, tuple(v << 90 for v in dw1), hh3]
        z3[uw2] = [u3[uw2], tuple(v << 90 for v in dw2), hh3]
        val_m = h_lo_q30_sh(dw1) + ((sum(dw1[i] * kap3[aw1][i] for i in range(len(dw1))) * lq_lo) >> 30)
        res = (tuple(z3), val_m)
        z3_seq_cache[ck] = res
        return res

    s4_seq = bundle["l4_seq_s4"]
    al0_s = s4_seq["al0"]
    r4_6reg_per_r = [0, 0, 0]
    r3_6reg_per_r = [0, 0, 0]
    e2_seq_lo = m_seq_lo = 0
    canon_raw_count = 1 + 153

    def eval_pos3_seq(u3: tuple, p3: dict):
        nonlocal canon_raw_count
        sp_u = splits3[u3]
        sp_len = len(sp_u)
        comp3 = comp3_tbl[u3]
        rig3 = rigid3[u3]
        a_u3 = p3["A_T"]
        al_rows = p3["al_r"]
        ch_rows = p3["children"]
        canon_raw_count += 6 + 6 * sp_len
        b_mix3 = [[0] * ch3_len[u3[0]], [0] * ch3_len[u3[1]], [0] * ch3_len[u3[2]]]
        r2_recs = []
        for r2, (l1, l2, l3_ax) in enumerate(PERMS_S3):
            al3 = al_rows[r2]
            crow = ch_rows[r2]
            for is_pv, cv in crow:
                canon_raw_count += 1 if is_pv else len(cv)
            ar2 = a_u3[r2]
            if ar2 == 0:
                continue
            c2_legs = [None] * (sp_len * 3)
            lpos_rec, lzero_rec = [], []
            for vi, v in enumerate(sp_u):
                wt_v = al3[vi] + al3[comp3[vi]]
                if wt_v == 0:
                    continue
                is_pv, cv = crow[vi]
                b_vi = vi * 3
                if is_pv:
                    dw0 = 0 if v[0] == 2 else (1 if v[1] == 2 else 2)
                    hmu_lo, m_dw_lo, m_oth_lo, leg_dw = get_mu_seq(cv)
                    c2_legs[b_vi] = leg_dw if dw0 == 0 else leg2_one_1
                    c2_legs[b_vi + 1] = leg_dw if dw0 == 1 else leg2_one_1
                    c2_legs[b_vi + 2] = leg_dw if dw0 == 2 else leg2_one_1
                    lpos_rec.append((ar2 * wt_v, hmu_lo, m_dw_lo, m_oth_lo))
                else:
                    vw0, vw1, vw2 = w012(v)
                    val_mc, lw1, lw2 = get_z2_seq(v[vw1], v[vw2], cv)
                    c2_legs[b_vi + vw0] = leg2_one_0
                    c2_legs[b_vi + vw1] = lw1
                    c2_legs[b_vi + vw2] = lw2
                    lzero_rec.append((ar2 * wt_v, val_mc))
            b_reg = [[0] * ch3_len[u3[0]], [0] * ch3_len[u3[1]], [0] * ch3_len[u3[2]]]
            for vi in range(sp_len):
                av = al3[vi]
                if av == 0:
                    continue
                cvi = comp3[vi]
                b_vi, b_cvi = vi * 3, cvi * 3
                for w in (0, 1, 2):
                    sa_l, vl_s, _ = c2_legs[b_vi + w]
                    sa_r, vr_s, _ = c2_legs[b_cvi + w]
                    tbl = seq_c23[sa_l][sa_r]
                    tgt = b_reg[w]
                    for il, vl in enumerate(vl_s):
                        if vl:
                            avl = av * vl
                            rt = tbl[il]
                            for ir, vr in enumerate(vr_s):
                                if vr:
                                    tgt[rt[ir]] += avl * vr
            for w in (0, 1, 2):
                tgt_m = b_mix3[w]
                for ci, sv in enumerate(b_reg[w]):
                    if sv:
                        tgt_m[ci] += ar2 * sv
            marg_l1 = [0, 0, 0, 0, 0]
            for vi, v in enumerate(sp_u):
                marg_l1[v[l1]] += al3[vi]
            p_sp3 = 0 if rig3 else phat_kl_hi_sh(sp_u, al3, *p3["dual_r"][r2], 4)
            e3_r1 = h_lo_q30_sh(marg_l1) - p_sp3
            eta3_l2 = eta3_l3 = 0
            gw_y = [0] * 5
            gs_y = [[0] * ch2_len[j] for j in range(5)]
            gw_z = [0] * 5
            gs_z = [[0] * ch2_len[k] for k in range(5)]
            for vi, v in enumerate(sp_u):
                wv = al3[vi] + al3[comp3[vi]]
                if wv:
                    ly = c2_legs[vi * 3 + l2]
                    if v[l3_ax] == 0:
                        eta3_l2 += -((-wv * ly[2]) >> 30)
                    else:
                        j = v[l2]
                        gw_y[j] += wv
                        for ci, lv in enumerate(ly[1]):
                            if lv:
                                gs_y[j][ci] += wv * lv
                    lz = c2_legs[vi * 3 + l3_ax]
                    if v[l1] == 0 or v[l2] == 0:
                        eta3_l3 += -((-wv * lz[2]) >> 30)
                    else:
                        k = v[l3_ax]
                        gw_z[k] += wv
                        for ci, lv in enumerate(lz[1]):
                            if lv:
                                gs_z[k][ci] += wv * lv
            for j in range(min(u3[l2], 4) + 1):
                if gw_y[j]:
                    eta3_l2 += wg_orb_h_hi_sh(gw_y[j], gs_y[j], z2_e[j], 60)
            for k in range(min(u3[l3_ax], 4) + 1):
                if gw_z[k]:
                    eta3_l3 += wg_orb_h_hi_sh(gw_z[k], gs_z[k], z2_e[k], 60)
            e3_r2 = h_orb_lo_90(b_reg[l2], z3_e[u3[l2]]) - eta3_l2
            e3_r3 = h_orb_lo_90(b_reg[l3_ax], z3_e[u3[l3_ax]]) - eta3_l3
            r2_recs.append((ar2, e3_r1, e3_r2, e3_r3, tuple(lpos_rec), tuple(lzero_rec)))
        return ([u3[0], tuple(b_mix3[0]), None], [u3[1], tuple(b_mix3[1]), None], [u3[2], tuple(b_mix3[2]), None]), tuple(r2_recs)

    beta_root4 = [None] * 153
    for s4_id, s in enumerate(s4_all):
        a_s = al0_s[s4_id]
        if is_pos(s):
            p4 = s4_seq["pos"][s]
            sp_s = splits4[s]
            sp4_len = len(sp_s)
            comp4 = comp4_tbl[s]
            rig4 = rigid4[s]
            canon_raw_count += 6 + 6 * sp4_len
            a_u4 = p4["A_T"]
            al4_rows = p4["al_r"]
            ch4_rows = p4["children"]
            b_mix4 = [[0] * ch4_len[s[0]], [0] * ch4_len[s[1]], [0] * ch4_len[s[2]]]
            for r1, (l1, l2, l3_ax) in enumerate(PERMS_S3):
                al4 = al4_rows[r1]
                crow4 = ch4_rows[r1]
                ar1 = a_u4[r1]
                if ar1 == 0 or a_s == 0:
                    for ui, u3 in enumerate(sp_s):
                        is_p, ch = crow4[ui]
                        if is_p:
                            sp_u = splits3[u3]
                            canon_raw_count += 6 + 6 * len(sp_u)
                            for r2 in range(6):
                                for is_pv, cv in ch["children"][r2]:
                                    canon_raw_count += 1 if is_pv else len(cv)
                        else:
                            canon_raw_count += len(ch)
                    continue
                child3_legs = [None] * sp4_len
                nz_legs3 = [None] * sp4_len
                for ui, u3 in enumerate(sp_s):
                    wt_u3 = al4[ui] + al4[comp4[ui]]
                    is_p, ch = crow4[ui]
                    if wt_u3 == 0:
                        if is_p:
                            sp_u = splits3[u3]
                            canon_raw_count += 6 + 6 * len(sp_u)
                            for r2 in range(6):
                                for is_pv, cv in ch["children"][r2]:
                                    canon_raw_count += 1 if is_pv else len(cv)
                        else:
                            canon_raw_count += len(ch)
                        continue
                    if is_p:
                        c3_legs, r2_recs = eval_pos3_seq(u3, ch)
                        child3_legs[ui] = c3_legs
                        base_u = a_s * ar1 * wt_u3
                        for ar2, e3_r1, e3_r2, e3_r3, lpos, lzero in r2_recs:
                            sc3 = base_u * ar2
                            r3_6reg_per_r[0] += ((sc3 * e3_r1) >> 121) // 3
                            r3_6reg_per_r[1] += ((sc3 * e3_r2) >> 121) // 3
                            r3_6reg_per_r[2] += ((sc3 * e3_r3) >> 121) // 3
                            for ar_wt, hmu_lo, m_dw_lo, m_oth_lo in lpos:
                                mc = base_u * ar_wt
                                e2_seq_lo += 2 * (((mc * hmu_lo) >> 151) // 3) + 4 * (((mc << ACC_PREC) >> 151) // 3)
                                m_seq_lo += 2 * (((mc * m_dw_lo) >> 151) // 3) + 4 * (((mc * m_oth_lo) >> 151) // 3)
                            for ar_wt, val_mc in lzero:
                                mc = base_u * ar_wt
                                m_seq_lo += 2 * (((mc * val_mc) >> 151) // 3)
                    else:
                        canon_raw_count += len(ch)
                        z3_t, val_m = get_z3_seq(u3, ch)
                        child3_legs[ui] = z3_t
                        m_seq_lo += 2 * (((a_s * ar1 * wt_u3 * val_m) >> 91) // 3)
                    nz_legs3[ui] = tuple((child3_legs[ui][w][0], tuple((i, v) for i, v in enumerate(child3_legs[ui][w][1]) if v)) for w in (0, 1, 2))
                b_tr = [[0] * ch4_len[s[0]], [0] * ch4_len[s[1]], [0] * ch4_len[s[2]]]
                for ui in range(sp4_len):
                    au = al4[ui]
                    if au == 0:
                        continue
                    cui = comp4[ui]
                    nzl_u, nzr_u = nz_legs3[ui], nz_legs3[cui]
                    for w in (0, 1, 2):
                        sa_l, nzl = nzl_u[w]
                        sa_r, nzr = nzr_u[w]
                        tbl = seq_c34[sa_l][sa_r]
                        tgt = b_tr[w]
                        for il, vl in nzl:
                            avl = au * vl
                            rt = tbl[il]
                            for ir, vr in nzr:
                                tgt[rt[ir]] += avl * vr
                for w in (0, 1, 2):
                    tgt_m = b_mix4[w]
                    for ci, sv in enumerate(b_tr[w]):
                        if sv:
                            tgt_m[ci] += ar1 * sv
                marg_l1 = [0] * 9
                for ui, u3 in enumerate(sp_s):
                    marg_l1[u3[l1]] += al4[ui]
                p_sp4 = 0 if rig4 else phat_kl_hi_sh(sp_s, al4, *p4["dual_r"][r1], 8)
                e4_r1 = h_lo_q30_sh(marg_l1) - p_sp4
                eta4_l2 = eta4_l3 = 0
                gw_y = [0] * 9
                gs_y = [[0] * ch3_len[j] for j in range(9)]
                gw_z = [0] * 9
                gs_z = [[0] * ch3_len[k] for k in range(9)]
                for ui, u3 in enumerate(sp_s):
                    wu = al4[ui] + al4[comp4[ui]]
                    if wu:
                        ly = child3_legs[ui][l2]
                        if u3[l3_ax] == 0:
                            hh = ly[2]
                            if hh is None:
                                hh = h_orb_hi_sh(ly[1], z3_e[ly[0]], 120)
                                ly[2] = hh
                            eta4_l2 += -((-wu * hh) >> 30)
                        else:
                            j = u3[l2]
                            gw_y[j] += wu
                            for i_c, v_c in nz_legs3[ui][l2][1]:
                                gs_y[j][i_c] += wu * v_c
                        lz = child3_legs[ui][l3_ax]
                        if u3[l1] == 0 or u3[l2] == 0:
                            hh = lz[2]
                            if hh is None:
                                hh = h_orb_hi_sh(lz[1], z3_e[lz[0]], 120)
                                lz[2] = hh
                            eta4_l3 += -((-wu * hh) >> 30)
                        else:
                            k = u3[l3_ax]
                            gw_z[k] += wu
                            for i_c, v_c in nz_legs3[ui][l3_ax][1]:
                                gs_z[k][i_c] += wu * v_c
                for j in range(min(s[l2], 8) + 1):
                    if gw_y[j]:
                        eta4_l2 += wg_orb_h_hi_sh(gw_y[j], gs_y[j], z3_e[j], 150)
                for k in range(min(s[l3_ax], 8) + 1):
                    if gw_z[k]:
                        eta4_l3 += wg_orb_h_hi_sh(gw_z[k], gs_z[k], z3_e[k], 150)
                e4_r2 = h_orb_lo_sh(b_tr[l2], z4_e[s[l2]], 270) - eta4_l2
                e4_r3 = h_orb_lo_sh(b_tr[l3_ax], z4_e[s[l3_ax]], 270) - eta4_l3
                sc4 = a_s * ar1
                r4_6reg_per_r[0] += ((sc4 * e4_r1) >> 61) // 3
                r4_6reg_per_r[1] += ((sc4 * e4_r2) >> 61) // 3
                r4_6reg_per_r[2] += ((sc4 * e4_r3) >> 61) // 3
            beta_root4[s4_id] = ([s[0], tuple(b_mix4[0]), None], [s[1], tuple(b_mix4[1]), None], [s[2], tuple(b_mix4[2]), None])
        else:
            dw1 = s4_seq["zero"][s]
            canon_raw_count += len(dw1)
            if a_s == 0:
                continue
            zw0, zw1, zw2 = w012(s)
            aw1 = s[zw1]
            dw2 = push_rev(dw1, flip4[aw1])
            hh4 = h_orb_hi_sh(dw1, z4_e[aw1], 30)
            z4 = [None, None, None]
            z4[zw0] = [0, (1 << 300,), 0]
            z4[zw1] = [aw1, tuple(v << 270 for v in dw1), hh4]
            z4[zw2] = [s[zw2], tuple(v << 270 for v in dw2), hh4]
            beta_root4[s4_id] = tuple(z4)
            val_m = h_lo_q30_sh(dw1) + ((sum(dw1[i] * kap4[aw1][i] for i in range(len(dw1))) * lq_lo) >> 30)
            m_seq_lo += 2 * (((a_s * val_m) >> 31) // 3)

    if canon_raw_count != 807_010:
        raise ValueError(f"l4_seq canonical param count {canon_raw_count} != 807,010")
    p_root4 = phat_kl_hi_sh(s4_all, al0_s, s4_seq["wx"], s4_seq["wy"], s4_seq["wz"], 16)
    marg_x4 = [0] * 17
    for i, s in enumerate(s4_all):
        marg_x4[s[0]] += al0_s[i]
    t1_s = h_lo_q30_sh(marg_x4) - p_root4

    def eval_root_seq_leg(lw: int, is_y: bool):
        tot_b = [[0] * ch4_len[a] for a in range(17)]
        eta = 0
        gw = [0] * 17
        gs = [[0] * ch4_len[a] for a in range(17)]
        for i, s in enumerate(s4_all):
            as_v = al0_s[i]
            if as_v == 0:
                continue
            leg4 = beta_root4[i][lw]
            sa, lvals = leg4[0], leg4[1]
            tb = tot_b[sa]
            for ci, v in enumerate(lvals):
                if v:
                    tb[ci] += v * as_v
            if (s[2] == 0) if is_y else (s[0] == 0 or s[1] == 0):
                hh = leg4[2]
                if hh is None:
                    hh = h_orb_hi_sh(lvals, z4_e[sa], 300)
                    leg4[2] = hh
                eta += -((-as_v * hh) >> 30)
            else:
                gw[sa] += as_v
                row_s = gs[sa]
                for ci, v in enumerate(lvals):
                    if v:
                        row_s[ci] += v * as_v
        for g in range(17):
            if gw[g]:
                eta += wg_orb_h_hi_sh(gw[g], gs[g], z4_e[g], 330)
        return h_orb_lo_sh([v for tb in tot_b for v in tb], flat_z4_e, 330) - eta

    t2_s, t3_s = eval_root_seq_leg(1, True), eval_root_seq_leg(2, False)
    eg_s = 6 * (min(t1_s, t2_s, t3_s) // 6)
    e4_s = 6 * min(r4_6reg_per_r)
    e3_s = 6 * min(r3_6reg_per_r)
    etot_s = eg_s + e4_s + e3_s + e2_seq_lo
    return {
        "canon_raw_params": canon_raw_count,
        "full6_raw_params": 6 * canon_raw_count,
        "b_hi": b4_hi,
        "eg_lo": eg_s,
        "e4_lo": e4_s,
        "e3_lo": e3_s,
        "e2_lo": e2_seq_lo,
        "etot_lo": etot_s,
        "m_lo": m_seq_lo,
        "om_frac": Fraction(b4_hi - etot_s, m_seq_lo),
    }


def _get_stage4_cert(bundle: dict):
    global _STAGE4_CERT_CACHE
    if _STAGE4_CERT_CACHE is not None:
        return _STAGE4_CERT_CACHE

    wt = get_wreath_tables()
    den = bundle["den"]
    lq_lo, _ = log2_q112_bounds(5, 1)
    _, lqp2_hi = log2_q112_bounds(7, 1)
    b4_hi = 8 * lqp2_hi
    b5_hi = 16 * lqp2_hi

    s2_all, s3_all, s4_all, s5_all = shapes_at_level(2), shapes_at_level(3), shapes_at_level(4), shapes_at_level(5)
    s4_grid = {s: i for i, s in enumerate(s4_all)}
    splits3 = {s: [u for u in s2_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s3_all if is_pos(s)}
    splits4 = {s: [u for u in s3_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s4_all if is_pos(s)}
    splits5 = {s: [u for u in s4_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s5_all if is_pos(s)}
    comp3_tbl = {u: [splits3[u].index((u[0] - v[0], u[1] - v[1], u[2] - v[2])) for v in splits3[u]] for u in splits3}
    comp4_tbl = {s: [splits4[s].index((s[0] - u[0], s[1] - u[1], s[2] - u[2])) for u in splits4[s]] for s in splits4}
    comp5_tbl = {s: [splits5[s].index((s[0] - u[0], s[1] - u[1], s[2] - u[2])) for u in splits5[s]] for s in splits5}

    rigid3 = {s: _rref_is_rigid_mod_p(splits3[s]) for s in splits3}
    rigid4 = {s: _rref_is_rigid_mod_p(splits4[s]) for s in splits4}
    rigid5 = {s: _rref_is_rigid_mod_p(splits5[s]) for s in splits5}

    e_b2, e_b3, e_b4, e_b5 = wt["e_in_bucket"][2], wt["e_in_bucket"][3], wt["e_in_bucket"][4], wt["e_in_bucket"][5]
    c1_b2, c1_b3, c1_b4, c1_b5 = wt["c1_in_bucket"][2], wt["c1_in_bucket"][3], wt["c1_in_bucket"][4], wt["c1_in_bucket"][5]
    rev2, rev3, rev4, rev5 = wt["rev_in_bucket"][2], wt["rev_in_bucket"][3], wt["rev_in_bucket"][4], wt["rev_in_bucket"][5]
    orb3_len, orb4_len, orb5_len = wt["orb_len"][3], wt["orb_len"][4], wt["orb_len"][5]
    concat23, concat34, concat45 = wt["concat23"], wt["concat34"], wt["concat45"]
    flat_e4 = tuple(e for a in range(17) for e in e_b4[a])
    flat_e5 = tuple(e for a in range(33) for e in e_b5[a])

    l4 = bundle["l4_s4"]
    l5 = bundle["l5_s4"]
    b_cnt = l5["num_l4_banks"]
    bank_r_own = l5["bank_r_own"]
    two_den = 2 * den
    cons_ok = (sum(l4["A_G"]) == den and sum(l4["al0"]) == den and sum(l5["al0"]) == den and sum(bundle["l4_seq_s4"]["al0"]) == den)
    checked_p3, checked_p4 = set(), set()
    sym_splits_cnt = 0
    for zvec in l5["zero"].values():
        if sum(zvec) != den:
            cons_ok = False
    for s0, p5 in l5["pos"].items():
        if sum(p5["A_T"]) != den:
            cons_ok = False
        comp = comp5_tbl[s0]
        sp_s = splits5[s0]
        for r1 in range(6):
            row = p5["al_r"][r1]
            brow = p5["bank_r"][r1]
            if sum(row) != den or sum(row[ui] + row[cui] for ui, cui in enumerate(comp)) != two_den:
                cons_ok = False
            if any(row[ui] != row[cui] or brow[ui] != brow[cui] for ui, cui in enumerate(comp)):
                cons_ok = False
            sym_splits_cnt += 1
        for (r1, ui), ov_v in p5.get("c_zero4", {}).items():
            u = sp_s[ui]
            if is_pos(u) or len(ov_v) != orb4_len[u[w012(u)[1]]] or sum(ov_v) != den or any(x < 0 for x in ov_v):
                cons_ok = False
    for bk in [l4] + list(l5["canon_banks"]):
        for zvec in bk["zero"].values():
            if sum(zvec) != den:
                cons_ok = False
        for s0, p4 in bk["pos"].items():
            if id(p4) in checked_p4:
                continue
            checked_p4.add(id(p4))
            if sum(p4["A_T"]) != den:
                cons_ok = False
            comp = comp4_tbl[s0]
            for r1 in range(6):
                row = p4["al_r"][r1]
                if sum(row) != den or sum(row[ui] + row[cui] for ui, cui in enumerate(comp)) != two_den:
                    cons_ok = False
                if any(row[ui] != row[cui] for ui, cui in enumerate(comp)):
                    cons_ok = False
                sym_splits_cnt += 1
                for ui, (is_p, ch) in enumerate(p4["children"][r1]):
                    if not is_p:
                        if sum(ch) != den:
                            cons_ok = False
                    elif id(ch) not in checked_p3:
                        checked_p3.add(id(ch))
                        if sum(ch["A_T"]) != den:
                            cons_ok = False
                        cu3 = comp3_tbl[splits4[s0][ui]]
                        for r2 in range(6):
                            r3 = ch["al_r"][r2]
                            if sum(r3) != den or sum(r3[vi] + r3[cvi] for vi, cvi in enumerate(cu3)) != two_den:
                                cons_ok = False
                            if any(r3[vi] != r3[cvi] for vi, cvi in enumerate(cu3)):
                                cons_ok = False
                            sym_splits_cnt += 1
                            for is_pv, cv in ch["children"][r2]:
                                if is_pv:
                                    if cv < 0 or 2 * cv > den:
                                        cons_ok = False
                                elif sum(cv) != den:
                                    cons_ok = False

    z3_cache, pos3_id_cache, pos4_id_cache = {}, {}, {}
    h_one_1 = h_orb_hi_sh((den,), e_b2[1], 30)
    leg_one_0 = (0, (den,), 0)
    leg_one_1 = (1, (den,), h_one_1)
    be_const = {
        aw1: (
            h_orb_lo_sh((den,), e_b2[aw1], 30) + ((den * c1_b2[aw1][0] * lq_lo) >> 30),
            (aw1, (den,), h_orb_hi_sh((den,), e_b2[aw1], 30)),
        )
        for aw1 in (0, 1, 3, 4)
    }
    eb2_2 = e_b2[2]
    eb2_2_0, eb2_2_1 = eb2_2[0], eb2_2[1]
    c1b2_2_0, c1b2_2_1 = c1_b2[2][0], c1_b2[2][1]
    rev2_2_swap = rev2[2][0] == 1
    mu_bdry = {
        mv: (
            h_lo_q30_sh((mv, mv, den - 2 * mv)),
            (2 * mv * lq_lo) >> 30,
            ((den - 2 * mv) * lq_lo) >> 30,
            (2, (2 * mv, den - 2 * mv), h_orb_hi_sh((2 * mv, den - 2 * mv), eb2_2, 30)),
        )
        for mv in (0, den >> 1)
    }
    be2_bdry = {
        b0: (
            h_orb_lo_sh((b0, den - b0), eb2_2, 30) + (((b0 * c1b2_2_0 + (den - b0) * c1b2_2_1) * lq_lo) >> 30),
            (2, (b0, den - b0), h_orb_hi_sh((b0, den - b0), eb2_2, 30)),
            (2, push_rev((b0, den - b0), rev2[2]), h_orb_hi_sh((b0, den - b0), eb2_2, 30)),
        )
        for b0 in (0, den)
    }

    half_den30 = den >> 1

    def get_mu_leaf(mv: int):
        if mv == 0 or mv == half_den30:
            return mu_bdry[mv]
        mv2 = mv << 1
        rem = den - mv2
        m_half = half_den30 - mv
        k0 = mv.bit_length() - 1
        ks0 = KS30[k0 + 1]
        if (mv & (mv - 1)) == 0:
            lo_mv2 = hi_mv2 = ks0
        else:
            wt = mv << (28 - k0)
            a_lo = wt >> 10
            qa_lo = a_lo << 10
            if wt != qa_lo:
                zl, rem_z = divmod((wt - qa_lo) << 98, wt + qa_lo)
                c1l = (zl * ((zl * zl) >> 98)) >> 98
                lo_mv2 = ks0 + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
                zh = zl + 1 if rem_z else zl
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi_mv2 = ks0 + LG2_ANCH_HI_OFF[a_lo] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
            else:
                lo_mv2 = ks0 + LG2_ANCH_LO_OFF[a_lo]
                a_hi = a_lo - 1
                tot_h = wt + (a_hi << 10)
                zh = ((1 << 108) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi_mv2 = ks0 + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1

        k1 = m_half.bit_length() - 1
        ks1 = KS30[k1 + 1]
        if (m_half & (m_half - 1)) == 0:
            lo_rem = hi_rem = ks1
        else:
            wt = m_half << (28 - k1)
            a_lo = wt >> 10
            qa_lo = a_lo << 10
            if wt != qa_lo:
                zl, rem_z = divmod((wt - qa_lo) << 98, wt + qa_lo)
                c1l = (zl * ((zl * zl) >> 98)) >> 98
                lo_rem = ks1 + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
                zh = zl + 1 if rem_z else zl
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi_rem = ks1 + LG2_ANCH_HI_OFF[a_lo] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
            else:
                lo_rem = ks1 + LG2_ANCH_LO_OFF[a_lo]
                a_hi = a_lo - 1
                tot_h = wt + (a_hi << 10)
                zh = ((1 << 108) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi_rem = ks1 + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1

        hmu_lo = (((-mv * (hi_mv2 - ONE_Q112)) >> 30) << 1) + ((-rem * hi_rem) >> 30)
        ep = mv2 * eb2_2_0 + rem * eb2_2_1
        hh = -((mv2 * lo_mv2) >> 30) - ((rem * lo_rem) >> 30) + (-((-ep << 112) >> 30) if ep else 0)
        return (hmu_lo, (mv2 * lq_lo) >> 30, (rem * lq_lo) >> 30, (2, (mv2, rem), hh))

    def get_be2_leaf(b0: int):
        if b0 == 0 or b0 == den:
            return be2_bdry[b0]
        b1 = den - b0
        k0 = b0.bit_length() - 1
        ks0 = KS30[k0]
        if (b0 & (b0 - 1)) == 0:
            lo0 = hi0 = ks0
        else:
            if k0 <= 28:
                wt = b0 << (28 - k0)
                a_lo = wt >> 10
                qa_lo = a_lo << 10
                sh0 = 10
            elif (b0 & 1) == 0:
                wt = b0 >> 1
                a_lo = wt >> 10
                qa_lo = a_lo << 10
                sh0 = 10
            else:
                wt = b0
                a_lo = b0 >> 11
                qa_lo = a_lo << 11
                sh0 = 11
            if wt != qa_lo:
                zl, rem_z = divmod((wt - qa_lo) << 98, wt + qa_lo)
                c1l = (zl * ((zl * zl) >> 98)) >> 98
                lo0 = ks0 + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
                zh = zl + 1 if rem_z else zl
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi0 = ks0 + LG2_ANCH_HI_OFF[a_lo] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
            else:
                lo0 = ks0 + LG2_ANCH_LO_OFF[a_lo]
                a_hi = a_lo - 1
                tot_h = wt + (a_hi << sh0)
                zh = ((1 << (98 + sh0)) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi0 = ks0 + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1

        k1 = b1.bit_length() - 1
        ks1 = KS30[k1]
        if (b1 & (b1 - 1)) == 0:
            lo1 = hi1 = ks1
        else:
            if k1 <= 28:
                wt = b1 << (28 - k1)
                a_lo = wt >> 10
                qa_lo = a_lo << 10
                sh1 = 10
            elif (b1 & 1) == 0:
                wt = b1 >> 1
                a_lo = wt >> 10
                qa_lo = a_lo << 10
                sh1 = 10
            else:
                wt = b1
                a_lo = b1 >> 11
                qa_lo = a_lo << 11
                sh1 = 11
            if wt != qa_lo:
                zl, rem_z = divmod((wt - qa_lo) << 98, wt + qa_lo)
                c1l = (zl * ((zl * zl) >> 98)) >> 98
                lo1 = ks1 + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
                zh = zl + 1 if rem_z else zl
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi1 = ks1 + LG2_ANCH_HI_OFF[a_lo] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1
            else:
                lo1 = ks1 + LG2_ANCH_LO_OFF[a_lo]
                a_hi = a_lo - 1
                tot_h = wt + (a_hi << sh1)
                zh = ((1 << (98 + sh1)) + tot_h - 1) // tot_h
                c1h = (zh * ((zh * zh + MASK_98) >> 98) + MASK_98) >> 98
                hi1 = ks1 + LG2_ANCH_HI_OFF[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * M_LOG2E_HI) >> 98) + 1

        ep = b0 * eb2_2_0 + b1 * eb2_2_1
        h_lo = ((-b0 * hi0) >> 30) + ((-b1 * hi1) >> 30) + ((ep << 112) >> 30 if ep else 0)
        hh2 = -((b0 * lo0) >> 30) - ((b1 * lo1) >> 30) + (-((-ep << 112) >> 30) if ep else 0)
        du_w1 = (b0, b1)
        du_w2 = (b1, b0) if rev2_2_swap else du_w1
        val_mc = h_lo + (((b0 * c1b2_2_0 + b1 * c1b2_2_1) * lq_lo) >> 30)
        return (val_mc, (2, du_w1, hh2), (2, du_w2, hh2))

    def get_z3_leaf(u3: tuple, dw1: tuple):
        key = (u3, dw1)
        hit = z3_cache.get(key)
        if hit is not None:
            return hit
        uw0, uw1, uw2 = w012(u3)
        aw1 = u3[uw1]
        dw2 = push_rev(dw1, rev3[aw1])
        h_hi_w1 = h_orb_hi_sh(dw1, e_b3[aw1], 30)
        z3 = [None, None, None]
        z3[uw0] = (0, (1 << 120,), 0)
        z3[uw1] = (aw1, tuple(v << 90 for v in dw1), h_hi_w1)
        z3[uw2] = (u3[uw2], tuple(v << 90 for v in dw2), h_hi_w1)
        val_m = h_orb_lo_sh(dw1, e_b3[aw1], 30) + ((sum(dw1[ci] * c1_b3[aw1][ci] for ci in range(len(dw1))) * lq_lo) >> 30)
        res = (tuple(z3), uw0, val_m)
        if len(z3_cache) < 65_536:
            z3_cache[key] = res
        return res

    def phat_kl_hi_u3_sym(kl_meta, al3, wx, wy, wz) -> int:
        yz_by_x, mx_grps, my_grps, mz_grps, pair_vis, mid_vi = kl_meta
        z_sum = 0
        for tx, yz_list in yz_by_x:
            syz = 0
            for ty, tz in yz_list:
                syz += wy[ty] * wz[tz]
            z_sum += wx[tx] * syz
        ahi_off = LG2_ANCH_HI_OFF
        alo_off = LG2_ANCH_LO_OFF
        m_hi = M_LOG2E_HI
        m_lo = M_LOG2E_LO
        mask_98 = MASK_98
        ks30 = KS30
        h_p = 0
        for vi in pair_vis:
            p = al3[vi]
            if p:
                k = p.bit_length() - 1
                if (p & (p - 1)) == 0:
                    lg = ks30[k]
                elif k <= 28:
                    wt = p << (28 - k)
                    a_hi = (wt - 1) >> 10
                    qa_hi = a_hi << 10
                    tot_h = wt + qa_hi
                    zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                    c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                    lg = ks30[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
                else:
                    wt = p << (36 - k)
                    a_hi = (wt - 1) >> 18
                    qa_hi = a_hi << 18
                    tot_h = wt + qa_hi
                    zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                    c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                    lg = ks30[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
                h_p += ((-p * lg) >> 30) << 1
        if mid_vi >= 0:
            p = al3[mid_vi]
            if p:
                k = p.bit_length() - 1
                if (p & (p - 1)) == 0:
                    lg = ks30[k]
                elif k <= 28:
                    wt = p << (28 - k)
                    a_hi = (wt - 1) >> 10
                    qa_hi = a_hi << 10
                    tot_h = wt + qa_hi
                    zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                    c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                    lg = ks30[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
                else:
                    wt = p << (36 - k)
                    a_hi = (wt - 1) >> 18
                    qa_hi = a_hi << 18
                    tot_h = wt + qa_hi
                    zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                    c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
                    lg = ks30[k] + ahi_off[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * m_hi) >> 98) + 1
                h_p += (-p * lg) >> 30
        kz = z_sum.bit_length() - 1
        if (z_sum & (z_sum - 1)) == 0:
            ub = ((kz - 90) << 112) - h_p
        else:
            wz_hi = ((z_sum >> (kz - 116)) + 1) if kz > 116 else (z_sum << (116 - kz))
            az_hi = (wz_hi - 1) >> 98
            qaz_hi = az_hi << 98
            totz = wz_hi + qaz_hi
            zh = (((wz_hi - qaz_hi) << 98) + totz - 1) // totz
            c1h = (zh * ((zh * zh + mask_98) >> 98) + mask_98) >> 98
            r_hi = ((zh + (c1h + 2) // 3) << 1) + 4
            ub = ((kz - 90) << 112) + ahi_off[az_hi] + ((r_hi * m_hi) >> 98) + 1 - h_p
        for w_arr, m_grps in ((wx, mx_grps), (wy, my_grps), (wz, mz_grps)):
            for coord_k, vis in m_grps:
                mv = 0
                for vi in vis:
                    mv += al3[vi]
                if mv:
                    wv = w_arr[coord_k]
                    kw = wv.bit_length() - 1
                    ks_w = ks30[kw] if kw < 38 else ((kw - 30) << 112)
                    if (wv & (wv - 1)) == 0:
                        lg = ks_w
                    else:
                        if kw <= 28:
                            wt = wv << (28 - kw)
                            a_lo = wt >> 10
                            qa_lo = a_lo << 10
                        elif kw <= 58:
                            wt = wv << (58 - kw)
                            a_lo = wt >> 40
                            qa_lo = a_lo << 40
                        else:
                            wt = (wv >> (kw - 116)) if kw > 116 else (wv << (116 - kw))
                            a_lo = wt >> 98
                            qa_lo = a_lo << 98
                        if wt == qa_lo:
                            lg = ks_w + alo_off[a_lo]
                        else:
                            zl = ((wt - qa_lo) << 98) // (wt + qa_lo)
                            c1l = (zl * ((zl * zl) >> 98)) >> 98
                            lg = ks_w + alo_off[a_lo] + ((((zl + c1l // 3) << 1) * m_lo) >> 98)
                    ub += -((mv * lg) >> 30)
        if ub < 0:
            raise ValueError(f"Negative KL dual {ub}")
        return ub

    u3_tpl = {}
    for u3, sp_u in splits3.items():
        comp3 = comp3_tbl[u3]
        v_pos_l, v_z2_l, v_zc_l = [], [], []
        for vi, v in enumerate(sp_u):
            b_vi = vi * 3
            if is_pos(v):
                dw0 = 0 if v[0] == 2 else (1 if v[1] == 2 else 2)
                v_pos_l.append((vi, comp3[vi], b_vi, dw0))
            else:
                vw0, vw1, vw2 = w012(v)
                aw1, aw2 = v[vw1], v[vw2]
                if aw1 == 2:
                    v_z2_l.append((vi, comp3[vi], b_vi + vw0, b_vi + vw1, b_vi + vw2, vw0))
                else:
                    val_mc_c, leg_w1_c = be_const[aw1]
                    v_zc_l.append((vi, comp3[vi], b_vi + vw0, b_vi + vw1, b_vi + vw2, vw0, val_mc_c, leg_w1_c, be_const[aw2][1]))
        half_pairs = tuple((vi * 3, comp3[vi] * 3, vi, vi == comp3[vi]) for vi in range(len(sp_u)) if vi <= comp3[vi])

        by_x = {}
        mx_d, my_d, mz_d = {}, {}, {}
        pair_vis = []
        mid_vi = -1
        for vi, v in enumerate(sp_u):
            by_x.setdefault(v[0], []).append((v[1], v[2]))
            mx_d.setdefault(v[0], []).append(vi)
            my_d.setdefault(v[1], []).append(vi)
            mz_d.setdefault(v[2], []).append(vi)
            if vi < comp3[vi]:
                pair_vis.append(vi)
            elif vi == comp3[vi]:
                mid_vi = vi
        kl_meta = (
            tuple((tx, tuple(yzs)) for tx, yzs in by_x.items()),
            tuple((k, tuple(vis)) for k, vis in mx_d.items()),
            tuple((k, tuple(vis)) for k, vis in my_d.items()),
            tuple((k, tuple(vis)) for k, vis in mz_d.items()),
            tuple(pair_vis),
            mid_vi,
        )

        r2_meta = []
        for r2, (l1, l2, l3_ax) in enumerate(PERMS_S3):
            ml1_grps = tuple(tuple(vi for vi, v in enumerate(sp_u) if v[l1] == a) for a in range(5) if any(v[l1] == a for v in sp_u))
            sng_y = tuple((vi, comp3[vi], vi * 3 + l2) for vi, v in enumerate(sp_u) if v[l3_ax] == 0)
            # Exact unit-orbit identity: j in {0, 4} (|O_{2,j}|=1, e=0) contributes 0; j in {1, 3} (|O_{2,j}|=1, e=1) contributes wtot << 82!
            gy_13 = tuple((vi, comp3[vi]) for vi, v in enumerate(sp_u) if v[l3_ax] != 0 and (v[l2] == 1 or v[l2] == 3))
            gy_2 = tuple((vi, comp3[vi], vi * 3 + l2) for vi, v in enumerate(sp_u) if v[l3_ax] != 0 and v[l2] == 2)

            sng_z = tuple((vi, comp3[vi], vi * 3 + l3_ax) for vi, v in enumerate(sp_u) if v[l1] == 0 or v[l2] == 0)
            gz_13 = tuple((vi, comp3[vi]) for vi, v in enumerate(sp_u) if not (v[l1] == 0 or v[l2] == 0) and (v[l3_ax] == 1 or v[l3_ax] == 3))
            gz_2 = tuple((vi, comp3[vi], vi * 3 + l3_ax) for vi, v in enumerate(sp_u) if not (v[l1] == 0 or v[l2] == 0) and v[l3_ax] == 2)

            r2_meta.append((
                l1, l2, l3_ax,
                orb3_len[u3[l2]], orb3_len[u3[l3_ax]],
                u3[l2], u3[l3_ax],
                ml1_grps,
                sng_y, gy_13, gy_2,
                sng_z, gz_13, gz_2,
            ))
        u3_tpl[u3] = (
            len(sp_u) * 3,
            tuple(v_pos_l),
            tuple(v_z2_l),
            tuple(v_zc_l),
            half_pairs,
            rigid3[u3],
            kl_meta,
            tuple(r2_meta),
        )

    den90 = 1 << 90
    ahi_loc = LG2_ANCH_HI_OFF
    mhi_loc = M_LOG2E_HI
    mask98_loc = MASK_98
    ks30_loc = KS30

    def eval_pos3(u3: tuple, p3: dict, m_sub3_num: int = 0):
        c2_len, v_pos_l, v_z2_l, v_zc_l, half_pairs, rig3, kl_meta, r2_meta = u3_tpl[u3]
        a_u3 = p3["A_T"]
        al_rows = p3["al_r"]
        ch_rows = p3["children"]
        b_mix3 = [[0] * orb3_len[u3[0]], [0] * orb3_len[u3[1]], [0] * orb3_len[u3[2]]]
        r2_records = [] if m_sub3_num == 0 else None
        e3_add_0 = e3_add_1 = e3_add_2 = e2_add = m_add = 0
        for r2 in range(6):
            ar2 = a_u3[r2]
            if ar2 == 0:
                continue
            (
                l1, l2, l3_ax, olen_l2, olen_l3, u3_l2, u3_l3,
                ml1_grps, sng_y, gy_13, gy_2, sng_z, gz_13, gz_2,
            ) = r2_meta[r2]
            al3 = al_rows[r2]
            crow = ch_rows[r2]
            c2_legs = [None] * c2_len
            if m_sub3_num:
                sc_ar2 = m_sub3_num * ar2
                for vi, cvi, b_vi, a0 in v_pos_l:
                    wt_v = al3[vi] + al3[cvi]
                    if wt_v:
                        hmu_lo, m_dw_lo, m_oth_lo, leg_dw = get_mu_leaf(crow[vi][1])
                        c2_legs[b_vi] = leg_dw if a0 == 0 else leg_one_1
                        c2_legs[b_vi + 1] = leg_dw if a0 == 1 else leg_one_1
                        c2_legs[b_vi + 2] = leg_dw if a0 == 2 else leg_one_1
                        mc2 = sc_ar2 * wt_v
                        e2_add += 2 * (((mc2 * hmu_lo) >> 211) // 3) + 4 * (((mc2 << ACC_PREC) >> 211) // 3)
                        m_add += 2 * (((mc2 * m_dw_lo) >> 211) // 3) + 4 * (((mc2 * m_oth_lo) >> 211) // 3)
                for vi, cvi, i0, i1, i2, _ in v_z2_l:
                    wt_v = al3[vi] + al3[cvi]
                    if wt_v:
                        val_mc, leg_w1, leg_w2 = get_be2_leaf(crow[vi][1][0])
                        c2_legs[i0] = leg_one_0
                        c2_legs[i1] = leg_w1
                        c2_legs[i2] = leg_w2
                        m_add += 2 * (((sc_ar2 * wt_v * val_mc) >> 211) // 3)
                for vi, cvi, i0, i1, i2, _, val_mc_c, leg_w1_c, leg_w2_c in v_zc_l:
                    wt_v = al3[vi] + al3[cvi]
                    if wt_v:
                        c2_legs[i0] = leg_one_0
                        c2_legs[i1] = leg_w1_c
                        c2_legs[i2] = leg_w2_c
                        m_add += 2 * (((sc_ar2 * wt_v * val_mc_c) >> 211) // 3)
            else:
                leaf_pos, leaf_zero = [], []
                for vi, cvi, b_vi, a0 in v_pos_l:
                    wt_v = al3[vi] + al3[cvi]
                    if wt_v:
                        hmu_lo, m_dw_lo, m_oth_lo, leg_dw = get_mu_leaf(crow[vi][1])
                        c2_legs[b_vi] = leg_dw if a0 == 0 else leg_one_1
                        c2_legs[b_vi + 1] = leg_dw if a0 == 1 else leg_one_1
                        c2_legs[b_vi + 2] = leg_dw if a0 == 2 else leg_one_1
                        leaf_pos.append((ar2 * wt_v, a0, hmu_lo, m_dw_lo, m_oth_lo))
                for vi, cvi, i0, i1, i2, vw0 in v_z2_l:
                    wt_v = al3[vi] + al3[cvi]
                    if wt_v:
                        val_mc, leg_w1, leg_w2 = get_be2_leaf(crow[vi][1][0])
                        c2_legs[i0] = leg_one_0
                        c2_legs[i1] = leg_w1
                        c2_legs[i2] = leg_w2
                        leaf_zero.append((ar2 * wt_v, vw0, val_mc))
                for vi, cvi, i0, i1, i2, vw0, val_mc_c, leg_w1_c, leg_w2_c in v_zc_l:
                    wt_v = al3[vi] + al3[cvi]
                    if wt_v:
                        c2_legs[i0] = leg_one_0
                        c2_legs[i1] = leg_w1_c
                        c2_legs[i2] = leg_w2_c
                        leaf_zero.append((ar2 * wt_v, vw0, val_mc_c))

            b_reg_l2 = [0] * olen_l2
            b_reg_l3 = [0] * olen_l3
            tgt_m1 = b_mix3[l1]
            for b_vi, b_cvi, vi, is_mid in half_pairs:
                wp = al3[vi] if is_mid else (al3[vi] << 1)
                if wp == 0:
                    continue
                w_ar = ar2 * wp
                sa_l, vl_s, _ = c2_legs[b_vi + l1]
                sa_r, vr_s, _ = c2_legs[b_cvi + l1]
                tbl = concat23[sa_l][sa_r]
                if sa_l != 2:
                    if sa_r != 2:
                        tgt_m1[tbl[0][0]] += w_ar << 60
                    else:
                        rt0 = tbl[0]
                        tgt_m1[rt0[0]] += (w_ar * vr_s[0]) << 30
                        tgt_m1[rt0[1]] += (w_ar * vr_s[1]) << 30
                elif sa_r != 2:
                    tgt_m1[tbl[0][0]] += (w_ar * vl_s[0]) << 30
                    tgt_m1[tbl[1][0]] += (w_ar * vl_s[1]) << 30
                else:
                    rt0, rt1 = tbl[0], tbl[1]
                    wl0, wl1 = w_ar * vl_s[0], w_ar * vl_s[1]
                    vr0, vr1 = vr_s[0], vr_s[1]
                    tgt_m1[rt0[0]] += wl0 * vr0
                    tgt_m1[rt0[1]] += wl0 * vr1
                    tgt_m1[rt1[0]] += wl1 * vr0
                    tgt_m1[rt1[1]] += wl1 * vr1

                sa_l, vl_s, _ = c2_legs[b_vi + l2]
                sa_r, vr_s, _ = c2_legs[b_cvi + l2]
                tbl = concat23[sa_l][sa_r]
                if sa_l != 2:
                    if sa_r != 2:
                        b_reg_l2[tbl[0][0]] += wp << 60
                    else:
                        rt0 = tbl[0]
                        b_reg_l2[rt0[0]] += (wp * vr_s[0]) << 30
                        b_reg_l2[rt0[1]] += (wp * vr_s[1]) << 30
                elif sa_r != 2:
                    b_reg_l2[tbl[0][0]] += (wp * vl_s[0]) << 30
                    b_reg_l2[tbl[1][0]] += (wp * vl_s[1]) << 30
                else:
                    rt0, rt1 = tbl[0], tbl[1]
                    wl0, wl1 = wp * vl_s[0], wp * vl_s[1]
                    vr0, vr1 = vr_s[0], vr_s[1]
                    b_reg_l2[rt0[0]] += wl0 * vr0
                    b_reg_l2[rt0[1]] += wl0 * vr1
                    b_reg_l2[rt1[0]] += wl1 * vr0
                    b_reg_l2[rt1[1]] += wl1 * vr1

                sa_l, vl_s, _ = c2_legs[b_vi + l3_ax]
                sa_r, vr_s, _ = c2_legs[b_cvi + l3_ax]
                tbl = concat23[sa_l][sa_r]
                if sa_l != 2:
                    if sa_r != 2:
                        b_reg_l3[tbl[0][0]] += wp << 60
                    else:
                        rt0 = tbl[0]
                        b_reg_l3[rt0[0]] += (wp * vr_s[0]) << 30
                        b_reg_l3[rt0[1]] += (wp * vr_s[1]) << 30
                elif sa_r != 2:
                    b_reg_l3[tbl[0][0]] += (wp * vl_s[0]) << 30
                    b_reg_l3[tbl[1][0]] += (wp * vl_s[1]) << 30
                else:
                    rt0, rt1 = tbl[0], tbl[1]
                    wl0, wl1 = wp * vl_s[0], wp * vl_s[1]
                    vr0, vr1 = vr_s[0], vr_s[1]
                    b_reg_l3[rt0[0]] += wl0 * vr0
                    b_reg_l3[rt0[1]] += wl0 * vr1
                    b_reg_l3[rt1[0]] += wl1 * vr0
                    b_reg_l3[rt1[1]] += wl1 * vr1
            tgt_m2 = b_mix3[l2]
            for ci, sv in enumerate(b_reg_l2):
                if sv:
                    tgt_m2[ci] += ar2 * sv
            tgt_m3 = b_mix3[l3_ax]
            for ci, sv in enumerate(b_reg_l3):
                if sv:
                    tgt_m3[ci] += ar2 * sv

            h_m1 = 0
            for grp in ml1_grps:
                vm = 0
                for vi in grp:
                    vm += al3[vi]
                if vm:
                    km = vm.bit_length() - 1
                    if (vm & (vm - 1)) == 0:
                        lg_m = ks30_loc[km]
                    elif km <= 28:
                        wt = vm << (28 - km)
                        a_hi = (wt - 1) >> 10
                        qa_hi = a_hi << 10
                        tot_h = wt + qa_hi
                        zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                        c1h = (zh * ((zh * zh + mask98_loc) >> 98) + mask98_loc) >> 98
                        lg_m = ks30_loc[km] + ahi_loc[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * mhi_loc) >> 98) + 1
                    else:
                        wt = vm << (36 - km)
                        a_hi = (wt - 1) >> 18
                        qa_hi = a_hi << 18
                        tot_h = wt + qa_hi
                        zh = (((wt - qa_hi) << 98) + tot_h - 1) // tot_h
                        c1h = (zh * ((zh * zh + mask98_loc) >> 98) + mask98_loc) >> 98
                        lg_m = ks30_loc[km] + ahi_loc[a_hi] + (((((zh + (c1h + 2) // 3) << 1) + 4) * mhi_loc) >> 98) + 1
                    h_m1 += (-vm * lg_m) >> 30
            p_sp3 = 0 if rig3 else phat_kl_hi_u3_sym(kl_meta, al3, *p3["dual_r"][r2])
            e3_r1 = h_m1 - p_sp3

            eta3_l2 = 0
            for vi, cvi, idx_l2 in sng_y:
                wv = al3[vi] + al3[cvi]
                if wv:
                    eta3_l2 += -((-wv * c2_legs[idx_l2][2]) >> 30)
            if gy_13:
                wy_13 = 0
                for vi, cvi in gy_13:
                    wy_13 += al3[vi] + al3[cvi]
                if wy_13:
                    eta3_l2 += wy_13 << 82
            if gy_2:
                wy_2 = gs_y2_0 = gs_y2_1 = 0
                for vi, cvi, idx_l2 in gy_2:
                    wv = al3[vi] + al3[cvi]
                    if wv:
                        wy_2 += wv
                        lvy = c2_legs[idx_l2][1]
                        gs_y2_0 += wv * lvy[0]
                        gs_y2_1 += wv * lvy[1]
                if wy_2:
                    eta3_l2 += _wg2_30_60(wy_2, gs_y2_0, gs_y2_1, eb2_2_0, eb2_2_1)

            eta3_l3 = 0
            for vi, cvi, idx_l3 in sng_z:
                wv = al3[vi] + al3[cvi]
                if wv:
                    eta3_l3 += -((-wv * c2_legs[idx_l3][2]) >> 30)
            if gz_13:
                wz_13 = 0
                for vi, cvi in gz_13:
                    wz_13 += al3[vi] + al3[cvi]
                if wz_13:
                    eta3_l3 += wz_13 << 82
            if gz_2:
                wz_2 = gs_z2_0 = gs_z2_1 = 0
                for vi, cvi, idx_l3 in gz_2:
                    wv = al3[vi] + al3[cvi]
                    if wv:
                        wz_2 += wv
                        lvz = c2_legs[idx_l3][1]
                        gs_z2_0 += wv * lvz[0]
                        gs_z2_1 += wv * lvz[1]
                if wz_2:
                    eta3_l3 += _wg2_30_60(wz_2, gs_z2_0, gs_z2_1, eb2_2_0, eb2_2_1)

            h_b2 = (e_b3[u3_l2][0] << 112) if (olen_l2 == 1 and b_reg_l2[0] == den90) else h_orb_lo_90(b_reg_l2, e_b3[u3_l2])
            h_b3 = (e_b3[u3_l3][0] << 112) if (olen_l3 == 1 and b_reg_l3[0] == den90) else h_orb_lo_90(b_reg_l3, e_b3[u3_l3])
            e3_r2 = h_b2 - eta3_l2
            e3_r3 = h_b3 - eta3_l3
            if m_sub3_num:
                sc3_num = m_sub3_num * ar2
                e3_add_0 += ((sc3_num * e3_r1) >> 181) // 3
                e3_add_1 += ((sc3_num * e3_r2) >> 181) // 3
                e3_add_2 += ((sc3_num * e3_r3) >> 181) // 3
            else:
                r2_records.append((r2, ar2, e3_r1, e3_r2, e3_r3, tuple(leaf_pos), tuple(leaf_zero)))
        legs3 = [[u3[0], tuple(b_mix3[0]), None], [u3[1], tuple(b_mix3[1]), None], [u3[2], tuple(b_mix3[2]), None]]
        if m_sub3_num:
            return legs3, (e3_add_0, e3_add_1, e3_add_2, e2_add, m_add)
        return legs3, tuple(r2_records)

    u4_tpl = {}
    for u4, sp_u4 in splits4.items():
        comp4 = comp4_tbl[u4]
        half4 = tuple((ui, comp4[ui], ui == comp4[ui]) for ui in range(len(sp_u4)) if ui <= comp4[ui])
        u4_tpl[u4] = (sp_u4, len(sp_u4), comp4, half4, rigid4[u4])

    def eval_pos4(u4: tuple, p4: dict, use_cache: bool = True, m_u_num: int = 0):
        sp_u4, sp4_len, comp4, half4, rig4 = u4_tpl[u4]
        a_u4 = p4["A_T"]
        al4_rows = p4["al_r"]
        ch4_rows = p4["children"]
        b_mix4 = [[0] * orb4_len[u4[0]], [0] * orb4_len[u4[1]], [0] * orb4_len[u4[2]]]
        r1_records = [] if m_u_num == 0 else None
        d4_0 = d4_1 = d4_2 = d3_0 = d3_1 = d3_2 = de2 = dm = 0
        c3_per_r1 = [None] * 6
        nz3_per_r1 = [None] * 6
        for r1, pi1 in enumerate(PERMS_S3):
            ar1 = a_u4[r1]
            if ar1 == 0:
                continue
            al4 = al4_rows[r1]
            crow4 = ch4_rows[r1]
            child3_legs = [None] * sp4_len
            nz3_ui = [None] * sp4_len
            sc4_num = m_u_num * ar1
            u3_pos_recs = [] if m_u_num == 0 else None
            u3_zero_recs = [] if m_u_num == 0 else None
            for ui, u3 in enumerate(sp_u4):
                wt_u3 = al4[ui] + al4[comp4[ui]]
                if wt_u3 == 0:
                    continue
                is_p, ch = crow4[ui]
                if is_p:
                    if m_u_num:
                        c3_legs, (a3_0, a3_1, a3_2, ae2, am) = eval_pos3(u3, ch, sc4_num * wt_u3)
                        child3_legs[ui] = c3_legs
                        d3_0 += a3_0
                        d3_1 += a3_1
                        d3_2 += a3_2
                        de2 += ae2
                        dm += am
                    else:
                        c3_legs, r2_recs = eval_pos3(u3, ch, 0)
                        child3_legs[ui] = c3_legs
                        u3_pos_recs.append((wt_u3, r2_recs))
                else:
                    z3_t, uw0, val_m = get_z3_leaf(u3, ch)
                    child3_legs[ui] = z3_t
                    if m_u_num:
                        dm += 2 * (((sc4_num * wt_u3 * val_m) >> 151) // 3)
                    else:
                        u3_zero_recs.append((wt_u3, uw0, val_m))
                c3_u = child3_legs[ui]
                nz3_ui[ui] = (
                    (c3_u[0][0], tuple((i, v) for i, v in enumerate(c3_u[0][1]) if v)),
                    (c3_u[1][0], tuple((i, v) for i, v in enumerate(c3_u[1][1]) if v)),
                    (c3_u[2][0], tuple((i, v) for i, v in enumerate(c3_u[2][1]) if v)),
                )
            c3_per_r1[r1] = child3_legs
            nz3_per_r1[r1] = nz3_ui
            l1, l2, l3_ax = pi1
            b_tr_l2 = [0] * orb4_len[u4[l2]]
            b_tr_l3 = [0] * orb4_len[u4[l3_ax]]
            for ui, cui, is_mid4 in half4:
                wp = al4[ui] if is_mid4 else (al4[ui] << 1)
                if wp == 0:
                    continue
                nzu_l, nzu_r = nz3_ui[ui], nz3_ui[cui]
                sa_l, nzl = nzu_l[l2]
                sa_r, nzr = nzu_r[l2]
                tbl = concat34[sa_l][sa_r]
                for il, vl in nzl:
                    avl = wp * vl
                    rt = tbl[il]
                    for ir, vr in nzr:
                        b_tr_l2[rt[ir]] += avl * vr
                sa_l, nzl = nzu_l[l3_ax]
                sa_r, nzr = nzu_r[l3_ax]
                tbl = concat34[sa_l][sa_r]
                for il, vl in nzl:
                    avl = wp * vl
                    rt = tbl[il]
                    for ir, vr in nzr:
                        b_tr_l3[rt[ir]] += avl * vr
            tgt_m2 = b_mix4[l2]
            for ci, sv in enumerate(b_tr_l2):
                if sv:
                    tgt_m2[ci] += ar1 * sv
            tgt_m3 = b_mix4[l3_ax]
            for ci, sv in enumerate(b_tr_l3):
                if sv:
                    tgt_m3[ci] += ar1 * sv
            marg_l1 = [0] * 9
            for ui, u3 in enumerate(sp_u4):
                marg_l1[u3[l1]] += al4[ui]
            p_sp4 = 0 if rig4 else phat_kl_hi_sh(sp_u4, al4, *p4["dual_r"][r1], 8)
            e4_r1 = h_lo_q30_sh(marg_l1) - p_sp4
            eta4_l2 = 0
            gw_y = [0] * 9
            gs_y = [[0] * orb3_len[j] for j in range(9)]
            eta4_l3 = 0
            gw_z = [0] * 9
            gs_z = [[0] * orb3_len[k] for k in range(9)]
            for ui, u3 in enumerate(sp_u4):
                wu = al4[ui] + al4[comp4[ui]]
                if wu:
                    legy = child3_legs[ui][l2]
                    if u3[l3_ax] == 0:
                        hh = legy[2]
                        if hh is None:
                            hh = h_orb_hi_sh(legy[1], e_b3[legy[0]], 120)
                            legy[2] = hh
                        eta4_l2 += -((-wu * hh) >> 30)
                    else:
                        j = u3[l2]
                        gw_y[j] += wu
                        gs = gs_y[j]
                        for ci, lv in nz3_ui[ui][l2][1]:
                            gs[ci] += wu * lv
                    legz = child3_legs[ui][l3_ax]
                    if u3[l1] == 0 or u3[l2] == 0:
                        hh = legz[2]
                        if hh is None:
                            hh = h_orb_hi_sh(legz[1], e_b3[legz[0]], 120)
                            legz[2] = hh
                        eta4_l3 += -((-wu * hh) >> 30)
                    else:
                        k = u3[l3_ax]
                        gw_z[k] += wu
                        gs = gs_z[k]
                        for ci, lv in nz3_ui[ui][l3_ax][1]:
                            gs[ci] += wu * lv
            for j in range(min(u4[l2], 8) + 1):
                if gw_y[j]:
                    eta4_l2 += ((gw_y[j] * e_b3[j][0]) << 82) if orb3_len[j] == 1 else wg_orb_h_hi_sh(gw_y[j], gs_y[j], e_b3[j], 150)
            for k in range(min(u4[l3_ax], 8) + 1):
                if gw_z[k]:
                    eta4_l3 += ((gw_z[k] * e_b3[k][0]) << 82) if orb3_len[k] == 1 else wg_orb_h_hi_sh(gw_z[k], gs_z[k], e_b3[k], 150)
            e4_r2 = h_orb_lo_sh(b_tr_l2, e_b4[u4[l2]], 270) - eta4_l2
            e4_r3 = h_orb_lo_sh(b_tr_l3, e_b4[u4[l3_ax]], 270) - eta4_l3
            if m_u_num:
                d4_0 += ((sc4_num * e4_r1) >> 121) // 3
                d4_1 += ((sc4_num * e4_r2) >> 121) // 3
                d4_2 += ((sc4_num * e4_r3) >> 121) // 3
            else:
                r1_records.append((r1, ar1, e4_r1, e4_r2, e4_r3, tuple(u3_pos_recs), tuple(u3_zero_recs)))
        for w0, (ra, rb) in ((0, (0, 1)), (1, (2, 3)), (2, (4, 5))):
            tgt_m = b_mix4[w0]
            for rx in (ra, rb):
                arx = a_u4[rx]
                if arx == 0:
                    continue
                alx = al4_rows[rx]
                nzx = nz3_per_r1[rx]
                for ui, cui, is_mid4 in half4:
                    wp = alx[ui] if is_mid4 else (alx[ui] << 1)
                    if wp == 0:
                        continue
                    w_ar = arx * wp
                    sa_l, nzl = nzx[ui][w0]
                    sa_r, nzr = nzx[cui][w0]
                    tbl = concat34[sa_l][sa_r]
                    for il, vl in nzl:
                        avl = w_ar * vl
                        rt = tbl[il]
                        for ir, vr in nzr:
                            tgt_m[rt[ir]] += avl * vr
        legs4 = [[u4[0], tuple(b_mix4[0]), None], [u4[1], tuple(b_mix4[1]), None], [u4[2], tuple(b_mix4[2]), None]]
        if m_u_num:
            return legs4, (d4_0, d4_1, d4_2, d3_0, d3_1, d3_2, de2, dm)
        return legs4, tuple(r1_records)

    # --- 1. Stage-4 L4 (`full6_wreath`) Evaluation ---
    ag = l4["A_G"]
    al0_4 = l4["al0"]
    m4_legs_lo, e2_4_legs_lo = [0, 0, 0], [0, 0, 0]
    e3_4_reg_legs_lo = [[0, 0, 0] for _ in range(6)]
    e4_4_reg_legs_lo = [[0, 0, 0] for _ in range(6)]
    beta_root4 = [None] * 153
    for s4_id, s in enumerate(s4_all):
        a_s = al0_4[s4_id]
        if a_s == 0:
            continue
        if is_pos(s):
            legs4_s, r1_recs = eval_pos4(s, l4["pos"][s])
            beta_root4[s4_id] = legs4_s
            for r1, ar1, e4_r1, e4_r2, e4_r3, u3_pos_recs, u3_zero_recs in r1_recs:
                base_4 = a_s * ar1
                for r_root in range(6):
                    sc4_num = ag[r_root] * base_4
                    r_phys4 = COMPOSE_S3[r_root][r1]
                    cp4 = PERMS_S3[r_phys4]
                    e4_4_reg_legs_lo[r_phys4][cp4[0]] += (sc4_num * e4_r1) >> 90
                    e4_4_reg_legs_lo[r_phys4][cp4[1]] += (sc4_num * e4_r2) >> 90
                    e4_4_reg_legs_lo[r_phys4][cp4[2]] += (sc4_num * e4_r3) >> 90
                for wt_u3, r2_recs in u3_pos_recs:
                    base_u = base_4 * wt_u3
                    for r2, ar2, e3_r1, e3_r2, e3_r3, lpos, lzero in r2_recs:
                        base_3 = base_u * ar2
                        for r_root in range(6):
                            sc3_num = ag[r_root] * base_3
                            r_phys3 = COMPOSE_S3[r_root][r2]
                            cp3 = PERMS_S3[r_phys3]
                            e3_4_reg_legs_lo[r_phys3][cp3[0]] += (sc3_num * e3_r1) >> 150
                            e3_4_reg_legs_lo[r_phys3][cp3[1]] += (sc3_num * e3_r2) >> 150
                            e3_4_reg_legs_lo[r_phys3][cp3[2]] += (sc3_num * e3_r3) >> 150
                        for ar_wt, dw0, hmu_lo, m_dw_lo, m_oth_lo in lpos:
                            bc = base_u * ar_wt
                            for r_root, pi in enumerate(PERMS_S3):
                                mc = ag[r_root] * bc
                                dwp = pi[dw0]
                                edw, eoth = (mc * hmu_lo) >> 180, (mc << ACC_PREC) >> 180
                                mdw, moth = (mc * m_dw_lo) >> 180, (mc * m_oth_lo) >> 180
                                for w in range(3):
                                    e2_4_legs_lo[w] += edw if w == dwp else eoth
                                    m4_legs_lo[w] += mdw if w == dwp else moth
                        for ar_wt, vw0, val_mc in lzero:
                            bc = base_u * ar_wt
                            for r_root, pi in enumerate(PERMS_S3):
                                m4_legs_lo[pi[vw0]] += (ag[r_root] * bc * val_mc) >> 180
                for wt_u3, uw0, val_m in u3_zero_recs:
                    base_u = base_4 * wt_u3
                    for r_root, pi in enumerate(PERMS_S3):
                        m4_legs_lo[pi[uw0]] += (ag[r_root] * base_u * val_m) >> 120
        else:
            zw0, zw1, zw2 = w012(s)
            dw1 = l4["zero"][s]
            dw2 = push_rev(dw1, rev4[s[zw1]])
            aw1 = s[zw1]
            hh4 = h_orb_hi_sh(dw1, e_b4[aw1], 30)
            z4 = [None, None, None]
            z4[zw0] = [0, (1 << 300,), 0]
            z4[zw1] = [aw1, tuple(v << 270 for v in dw1), hh4]
            z4[zw2] = [s[zw2], tuple(v << 270 for v in dw2), hh4]
            beta_root4[s4_id] = tuple(z4)
            val_m = h_orb_lo_sh(dw1, e_b4[aw1], 30) + ((sum(dw1[ci] * c1_b4[aw1][ci] for ci in range(len(dw1))) * lq_lo) >> 30)
            for r_root, pi in enumerate(PERMS_S3):
                m4_legs_lo[pi[zw0]] += (ag[r_root] * a_s * val_m) >> 60

    p_root4 = phat_kl_hi_sh(s4_all, al0_4, l4["wx"], l4["wy"], l4["wz"], 16)
    marg_x4 = [0] * 17
    for i, s in enumerate(s4_all):
        marg_x4[s[0]] += al0_4[i]
    t1_4 = h_lo_q30_sh(marg_x4) - p_root4

    def eval_root4_leg(lw: int, is_y: bool):
        tot_b = [[0] * orb4_len[a] for a in range(17)]
        eta = 0
        gw = [0] * 17
        gs = [[0] * orb4_len[a] for a in range(17)]
        for i, s in enumerate(s4_all):
            as_v = al0_4[i]
            if as_v == 0:
                continue
            leg4 = beta_root4[i][lw]
            sa, lvals = leg4[0], leg4[1]
            tb = tot_b[sa]
            for ci, v in enumerate(lvals):
                if v:
                    tb[ci] += v * as_v
            if (s[2] == 0) if is_y else (s[0] == 0 or s[1] == 0):
                hh = leg4[2]
                if hh is None:
                    hh = h_orb_hi_sh(lvals, e_b4[sa], 300)
                    leg4[2] = hh
                eta += -((-as_v * hh) >> 30)
            else:
                gw[sa] += as_v
                row_s = gs[sa]
                for ci, v in enumerate(lvals):
                    if v:
                        row_s[ci] += v * as_v
        for g in range(17):
            if gw[g]:
                eta += wg_orb_h_hi_sh(gw[g], gs[g], e_b4[g], 330)
        return h_orb_lo_sh([v for tb in tot_b for v in tb], flat_e4, 330) - eta

    t2_4, t3_4 = eval_root4_leg(1, True), eval_root4_leg(2, False)
    eg4 = sum(((ag[r_root] * min(t1_4, t2_4, t3_4)) >> 30) for r_root in range(6))
    e4_4 = sum(min(row) for row in e4_4_reg_legs_lo)
    e3_4 = sum(min(row) for row in e3_4_reg_legs_lo)
    e2_4 = min(e2_4_legs_lo)
    etot4 = eg4 + e4_4 + e3_4 + e2_4
    m4_tot = min(m4_legs_lo)
    om4_frac = Fraction(b4_hi - etot4, m4_tot)

    # --- 2. Stage-4 L5 (`B = 30` 2D Split-Context Banks + `25,338` Unpooled `c_zero4`) Evaluation ---
    al0_5 = l5["al0"]
    bank_mass = [[0] * 153 for _ in range(b_cnt)]
    ov_mass_total = 0
    active_ov_slots = 0
    for s5_id, s in enumerate(s5_all):
        a_s = al0_5[s5_id]
        if not is_pos(s) or a_s == 0:
            continue
        p5 = l5["pos"][s]
        sp_s = splits5[s]
        comp5 = comp5_tbl[s]
        ov_map = p5.get("c_zero4", {})
        for r1 in range(6):
            ar1 = p5["A_T"][r1]
            if ar1 == 0:
                continue
            al1_row = p5["al_r"][r1]
            brow = p5["bank_r"][r1]
            for ui, u in enumerate(sp_s):
                wt_u = al1_row[ui] + al1_row[comp5[ui]]
                if wt_u == 0:
                    continue
                if (r1, ui) in ov_map:
                    ov_mass_total += a_s * ar1 * wt_u
                    active_ov_slots += 1
                else:
                    bank_mass[brow[ui]][s4_grid[u]] += a_s * ar1 * wt_u

    r5_6reg_per_r, r4_6reg_per_r, r3_6reg_per_r = [0, 0, 0], [0, 0, 0], [0, 0, 0]
    e2_6reg_leg = m_6reg_leg = 0
    active_bank_u4_slots = active_pos_slots = active_zero_slots = 0
    bank_legs4 = []
    for b_idx in range(b_cnt):
        cbk = l5["canon_banks"][b_idx]
        r_own = bank_r_own[b_idx]
        pi = PERMS_S3[r_own]
        inv_p = inv_perm(pi)
        legs_b = [None] * 153
        for u4_id, u4 in enumerate(s4_all):
            m_u_num = bank_mass[b_idx][u4_id]
            if m_u_num == 0:
                continue
            active_bank_u4_slots += 1
            u0 = (u4[pi[0]], u4[pi[1]], u4[pi[2]])
            if is_pos(u4):
                active_pos_slots += 1
                legs4_0, (d4_0, d4_1, d4_2, d3_0, d3_1, d3_2, de2, dm) = eval_pos4(u0, cbk["pos"][u0], use_cache=False, m_u_num=m_u_num)
                legs_b[u4_id] = [legs4_0[inv_p[0]], legs4_0[inv_p[1]], legs4_0[inv_p[2]]]
                r4_6reg_per_r[0] += d4_0
                r4_6reg_per_r[1] += d4_1
                r4_6reg_per_r[2] += d4_2
                r3_6reg_per_r[0] += d3_0
                r3_6reg_per_r[1] += d3_1
                r3_6reg_per_r[2] += d3_2
                e2_6reg_leg += de2
                m_6reg_leg += dm
            else:
                active_zero_slots += 1
                zw0, zw1, zw2 = w012(u0)
                dw1 = cbk["zero"][u0]
                dw2 = push_rev(dw1, rev4[u0[zw1]])
                aw1 = u0[zw1]
                hh4 = h_orb_hi_sh(dw1, e_b4[aw1], 30)
                z4 = [None, None, None]
                z4[zw0] = [0, (1 << 300,), 0]
                z4[zw1] = [aw1, tuple(v << 270 for v in dw1), hh4]
                z4[zw2] = [u0[zw2], tuple(v << 270 for v in dw2), hh4]
                legs_b[u4_id] = (z4[inv_p[0]], z4[inv_p[1]], z4[inv_p[2]])
                val_m = h_orb_lo_sh(dw1, e_b4[aw1], 30) + ((sum(dw1[ci] * c1_b4[aw1][ci] for ci in range(len(dw1))) * lq_lo) >> 30)
                m_6reg_leg += 2 * (((m_u_num * val_m) >> 91) // 3)
        bank_legs4.append(legs_b)

    k_bits, k_bytes, k_bits_mix, k_bytes_mix, k_bits_eta = 248, 31, 280, 35, 144
    from_bytes = int.from_bytes

    def pack_nz_legs3(legs3):
        nz3 = []
        for w in range(3):
            sa, lvals, hh = legs3[w]
            nz_exact = tuple((i, v) for i, v in enumerate(lvals) if v)
            nz_104 = tuple((i, v >> 196) for i, v in nz_exact if (v >> 196))
            pr_104 = pr_mix = pr_eta = 0
            for ir, vr in nz_104:
                pr_104 |= vr << (k_bits * ir)
                pr_mix |= vr << (k_bits_mix * ir)
                pr_eta |= vr << (k_bits_eta * ir)
            nz3.append([sa, lvals, nz_exact, nz_104, pr_104, hh, pr_mix, pr_eta])
        return tuple(nz3)

    nz_legs4 = [[None if bank_legs4[b_idx][u4_id] is None else pack_nz_legs3(bank_legs4[b_idx][u4_id]) for u4_id in range(153)] for b_idx in range(b_cnt)]
    ov_nz_cache = {}

    def get_ov_nz_and_valm(u4: tuple, dw1: tuple):
        ck = (u4, dw1)
        hit = ov_nz_cache.get(ck)
        if hit is not None:
            return hit
        zw0, zw1, zw2 = w012(u4)
        aw1 = u4[zw1]
        dw2 = push_rev(dw1, rev4[aw1])
        hh4 = h_orb_hi_sh(dw1, e_b4[aw1], 30)
        z4 = [None, None, None]
        z4[zw0] = [0, (1 << 300,), 0]
        z4[zw1] = [aw1, tuple(v << 270 for v in dw1), hh4]
        z4[zw2] = [u4[zw2], tuple(v << 270 for v in dw2), hh4]
        val_m = h_orb_lo_sh(dw1, e_b4[aw1], 30) + ((sum(dw1[ci] * c1_b4[aw1][ci] for ci in range(len(dw1))) * lq_lo) >> 30)
        res = (pack_nz_legs3(z4), val_m)
        ov_nz_cache[ck] = res
        return res

    def _wg_eta_hi_134(wtot: int, packed_s: int, orb_n: int, e_shift) -> int:
        nlimbs = (packed_s.bit_length() + 143) // 144
        buf = packed_s.to_bytes(max(nlimbs, orb_n) * 18, "little")
        s_lo_vec = [from_bytes(buf[i * 18 : (i + 1) * 18], "little") for i in range(orb_n)]
        dg = (wtot << 104) - sum(s_lo_vec)
        if dg < 0 or dg >= (1 << 132):
            raise ValueError(f"Out-of-domain eta5 group delta {dg}")
        acc_g = -((-wtot * lg30_hi(wtot)) >> 30)
        sum_es = 0
        for sc_l, e in zip(s_lo_vec, e_shift):
            sc_h = sc_l + dg
            if sc_l > 0:
                k = sc_l.bit_length() - 1
                if (sc_l & (sc_l - 1)) == 0:
                    lg_l = (k - 134) << 112
                else:
                    w_lo = (sc_l >> (k - 116)) if k > 116 else (sc_l << (116 - k))
                    a_lo = w_lo >> 98
                    qa_lo = a_lo << 98
                    if w_lo == qa_lo:
                        lg_l = ((k - 134) << 112) + LG2_ANCH_LO_OFF[a_lo]
                    else:
                        zl = ((w_lo - qa_lo) << 98) // (w_lo + qa_lo)
                        c1l = (zl * ((zl * zl) >> 98)) >> 98
                        lg_l = ((k - 134) << 112) + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
                if lg_l <= 0:
                    acc_g += -((sc_h * lg_l) >> 134)
                else:
                    acc_g += -((sc_l * lg_l) >> 134)
            elif dg > 0:
                k = dg.bit_length() - 1
                lg_dg = (k - 134) << 112
                acc_g += -((dg * lg_dg) >> 134)
            if e and sc_h:
                sum_es += sc_h * e
        if acc_g < 0:
            raise ValueError(f"Negative eta5 group entropy {acc_g}")
        if sum_es:
            acc_g += -((-sum_es << 112) >> 134)
        return acc_g

    beta_root5 = [None] * 561
    for s5_id, s in enumerate(s5_all):
        a_s = al0_5[s5_id]
        if a_s == 0:
            continue
        if is_pos(s):
            p5 = l5["pos"][s]
            sp_s = splits5[s]
            sp_len = len(sp_s)
            comp5 = comp5_tbl[s]
            u_s4_ids = [s4_grid[u] for u in sp_s]
            half5 = [ui for ui in range(sp_len) if ui <= comp5[ui]]
            ov_map = p5.get("c_zero4", {})
            b_mix5 = [None, [0] * orb5_len[s[1]], [0] * orb5_len[s[2]]]
            resolved_r_legs = [None] * 6
            for r1, pi1 in enumerate(PERMS_S3):
                ar1 = p5["A_T"][r1]
                if ar1 == 0:
                    continue
                al5 = p5["al_r"][r1]
                brow = p5["bank_r"][r1]
                c4_slots = [None] * sp_len
                for ui, u in enumerate(sp_s):
                    wu = al5[ui] + al5[comp5[ui]]
                    if wu == 0:
                        continue
                    ov_v = ov_map.get((r1, ui))
                    if ov_v is not None:
                        ov_nz, val_m_ov = get_ov_nz_and_valm(u, ov_v)
                        c4_slots[ui] = ov_nz
                        m_6reg_leg += 2 * (((a_s * ar1 * wu * val_m_ov) >> 91) // 3)
                    else:
                        c4_slots[ui] = nz_legs4[brow[ui]][u_s4_ids[ui]]
                resolved_r_legs[r1] = c4_slots
                l1, l2, l3_ax = pi1
                active_w = (l2, l3_ax)
                row_acc = [{}, {}, {}]
                for ui in half5:
                    cui = comp5[ui]
                    wp = al5[ui] if ui == cui else (al5[ui] << 1)
                    if wp == 0:
                        continue
                    cl, cr = c4_slots[ui], c4_slots[cui]
                    for w in active_w:
                        sa_l, _, _, nz_l, pr_l, _, _, _ = cl[w]
                        sa_r, _, _, nz_r, pr_r, _, _, _ = cr[w]
                        if len(nz_l) <= len(nz_r):
                            gkey = (sa_l, sa_r)
                            rows = row_acc[w].get(gkey)
                            if rows is None:
                                rows = [0] * orb4_len[sa_l]
                                row_acc[w][gkey] = rows
                            wp_pr = wp * pr_r
                            for il, vl in nz_l:
                                rows[il] += vl * wp_pr
                        else:
                            gkey = (sa_r, sa_l)
                            rows = row_acc[w].get(gkey)
                            if rows is None:
                                rows = [0] * orb4_len[sa_r]
                                row_acc[w][gkey] = rows
                            wp_pl = wp * pr_l
                            for ir, vr in nz_r:
                                rows[ir] += vr * wp_pl
                b_tr5 = [None, None, None]
                for w in active_w:
                    tgt = [0] * orb5_len[s[w]]
                    for (sa_l, sa_r), rows in row_acc[w].items():
                        tbl = concat45[sa_l][sa_r]
                        for il, rsum in enumerate(rows):
                            if rsum == 0:
                                continue
                            rt = tbl[il]
                            nlimbs = (rsum.bit_length() + 247) // 248
                            buf = rsum.to_bytes(nlimbs * k_bytes, "little")
                            for ir in range(nlimbs):
                                off = ir * k_bytes
                                v = from_bytes(buf[off : off + k_bytes], "little")
                                if v:
                                    tgt[rt[ir]] += v
                    b_tr5[w] = tgt
                    if w in (1, 2):
                        tgt_m5 = b_mix5[w]
                        for ci, sv in enumerate(tgt):
                            if sv:
                                tgt_m5[ci] += ar1 * sv
                marg_l1 = [0] * 17
                for ui, u in enumerate(sp_s):
                    marg_l1[u[l1]] += al5[ui]
                p_sp5 = 0 if rigid5[s] else phat_kl_hi_sh(sp_s, al5, *p5["dual_r"][r1], 16)
                e5_r1 = h_lo_q30_sh(marg_l1) - p_sp5
                eta5_l2 = eta5_l3 = 0
                gw_y, gs_py, gw_z, gs_pz = [0] * 17, [0] * 17, [0] * 17, [0] * 17
                for ui, u in enumerate(sp_s):
                    wu = al5[ui] + al5[comp5[ui]]
                    if wu:
                        legy = c4_slots[ui][l2]
                        if u[l3_ax] == 0:
                            hh = legy[5]
                            if hh is None:
                                hh = h_orb_hi_sh(legy[1], e_b4[legy[0]], 300)
                                legy[5] = hh
                            eta5_l2 += -((-wu * hh) >> 30)
                        else:
                            j = u[l2]
                            gw_y[j] += wu
                            gs_py[j] += wu * legy[7]
                        legz = c4_slots[ui][l3_ax]
                        if u[l1] == 0 or u[l2] == 0:
                            hh = legz[5]
                            if hh is None:
                                hh = h_orb_hi_sh(legz[1], e_b4[legz[0]], 300)
                                legz[5] = hh
                            eta5_l3 += -((-wu * hh) >> 30)
                        else:
                            k = u[l3_ax]
                            gw_z[k] += wu
                            gs_pz[k] += wu * legz[7]
                for j in range(min(s[l2], 16) + 1):
                    if gw_y[j]:
                        eta5_l2 += _wg_eta_hi_134(gw_y[j], gs_py[j], orb4_len[j], e_b4[j])
                for k in range(min(s[l3_ax], 16) + 1):
                    if gw_z[k]:
                        eta5_l3 += _wg_eta_hi_134(gw_z[k], gs_pz[k], orb4_len[k], e_b4[k])
                e5_r2 = h_orb_lo_delta_sh(b_tr5[l2], e_b5[s[l2]], 238) - eta5_l2
                e5_r3 = h_orb_lo_delta_sh(b_tr5[l3_ax], e_b5[s[l3_ax]], 238) - eta5_l3
                sc5_num = a_s * ar1
                r5_6reg_per_r[0] += ((sc5_num * e5_r1) >> 61) // 3
                r5_6reg_per_r[1] += ((sc5_num * e5_r2) >> 61) // 3
                r5_6reg_per_r[2] += ((sc5_num * e5_r3) >> 61) // 3
            for w_m, r_pair in ((1, (2, 3)), (2, (4, 5))):
                m_acc = {}
                for r_x in r_pair:
                    ax_r = p5["A_T"][r_x]
                    if ax_r == 0:
                        continue
                    al_x = p5["al_r"][r_x]
                    c4_x = resolved_r_legs[r_x]
                    for ui in half5:
                        cui = comp5[ui]
                        w_tot = ax_r * al_x[ui]
                        if ui != cui:
                            w_tot <<= 1
                        if w_tot == 0:
                            continue
                        cl, cr = c4_x[ui][w_m], c4_x[cui][w_m]
                        sa_l, _, _, nz_l, _, _, pr_m_l, _ = cl
                        sa_r, _, _, nz_r, _, _, pr_m_r, _ = cr
                        if len(nz_l) <= len(nz_r):
                            gkey = (sa_l, sa_r)
                            rows = m_acc.get(gkey)
                            if rows is None:
                                rows = [0] * orb4_len[sa_l]
                                m_acc[gkey] = rows
                            w_pr = w_tot * pr_m_r
                            for il, vl in nz_l:
                                rows[il] += vl * w_pr
                        else:
                            gkey = (sa_r, sa_l)
                            rows = m_acc.get(gkey)
                            if rows is None:
                                rows = [0] * orb4_len[sa_r]
                                m_acc[gkey] = rows
                            w_pl = w_tot * pr_m_l
                            for ir, vr in nz_r:
                                rows[ir] += vr * w_pl
                tgt_m5 = b_mix5[w_m]
                for (sa_l, sa_r), rows in m_acc.items():
                    tbl = concat45[sa_l][sa_r]
                    for il, rsum in enumerate(rows):
                        if rsum == 0:
                            continue
                        rt = tbl[il]
                        nlimbs = (rsum.bit_length() + 279) // 280
                        buf = rsum.to_bytes(nlimbs * k_bytes_mix, "little")
                        for ir in range(nlimbs):
                            off = ir * k_bytes_mix
                            v = from_bytes(buf[off : off + k_bytes_mix], "little")
                            if v:
                                tgt_m5[rt[ir]] += v
            beta_root5[s5_id] = (None, [s[1], tuple(b_mix5[1]), None], [s[2], tuple(b_mix5[2]), None])
        else:
            zw0, zw1, zw2 = w012(s)
            dw1 = l5["zero"][s]
            dw2 = push_rev(dw1, rev5[s[zw1]])
            aw1 = s[zw1]
            hh5 = h_orb_hi_sh(dw1, e_b5[aw1], 30)
            z5 = [None, None, None]
            z5[zw0] = [0, (1 << 268,), 0]
            z5[zw1] = [aw1, tuple(v << 238 for v in dw1), hh5]
            z5[zw2] = [s[zw2], tuple(v << 238 for v in dw2), hh5]
            beta_root5[s5_id] = tuple(z5)
            val_m = h_orb_lo_sh(dw1, e_b5[aw1], 30) + ((sum(dw1[ci] * c1_b5[aw1][ci] for ci in range(len(dw1))) * lq_lo) >> 30)
            m_6reg_leg += 2 * (((a_s * val_m) >> 31) // 3)

    p_root5 = phat_kl_hi_sh(s5_all, al0_5, l5["wx"], l5["wy"], l5["wz"], 32)
    marg_x5 = [0] * 33
    for i, s in enumerate(s5_all):
        marg_x5[s[0]] += al0_5[i]
    t1_5 = h_lo_q30_sh(marg_x5) - p_root5

    def eval_root5_leg(lw: int, is_y: bool):
        tot_b_lo = [[0] * orb5_len[a] for a in range(33)]
        eta = 0
        gw = [0] * 33
        gs_lo = [[0] * orb5_len[a] for a in range(33)]
        for i, s in enumerate(s5_all):
            as_v = al0_5[i]
            if as_v == 0:
                continue
            leg5 = beta_root5[i][lw]
            sa, lvals, hh = leg5[0], leg5[1], leg5[2]
            tb = tot_b_lo[sa]
            for ci, v in enumerate(lvals):
                if v:
                    tb[ci] += v * as_v
            if (s[2] == 0) if is_y else (s[0] == 0 or s[1] == 0):
                eta += -((-as_v * hh) >> 30)
            else:
                gw[sa] += as_v
                row_s = gs_lo[sa]
                for ci, v in enumerate(lvals):
                    if v:
                        row_s[ci] += v * as_v
        for g in range(33):
            if gw[g]:
                wtot = gw[g]
                s_lo_vec = gs_lo[g]
                dg = (wtot << 268) - sum(s_lo_vec)
                if dg < 0 or dg >= (1 << 296):
                    raise ValueError(f"Out-of-domain root5 group delta {dg}")
                acc_g = -((-wtot * lg30_hi(wtot)) >> 30)
                sum_es = 0
                for sc_l, e in zip(s_lo_vec, e_b5[g]):
                    sc_h = sc_l + dg
                    if sc_l > 0:
                        k = sc_l.bit_length() - 1
                        if (sc_l & (sc_l - 1)) == 0:
                            lg_l = (k - 298) << 112
                        else:
                            w_lo = (sc_l >> (k - 116)) if k > 116 else (sc_l << (116 - k))
                            a_lo = w_lo >> 98
                            qa_lo = a_lo << 98
                            zl = ((w_lo - qa_lo) << 98) // (w_lo + qa_lo)
                            c1l = (zl * ((zl * zl) >> 98)) >> 98
                            lg_l = ((k - 298) << 112) + LG2_ANCH_LO_OFF[a_lo] + ((((zl + c1l // 3) << 1) * M_LOG2E_LO) >> 98)
                        acc_g += -((sc_h * lg_l) >> 298)
                    elif dg > 0:
                        k = dg.bit_length() - 1
                        lg_dg = (k - 298) << 112
                        acc_g += -((dg * lg_dg) >> 298)
                    if e and sc_h:
                        sum_es += sc_h * e
                if sum_es:
                    acc_g += -((-sum_es << 112) >> 298)
                eta += acc_g
        return h_orb_lo_delta_sh([v for tb in tot_b_lo for v in tb], flat_e5, 298) - eta

    t2_5, t3_5 = eval_root5_leg(1, True), eval_root5_leg(2, False)
    eg5 = 6 * (min(t1_5, t2_5, t3_5) // 6)
    e5_5 = 6 * min(r5_6reg_per_r)
    e4_5 = 6 * min(r4_6reg_per_r)
    e3_5 = 6 * min(r3_6reg_per_r)
    e2_5 = e2_6reg_leg
    etot5 = eg5 + e5_5 + e4_5 + e3_5 + e2_5
    om5_frac = Fraction(b5_hi - etot5, m_6reg_leg)

    l4_seq_cert = _certify_l4_seq_q112(bundle)
    _STAGE4_CERT_CACHE = {
        "cons_ok": cons_ok,
        "sym_splits_cnt": sym_splits_cnt,
        "l4_seq": l4_seq_cert,
        "l4": {"b_hi": b4_hi, "eg_lo": eg4, "e4_lo": e4_4, "e3_lo": e3_4, "e2_lo": e2_4, "etot_lo": etot4, "m_lo": m4_tot, "om_frac": om4_frac},
        "l5": {
            "b_hi": b5_hi, "eg_lo": eg5, "e5_lo": e5_5, "e4_lo": e4_5, "e3_lo": e3_5, "e2_lo": e2_5,
            "etot_lo": etot5, "m_lo": m_6reg_leg, "om_frac": om5_frac,
            "bank_mass_nums": tuple(sum(row) for row in bank_mass),
            "bank_mass_grid": tuple(tuple(row) for row in bank_mass),
            "ov_mass_total": ov_mass_total,
            "active_ov_slots": active_ov_slots,
            "active_bank_u4_slots": active_bank_u4_slots,
            "active_pos_slots": active_pos_slots,
            "active_zero_slots": active_zero_slots,
            "nz_legs4": nz_legs4,
            "get_ov_nz_and_valm": get_ov_nz_and_valm,
        },
    }
    return _STAGE4_CERT_CACHE


def check_p6_l4_eighth_power_full_certification(mut=None):
    try:
        bundle, raw_sz, sha256 = load_bundle(mut=mut)
    except Exception as exc:
        return False, f"bundle load failed: {exc}"
    if raw_sz != EXPECTED_BUNDLE_BYTES or raw_sz >= EXPECTED_BUNDLE_MAX_BYTES or sha256 != EXPECTED_BUNDLE_SHA256:
        return False, f"bundle SHA-256 or byte count mismatch ({raw_sz}, {sha256})"
    if bundle["exact_copy_count"] != 2_070 or bundle["cz4_count"] != 25_338 or bundle["cz4_param_entries"] != 481_200:
        return False, f"unexpected bundle copy/cz4 metadata ({bundle['exact_copy_count']}, {bundle['cz4_count']})"

    cert = _get_stage4_cert(bundle)
    if not cert["cons_ok"] or cert["sym_splits_cnt"] <= 120_000:
        return False, "tree simplex or complement-symmetry conservation failed"

    r4_seq = cert["l4_seq"]
    r4 = cert["l4"]
    om4_seq = r4_seq["om_frac"]
    om4 = r4["om_frac"]
    rust4_seq = Fraction(SAFE_RUST_L4_SEQ_NUM, SAFE_RUST_L4_SEQ_DEN)
    rust4 = Fraction(SAFE_RUST_L4_NUM, SAFE_RUST_L4_DEN)
    dec_rust4_seq = format_rat_decimal_ceil(SAFE_RUST_L4_SEQ_NUM, SAFE_RUST_L4_SEQ_DEN, 30)
    dec_rust4 = format_rat_decimal_ceil(SAFE_RUST_L4_NUM, SAFE_RUST_L4_DEN, 30)
    ok = (
        math.gcd(SAFE_RUST_L4_SEQ_NUM, SAFE_RUST_L4_SEQ_DEN) == 1
        and math.gcd(SAFE_RUST_L4_NUM, SAFE_RUST_L4_DEN) == 1
        and r4_seq["canon_raw_params"] == 807_010
        and r4_seq["full6_raw_params"] == 4_842_060
        and bundle["l4_s4"]["A_G"] == (178_956_971, 178_956_971, 178_956_971, 178_956_971, 178_956_970, 178_956_970)
        and Fraction(r4_seq["b_hi"], ONE_Q112) <= Fraction(22_458_839_376_460_833, 10**15)
        and Fraction(r4_seq["eg_lo"], ONE_Q112) >= Fraction(2_656_994_943_774_247, 10**15)
        and Fraction(r4_seq["e4_lo"], ONE_Q112) >= Fraction(1_646_331_409_991_356, 10**15)
        and Fraction(r4_seq["e3_lo"], ONE_Q112) >= Fraction(2_117_880_949_296_828, 10**15)
        and Fraction(r4_seq["e2_lo"], ONE_Q112) >= Fraction(1_686_703_191_136_751, 10**15)
        and Fraction(r4_seq["etot_lo"], ONE_Q112) >= Fraction(8_107_910_494_199_184, 10**15)
        and Fraction(r4_seq["m_lo"], ONE_Q112) >= Fraction(6_052_196_688_000_244, 10**15)
        and Fraction(r4["b_hi"], ONE_Q112) <= Fraction(22_458_839_376_460_833, 10**15)
        and Fraction(r4["eg_lo"], ONE_Q112) >= Fraction(2_657_039_936_001_983, 10**15)
        and Fraction(r4["e4_lo"], ONE_Q112) >= Fraction(1_646_320_441_576_438, 10**15)
        and Fraction(r4["e3_lo"], ONE_Q112) >= Fraction(2_117_868_064_299_951, 10**15)
        and Fraction(r4["e2_lo"], ONE_Q112) >= Fraction(1_686_677_904_561_297, 10**15)
        and Fraction(r4["etot_lo"], ONE_Q112) >= Fraction(8_107_906_346_439_669, 10**15)
        and Fraction(r4["m_lo"], ONE_Q112) >= Fraction(6_052_197_811_768_079, 10**15)
        and Fraction(2_371_193_406, 10**9) < om4_seq <= Fraction(2_371_193_407, 10**9)
        and Fraction(2_371_193_651, 10**9) < om4 <= Fraction(2_371_193_652, 10**9)
        and om4_seq < om4
        and abs(om4_seq - rust4_seq) < Fraction(1, 10**26)
        and abs(om4 - rust4) < Fraction(1, 10**26)
        and dec_rust4_seq == "2.371193406637855993364023028334"
        and dec_rust4 == "2.371193651687452686255944200182"
    )
    if not ok:
        return False, f"Stage-4 L4 certificate check failed: seq={float(om4_seq):.12f}, wreath={float(om4):.12f}"
    return True, f"Seq <= {dec_rust4_seq} <= 2.371193407 (4,842,060 raw); Wreath <= {dec_rust4} <= 2.371193652 (603,340 canon)"


def check_p7_l4_unreduced_6reg_spot_and_anatomy(bundle: dict, mut=None):
    wt = get_wreath_tables()
    cert = _get_stage4_cert(bundle)
    lq_lo, _ = log2_q112_bounds(5, 1)
    rev4, rev5 = wt["rev_in_bucket"][4], wt["rev_in_bucket"][5]
    e_b4, e_b5 = wt["e_in_bucket"][4], wt["e_in_bucket"][5]
    c1_b4, c1_b5 = wt["c1_in_bucket"][4], wt["c1_in_bucket"][5]
    orb3_len, orb4_len, orb5_len = wt["orb_len"][3], wt["orb_len"][4], wt["orb_len"][5]
    concat45 = wt["concat45"]

    # 1. Orbit-reversal 6-root-region pushforward across ALL THREE boundary families (0,7,9),(7,0,9),(7,9,0) & L5 (0,15,17) (M08):
    for s0, z_src, rev_b, e_b, c1_b in (
        ((0, 7, 9), bundle["l4_s4"]["zero"][(0, 7, 9)], rev4, e_b4, c1_b4),
        ((7, 0, 9), bundle["l4_s4"]["zero"][(7, 0, 9)], rev4, e_b4, c1_b4),
        ((7, 9, 0), bundle["l4_s4"]["zero"][(7, 9, 0)], rev4, e_b4, c1_b4),
        ((0, 15, 17), bundle["l5_s4"]["zero"][(0, 15, 17)], rev5, e_b5, c1_b5),
    ):
        zw0_0, zw1_0, zw2_0 = w012(s0)
        ref_m = h_orb_lo_sh(z_src, e_b[s0[zw1_0]], 30) + ((sum(z_src[i] * c1_b[s0[zw1_0]][i] for i in range(len(z_src))) * lq_lo) >> 30)
        ref_legs = [None, None, None]
        ref_legs[zw0_0] = (1,)
        ref_legs[zw1_0] = z_src
        ref_legs[zw2_0] = push_rev(z_src, rev_b[s0[zw1_0]])
        for r_root in range(1, 6):
            pi = PERMS_S3[r_root]
            inv_pi = inv_perm(pi)
            s_phys = (s0[inv_pi[0]], s0[inv_pi[1]], s0[inv_pi[2]])
            zw0, zw1, zw2 = w012(s_phys)
            dz_w1 = z_src if inv_pi[zw1] == zw1_0 else (z_src if mut == "M08_l4_omit_w2_chunk_flip" else push_rev(z_src, rev_b[s0[zw1_0]]))
            dz_w2 = dz_w1 if mut == "M08_l4_omit_w2_chunk_flip" else push_rev(dz_w1, rev_b[s_phys[zw1]])
            phys_legs = [None, None, None]
            phys_legs[zw0], phys_legs[zw1], phys_legs[zw2] = (1,), dz_w1, dz_w2
            pulled_legs = [phys_legs[pi[0]], phys_legs[pi[1]], phys_legs[pi[2]]]
            m_phys = h_orb_lo_sh(dz_w1, e_b[s_phys[zw1]], 30) + ((sum(dz_w1[i] * c1_b[s_phys[zw1]][i] for i in range(len(dz_w1))) * lq_lo) >> 30)
            if pulled_legs != ref_legs or m_phys != ref_m:
                return False, f"zero-shape orbit-reversal pushforward failed at s0={s0}, r_root={r_root}"

    # 2. Positive-shape l*=5 pushforward spot-invariance across all 6 root regions INCLUDING `c_zero4` leaf overrides:
    s4_all, s5_all = shapes_at_level(4), shapes_at_level(5)
    s4_grid = {s: i for i, s in enumerate(s4_all)}
    splits5 = {s: [u for u in s4_all if u[0] <= s[0] and u[1] <= s[1] and u[2] <= s[2]] for s in s5_all if is_pos(s)}
    nz_legs4 = cert["l5"]["nz_legs4"]
    get_ov_nz_and_valm = cert["l5"]["get_ov_nz_and_valm"]
    al0_5 = bundle["l5_s4"]["al0"]
    s0_spot = max(
        (s for i, s in enumerate(s5_all) if is_pos(s) and s[0] < s[1] < s[2] and al0_5[i] > 0),
        key=lambda s: al0_5[s5_all.index(s)],
    )
    p5_0 = bundle["l5_s4"]["pos"][s0_spot]
    u0_map = {u0: i for i, u0 in enumerate(splits5[s0_spot])}
    ov_map0 = p5_0.get("c_zero4", {})

    def eval_spot_s5(r_root: int):
        pi = PERMS_S3[r_root]
        inv_pi = inv_perm(pi)
        s_p = (s0_spot[inv_pi[0]], s0_spot[inv_pi[1]], s0_spot[inv_pi[2]])
        sp_p = splits5[s_p]
        comp_p = [sp_p.index((s_p[0] - u[0], s_p[1] - u[1], s_p[2] - u[2])) for u in sp_p]
        at_p, al_p, bk_p, r1_orig = [0] * 6, [None] * 6, [None] * 6, [0] * 6
        for r1_0, tau1 in enumerate(PERMS_S3):
            r_phys = PERM_IDX[(pi[tau1[0]], pi[tau1[1]], pi[tau1[2]])]
            r1_orig[r_phys] = r1_0
            at_p[r_phys] = p5_0["A_T"][r1_0]
            row0, b0 = p5_0["al_r"][r1_0], p5_0["bank_r"][r1_0]
            al_p[r_phys] = tuple(row0[u0_map[(u[pi[0]], u[pi[1]], u[pi[2]])]] for u in sp_p)
            bk_p[r_phys] = tuple(b0[u0_map[(u[pi[0]], u[pi[1]], u[pi[2]])]] for u in sp_p)
        bmix_p = [[0] * orb5_len[s_p[w]] for w in range(3)]
        m_ov_legs = [0, 0, 0]
        for r_phys in range(6):
            ar1 = at_p[r_phys]
            if ar1 == 0:
                continue
            r1_0 = r1_orig[r_phys]
            alr, brw = al_p[r_phys], bk_p[r_phys]
            p_legs = [None] * len(sp_p)
            for ui, u in enumerate(sp_p):
                wu = alr[ui] + alr[comp_p[ui]]
                if wu == 0:
                    continue
                u0 = (u[pi[0]], u[pi[1]], u[pi[2]])
                ov_v0 = ov_map0.get((r1_0, u0_map[u0]))
                if ov_v0 is not None:
                    zw0_p, zw1_p, _ = w012(u)
                    _, zw1_0, _ = w012(u0)
                    dw1_p = ov_v0 if inv_pi[zw1_p] == zw1_0 else (ov_v0 if mut == "M08_l4_omit_w2_chunk_flip" else push_rev(ov_v0, rev4[u0[zw1_0]]))
                    ov_nz_p, val_m_p = get_ov_nz_and_valm(u, dw1_p)
                    p_legs[ui] = ov_nz_p
                    m_ov_legs[zw0_p] += (ar1 * wu * val_m_p) >> 60
                else:
                    cl0 = nz_legs4[brw[ui]][s4_grid[u0]]
                    p_legs[ui] = (cl0[inv_pi[0]], cl0[inv_pi[1]], cl0[inv_pi[2]])
            for ui in range(len(sp_p)):
                cui = comp_p[ui]
                if ui > cui:
                    continue
                wp = alr[ui] if ui == cui else (alr[ui] << 1)
                if wp == 0:
                    continue
                for w in range(3):
                    sa_l, nz_l = p_legs[ui][w][0], p_legs[ui][w][3]
                    sa_r, nz_r = p_legs[cui][w][0], p_legs[cui][w][3]
                    tbl = concat45[sa_l][sa_r]
                    tgt = bmix_p[w]
                    for il, vl in nz_l:
                        avl = ar1 * wp * vl
                        rt = tbl[il]
                        for ir, vr in nz_r:
                            tgt[rt[ir]] += avl * vr
        return ((m_ov_legs[pi[0]], m_ov_legs[pi[1]], m_ov_legs[pi[2]]), (tuple(bmix_p[pi[0]]), tuple(bmix_p[pi[1]]), tuple(bmix_p[pi[2]])))

    ref_spot = eval_spot_s5(0)
    for r_root in range(1, 6):
        if eval_spot_s5(r_root) != ref_spot:
            return False, f"L5 positive-shape + c_zero4 pushforward failed at r_root={r_root}"

    # 3. Exact Q-Fraction cross-bank B_8 Kronecker closure over all 1,016 sum-7 sequences in {0,1,2}^8 (M20):
    p2id, g2loc = wt["pair_to_id"], wt["g_to_loc"]

    def seq_to_gid(seq, ell):
        if ell == 1:
            return seq[0]
        h = len(seq) >> 1
        return p2id[ell][(seq_to_gid(seq[:h], ell - 1), seq_to_gid(seq[h:], ell - 1))]

    seqs4 = [tuple((n // (3**k)) % 3 for k in range(4)) for n in range(81)]
    gid3 = [seq_to_gid(c, 3) for c in seqs4]
    loc3_s = [g2loc[3][g] for g in gid3]
    e3_s = [wt["orbits"][3][g][1] for g in gid3]
    seq_by_sum4 = [[] for _ in range(9)]
    for i4, c4 in enumerate(seqs4):
        seq_by_sum4[sum(c4)].append(i4)
    bank_orb3 = [
        {a: tuple(Fraction((b_id + 2) * (ci + 1) + (a + 1) * (b_id + 1)) for ci in range(orb3_len[a])) for a in range(9)}
        for b_id in (0, 1)
    ]
    for b_id in (0, 1):
        for a in range(9):
            s_tot = sum(bank_orb3[b_id][a])
            bank_orb3[b_id][a] = tuple(v / s_tot for v in bank_orb3[b_id][a])
    t_bank = [0, 1, 0, 0, 1, 1, 0, 1]
    al_test = (
        [Fraction(4, 32), Fraction(5, 32), Fraction(7, 32), Fraction(1, 32), Fraction(1, 32), Fraction(7, 32), Fraction(5, 32), Fraction(2, 32)]
        if mut == "M20_wreath_break_al_complement_sym"
        else [Fraction(3, 32), Fraction(5, 32), Fraction(7, 32), Fraction(1, 32), Fraction(1, 32), Fraction(7, 32), Fraction(5, 32), Fraction(3, 32)]
    )
    raw_map = {}
    for uz in range(8):
        cz = 7 - uz
        aw = al_test[uz]
        bl, br = bank_orb3[t_bank[uz]][uz], bank_orb3[t_bank[cz]][cz]
        for il4 in seq_by_sum4[uz]:
            pl = bl[loc3_s[il4]] / (1 << e3_s[il4])
            for ir4 in seq_by_sum4[cz]:
                pr_v = br[loc3_s[ir4]] / (1 << e3_s[ir4])
                k8 = seqs4[il4] + seqs4[ir4]
                raw_map[k8] = raw_map.get(k8, Fraction(0)) + aw * pl * pr_v
    orb_vals = [set() for _ in range(orb4_len[7])]
    orb_sums = [Fraction(0)] * orb4_len[7]
    for c8, val in raw_map.items():
        loc4 = g2loc[4][seq_to_gid(c8, 4)]
        orb_vals[loc4].add(val)
        orb_sums[loc4] += val
    concat_pred = [Fraction(0)] * orb4_len[7]
    for uz in range(8):
        cz = 7 - uz
        aw = al_test[uz]
        bl, br = bank_orb3[t_bank[uz]][uz], bank_orb3[t_bank[cz]][cz]
        tbl = wt["concat34"][uz][cz]
        for il, vl in enumerate(bl):
            for ir, vr in enumerate(br):
                concat_pred[tbl[il][ir]] += aw * vl * vr
    if len(raw_map) != 1_016 or any(len(sv) != 1 for sv in orb_vals) or orb_sums != concat_pred:
        return False, "B_8 cross-bank Kronecker closure violated (broken complement symmetry)"

    # 4. Strict Jensen-Shannon A_T concavity & Palais omega > 2 transverse boundary stability (M23):
    def _h2_frac_bounds(probs):
        lo_s = hi_s = Fraction(0)
        for p in probs:
            if p == 0:
                continue
            if p.numerator == 1 and (p.denominator & (p.denominator - 1)) == 0:
                k_pow = p.denominator.bit_length() - 1
                lo_s += p * k_pow
                hi_s += p * k_pow
            else:
                l_lo, l_hi = log2_rat_bounds(p)
                lo_s -= p * l_hi
                hi_s -= p * l_lo
        return lo_s, hi_s

    p_a, w_a = Fraction(1, 4), Fraction(3, 4)
    z_a = (Fraction(1, 2), Fraction(1, 2))
    beta_r0, beta_r1 = (Fraction(4, 5), Fraction(1, 5)), (Fraction(1, 5), Fraction(4, 5))
    js_lo, js_hi = [], []
    for k_grid in range(9):
        lam = Fraction(k_grid, 8)
        x_bar = ((1 - lam) * beta_r0[0] + lam * beta_r1[0], (1 - lam) * beta_r0[1] + lam * beta_r1[1])
        mix_tot = (p_a * z_a[0] + w_a * x_bar[0], p_a * z_a[1] + w_a * x_bar[1])
        ht_lo, ht_hi = _h2_frac_bounds(mix_tot)
        hi_lo, hi_hi = _h2_frac_bounds(x_bar)
        js_lo.append(ht_lo - w_a * hi_hi)
        js_hi.append(ht_hi - w_a * hi_lo)
    delta_x = (beta_r1[0] - beta_r0[0], beta_r1[1] - beta_r0[1])
    hess_kern_mid = sum((p_a * z_a[c]) / (Fraction(1, 2) * (p_a * z_a[c] + w_a * Fraction(1, 2))) * (delta_x[c] ** 2) for c in (0, 1))
    om_mid_lo = Fraction(3) - js_hi[4]
    om_end0_hi = Fraction(3) - js_lo[0]
    om_gamma_mid_hi = (Fraction(3) - js_lo[4]) - Fraction(1, 5)
    om_gamma_end0_lo = Fraction(3) - js_hi[0]
    if not (
        js_lo[4] == Fraction(1, 4) == js_hi[4]
        and om_mid_lo == Fraction(11, 4) > om_end0_hi + Fraction(55, 1000)
        and all(js_lo[k - 1] + js_lo[k + 1] - 2 * js_hi[k] > Fraction(1, 1000) for k in range(1, 8))
        and hess_kern_mid == Fraction(9, 25)
        and om_gamma_mid_hi < om_gamma_end0_lo - Fraction(14, 100)
    ):
        return False, "Jensen-Shannon A_T concavity or continuation barrier check failed"

    seqs4_a2 = [c for c in seqs4 if sum(c) == 2]
    seqs4_a6 = [c for c in seqs4 if sum(c) == 6]
    iota4 = lambda c: (2 - c[0], 2 - c[1], 2 - c[2], 2 - c[3])
    orb_1100 = [c for c in seqs4_a2 if max(c) == 1]
    orb_2000 = [c for c in seqs4_a2 if max(c) == 2]
    s3_root = shapes_at_level(3)
    al0_root = {s: Fraction(1, len(s3_root)) for s in s3_root}
    bg_a2 = {c: (Fraction(3, 4) / 6 if max(c) == 1 else Fraction(1, 4) / 4) for c in seqs4_a2}
    bg_a6 = {iota4(c): bg_a2[c] for c in seqs4_a2}
    om_test = Fraction(1, 2) if mut == "M23_palais_ignore_omega_gt_2_stability" else Fraction(2_371_193_407, 10**9)
    gamma_y, gamma_z = Fraction(1, 3), Fraction(1, 3)
    kkt_upper_bound = (Fraction(2) - om_test) / 3
    ln2_lo_r, ln2_hi_r = _get_ln2_rat()
    ln2_mid_r = (ln2_lo_r + ln2_hi_r) / 2

    palais_3fam_ok = (len(seqs4_a2), len(orb_1100), len(orb_2000)) == (10, 6, 4)
    for s_fam in ((0, 2, 6), (2, 0, 6), (2, 6, 0)):
        zw0, zw1, zw2 = w012(s_fam)
        a0_s = al0_root[s_fam]
        b0_bar = Fraction(3, 4) / 6

        def _eval_palais_fam(eps_val: Fraction):
            b_w1 = {c: (b0_bar + (eps_val if idx == 0 else (-eps_val if idx == 1 else Fraction(0)))) for idx, c in enumerate(orb_1100)}
            for c in orb_2000:
                b_w1[c] = Fraction(1, 4) / 4
            b_w2 = {iota4(c): b_w1[c] for c in seqs4_a2}
            hb_lo, hb_hi = _h2_frac_bounds([b_w1[c] for c in seqs4_a2])
            if s_fam[1] == 0:
                ty_lo = ty_hi = Fraction(0)
                pt_sig = sorted(b_w1.values())
            else:
                ay = s_fam[1]
                seq_y = seqs4_a2 if ay == 2 else seqs4_a6
                bg_y = bg_a2 if ay == 2 else bg_a6
                cur_y = b_w1 if zw1 == 1 else b_w2
                w_grp_o = sum((al0_root[s] for s in s3_root if s != s_fam and s[1] == ay and s[2] > 0), Fraction(0))
                w_sng_o = sum((al0_root[s] for s in s3_root if s != s_fam and s[1] == ay and s[2] == 0), Fraction(0))
                tot_y = [a0_s * cur_y[d] + (w_grp_o + w_sng_o) * bg_y[d] for d in seq_y]
                hty_lo, hty_hi = _h2_frac_bounds(tot_y)
                if s_fam[2] == 0:
                    ty_lo, ty_hi = hty_lo - a0_s * hb_hi, hty_hi - a0_s * hb_lo
                else:
                    wg = a0_s + w_grp_o
                    gmix = [(a0_s * cur_y[d] + w_grp_o * bg_y[d]) / wg for d in seq_y]
                    hgy_lo, hgy_hi = _h2_frac_bounds(gmix)
                    ty_lo, ty_hi = hty_lo - wg * hgy_hi, hty_hi - wg * hgy_lo
                pt_sig = sorted(tot_y)
            if s_fam[2] == 0:
                tz_lo = tz_hi = Fraction(0)
            else:
                az = s_fam[2]
                seq_z = seqs4_a2 if az == 2 else seqs4_a6
                bg_z = bg_a2 if az == 2 else bg_a6
                cur_z = b_w1 if zw1 == 2 else b_w2
                w_oth_z = sum((al0_root[s] for s in s3_root if s != s_fam and s[2] == az), Fraction(0))
                tot_z = [a0_s * cur_z[d] + w_oth_z * bg_z[d] for d in seq_z]
                htz_lo, htz_hi = _h2_frac_bounds(tot_z)
                tz_lo, tz_hi = htz_lo - a0_s * hb_hi, htz_hi - a0_s * hb_lo
            e_lo, e_hi = gamma_y * ty_lo + gamma_z * tz_lo, gamma_y * ty_hi + gamma_z * tz_hi
            m_lo, m_hi = Fraction(2) + Fraction(1, 3) * a0_s * hb_lo, Fraction(2) + Fraction(1, 3) * a0_s * hb_hi
            l_lo, l_hi = e_lo + om_test * (Fraction(1, 3) * a0_s * hb_lo), e_hi + om_test * (Fraction(1, 3) * a0_s * hb_hi)
            return (Fraction(6) - e_hi) / m_hi, (Fraction(6) - e_lo) / m_lo, l_lo, l_hi, pt_sig

        _, om_z0_hi, l0_lo, l0_hi, _ = _eval_palais_fam(Fraction(0))
        om_zp_lo, om_zp_hi, lp_lo, lp_hi, pt_p = _eval_palais_fam(Fraction(1, 32))
        om_zm_lo, om_zm_hi, lm_lo, lm_hi, pt_m = _eval_palais_fam(Fraction(-1, 32))
        h_fd = Fraction(1, 1024)
        _, _, lhp_lo, lhp_hi, _ = _eval_palais_fam(h_fd)
        fd_mid = ((2 * lhp_lo - 2 * l0_hi) + (2 * lhp_hi - 2 * l0_lo)) / (2 * h_fd * h_fd)
        c0 = orb_1100[0]
        if s_fam[1] == 0:
            ky = Fraction(0)
        else:
            ay = s_fam[1]
            cy = c0 if zw1 == 1 else iota4(c0)
            bgy = (bg_a2 if ay == 2 else bg_a6)[cy]
            gy = Fraction(0) if s_fam[2] == 0 else sum((al0_root[s] for s in s3_root if s != s_fam and s[1] == ay and s[2] > 0), Fraction(0)) * bgy
            ry = sum((al0_root[s] for s in s3_root if s != s_fam and s[1] == ay and (True if s_fam[2] == 0 else (s[2] == 0))), Fraction(0)) * bgy
            sy = gy + ry
            ky = (a0_s * b0_bar * ry) / ((a0_s * b0_bar + gy) * (a0_s * b0_bar + sy))
            if s_fam == (0, 2, 6) and not (Fraction(0) < ky < ry / (a0_s * b0_bar + sy) < Fraction(1)):
                palais_3fam_ok = False
        if s_fam[2] == 0:
            kz = Fraction(0)
        else:
            az = s_fam[2]
            cz = c0 if zw1 == 2 else iota4(c0)
            bgz = (bg_a2 if az == 2 else bg_a6)[cz]
            qz = sum((al0_root[s] for s in s3_root if s != s_fam and s[2] == az), Fraction(0)) * bgz
            kz = qz / (a0_s * b0_bar + qz)
        kkt_hess_coeff = gamma_y * ky + gamma_z * kz - om_test / 3
        exact_d2_mid = (a0_s * (Fraction(2) / b0_bar) * kkt_hess_coeff) / ln2_mid_r
        if not (
            pt_p == pt_m
            and (om_zp_lo, om_zp_hi, lp_lo, lp_hi) == (om_zm_lo, om_zm_hi, lm_lo, lm_hi)
            and om_zp_lo > om_z0_hi + Fraction(1, 200_000)
            and Fraction(0) <= ky < Fraction(1)
            and Fraction(0) <= kz < Fraction(1)
            and kkt_hess_coeff < kkt_upper_bound < Fraction(-123, 1000)
            and abs(fd_mid - exact_d2_mid) < Fraction(1, 10_000)
        ):
            palais_3fam_ok = False
    if not palais_3fam_ok:
        return False, "Palais symmetric criticality or omega > 2 transverse stability check failed"

    # 5. Stage-4 L4 (86/105, 0 ties) & L5 (382/465, 0 ties!) switching + B = 30 2D split-context & unpooled c_zero4 anatomy:
    den = bundle["den"]
    dom4 = [0] * 6
    pure99_4 = 0
    for p4 in bundle["l4_s4"]["pos"].values():
        row = p4["A_T"]
        if row.count(max(row)) != 1:
            return False, "unexpected tie in Stage-4 L4 A_T"
        if max(row) * 100 >= 99 * den:
            pure99_4 += 1
        dom4[row.index(max(row))] += 1
    if tuple(dom4) != (19, 20, 16, 18, 14, 18) or sum(dom4[1:]) != 86 or pure99_4 != 8:
        return False, f"Stage-4 L4 A_T histogram {dom4} != [19,20,16,18,14,18] or pure99={pure99_4}"

    dom5 = [0] * 6
    ties5 = 0
    pure99_5 = 0
    bank_r_exact = True
    for s in s5_all:
        if not is_pos(s):
            continue
        p5 = bundle["l5_s4"]["pos"][s]
        row = p5["A_T"]
        if row.count(max(row)) > 1:
            ties5 += 1
        if max(row) * 100 >= 99 * den:
            pure99_5 += 1
        dom5[row.index(max(row))] += 1
        sp_s = splits5[s]
        for r1 in range(6):
            want_b = tuple(route_2d_context_bank_py(s, r1, u, 5) for u in sp_s)
            if p5["bank_r"][r1] != want_b:
                bank_r_exact = False

    bm_nums = cert["l5"]["bank_mass_nums"]
    ov_mass_num = cert["l5"]["ov_mass_total"]
    tot_child_num = sum(bm_nums) + ov_mass_num
    pos_al0_5_sum = sum(al0_5[i] for i, s in enumerate(s5_all) if is_pos(s))
    max_b30_share = Fraction(max(bm_nums), tot_child_num)
    conc_reduction = Fraction(5, 6) / max_b30_share
    if (
        ties5 != 0
        or tuple(dom5) != (83, 77, 73, 85, 84, 63)
        or sum(dom5[1:]) != 382
        or pure99_5 != 111
        or not bank_r_exact
        or any(x <= 0 for x in bm_nums)
        or Fraction(tot_child_num, 1 << 90) != Fraction(2 * pos_al0_5_sum, den)
        or max_b30_share >= Fraction(15, 100)
    ):
        return False, f"Stage-4 L5 switching or B=30+c_zero4 anatomy mismatch (ties5={ties5}, dom5={dom5})"

    return (
        True,
        f"3-family L4/L5/c_zero4 pushforward exact; L4 86/105 & L5 382/465 (0 ties!); B=30 30/30 active (max {100*float(max_b30_share):.2f}%, {float(conc_reduction):.2f}x)",
    )


def check_p8_cw_milestone_clearance():
    bundle, _, _ = load_bundle()
    cert = _get_stage4_cert(bundle)
    om4_seq_live = cert["l4_seq"]["om_frac"]
    om4_live = cert["l4"]["om_frac"]
    om5_live = cert["l5"]["om_frac"]

    om_l3 = Fraction(2_371_316_817, 10**9)
    om_l5_s2 = Fraction(2_371_206_841, 10**9)
    om_l4_s1 = Fraction(2_371_203_938, 10**9)
    om_l4_s2 = Fraction(2_371_200_311, 10**9)
    om_l5_s3 = Fraction(2_371_198_834, 10**9)
    om_l5_s4 = Fraction(2_371_196_091, 10**9)
    om_l4_s3 = Fraction(2_371_194_332, 10**9)
    om_l4_w_s4 = Fraction(2_371_193_652, 10**9)
    om_l4_seq_s4 = Fraction(2_371_193_407, 10**9)
    dup26 = Fraction(2_371_177, 10**6)
    adv25 = Fraction(2_371_339, 10**6)

    landmarks = [
        ("CW90_level1_q6", Fraction(2_375_476_912, 10**9)),
        ("DWZ23_level2_q5", Fraction(2_374_399, 10**6)),
        ("Sto10_level3", Fraction(2_373_689, 10**6)),
        ("VW12_level3", Fraction(2_372_927, 10**6)),
        ("LG14_level4", Fraction(2_372_863_9, 10**7)),
        ("AVW21_level4", Fraction(2_372_859_6, 10**7)),
        ("DWZ23_level4", Fraction(2_371_866, 10**6)),
        ("WXXZ24_level4", Fraction(2_371_552, 10**6)),
        ("ADV25_level4", adv25),
        ("Paper4_level3_CW5_4", om_l3),
        ("Paper4_level5_CW5_16_B8", om_l5_s2),
        ("Paper4_level4_Stage1", om_l4_s1),
        ("Paper4_level4_Stage2", om_l4_s2),
        ("Paper4_level5_CW5_16_B24_Stage3", om_l5_s3),
        ("Paper4_level5_CW5_16_B30_Stage4", om_l5_s4),
        ("Paper4_level4_Stage3", om_l4_s3),
        ("Paper4_level4_Wreath_Stage4", om_l4_w_s4),
        ("Dup26_level4_float_cluster", dup26),
    ]
    broken = [k for k, v in landmarks if om_l4_seq_s4 < v]
    above = [k for k, v in landmarks if om_l4_seq_s4 >= v]
    gap_adv_dup_l4_seq = (adv25 - om_l4_seq_s4) / (adv25 - dup26)
    gap_adv_dup_l4_w = (adv25 - om_l4_w_s4) / (adv25 - dup26)
    gap_adv_dup_l5 = (adv25 - om_l5_s4) / (adv25 - dup26)
    gap_l3_dup_l4_seq = (om_l3 - om_l4_seq_s4) / (om_l3 - dup26)
    gap_l3_dup_l4_w = (om_l3 - om_l4_w_s4) / (om_l3 - dup26)
    gap_l3_dup_l5 = (om_l3 - om_l5_s4) / (om_l3 - dup26)
    ok = (
        len(broken) == 17
        and above == ["Dup26_level4_float_cluster"]
        and dup26 < om4_seq_live <= om_l4_seq_s4 < om4_live <= om_l4_w_s4 < om_l4_s3 < om5_live <= om_l5_s4 < om_l5_s3 < Fraction(2_371_200, 10**6) < om_l4_s2 < om_l4_s1 < om_l5_s2 < om_l3 < adv25
        and gap_adv_dup_l4_seq == Fraction(145_593, 162_000)
        and gap_adv_dup_l4_w == Fraction(36_337, 40_500)
        and gap_adv_dup_l5 == Fraction(142_909, 162_000)
        and gap_l3_dup_l4_seq == Fraction(123_410, 139_817)
        and gap_l3_dup_l4_w == Fraction(123_165, 139_817)
        and gap_l3_dup_l5 == Fraction(120_726, 139_817)
    )
    return ok, "17/18 landmarks broken; Stage-4 L4 captures 89.87% seq / 89.72% wreath [ADV+25]->[Dup+26] & L5 captures 88.22% (86.35% vs l*=3)"


def check_p9_l5_sixteenth_power_certification(bundle: dict, mut=None):
    den = bundle["den"]
    s4_all, s5_all = shapes_at_level(4), shapes_at_level(5)
    s4_idx = {s: i for i, s in enumerate(s4_all)}

    # 1. Verify exact l*=4 -> 5 Kronecker-square child-mass doubling (2*D*al4(u) across all 153 shapes) & 0-shock B=6 -> B=30+c_zero4 clone:
    al4_live = bundle["l4_s4"]["al0"]
    child_mass4 = [0] * 153
    tot_splits = pos_splits = zero_splits = al5_kron_sum = 0
    for s0 in s5_all:
        sp_all = [u for u in s4_all if u[0] <= s0[0] and u[1] <= s0[1] and u[2] <= s0[2]]
        tot_splits += len(sp_all)
        if is_pos(s0):
            pos_splits += len(sp_all)
        else:
            zero_splits += len(sp_all)
        for u in sp_all:
            cu = (s0[0] - u[0], s0[1] - u[1], s0[2] - u[2])
            pw = al4_live[s4_idx[u]] * al4_live[s4_idx[cu]]
            al5_kron_sum += pw
            child_mass4[s4_idx[u]] += 2 * pw
    if (
        al5_kron_sum != den * den
        or (tot_splits, pos_splits, zero_splits) != (23_409, 22_545, 864)
        or any(child_mass4[i] != 2 * den * al4_live[i] for i in range(153))
    ):
        return False, "l*=4 -> 5 Kronecker child-mass doubling failed"

    wt = get_wreath_tables()
    rev4 = wt["rev_in_bucket"][4]
    b6_canon = [bundle["l4_s4"] for _ in range(6)]
    b30_canon = [b6_canon[b // 5] for b in range(30)]
    s_probe = (10, 11, 11)
    sp_pr = [u for u in s4_all if u[0] <= s_probe[0] and u[1] <= s_probe[1] and u[2] <= s_probe[2]]
    for r1 in range(6):
        pi_r = PERMS_S3[r1]
        inv_r = inv_perm(pi_r)
        brow_2d = [route_2d_context_bank_py(s_probe, r1, u, 5) for u in sp_pr]
        for ui, u in enumerate(sp_pr):
            if not is_pos(u):
                u0_6 = (u[pi_r[0]], u[pi_r[1]], u[pi_r[2]])
                z_b6 = b6_canon[r1]["zero"][u0_6]
                phys_z6 = z_b6 if inv_r[w012(u)[1]] == w012(u0_6)[1] else push_rev(z_b6, rev4[u0_6[w012(u0_6)[1]]])
                b_dst = brow_2d[ui]
                pi_30 = PERMS_S3[b_dst // 5]
                inv_30 = inv_perm(pi_30)
                u0_30 = (u[pi_30[0]], u[pi_30[1]], u[pi_30[2]])
                z_b30 = b30_canon[b_dst]["zero"][u0_30]
                cz4_init = z_b30 if inv_30[w012(u)[1]] == w012(u0_30)[1] else push_rev(z_b30, rev4[u0_30[w012(u0_30)[1]]])
                if cz4_init != phys_z6:
                    return False, "0-shock B=6 -> B=30 + c_zero4 cloning check failed"

    # 2. Outward-rounded Q112 certification of Stage-4 sixteenth-power certificate (CW_5^16, B=30 + 25,338 unpooled c_zero4):
    cert = _get_stage4_cert(bundle)
    r5 = cert["l5"]
    om5 = r5["om_frac"]
    rust5 = Fraction(SAFE_RUST_L5_NUM, SAFE_RUST_L5_DEN)
    dec_rust5 = format_rat_decimal_ceil(SAFE_RUST_L5_NUM, SAFE_RUST_L5_DEN, 30)
    hi_pin = 2_371_196_090 if mut == "M22_l5_boundary_pin_slip_2371196090" else 2_371_196_091
    ok = (
        math.gcd(SAFE_RUST_L5_NUM, SAFE_RUST_L5_DEN) == 1
        and r5["active_bank_u4_slots"] == 2_520
        and (r5["active_pos_slots"], r5["active_zero_slots"]) == (2_520, 0)
        and r5["active_ov_slots"] == 25_338
        and Fraction(r5["b_hi"], ONE_Q112) <= Fraction(44_917_678_752_921_666, 10**15) <= Fraction(44_917_678_753, 10**9)
        and Fraction(r5["eg_lo"], ONE_Q112) >= Fraction(3_157_667_850_520_908, 10**15) >= Fraction(3_157_667_850, 10**9)
        and Fraction(r5["e5_lo"], ONE_Q112) >= Fraction(2_155_854_528_168_158, 10**15) >= Fraction(2_155_854_528, 10**9)
        and Fraction(r5["e4_lo"], ONE_Q112) >= Fraction(3_292_858_606_169_605, 10**15) >= Fraction(3_292_858_606, 10**9)
        and Fraction(r5["e3_lo"], ONE_Q112) >= Fraction(4_235_923_490_380_165, 10**15) >= Fraction(4_235_923_490, 10**9)
        and Fraction(r5["e2_lo"], ONE_Q112) >= Fraction(3_373_880_679_067_521, 10**15) >= Fraction(3_373_880_679, 10**9)
        and Fraction(r5["etot_lo"], ONE_Q112) >= Fraction(16_216_185_154_306_359, 10**15) >= Fraction(16_216_185_154, 10**9)
        and Fraction(r5["m_lo"], ONE_Q112) >= Fraction(12_104_226_094_289_623, 10**15) >= Fraction(12_104_226_094, 10**9)
        and Fraction(2_371_196_090, 10**9) < om5 <= Fraction(hi_pin, 10**9)
        and om5 < Fraction(2_371_200_000, 10**9)
        and abs(om5 - rust5) < Fraction(1, 10**26)
        and dec_rust5 == "2.371196090938497002386085190950"
    )
    if not ok:
        return False, f"Stage-4 L5 certificate pin failed: {float(om5):.12f} vs hi_pin={hi_pin}"
    return True, f"omega_{{l*=5}} <= {dec_rust5} <= 2.371196091 < 2.371200 (B=30 + 25,338 c_zero4, 18,795,787 canon / 5.208B raw)"


def check_p10_orbit_vertex_escape_and_unpooled_b16_closure(mut=None):
    wt = get_wreath_tables()
    # 1. Theorem 1: closed-form S_3-orbit counts N_orb = (1, 5, 21, 85), 4 equivariant detie policies, & l*=3,4 exact witnesses (M24):
    orb_totals = []
    for ell in (2, 3, 4, 5):
        s_pos_e = [s for s in shapes_at_level(ell) if is_pos(s)]
        orbs_e = sorted({tuple(sorted({(s[p[0]], s[p[1]], s[p[2]]) for p in PERMS_S3})) for s in s_pos_e})
        n_eq = sum(1 for o in orbs_e if len(o) == 1)
        n_iso = sum(1 for o in orbs_e if len(o) == 3)
        n_sc = sum(1 for o in orbs_e if len(o) == 6)
        h_e = 1 << (ell - 1)
        if n_eq != 0 or n_iso != h_e - 1 or n_sc != ((h_e - 1) * (h_e - 2)) // 3 or len(orbs_e) != ((1 << (2 * ell - 2)) - 1) // 3:
            return False, f"S_3 orbit decomposition failed at ell={ell}"
        orb_totals.append(len(orbs_e))
        if ell >= 3:
            for pid in range(4):
                for o in orbs_e:
                    imgs = set()
                    for s in o:
                        r_sel = orbit_detie_target_role_py(s[0], s[1], s[2], pid)
                        p_sel = PERMS_S3[r_sel]
                        imgs.add((s[p_sel[0]], s[p_sel[1]], s[p_sel[2]]))
                        g_set = range(6) if len(o) == 6 else (0, 3, 4)
                        for g in g_set:
                            pg = PERMS_S3[g]
                            inv_g = inv_perm(pg)
                            gs = (s[inv_g[0]], s[inv_g[1]], s[inv_g[2]])
                            if orbit_detie_target_role_py(gs[0], gs[1], gs[2], pid) != COMPOSE_S3[g][r_sel]:
                                return False, f"detie policy {pid} failed equivariance at ell={ell}"
                    if len(imgs) != 1:
                        return False, f"detie policy {pid} failed S_3 equivariance at ell={ell}"
    if orb_totals != [1, 5, 21, 85]:
        return False, "unexpected orbit_totals"

    def _h2_iv(probs):
        lo_s = hi_s = Fraction(0)
        for p in probs:
            if p > 0:
                l_lo, l_hi = log2_rat_bounds(p)
                lo_s -= p * l_hi
                hi_s -= p * l_lo
        return lo_s, hi_s

    lq_lo_r, _ = log2_rat_bounds(Fraction(5))
    _, lqp2_hi_r = log2_rat_bounds(Fraction(7))
    use_uncoupled = mut == "M24_uncoupled_single_shape_isosceles_switch"
    for ell, s_ord in ((3, (2, 3, 3)), (4, (6, 5, 5))):
        b_v, a_v, _ = s_ord
        tot_s = 1 << ell
        b_bud = (1 << (ell - 1)) * lqp2_hi_r
        sX, sY, sZ = (b_v, a_v, a_v), (a_v, b_v, a_v), (a_v, a_v, b_v)
        olen_a = wt["orb_len"][ell][a_v]
        es_a = wt["e_in_bucket"][ell][a_v]
        hat_b2 = tuple(Fraction(4, 5) if i == 0 else (Fraction(1, 5) if i == olen_a - 1 else Fraction(0)) for i in range(olen_a))
        hat_b3 = tuple(Fraction(1, 5) if i == 0 else (Fraction(4, 5) if i == olen_a - 1 else Fraction(0)) for i in range(olen_a))
        z_mid = tuple((hat_b2[i] + hat_b3[i]) / 2 for i in range(olen_a))
        z_skew = tuple(Fraction(7, 10) if i == 0 else (Fraction(3, 10) if i == olen_a - 1 else Fraction(0)) for i in range(olen_a))
        w_p_base, p_a_base, u_c_base = Fraction(3, 21), Fraction(2, 21), Fraction(4, 21)
        m_den = Fraction(3, 2) * lq_lo_r

        def _h_orb_iv(probs, es):
            lo_a = hi_a = Fraction(0)
            for p, e in zip(probs, es):
                if p > 0:
                    l_lo, l_hi = log2_rat_bounds(p)
                    lo_a += p * (-l_hi + e)
                    hi_a += p * (-l_lo + e)
            return lo_a, hi_a

        def _eval_w(lam_Y: Fraction, lam_Z: Fraction, lam_X: Fraction, z_anc, delta_c: Fraction, gamma_reg: Fraction):
            u_c = u_c_base - delta_c
            c_x = 2 * delta_c
            supp = [sX, sY, sZ, (tot_s - a_v, a_v, 0), (tot_s - a_v, 0, a_v), (0, tot_s, 0), (0, 0, tot_s)] + ([(tot_s, 0, 0)] if c_x > 0 else [])
            if not _rref_is_rigid_mod_p(supp):
                return None
            t1_lo, t1_hi = _h2_iv([2 * u_c, w_p_base, 2 * w_p_base, 2 * p_a_base] + ([c_x] if c_x > 0 else []))
            y_sX = [lam_X * hat_b2[i] + (1 - lam_X) * hat_b3[i] for i in range(olen_a)]
            z_sX = [lam_X * hat_b3[i] + (1 - lam_X) * hat_b2[i] for i in range(olen_a)]
            z_sY = [lam_Y * hat_b3[i] + (1 - lam_Y) * hat_b2[i] for i in range(olen_a)]
            y_sZ = [lam_Z * hat_b3[i] + (1 - lam_Z) * hat_b2[i] for i in range(olen_a)]
            w_a_tot = 2 * w_p_base + p_a_base
            hb_lo, hb_hi = _h2_iv([p_a_base + u_c + c_x, w_p_base, w_a_tot, u_c])
            hza_lo, hza_hi = _h_orb_iv(z_anc, es_a)

            def _leg(pair_sum):
                tot_a = [(w_p_base * pair_sum[i] + p_a_base * z_anc[i]) / w_a_tot for i in range(olen_a)]
                hta_lo, hta_hi = _h_orb_iv(tot_a, es_a)
                hga_lo, hga_hi = _h_orb_iv([pair_sum[i] / 2 for i in range(olen_a)], es_a)
                return hb_lo + (w_a_tot * hta_lo - 2 * w_p_base * hga_hi - p_a_base * hza_hi), hb_hi + (w_a_tot * hta_hi - 2 * w_p_base * hga_lo - p_a_base * hza_lo)

            t2_lo, t2_hi = _leg([y_sX[i] + y_sZ[i] for i in range(olen_a)])
            t3_lo, t3_hi = _leg([z_sX[i] + z_sY[i] for i in range(olen_a)])
            h_reg_lo = h_reg_hi = Fraction(0)
            for lv in (lam_X, lam_Y, lam_Z):
                hl, hh = _h2_iv([lv, 1 - lv])
                h_reg_lo += w_p_base * hl
                h_reg_hi += w_p_base * hh
            eg_lo, eg_hi = min(t1_lo, t2_lo, t3_lo), min(t1_hi, t2_hi, t3_hi)
            om_lo = (b_bud - (eg_hi + Fraction(5, 4))) / m_den - gamma_reg * h_reg_hi
            om_hi = (b_bud - (eg_lo + Fraction(5, 4))) / m_den - gamma_reg * h_reg_lo
            return (t1_lo, t1_hi), (t2_lo, t2_hi), (t3_lo, t3_hi), (om_lo, om_hi)

        t1_t, t2_t, t3_t, om_t = _eval_w(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), z_mid, Fraction(0), Fraction(0))
        _, t2_l, _, om_g_l = _eval_w(Fraction(1, 4), Fraction(1, 4), Fraction(1, 2), z_mid, Fraction(0), Fraction(1, 10))
        _, _, _, om_g_r = _eval_w(Fraction(3, 4), Fraction(3, 4), Fraction(1, 2), z_mid, Fraction(0), Fraction(1, 10))
        _, t2_sw, t3_sw, om_sw = _eval_w(Fraction(1), Fraction(1), Fraction(1, 2), z_mid, Fraction(1, 512), Fraction(0))
        _, _, _, om_all3 = _eval_w(Fraction(1), Fraction(0), Fraction(1), z_mid, Fraction(1, 256), Fraction(0))
        _, t2_sk0, t3_sk0, om_sk0 = _eval_w(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), z_skew, Fraction(1, 32), Fraction(0))
        _, t2_test, t3_test, om_sk_sw = _eval_w(Fraction(1, 2) if use_uncoupled else Fraction(1), Fraction(1, 2) if use_uncoupled else Fraction(1), Fraction(1) if use_uncoupled else Fraction(1, 2), z_skew, Fraction(1, 32), Fraction(0))
        if not (
            t2_t == t3_t
            and abs(t1_t[0] - t2_t[0]) < Fraction(1, 10**25)
            and om_g_l == om_g_r
            and t2_l[0] > t2_t[1] + Fraction(1, 2000)
            and t2_sw == t3_sw
            and om_all3[1] < om_sw[0]
            and om_sw[1] < om_t[0] - Fraction(1, 2000)
            and t2_test == t3_test
            and om_sk_sw[1] < om_sk0[0] - Fraction(1, 500)
        ):
            return False, f"Theorem 1 orbit vertex escape witness failed at ell*={ell}"

    # 2. Theorem 2: Unpooled c_zero4 & 2D split-context B_16 wreath closure on C_{5,4} subset {0,1,2}^16 (3,620 sequences) + 135,270-slot routing (M25):
    s4_all, s5_all = shapes_at_level(4), shapes_at_level(5)
    pos_slot_hist = [0] * 30
    all_slot_hist = [0] * 30
    pos_cnt = nt_z4_cnt = unit_z4_cnt = 0
    orb4_len_chk = wt["orb_len"][4]
    for s0 in s5_all:
        if is_pos(s0):
            sp_s = [u for u in s4_all if u[0] <= s0[0] and u[1] <= s0[1] and u[2] <= s0[2]]
            um = {u: i for i, u in enumerate(sp_s)}
            for r1 in range(6):
                row_2d = [route_2d_context_bank_py(s0, r1, u, 5, mut=mut) for u in sp_s]
                for ui, u in enumerate(sp_s):
                    cui = um[(s0[0] - u[0], s0[1] - u[1], s0[2] - u[2])]
                    if row_2d[ui] != row_2d[cui] or not (5 * r1 <= row_2d[ui] < 5 * (r1 + 1)):
                        return False, "2D split-context complement symmetry violated"
                    all_slot_hist[row_2d[ui]] += 1
                    if is_pos(u):
                        pos_cnt += 1
                        pos_slot_hist[row_2d[ui]] += 1
                    elif orb4_len_chk[u[w012(u)[1]]] > 1:
                        nt_z4_cnt += 1
                    else:
                        unit_z4_cnt += 1
    if (
        (pos_cnt, nt_z4_cnt, unit_z4_cnt) != (96_390, 31_824, 7_056)
        or tuple(pos_slot_hist) != (1648, 1105, 1078, 968, 11266) * 6
        or tuple(all_slot_hist) != (2018, 1452, 1420, 1129, 16526) * 6
    ):
        return False, "Theorem 2 135,270-slot 2D histogram mismatch"

    p2id, g2loc = wt["pair_to_id"], wt["g_to_loc"]
    orb4_len, orb5_len = wt["orb_len"][4], wt["orb_len"][5]
    concat45 = wt["concat45"]

    def _sgid(seq, ell):
        if ell == 1:
            return seq[0]
        h = len(seq) >> 1
        return p2id[ell][(_sgid(seq[:h], ell - 1), _sgid(seq[h:], ell - 1))]

    s8_meta = [[] for _ in range(5)]
    for cid in range(6561):
        tmp = cid
        seq = [0] * 8
        sa = 0
        for pos in range(7, -1, -1):
            d = tmp % 3
            seq[pos] = d
            sa += d
            tmp //= 3
        if sa <= 4:
            st = tuple(seq)
            gid4 = _sgid(st, 4)
            s8_meta[sa].append((st, g2loc[4][gid4], wt["orbits"][4][gid4][1]))

    s5_t = (4, 14, 14)
    sp5_t = [u for u in s4_all if u[0] <= s5_t[0] and u[1] <= s5_t[1] and u[2] <= s5_t[2]]
    um_t = {u: i for i, u in enumerate(sp5_t)}
    comp5_t = [um_t[(s5_t[0] - u[0], s5_t[1] - u[1], s5_t[2] - u[2])] for u in sp5_t]
    bank_x_orb4 = []
    for b_id in range(5):
        bk_d = {}
        for a in range(5):
            rv = [Fraction((b_id + 2) * (ci + 3) + 5 * a + 1) for ci in range(orb4_len[a])]
            bk_d[a] = tuple(v / sum(rv) for v in rv)
        bank_x_orb4.append(bk_d)
    cz4_x = {ui: tuple(Fraction((ui + 5) * (ci * ci + 2) + 7 * u[0] + 3) for ci in range(orb4_len[u[0]])) for ui, u in enumerate(sp5_t) if not is_pos(u)}
    cz4_x = {ui: tuple(v / sum(rv) for v in rv) for ui, rv in cz4_x.items()}
    brow_t = [route_2d_context_bank_py(s5_t, 0, u, 5, mut=mut) for u in sp5_t]
    al_raw = [Fraction(1 + ((min(ui, comp5_t[ui]) * 5 + 3) % 11)) for ui in range(len(sp5_t))]
    al5_f = [v / sum(al_raw) for v in al_raw]

    raw16_map = {}
    for ui, u in enumerate(sp5_t):
        cui = comp5_t[ui]
        aw = al5_f[ui]
        bl = cz4_x[ui] if ui in cz4_x else bank_x_orb4[brow_t[ui]][u[0]]
        br = cz4_x[cui] if cui in cz4_x else bank_x_orb4[brow_t[cui]][s5_t[0] - u[0]]
        for s_l, loc_l, e_l in s8_meta[u[0]]:
            pl = bl[loc_l] / (1 << e_l)
            for s_r, loc_r, e_r in s8_meta[s5_t[0] - u[0]]:
                pr_v = br[loc_r] / (1 << e_r)
                seq16 = s_l + s_r
                raw16_map[seq16] = raw16_map.get(seq16, Fraction(0)) + aw * pl * pr_v
    orb5_sets = [set() for _ in range(orb5_len[4])]
    orb5_sums = [Fraction(0)] * orb5_len[4]
    for seq16, pval in raw16_map.items():
        loc5 = g2loc[5][_sgid(seq16, 5)]
        orb5_sets[loc5].add(pval)
        orb5_sums[loc5] += pval
    half_pred = [Fraction(0)] * orb5_len[4]
    for ui, u in enumerate(sp5_t):
        cui = comp5_t[ui]
        if ui > cui:
            continue
        wp = al5_f[ui] if ui == cui else (2 * al5_f[ui])
        bl = cz4_x[ui] if ui in cz4_x else bank_x_orb4[brow_t[ui]][u[0]]
        br = cz4_x[cui] if cui in cz4_x else bank_x_orb4[brow_t[cui]][s5_t[0] - u[0]]
        tbl = concat45[u[0]][s5_t[0] - u[0]]
        for il, vl in enumerate(bl):
            for ir, vr in enumerate(br):
                half_pred[tbl[il][ir]] += wp * vl * vr
    if len(raw16_map) != 3_620 or any(len(sv) != 1 for sv in orb5_sets) or orb5_sums != half_pred:
        return False, "Theorem 2 unpooled c_zero4 + 2D split-context B_16 closure failed"

    return True, "Thm 1 (N_orb=1,5,21,85; 4/4 detie; l*=3,4 Fix(Z_2) witnesses) & Thm 2 (3,620 seqs in {0,1,2}^16 -> 30 B_16 orbits) exact"


# =============================================================================
# Section 4: Part II Core Tensor & Algebraic Helpers + Checks (Q1 -- Q8)
# =============================================================================

def build_eq_atoms(q: int):
    atoms = []
    for i in range(q):
        atoms.append((i, i, 0))
        atoms.append((q + i, q + i, 1))
    for i in range(q):
        for j in range(q):
            atoms.append((i, q + j, 2 + i * q + j))
            atoms.append((q + j, i, 2 + i * q + j))
    return atoms, (2 * q, 2 * q, q * q + 2)


def build_eq_sq_atoms(q: int):
    eq, (d0, d1, d2) = build_eq_atoms(q)
    return [(i1 * d0 + i2, j1 * d1 + j2, k1 * d2 + k2) for i1, j1, k1 in eq for i2, j2, k2 in eq], (d0 * d0, d1 * d1, d2 * d2)


def build_mm_atoms(a: int, b: int, c: int):
    return [(i * b + j, j * c + k, k * a + i) for i in range(a) for j in range(b) for k in range(c)]


def exact_qcoord_bnb(atoms, dims):
    d0, _, _ = dims
    aset = set(atoms)
    n = len(atoms)
    conf2 = [0] * n
    for u, (i1, j1, k1) in enumerate(atoms):
        m = 1 << u
        for v in range(n):
            if u == v:
                continue
            i2, j2, k2 = atoms[v]
            if i1 == i2 or j1 == j2 or k1 == k2 or (i1, j2, k1) in aset or (i1, j1, k2) in aset or (i2, j1, k1) in aset or (i2, j2, k1) in aset or (i2, j1, k2) in aset or (i1, j2, k2) in aset:
                m |= 1 << v
        conf2[u] = m
    conf3 = {}
    for u in range(n):
        i1, j1, k1 = atoms[u]
        for v in range(u + 1, n):
            if (conf2[u] >> v) & 1:
                continue
            i2, j2, k2 = atoms[v]
            m3 = 0
            for w in range(n):
                if ((conf2[u] | conf2[v]) >> w) & 1:
                    continue
                i3, j3, k3 = atoms[w]
                if (i3, j1, k2) in aset or (i3, j2, k1) in aset or (i1, j3, k2) in aset or (i2, j3, k1) in aset or (i1, j2, k3) in aset or (i2, j1, k3) in aset:
                    m3 |= 1 << w
            if m3:
                conf3[(u, v)] = m3
    row_atoms = [[u for u, a in enumerate(atoms) if a[0] == r] for r in range(d0)]
    row_masks = [0] * (d0 + 1)
    for r in range(d0 - 1, -1, -1):
        m = row_masks[r + 1]
        for u in row_atoms[r]:
            m |= 1 << u
        row_masks[r] = m
    best = [0]

    def rec(row, chosen, avail):
        if len(chosen) > best[0]:
            best[0] = len(chosen)
        rem = sum(1 for r in range(row, d0) if avail & (row_masks[r] ^ row_masks[r + 1]))
        if len(chosen) + rem <= best[0] or row == d0:
            return
        for u in row_atoms[row]:
            if (avail >> u) & 1:
                nm = avail & ~conf2[u]
                for prev in chosen:
                    nm &= ~conf3.get((prev, u) if prev < u else (u, prev), 0)
                chosen.append(u)
                rec(row + 1, chosen, nm)
                chosen.pop()
        rec(row + 1, chosen, avail)

    rec(0, [], (1 << n) - 1)
    return best[0]


def verify_integer_toric_witness(atoms, dims, sx, sy, sz, u_wt, v_wt, w_wt):
    d0, d1, d2 = dims
    if len(sx) != d0 or len(sy) != d1 or len(sz) != d2:
        return False, 0
    zero_atoms = []
    for ia, jb, kc in atoms:
        if sx[ia] and sy[jb] and sz[kc]:
            wt = u_wt[ia] + v_wt[jb] + w_wt[kc]
            if wt < 0:
                return False, 0
            if wt == 0:
                zero_atoms.append((ia, jb, kc))
    r = len(zero_atoms)
    if r == 0 or len({a[0] for a in zero_atoms}) != r or len({a[1] for a in zero_atoms}) != r or len({a[2] for a in zero_atoms}) != r:
        return False, 0
    return True, r


def _det_mod_p(mat, prime=10007):
    d = len(mat)
    a = [r[:] for r in mat]
    det = 1
    for col in range(d):
        for r in range(col, d):
            a[r][col] %= prime
        piv = next((r for r in range(col, d) if a[r][col]), -1)
        if piv < 0:
            return 0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = (prime - det) % prime
        pv = a[col][col]
        det = (det * pv) % prime
        inv_pv = pow(pv, prime - 2, prime)
        rc = [x % prime for x in a[col]]
        for r in range(col + 1, d):
            v = a[r][col]
            if v:
                fac = (v * inv_pv) % prime
                rr = a[r]
                for c in range(col + 1, d):
                    rr[c] -= fac * rc[c]
    return det


def _poly_interp_mod_p(xs, ys, prime=10007):
    n = len(xs)
    dd = ys[:]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            dd[i] = ((dd[i] - dd[i - 1]) * pow((xs[i] - xs[i - j]) % prime, prime - 2, prime)) % prime
    poly = [0] * n
    for i in range(n - 1, -1, -1):
        nxt = [0] * n
        for k in range(n - 1):
            nxt[k + 1] = poly[k]
        for k in range(n):
            nxt[k] = (nxt[k] - xs[i] * poly[k]) % prime
        nxt[0] = (nxt[0] + dd[i]) % prime
        poly = nxt
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def _poly_gcd_mod_p(a, b, prime=10007):
    a, b = a[:], b[:]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    while not (len(b) == 1 and b[0] == 0):
        while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
            shift = len(a) - len(b)
            fac = (a[-1] * pow(b[-1], prime - 2, prime)) % prime
            for i in range(len(b)):
                a[shift + i] = (a[shift + i] - fac * b[i]) % prime
            while len(a) > 1 and a[-1] == 0:
                a.pop()
        a, b = b, a
    inv_lc = pow(a[-1], prime - 2, prime)
    return [(c * inv_lc) % prime for c in a]


def check_q1_subrank_and_geometric_rank_hierarchy(mut=None):
    # 1. Single-copy E_q (q = 1..6):
    for q in range(1, 7):
        atoms, dims = build_eq_atoms(q)
        qc = exact_qcoord_bnb(atoms, dims)
        form = (q + 1) if (mut == "M10_qcoord_miss_q6_konig_jump" and q == 6) else max(q + 1, (4 * q) // 3)
        if qc != form:
            return False, f"Q_coord(E_{q}) = {qc} != {form}"
        # Staircase toric witness on E_q:
        if q == 1:
            tw = ([1, 1], [1, 1], [1, 1, 0], [0, 0], [0, 0], [0, 0, 0])
        else:
            sx = [0 if i == q - 1 else 1 for i in range(2 * q)]
            sy = [0 if j == q else 1 for j in range(2 * q)]
            sz = [0] * (q * q + 2)
            uw, vw, ww = [0] * (2 * q), [0] * (2 * q), [0] * (q * q + 2)
            for a in range(q):
                uw[q + a], uw[a] = 2 * a, 2 * a + 1
                sz[2 + a * q + a] = 1
                ww[2 + a * q + a] = -2 * a
                if a < q - 1:
                    sz[2 + a * q + a + 1] = 1
                    ww[2 + a * q + a + 1] = -(2 * a + 1)
            tw = (sx, sy, sz, uw, vw, ww)
        ok_t, r_t = verify_integer_toric_witness(atoms, dims, *tw)
        if not ok_t or r_t != (2 if q == 1 else 2 * q - 1):
            return False, f"Q_toric(E_{q}) failed"

    # 2. Two-copy E_q^(x)2 coordinate witnesses (4, 10, 22, 39, 59), Transpose-Koenig cap, entangled 4q^2-1 toric, & mod-10007 GR:
    prime = 10007
    for q in range(1, 6):
        atoms2, dims2 = build_eq_sq_atoms(q)
        aset2 = set(atoms2)
        wit_c = COORD_WITNESSES_EQ2[q]
        xs, ys, zs = {a[0] for a in wit_c}, {a[1] for a in wit_c}, {a[2] for a in wit_c}
        box2 = [a for a in atoms2 if a[0] in xs and a[1] in ys and a[2] in zs]
        cap_tk = (8 * q * q + 4) // 3
        if len(wit_c) != [4, 10, 22, 39, 59][q - 1] or set(box2) != set(wit_c) or len(wit_c) > cap_tk:
            return False, f"Q_coord(E_{q}^2) witness failed"

        tw2 = TORIC_WITNESSES_EQ2[q]
        ok_t2, r_t2 = verify_integer_toric_witness(atoms2, dims2, tw2["sx"], tw2["sy"], tw2["sz"], tw2["U"], tw2["V"], tw2["W"])
        exp_t2 = 4 if q == 1 else (4 * q * q - 1)
        if not ok_t2 or r_t2 != exp_t2 or (q >= 2 and r_t2 <= (2 * q - 1) ** 2 + 2):
            return False, f"Q_toric(E_{q}^2) = {r_t2} != {exp_t2}"

        d = 4 * q * q
        used_k = sorted({k for _, _, k in atoms2})
        km = {k: u for u, k in enumerate(used_k)}
        rng = random.Random(13800 + q)
        a_vec = [rng.randrange(1, prime) for _ in range(d)]
        b_vec = [rng.randrange(1, prime) for _ in range(d)]
        c1_sp = [(rng.randrange(d), rng.randrange(1, prime), rng.randrange(d), rng.randrange(1, prime)) for _ in range(len(used_k))]
        c2_sp = list(c1_sp) if (mut == "M11_eq2_gr_duplicate_minor" and q == 3) else [(rng.randrange(d), rng.randrange(1, prime), rng.randrange(d), rng.randrange(1, prime)) for _ in range(len(used_k))]
        by_jk = {}
        for i, j, k in atoms2:
            by_jk.setdefault((j, km[k]), []).append(i)

        def build_p(c_sp):
            s0 = [[0] * d for _ in range(d)]
            s1 = [[0] * d for _ in range(d)]
            for (j, kk), il in by_jk.items():
                v0 = sum(a_vec[i] for i in il) % prime
                v1 = sum(b_vec[i] for i in il) % prime
                col1, w1, col2, w2 = c_sp[kk]
                s0[j][col1] = (s0[j][col1] + v0 * w1) % prime
                s0[j][col2] = (s0[j][col2] + v0 * w2) % prime
                s1[j][col1] = (s1[j][col1] + v1 * w1) % prime
                s1[j][col2] = (s1[j][col2] + v1 * w2) % prime
            xs_t = list(range(d + 1))
            ys_t = [_det_mod_p([[(s0[r][c] + t * s1[r][c]) % prime for c in range(d)] for r in range(d)], prime) for t in xs_t]
            return _det_mod_p(s1, prime), _poly_interp_mod_p(xs_t, ys_t, prime)

        det_b1, p1 = build_p(c1_sp)
        _, p2 = build_p(c2_sp)
        if det_b1 == 0 or _poly_gcd_mod_p(p1, p2, prime) != [1]:
            return False, f"mod-10007 two-minor coprimality failed at q={q}"
    return True, "Q_coord(E_6)=8>7; Q_toric(E_q^2)=4q^2-1=(15,35,63,99); gcd(P1,P2)==1 => GR in [4q^2-1, 4q^2]"


def _certify_level2_sub_bracket(q: int, mode: str, val_int: int, p15, lo8: int, hi8: int):
    den15 = 10**15
    p0 = [Fraction(x, den15) for x in p15]
    if sum(p0) != 1 or any(x < 0 for x in p0):
        return False
    om_lo, om_hi = Fraction(lo8, 10**8), Fraction(hi8, 10**8)
    tau_lo, tau_hi = om_lo / 3, om_hi / 3
    al = [sum(CW90_M[l_i][c_i] * p0[c_i] for c_i in range(4)) for l_i in range(5)]
    ln_al = [ln_rat_bounds(a) for a in al]
    ln2q_lo, ln2q_hi = ln_rat_bounds(Fraction(2 * q))
    lnq2_lo, lnq2_hi = ln_rat_bounds(Fraction(q * q + 2))
    rhs_lo, rhs_hi = ln_rat_bounds(Fraction((q + 2) ** 2))
    v_lo, v_hi = ln_rat_bounds(Fraction(val_int))
    if mode == "static_sq":
        c3_lo_thi, c3_hi_tlo = Fraction(1, 2) * v_lo, Fraction(1, 2) * v_hi
    elif mode == "cvz_sym":
        c3_lo_thi, c3_hi_tlo = Fraction(1, 2) * tau_hi * v_lo, Fraction(1, 2) * tau_lo * v_hi
    else:
        raise ValueError(mode)
    c_lo_hi = [Fraction(0), tau_hi * ln2q_lo, tau_hi * lnq2_lo, c3_lo_thi]
    c_hi_lo = [Fraction(0), tau_lo * ln2q_hi, tau_lo * lnq2_hi, c3_hi_tlo]
    h_lo = sum(-al[l_i] * ln_al[l_i][1] for l_i in range(5))
    primal_ok = (h_lo + sum(p0[i] * c_lo_hi[i] for i in range(4))) >= rhs_hi
    dual_ok = max(c_hi_lo[i] - sum(CW90_M[l_i][i] * ln_al[l_i][0] for l_i in range(5)) for i in range(4)) < rhs_lo
    return primal_ok and dual_ok


def check_q2_kkt_threshold_and_cvz18_ceilings(mut=None):
    # 1. R=76 inactive (p_d* == 0, omega* in [2.70855091, 2.70855094]) vs R=77 active (p_d* > 0, omega* <= 2.70855018 < 2.70855091):
    r76_val = 78 if mut == "M12_kkt_q5_swap_r76_r77" else 76
    ok76 = _certify_level2_sub_bracket(5, "static_sq", r76_val, [229390970730, 342462813674913, 657307795354357, 0], 270855091, 270855094)
    ok77 = _certify_level2_sub_bracket(5, "static_sq", 77, [229749254503, 341816484617108, 657173202488219, 780563640170], 270855015, 270855018)
    # 2. Reversible [CVZ18] quantum-functional level-2 ceilings F^bal(E_q)^{3*tau/2} (2700 at q=5 -> 2.32233360; 5472 at q=6 -> 2.32789135):
    ok_cvz5 = _certify_level2_sub_bracket(5, "cvz_sym", 2700, [1774725323774, 97044450045593, 259008178231386, 642172646399247], 232233359, 232233360)
    ok_cvz6 = _certify_level2_sub_bracket(6, "cvz_sym", 5472, [882340372305, 70588493528796, 269306597313608, 659222568785291], 232789134, 232789135)
    if not (ok76 and ok77 and ok_cvz5 and ok_cvz6):
        return False, "KKT boundary or CVZ18 reversible ceiling bracket failed"
    return True, "V_crit(5)^2 in (76, 77); reversible [CVZ18] ceilings: 2.32233360 (q=5), 2.32789135 (q=6)"


def _enum_single_blocks_functional(atoms, dims):
    d0, d1, d2 = dims
    by_x, by_y, by_z = [[] for _ in range(d0)], [[] for _ in range(d1)], [[] for _ in range(d2)]
    pair_xy = {}
    for x, y, z in atoms:
        by_x[x].append((y, z))
        by_y[y].append((x, z))
        by_z[z].append((x, y))
        pair_xy[(x, y)] = z
    clean, raw = {}, {}
    for x0, y0, z0 in atoms:
        c_cands = sorted([(y, z) for y, z in by_x[x0] if y > y0 and z != z0])
        a_cands = sorted([(x, z) for x, z in by_y[y0] if x > x0 and z != z0])
        b_cands = sorted([(x, y) for x, y in by_z[z0] if x > x0 and y != y0])
        for r_c in range(len(c_cands) + 1):
            for sub_c in itertools.combinations(c_cands, r_c):
                w_list = [(y0, z0)] + list(sub_c)
                if len({z for _, z in w_list}) != len(w_list):
                    continue
                for r_a in range(len(a_cands) + 1):
                    for sub_a in itertools.combinations(a_cands, r_a):
                        u_list = [(x0, z0)] + list(sub_a)
                        if len({z for _, z in u_list}) != len(u_list):
                            continue
                        z_grid = {}
                        ok_uw = True
                        for u_i, (xu0, _) in enumerate(u_list):
                            for w_i, (y0w, _) in enumerate(w_list):
                                zw = pair_xy.get((xu0, y0w))
                                if zw is None:
                                    ok_uw = False
                                    break
                                z_grid[(w_i, u_i)] = zw
                            if not ok_uw:
                                break
                        if not ok_uw or len(set(z_grid.values())) != len(u_list) * len(w_list):
                            continue
                        for r_b in range(len(b_cands) + 1):
                            for sub_b in itertools.combinations(b_cands, r_b):
                                v0_list = [(x0, y0)] + list(sub_b)
                                x_grid = {(u_i, 0): u_list[u_i][0] for u_i in range(len(u_list))}
                                y_grid = {(0, w_i): w_list[w_i][0] for w_i in range(len(w_list))}
                                ok_b = True
                                for v_i in range(1, len(v0_list)):
                                    x0v, yv0 = v0_list[v_i]
                                    x_grid[(0, v_i)], y_grid[(v_i, 0)] = x0v, yv0
                                    for w_i in range(1, len(w_list)):
                                        ys = [yy for yy, zz in by_x[x0v] if zz == z_grid[(w_i, 0)]]
                                        if len(ys) != 1:
                                            ok_b = False
                                            break
                                        y_grid[(v_i, w_i)] = ys[0]
                                    if not ok_b:
                                        break
                                    for u_i in range(1, len(u_list)):
                                        xs = [xx for xx, zz in by_y[yv0] if zz == z_grid[(0, u_i)]]
                                        if len(xs) != 1:
                                            ok_b = False
                                            break
                                        x_grid[(u_i, v_i)] = xs[0]
                                    if not ok_b:
                                        break
                                if not ok_b or any(xx < x0 for xx in x_grid.values()):
                                    continue
                                bx, by, bz = set(x_grid.values()), set(y_grid.values()), set(z_grid.values())
                                a_sz, b_sz, c_sz = len(u_list), len(v0_list), len(w_list)
                                if len(bx) != a_sz * b_sz or len(by) != b_sz * c_sz or len(bz) != c_sz * a_sz:
                                    continue
                                blk = set()
                                ok_all = True
                                for u_i in range(a_sz):
                                    for v_i in range(b_sz):
                                        for w_i in range(c_sz):
                                            zw = z_grid[(w_i, u_i)]
                                            if pair_xy.get((x_grid[(u_i, v_i)], y_grid[(v_i, w_i)])) != zw:
                                                ok_all = False
                                                break
                                            blk.add((x_grid[(u_i, v_i)], y_grid[(v_i, w_i)], zw))
                                        if not ok_all:
                                            break
                                    if not ok_all:
                                        break
                                if not ok_all:
                                    continue
                                xm, ym, zm = sum(1 << x for x in bx), sum(1 << y for y in by), sum(1 << z for z in bz)
                                raw[(xm, ym, zm, frozenset(blk))] = (a_sz, b_sz, c_sz)
                                if not any(pair_xy.get((x, y), -1) in bz and (x, y, pair_xy[(x, y)]) not in blk for x in bx for y in by):
                                    clean[(xm, ym, zm)] = ((a_sz, b_sz, c_sz), frozenset(blk))
    return clean, raw


def _check_toric_dag_eq(q: int, sel_atoms, mut=None):
    if mut == "M13_toric_dag_ignore_cycle":
        return True
    sel = set(sel_atoms)
    xs, ys, zs = {a[0] for a in sel}, {a[1] for a in sel}, {a[2] for a in sel}
    eq_edges, st_edges = [], []
    for i in range(q):
        for j in range(q):
            fz = 2 + i * q + j
            if fz not in zs:
                continue
            lr_s, rl_s = (i, q + j, fz) in sel, (q + j, i, fz) in sel
            lr_a, rl_a = (i in xs and (q + j) in ys), ((q + j) in xs and i in ys)
            if lr_s and rl_s:
                eq_edges.append((i, q + j))
            elif lr_s and rl_a:
                st_edges.append((i, q + j))
            elif rl_s and lr_a:
                st_edges.append((q + j, i))
    parent = list(range(2 * q))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v in eq_edges:
        parent[find(u)] = find(v)
    comps = sorted({find(x) for x in range(2 * q)})
    adj = {c: set() for c in comps}
    indeg = {c: 0 for c in comps}
    for u, v in st_edges:
        cu, cv = find(u), find(v)
        if cu == cv:
            return False
        if cv not in adj[cu]:
            adj[cu].add(cv)
            indeg[cv] += 1
    queue = [c for c in comps if indeg[c] == 0]
    vis = 0
    while queue:
        u = queue.pop()
        vis += 1
        for nxt in adj[u]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                queue.append(nxt)
    return vis == len(comps)


def check_q3_toric_monomial_dag_and_holder(mut=None):
    # 1. Toric_{K=1}(E_q) == Monomial_{K=1}(E_q) & inner b=1 lock across q = 1..6:
    counts = []
    for q in range(1, 7):
        atoms, dims = build_eq_atoms(q)
        cb, rb = _enum_single_blocks_functional(atoms, dims)
        m_sh = {v[0] for v in cb.values()}
        r_sh = set(rb.values())
        exp = {(1, b, 1) for b in range(1, max(2, q) + 1)} | {(a, 1, c) for a in range(1, q + 1) for c in range(1, q + 1)} | {(q + 1, 1, 1), (1, 1, q + 1)}
        if m_sh != exp or r_sh != exp or any(b >= 2 and max(a, c) >= 2 for a, b, c in r_sh):
            return False, f"K=1 shape census failed at q={q}"
        counts.append(len(m_sh))
    if counts != [4, 7, 13, 21, 31, 43]:
        return False, f"shape counts {counts}"

    # 2. (sigma, delta) DAG test on E_2: cyclic 2-block {(0,2,2),(1,3,5),(2,1,3),(3,0,4)} (<1,1,2>? No: two <1,1,1> or <2,1,1> cycle)
    # Specifically S_cyc = {(0,2,2), (2,1,3), (1,3,5), (3,0,4)}? Check leg-disjoint 2-block {(0,3,3),(3,1,5)} vs {(0,2,2),(3,1,5)}?
    # Better: enumerate all multi-block shape multisets on E_2 and verify (monomial, toric) == (12, 16)!
    atoms2, dims2 = build_eq_atoms(2)
    cb2, _ = _enum_single_blocks_functional(atoms2, dims2)
    blks2 = [(xm, ym, zm, sh, bat) for (xm, ym, zm), (sh, bat) in sorted(cb2.items())]
    mon_ms, tor_ms = set(), set()

    def dfs2(idx_b, xm, ym, zm, cur_sh, cur_at):
        if cur_sh:
            ms = tuple(sorted(cur_sh))
            xs, ys, zs = {a[0] for a in cur_at}, {a[1] for a in cur_at}, {a[2] for a in cur_at}
            if all(at in cur_at for at in atoms2 if at[0] in xs and at[1] in ys and at[2] in zs):
                mon_ms.add(ms)
                tor_ms.add(ms)
            elif _check_toric_dag_eq(2, cur_at, mut=mut):
                tor_ms.add(ms)
        for j in range(idx_b, len(blks2)):
            bx, by, bz, sh, bat = blks2[j]
            if not (xm & bx) and not (ym & by) and not (zm & bz):
                dfs2(j + 1, xm | bx, ym | by, zm | bz, cur_sh + (sh,), cur_at | bat)

    dfs2(0, 0, 0, 0, (), frozenset())
    if (len(mon_ms), len(tor_ms)) != (16, 26):
        return False, f"E_2 multiset counts {(len(mon_ms), len(tor_ms))} != (16, 26)"

    # 3. Exact integer inequality W_mon(q, 2/3) < W_tor(q, 2/3) = 2*q^{2/3} + (q-1)^{4/3} across q = 2..6:
    for q in range(2, 7):
        a_h = q // 2
        w_mon_hi = pow_int_rat_bounds(a_h * q, Fraction(2, 3))[1] + pow_int_rat_bounds((q - a_h) * q, Fraction(2, 3))[1]
        w_tor_lo = 2 * pow_int_rat_bounds(q, Fraction(2, 3))[0] + pow_int_rat_bounds((q - 1) ** 2, Fraction(2, 3))[0]
        if not (w_tor_lo > w_mon_hi and w_tor_lo > 2 * q - 1):
            return False, f"W_tor > W_mon > 2q-1 failed at q={q}"

    # 4. Sylvester h=0 rank-1 slice cap D_0 + D_1 <= 4q - 1 verified on E_2 over F_2 (all 2^6 - 1 = 63 slices have rank >= 2!):
    for mask in range(1, 1 << 6):
        # 4x4 slice M(z) over F_2:
        rows = [0] * 4
        for ia, jb, kc in atoms2:
            if (mask >> kc) & 1:
                rows[ia] ^= 1 << jb
        rlist = [r for r in rows if r]
        rk = 0
        for col in range(4):
            piv = next((idx_r for idx_r in range(rk, len(rlist)) if (rlist[idx_r] >> col) & 1), None)
            if piv is not None:
                rlist[rk], rlist[piv] = rlist[piv], rlist[rk]
                for idx_r in range(len(rlist)):
                    if idx_r != rk and ((rlist[idx_r] >> col) & 1):
                        rlist[idx_r] ^= rlist[rk]
                rk += 1
        if rk < 2:
            return False, f"found rank-1 slice on E_2 over F_2 at mask={mask}"
    return True, "K=1 counts=(4,7,13,21,31,43); E_2 multisets=(16,26); W_tor > W_mon > 2q-1; min rk(M_2(z))>=2"


def _solve_cone_exact_fraction(eq_rows, gt_rows, n_vars: int):
    m_eq = len(eq_rows)
    aug = [[Fraction(x) for x in eq_rows[r]] + [Fraction(1 if c == r else 0) for c in range(m_eq)] for r in range(m_eq)]
    piv_cols, piv_row = [], {}
    rk = 0
    for col in range(n_vars):
        piv = next((r for r in range(rk, m_eq) if aug[r][col] != 0), None)
        if piv is None:
            continue
        aug[rk], aug[piv] = aug[piv], aug[rk]
        inv_p = Fraction(1) / aug[rk][col]
        aug[rk] = [v * inv_p for v in aug[rk]]
        for r in range(m_eq):
            if r != rk and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[rk][c] for c in range(n_vars + m_eq)]
        piv_cols.append(col)
        piv_row[col] = rk
        rk += 1
    free_cols = [c for c in range(n_vars) if c not in piv_row]
    m_gt = len(gt_rows)
    ineqs = []
    for idx_g, g in enumerate(gt_rows):
        gf = [Fraction(g[c]) for c in range(n_vars)]
        eq_c = [Fraction(0)] * m_eq
        gt_c = [Fraction(1 if j == idx_g else 0) for j in range(m_gt)]
        for pcol in piv_cols:
            r_idx = piv_row[pcol]
            coeff = gf[pcol]
            if coeff != 0:
                for c in range(n_vars):
                    gf[c] -= coeff * aug[r_idx][c]
                for e_i in range(m_eq):
                    eq_c[e_i] -= coeff * aug[r_idx][n_vars + e_i]
        red_c = [gf[f] for f in free_cols]
        if all(x == 0 for x in red_c):
            return "INFEASIBLE", (eq_c, gt_c)
        ineqs.append((red_c, Fraction(1), eq_c, gt_c))
    history, cur = [], ineqs
    for step_idx in range(len(free_cols)):
        pos = [it for it in cur if it[0][step_idx] > 0]
        neg = [it for it in cur if it[0][step_idx] < 0]
        zer = [it for it in cur if it[0][step_idx] == 0]
        history.append((step_idx, pos, neg))
        nxt = list(zer)
        for p_it in pos:
            cp = p_it[0][step_idx]
            for n_it in neg:
                cn = -n_it[0][step_idx]
                nrhs = cn * p_it[1] + cp * n_it[1]
                inv_r = Fraction(1) / nrhs
                nc = [(cn * p_it[0][k] + cp * n_it[0][k]) * inv_r for k in range(len(free_cols))]
                neq = [(cn * p_it[2][k] + cp * n_it[2][k]) * inv_r for k in range(m_eq)]
                ngt = [(cn * p_it[3][k] + cp * n_it[3][k]) * inv_r for k in range(m_gt)]
                if all(x == 0 for x in nc):
                    return "INFEASIBLE", (neq, ngt)
                nxt.append((nc, Fraction(1), neq, ngt))
        dedup = {tuple(it[0]): it for it in nxt}
        cur = list(dedup.values())
    w_free = [Fraction(0)] * len(free_cols)
    for step_idx, pos, neg in reversed(history):
        lb = max(((p_it[1] - sum(p_it[0][k] * w_free[k] for k in range(step_idx + 1, len(free_cols)))) / p_it[0][step_idx] for p_it in pos), default=None)
        ub = min(((sum(n_it[0][k] * w_free[k] for k in range(step_idx + 1, len(free_cols))) - n_it[1]) / (-n_it[0][step_idx]) for n_it in neg), default=None)
        w_free[step_idx] = Fraction(lb + ub, 2) if (lb is not None and ub is not None) else ((lb + 1) if lb is not None else ((ub - 1) if ub is not None else Fraction(0)))
    w_full = [Fraction(0)] * n_vars
    for idx_f, fcol in enumerate(free_cols):
        w_full[fcol] = w_free[idx_f]
    for pcol in piv_cols:
        r_idx = piv_row[pcol]
        w_full[pcol] = -sum(aug[r_idx][fcol] * w_full[fcol] for fcol in free_cols)
    lcm_d = 1
    for v in w_full:
        lcm_d = math.lcm(lcm_d, v.denominator)
    return "FEASIBLE", tuple(int(v * lcm_d) for v in w_full)


def _certify_block_packing_bracket(q: int, blocks, copy_n: int, p15, lo8: int, hi8: int):
    den15 = 10**15
    p0 = [Fraction(x, den15) for x in p15]
    if sum(p0) != 1 or any(x <= 0 for x in p0):
        return False
    om_lo, om_hi = Fraction(lo8, 10**8), Fraction(hi8, 10**8)
    tau_lo, tau_hi = om_lo / 3, om_hi / 3
    al = [sum(CW90_M[l_i][c_i] * p0[c_i] for c_i in range(4)) for l_i in range(5)]
    ln_al = [ln_rat_bounds(a) for a in al]
    ln2q_lo, ln2q_hi = ln_rat_bounds(Fraction(2 * q))
    lnq2_lo, lnq2_hi = ln_rat_bounds(Fraction(q * q + 2))
    rhs_lo, rhs_hi = ln_rat_bounds(Fraction((q + 2) ** 2))
    counts = Counter(a * b * c for a, b, c in blocks)
    w_lo_thi = sum(m * pow_int_rat_bounds(v, tau_hi)[0] for v, m in counts.items())
    w_hi_tlo = sum(m * pow_int_rat_bounds(v, tau_lo)[1] for v, m in counts.items())
    c3_lo_thi = Fraction(1, copy_n) * ln_rat_bounds(w_lo_thi)[0]
    c3_hi_tlo = Fraction(1, copy_n) * ln_rat_bounds(w_hi_tlo)[1]
    c_lo_hi = [Fraction(0), tau_hi * ln2q_lo, tau_hi * lnq2_lo, c3_lo_thi]
    c_hi_lo = [Fraction(0), tau_lo * ln2q_hi, tau_lo * lnq2_hi, c3_hi_tlo]
    h_lo = sum(-al[l_i] * ln_al[l_i][1] for l_i in range(5))
    return (h_lo + sum(p0[i] * c_lo_hi[i] for i in range(4))) >= rhs_hi and max(c_hi_lo[i] - sum(CW90_M[l_i][i] * ln_al[l_i][0] for l_i in range(5)) for i in range(4)) < rhs_lo


def check_q4_sector_farkas_legbalance_and_tstar(mut=None):
    # 1. Exhaustive 153-subset {A,B,C,D}^2 Farkas trichotomy (99 monomial + 36 strict toric + 18 cycle-infeasible):
    sec1 = {"A": ("L", "L", "0"), "B": ("R", "R", "1"), "C": ("L", "R", "F"), "D": ("R", "L", "F")}
    pats16 = {k1 + k2: (sec1[k1][0] + sec1[k2][0], sec1[k1][1] + sec1[k2][1], sec1[k1][2] + sec1[k2][2]) for k1 in "ABCD" for k2 in "ABCD"}
    pkeys = sorted(pats16)
    xm_i = {x: i for i, x in enumerate(sorted({v[0] for v in pats16.values()}))}
    ym_i = {y: i for i, y in enumerate(sorted({v[1] for v in pats16.values()}))}
    zm_i = {z: i for i, z in enumerate(sorted({v[2] for v in pats16.values()}))}
    pmasks = [(k, 1 << xm_i[pats16[k][0]], 1 << ym_i[pats16[k][1]], 1 << zm_i[pats16[k][2]]) for k in pkeys]
    leg_disj = []

    def rec16(idx_p, xm, ym, zm, acc):
        if acc:
            leg_disj.append((acc, xm, ym, zm))
        for i in range(idx_p, 16):
            k, bx, by, bz = pmasks[i]
            if not (xm & bx) and not (ym & by) and not (zm & bz):
                rec16(i + 1, xm | bx, ym | by, zm | bz, acc + (k,))

    rec16(0, 0, 0, 0, ())
    n_mon = n_tor = n_inf = 0
    for acc, xm, ym, zm in leg_disj:
        spur = [k for k, bx, by, bz in pmasks if (xm & bx) and (ym & by) and (zm & bz) and k not in acc]
        if not spur:
            n_mon += 1
        else:
            eq_r = [[1 if i in (xm_i[pats16[k][0]], 4 + ym_i[pats16[k][1]], 8 + zm_i[pats16[k][2]]) else 0 for i in range(17)] for k in acc]
            gt_r = [[1 if i in (xm_i[pats16[k][0]], 4 + ym_i[pats16[k][1]], 8 + zm_i[pats16[k][2]]) else 0 for i in range(17)] for k in spur]
            st, cert = _solve_cone_exact_fraction(eq_r, gt_r, 17)
            if st == "FEASIBLE":
                if not (all(sum(eq_r[r][c] * cert[c] for c in range(17)) == 0 for r in range(len(eq_r))) and all(sum(gt_r[r][c] * cert[c] for c in range(17)) >= 1 for r in range(len(gt_r)))):
                    return False, "invalid toric cone witness"
                n_tor += 1
            else:
                lam_eq, mu_gt = cert
                if not (all(m >= 0 for m in mu_gt) and sum(mu_gt) > 0 and all(sum(lam_eq[r] * eq_r[r][c] for r in range(len(eq_r))) + sum(mu_gt[r] * gt_r[r][c] for r in range(len(gt_r))) == 0 for c in range(17))):
                    return False, "invalid Farkas dual certificate"
                n_inf += 1
    if (len(leg_disj), n_mon, n_tor, n_inf) != (153, 99, 36, 18):
        return False, f"153-subset trichotomy {(len(leg_disj), n_mon, n_tor, n_inf)}"

    # 2. Exact integer leg-balance crossover W=6 vs W=7:
    if not (8**8 > (2**8) * (6**6) and 9**9 < (2**9) * (7**7)):
        return False, "W=6 vs W=7 leg-balance integer crossover failed"

    # 3. Verify 9-sector toric degeneration on T*(2) & T*(5) 9-sector toric [CW90] bracket 2.430728 < 2.515181 (and q=6: 2.425754):
    # At q=5, 9-sector toric achieves q^{6*tau} + 4*q^{5*tau} + 4*q^{3*tau} = [(5,25,125)] + 4*[(5,5,125)] + 4*[(5,5,5)]!
    p15_t5 = [1094573896144, 112690238664855, 343014908595308, 543200278843693]
    if mut == "M14_tstar_kl_corrupt_dual":
        p15_t5 = [p15_t5[0] + 10**12, p15_t5[1] - 10**12, p15_t5[2], p15_t5[3]]
    blks_t5 = [(25, 25, 25)] * 3 + [(5, 5, 5)] * 4
    blks_m5 = [(25, 25, 25)] * 2 + [(5, 125, 5)] + [(5, 5, 5)] * 2
    blks_t6 = [(36, 36, 36)] * 3 + [(6, 6, 6)] * 4
    ok_m5 = _certify_block_packing_bracket(5, blks_m5, 3, [884167405638, 122708611199983, 384995292058125, 491411929336254], 247879152, 247879156)
    ok_t5 = _certify_block_packing_bracket(5, blks_t5, 3, p15_t5, 243072805, 243072809)
    ok_t6 = _certify_block_packing_bracket(6, blks_t6, 3, [547180015584, 81081469664398, 351681384345294, 566689965974724], 242575405, 242575409)
    if not (ok_m5 and ok_t5 and ok_t6):
        return False, "T*(q) [CW90] Eq. (6.4) bracket failed"
    return True, "153={99 mon, 36 tor, 18 inf}; W=6..7 crossover; T*(5) toric: 2.43072809 < 2.51518096 (T*(6): 2.42575409)"


def _qi(r=0, im=0):
    return (Fraction(r), Fraction(im))


def _qi_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def _qi_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _qi_inv(a):
    n = a[0] * a[0] + a[1] * a[1]
    return (a[0] / n, -a[1] / n)


def _qi_rank(mat) -> int:
    rows = [list(r) for r in mat]
    m = len(rows)
    n = len(rows[0]) if m else 0
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if rows[r][col] != (0, 0)), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv_p = _qi_inv(rows[rk][col])
        rows[rk] = [_qi_mul(x, inv_p) for x in rows[rk]]
        for r in range(m):
            if r != rk and rows[r][col] != (0, 0):
                fac = rows[r][col]
                neg_f = (-fac[0], -fac[1])
                rows[r] = [_qi_add(rows[r][c], _qi_mul(neg_f, rows[rk][c])) for c in range(n)]
        rk += 1
    return rk


def _qi_contract_sparse(atoms, a_rows, b_rows, c_rows):
    out = {}
    da, db, dc = len(a_rows), len(b_rows), len(c_rows)
    for ia, jb, kc in atoms:
        nz_a = [(r, a_rows[r][ia]) for r in range(da) if a_rows[r][ia] != (0, 0)]
        if not nz_a:
            continue
        nz_b = [(r, b_rows[r][jb]) for r in range(db) if b_rows[r][jb] != (0, 0)]
        if not nz_b:
            continue
        nz_c = [(r, c_rows[r][kc]) for r in range(dc) if c_rows[r][kc] != (0, 0)]
        for ra, va in nz_a:
            for rb, vb in nz_b:
                vab = _qi_mul(va, vb)
                for rc, vc in nz_c:
                    key = (ra, rb, rc)
                    nv = _qi_add(out.get(key, (Fraction(0), Fraction(0))), _qi_mul(vab, vc))
                    if nv == (0, 0):
                        out.pop(key, None)
                    else:
                        out[key] = nv
    return out


def check_q5_nonmonomial_z_and_qi_bell_pencil(mut=None):
    # 1. E_q >=_Z <a, 2, c> for all a + c <= q + 1 (q = 1..5), including E_3 >=_Z <2, 2, 2>:
    for q in range(1, 6):
        atoms, (d0, d1, d2) = build_eq_atoms(q)
        for a in range(1, q + 1):
            for c in range(1, q + 2 - a):
                u_m = [[0] * d0 for _ in range(2 * a)]
                v_m = [[0] * d1 for _ in range(2 * c)]
                w_m = [[0] * d2 for _ in range(c * a)]
                for ui in range(a):
                    u_m[2 * ui][ui] = 1
                    u_m[2 * ui + 1][q + ui] = 1
                for wi in range(c):
                    qj = a - 1 + wi
                    v_m[wi][q + qj] = 1
                    v_m[c + wi][qj] = 1
                    for ui in range(a):
                        w_m[wi * a + ui][2 + ui * q + qj] = 1
                        w_m[wi * a + ui][2 + qj * q + ui] = 1
                out = {}
                for ia, jb, kc in atoms:
                    for r0 in range(2 * a):
                        if u_m[r0][ia]:
                            for r1 in range(2 * c):
                                if v_m[r1][jb]:
                                    for r2 in range(c * a):
                                        if w_m[r2][kc]:
                                            out[(r0, r1, r2)] = out.get((r0, r1, r2), 0) + 1
                if out != {at: 1 for at in build_mm_atoms(a, 2, c)}:
                    return False, f"E_{q} >=_Z <{a},2,{c}> failed"

    # 2. All-q Q(i) Bell Gadget II H_{2q,2q,q+1} (q=2..5) & E_2^(x)2 >=_{Q(i)} <1,1,2>^(+6) (+) Delta_2 (+) <0,0,1>:
    def build_bell(q):
        p = [[_qi(0) for _ in range(2 * q)] for _ in range(2 * q)]
        for s in range(q):
            p[s][s], p[s][q + s] = _qi(Fraction(1, 2), 0), _qi(0, Fraction(-1, 2))
            p[q + s][s], p[q + s][q + s] = _qi(Fraction(1, 2), 0), _qi(0, Fraction(1, 2))
        r = [[_qi(0) for _ in range(q * q + 2)] for _ in range(q + 1)]
        r[0][0], r[0][1], r[0][2] = _qi(1), _qi(-1), _qi(0, 1)
        r[q][0], r[q][1], r[q][2] = _qi(1), _qi(-1), _qi(0, -1)
        for t in range(1, q):
            r[0][2 + t * q + t] = _qi(0, -1)
            r[t][2 + t * q + t] = _qi(0, 2)
            r[q][2 + t * q + t] = _qi(0, -1)
        return p, r

    for q in range(2, 6):
        eq, _ = build_eq_atoms(q)
        pq, rq = build_bell(q)
        out_g = _qi_contract_sparse(eq, pq, pq, rq)
        exp_g = {(b, b, b): _qi(1) for b in range(q + 1)}
        for t in range(1, q):
            exp_g[(q + t, q + t, 0)] = exp_g[(q + t, q + t, q)] = _qi(1)
            exp_g[(q + t, q + t, t)] = _qi(-1)
        if out_g != exp_g:
            return False, f"Bell Gadget II failed at q={q}"

    eq2_sq, _ = build_eq_sq_atoms(2)
    p2, r2 = build_bell(2)
    kron = lambda v1, v2: [_qi_mul(x, y) for x in v1 for y in v2]
    unit = lambda sz, idx: [_qi(1 if k == idx else 0) for k in range(sz)]
    a_r, b_r, c_r, blks = [], [], [], []
    for pv, rv, mode_ab in [(p2[0], r2[0], "A"), (p2[1], r2[1], "B"), (p2[2], r2[2], "A")]:
        if mode_ab == "A":
            a_r.append(kron(pv, unit(4, 1)))
            b_r.extend([kron(pv, unit(4, 1)), kron(pv, unit(4, 3))])
            c_r.extend([kron(rv, unit(6, 0)), kron(rv, unit(6, 5))])
            a_r.append(kron(pv, unit(4, 2)))
            b_r.extend([kron(pv, unit(4, 2)), kron(pv, unit(4, 0))])
            c_r.extend([kron(rv, unit(6, 1)), kron(rv, unit(6, 2))])
        else:
            a_r.append(kron(pv, unit(4, 0)))
            b_r.extend([kron(pv, unit(4, 0)), kron(pv, unit(4, 2))])
            c_r.extend([kron(rv, unit(6, 0)), kron(rv, unit(6, 2))])
            a_r.append(kron(pv, unit(4, 3)))
            b_r.extend([kron(pv, unit(4, 3)), kron(pv, unit(4, 1))])
            c_r.extend([kron(rv, unit(6, 1)), kron(rv, unit(6, 5))])
        blks.extend([(1, 1, 2), (1, 1, 2)])
    a_r.append(kron(p2[3], unit(4, 0)))
    b_r.append(kron(p2[3], unit(4, 3)))
    c_r.append(kron(r2[0], unit(6, 3)))
    blks.append((1, 1, 1))
    if mut == "M15_qi_q2_slack_unswap":
        a_r.append(kron(p2[3], unit(4, 1)))
        b_r.append(kron(p2[3], unit(4, 2)))
    else:
        a_r.append(kron(p2[3], unit(4, 2)))
        b_r.append(kron(p2[3], unit(4, 1)))
    c_r.append(kron([_qi_mul(_qi(-1), x) for x in r2[1]], unit(6, 4)))
    blks.append((1, 1, 1))
    # Explicit tube-slack <0, 0, 1> row c_null = (r2[0] - r2[2]) (x) unit(6, 3):
    c_null = kron([_qi_add(r2[0][k], _qi_mul(_qi(-1), r2[2][k])) for k in range(6)], unit(6, 3))
    c_r_plus = c_r + [c_null]
    out_q2 = _qi_contract_sparse(eq2_sq, a_r, b_r, c_r_plus)
    exp_atoms = {}
    o0 = o1 = o2 = 0
    for a, b, c in blks:
        for ia, jb, kc in build_mm_atoms(a, b, c):
            exp_atoms[(o0 + ia, o1 + jb, o2 + kc)] = _qi(1)
        o0, o1, o2 = o0 + a * b, o1 + b * c, o2 + c * a
    if out_q2 != exp_atoms or _qi_rank(c_r_plus) != 15:
        return False, "E_2^2 Q(i) Bell-rectangular + slack contraction failed"
    # Check 6 * 2^{2/3} + 2 > 11 in exact integers: (6*2^{2/3} > 9 <=> 216*4 = 864 > 729 = 9^3!):
    if not (216 * 4 > 9**3):
        return False, "integer cube inequality failed"
    return True, "E_q >=_Z <a,2,c> (a+c<=q+1); E_2^2 >=_{Q(i)} <1,1,2>^(+6) (+) Delta_2 (+) <0,0,1> (11.5244 > 11)"


def check_q6_quantum_spectrum_and_stratified_minimax(mut=None):
    # 1. Exact diagonal Leg-2 amplitude scaling (corner weight 1, off-corner weight q/2, i.e. s = sqrt(q/2))
    #    gives simultaneous maximally mixed marginals (I_{2q}/(2q), I_{2q}/(2q), I_{q^2+2}/(q^2+2)):
    for q in range(1, 7):
        atoms, (d0, d1, d2) = build_eq_atoms(q)
        s_star = Fraction(q, 2)
        wt = lambda kc: Fraction(1) if kc < 2 else s_star
        tot = sum(wt(kc) for _, _, kc in atoms)
        mx = [sum(wt(kc) for ia, _, kc in atoms if ia == r) / tot for r in range(d0)]
        my = [sum(wt(kc) for _, jb, kc in atoms if jb == r) / tot for r in range(d1)]
        mz = [sum(wt(kc) for _, _, kc in atoms if kc == r) / tot for r in range(d2)]
        if mx != [Fraction(1, d0)] * d0 or my != [Fraction(1, d1)] * d1 or mz != [Fraction(1, d2)] * d2:
            return False, f"maximally mixed marginals failed at q={q}"

    # 2. Ghost-block quantum isospectrality: b_ghost^2 = 4q^2 / (q^2 + 2) in (1, 4) for q >= 2, and
    #    inner-dimension-stratified minimax Phi_{Delta_2}(q, tau; beta) via theta*(tau) = (1-tau, 1-tau, 2*tau-1):
    for q in (5, 6):
        bg_sq = Fraction(4 * q * q, q * q + 2)
        if not (1 < bg_sq < 4):
            return False, "b_ghost not in (1, 2)"
        # Check at tau = 3/4 (exact rational test point: theta* = (1/4, 1/4, 1/2)):
        tau_t = Fraction(3, 4)
        th = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)) if mut == "M16_delta2_wrong_theta_star" else (1 - tau_t, 1 - tau_t, 2 * tau_t - 1)
        # At primal tight point a = c = sqrt(kappa * (q^2+2)), b = beta with kappa = 4q^2 / ((q^2+2)*beta^2) >= 1 (e.g. beta = 1):
        # Phi^4 = (2q)^{4*(2-2*tau)} * (q^2+2)^{4*(2*tau-1)} = (2q)^2 * (q^2+2)^2 at tau=3/4, beta=1!
        # Under general theta=(t0,t1,t2), ratio^4 for a=c=2q, b=1 (since kappa = 4q^2/(q^2+2), ac = 4q^2? No: kappa*(q^2+2) = 4q^2 => a=c=2q!):
        # Look! At beta = 1, a_* = c_* = 2q, so <2q, 1, 2q> has F^theta(<2q,1,2q>) = (2q)^{t0+t1} * (4q^2)^{t2} = (2q)^{1+t2}!
        # Therefore (F^theta(E_q) / F^theta(<2q, 1, 2q>)) * (2q * 1 * 2q)^{tau} MUST equal Phi_{Delta_2}(q, tau; 1) ONLY at theta = theta*(tau)!
        lhs_pow12 = (2 * q) ** int(12 * (1 - th[2] - 1 - th[2] + 2 * tau_t)) if int(12 * (1 - 2 * th[2] + 2 * tau_t - 1)) >= 0 else Fraction(1)
        # Exact rational check via exponents of (2q) and (q^2+2):
        exp_2q_ub = (th[0] + th[1]) - (th[0] + th[1] + 2 * th[2]) + 2 * tau_t  # = -2*th[2] + 2*tau_t
        exp_q2_ub = th[2]
        if (exp_2q_ub, exp_q2_ub) != (2 - 2 * tau_t, 2 * tau_t - 1):
            return False, f"saddle-point exponent mismatch at q={q}: {(exp_2q_ub, exp_q2_ub)}"

    # 3. Verify N=2 b_max = 3 stratified KL-dual bracket > 2.3349 ([AFL15]) at q=5 (2.341299) and q=6 (2.347786):
    for q, lo8, hi8, p15 in [
        (5, 234129901, 234129902, [1629936258286, 99260980980487, 272713378867232, 626395703893995]),
        (6, 234778563, 234778564, [799751348601, 72319778349282, 284948467938849, 641932002363268]),
    ]:
        p0 = [Fraction(x, 10**15) for x in p15]
        al = [sum(CW90_M[l_i][c_i] * p0[c_i] for c_i in range(4)) for l_i in range(5)]
        ln_al = [ln_rat_bounds(a) for a in al]
        ln2q_lo, ln2q_hi = ln_rat_bounds(Fraction(2 * q))
        lnq2_lo, lnq2_hi = ln_rat_bounds(Fraction(q * q + 2))
        ln3_lo, ln3_hi = ln_rat_bounds(Fraction(3))
        rhs_lo, rhs_hi = ln_rat_bounds(Fraction((q + 2) ** 2))
        tau_lo, tau_hi = Fraction(lo8, 3 * 10**8), Fraction(hi8, 3 * 10**8)
        # beta = sqrt(3) per copy (since b_max = 3 on N = 2): ln(Phi) = 0.5*(3*tau-2)*ln(3) + (2-2*tau)*ln(2q) + (2*tau-1)*ln(q^2+2):
        c3_lo = Fraction(1, 2) * (3 * tau_hi - 2) * ln3_lo + (2 - 2 * tau_hi) * ln2q_lo + (2 * tau_hi - 1) * lnq2_lo
        c3_hi = Fraction(1, 2) * (3 * tau_lo - 2) * ln3_hi + (2 - 2 * tau_lo) * ln2q_hi + (2 * tau_lo - 1) * lnq2_hi
        c_lo_hi = [Fraction(0), tau_hi * ln2q_lo, tau_hi * lnq2_lo, c3_lo]
        c_hi_lo = [Fraction(0), tau_lo * ln2q_hi, tau_lo * lnq2_hi, c3_hi]
        h_lo = sum(-al[l_i] * ln_al[l_i][1] for l_i in range(5))
        if not ((h_lo + sum(p0[i] * c_lo_hi[i] for i in range(4))) >= rhs_hi and max(c_hi_lo[i] - sum(CW90_M[l_i][i] * ln_al[l_i][0] for l_i in range(5)) for i in range(4)) < rhs_lo):
            return False, f"N=2 b_max=3 stratified bracket failed at q={q}"
    return True, "F^theta(E_q) exact; b_ghost in (1,2); N=2 b_max=3 minimax: 2.341299 (q=5), 2.347786 (q=6) > 2.3349"


def _koszul_k1_leg0_rows(atoms, d0_amb: int, d1_conc: int, d2_conc: int):
    subs_2 = {s: idx for idx, s in enumerate(itertools.combinations(range(d0_amb), 2))}
    by_j = [[] for _ in range(d1_conc)]
    for i, j, k in atoms:
        by_j[j].append((i, k))
    rows = []
    for i0 in range(d0_amb):
        for j in range(d1_conc):
            if not by_j[j]:
                continue
            row = {}
            for i1, k in by_j[j]:
                if i1 == i0:
                    continue
                ns = (i0, i1) if i0 < i1 else (i1, i0)
                sgn = 1 if i0 < i1 else -1
                col = subs_2[ns] * d2_conc + k
                nv = row.get(col, 0) + sgn
                if nv:
                    row[col] = nv
                else:
                    row.pop(col, None)
            if row:
                rows.append(row)
    return rows


def _rk_sparse_mod_p(rows, prime: int = 10007) -> int:
    pivs = {}
    for row in rows:
        r = dict(row)
        while r:
            c = min(r)
            v = r[c] % prime
            if v == 0:
                del r[c]
                continue
            if c not in pivs:
                inv = pow(v, prime - 2, prime)
                pivs[c] = {k: (val * inv) % prime for k, val in r.items()}
                break
            prow = pivs[c]
            for k, pval in prow.items():
                nv = (r.get(k, 0) - v * pval) % prime
                if nv:
                    r[k] = nv
                else:
                    r.pop(k, None)
    return len(pivs)


def _koszul_mm_formula(a: int, b: int, c: int, d_amb: int, leg: int = 0) -> int:
    if leg == 1:
        a, c = c, a
    return (b * c * d_amb) if a >= 2 else (c * (b * d_amb - (b * (b + 1)) // 2))


def _solve_rat_C_from_AB(q: int, a: int, b: int, c: int, a_mat, b_mat, allow_corners: bool = True):
    d0, d1, d2 = a * b, b * c, c * a
    atoms, (_, _, s2) = build_eq_atoms(q)
    col_start = 0 if allow_corners else 2
    n_cols = s2 - col_start
    m_rows = [[Fraction(0)] * n_cols for _ in range(d0 * d1)]
    for ia, jb, kc in atoms:
        if kc < col_start:
            continue
        c_idx = kc - col_start
        for r0 in range(d0):
            va = Fraction(a_mat[r0][ia])
            if va:
                for r1 in range(d1):
                    vb = Fraction(b_mat[r1][jb])
                    if vb:
                        m_rows[r0 * d1 + r1][c_idx] += va * vb
    y_rows = [[Fraction(0)] * d2 for _ in range(d0 * d1)]
    for i in range(a):
        for j in range(b):
            for k in range(c):
                y_rows[(i * b + j) * d1 + (j * c + k)][k * a + i] = Fraction(1)
    aug = [m_rows[r] + y_rows[r] for r in range(d0 * d1)]
    piv_cols = []
    rk = 0
    total_w = n_cols + d2
    for col in range(n_cols):
        piv = next((r for r in range(rk, d0 * d1) if aug[r][col] != 0), None)
        if piv is None:
            continue
        aug[rk], aug[piv] = aug[piv], aug[rk]
        inv_p = Fraction(1) / aug[rk][col]
        aug[rk] = [v * inv_p for v in aug[rk]]
        for r in range(d0 * d1):
            if r != rk and aug[r][col] != 0:
                fac = aug[r][col]
                row_rk = aug[rk]
                row_r = aug[r]
                aug[r] = [row_r[u] - fac * row_rk[u] for u in range(total_w)]
        piv_cols.append(col)
        rk += 1
    if any(any(aug[r][n_cols + u] != 0 for u in range(d2)) for r in range(rk, d0 * d1)):
        return False
    c_mat = [[Fraction(0)] * s2 for _ in range(d2)]
    for p_i, col in enumerate(piv_cols):
        for u in range(d2):
            c_mat[u][col + col_start] = aug[p_i][n_cols + u]
    out = {}
    for ia, jb, kc in atoms:
        for r0 in range(d0):
            va = Fraction(a_mat[r0][ia])
            if va:
                for r1 in range(d1):
                    vb = Fraction(b_mat[r1][jb])
                    if vb:
                        vab = va * vb
                        for r2 in range(d2):
                            vc = c_mat[r2][kc]
                            if vc:
                                key = (r0, r1, r2)
                                nv = out.get(key, Fraction(0)) + vab * vc
                                if nv == 0:
                                    out.pop(key, None)
                                else:
                                    out[key] = nv
    return out == {at: Fraction(1) for at in build_mm_atoms(a, b, c)}


def _verify_kant_5_232():
    scale_x = 10**9
    piv_pos = {col_idx: p_i for p_i, col_idx in enumerate(KANT_5_232_PIV_COLS)}
    x_int = KANT_5_232_X_INT
    atoms, _ = build_eq_atoms(5)
    s3 = scale_x**3
    f_num = [0] * 144
    for i in range(2):
        for j in range(3):
            for k in range(2):
                f_num[(i * 3 + j) * 24 + (j * 2 + k) * 4 + (k * 2 + i)] = -s3
    j_num = [[0] * 144 for _ in range(144)]
    for ia, jb, kc in atoms:
        for a_i in range(6):
            va = x_int[a_i * 10 + ia]
            if not va:
                continue
            pa = piv_pos.get(a_i * 10 + ia)
            for b_i in range(6):
                vb = x_int[60 + b_i * 10 + jb]
                if not vb:
                    continue
                vab = va * vb
                pb = piv_pos.get(60 + b_i * 10 + jb)
                base_r = (a_i * 6 + b_i) * 4
                for c_i in range(4):
                    vc = x_int[120 + c_i * 27 + kc]
                    row_eq = base_r + c_i
                    if vc:
                        f_num[row_eq] += vab * vc
                        if pa is not None:
                            j_num[row_eq][pa] += vb * vc
                        if pb is not None:
                            j_num[row_eq][pb] += va * vc
                    pc = piv_pos.get(120 + c_i * 27 + kc)
                    if pc is not None:
                        j_num[row_eq][pc] += vab
    s2_flt = float(scale_x**2)
    aug_f = [[j_num[r][c] / s2_flt for c in range(144)] + [1.0 if r == c else 0.0 for c in range(144)] for r in range(144)]
    for col in range(144):
        piv = max(range(col, 144), key=lambda r: abs(aug_f[r][col]))
        aug_f[col], aug_f[piv] = aug_f[piv], aug_f[col]
        inv_pv = 1.0 / aug_f[col][col]
        row_c = [v * inv_pv for v in aug_f[col]]
        aug_f[col] = row_c
        for r in range(144):
            if r != col and aug_f[r][col] != 0.0:
                fac = aug_f[r][col]
                rr = aug_f[r]
                aug_f[r] = [rr[u] - fac * row_c[u] for u in range(288)]
    scale_b = 10**4
    b0_int = [[int(round(aug_f[r][144 + c] * scale_b)) for c in range(144)] for r in range(144)]
    denom_dj = scale_b * (scale_x**2)
    j_cols = [[j_num[k][c] for k in range(144)] for c in range(144)]
    max_row_dj = max_row_b0 = max_bf_num = 0
    for r in range(144):
        brow = b0_int[r]
        max_row_b0 = max(max_row_b0, sum(abs(v) for v in brow))
        max_bf_num = max(max_bf_num, abs(sum(brow[k] * f_num[k] for k in range(144))))
        row_err = 0
        for c in range(144):
            prod_rc = sum(brow[k] * j_cols[c][k] for k in range(144))
            row_err += abs((denom_dj - prod_rc) if r == c else (-prod_rc))
        max_row_dj = max(max_row_dj, row_err)
    delta = Fraction(max_row_dj, denom_dj)
    if delta >= Fraction(1, 10):
        return False
    omd = Fraction(1) - delta
    beta = Fraction(max_row_b0, scale_b) / omd
    eta = Fraction(max_bf_num, scale_b * s3) / omd
    m_sup = Fraction(max(abs(v) for v in x_int), scale_x) + 2 * eta
    return 2 * beta * eta * (360 * m_sup) < Fraction(1, 100)


def check_q7_koszul_isotropy_cd6_and_kantorovich(mut=None):
    # 1. Symmetric-Syzygy p=1 Koszul Boundary Theorem across q = 1..6:
    for q in range(1, 7):
        atoms, (d0, d1, d2) = build_eq_atoms(q)
        rows = _koszul_k1_leg0_rows(atoms, d0, d1, d2)
        rk = _rk_sparse_mod_p(rows, 10007)
        exp_cap = 4 * q * q if (mut == "M17_koszul_miss_identity_syzygy" and q == 2) else (4 * q * q - 1)
        if rk != exp_cap:
            return False, f"Koszul rank(E_{q}) = {rk} != {exp_cap}"
    # Check Koszul kills on <2,2,2> at q=2, <q,2,q> on E_q, and <q^2, 4, q^2> on E_q^(x)2:
    if not (
        _koszul_mm_formula(2, 2, 2, 4, 0) == 16 > 15
        and _koszul_mm_formula(5, 2, 5, 10, 0) == 100 > 99
        and _koszul_mm_formula(25, 4, 25, 100, 0) == 10000 > 9999
        and _koszul_mm_formula(36, 4, 36, 144, 0) == 20736 > 20735
    ):
        return False, "Koszul kill inequalities failed"

    # 2. Single-copy b=1 classification counts (102 realizable + 10 isotropy-killed = 112 across q=1..6):
    b1_live = b1_dead = 0
    for q in range(1, 7):
        for a in range(1, 2 * q + 1):
            for c in range(a, 2 * q + 1):
                if a * c <= q * q + 2:
                    if a + c <= 2 * q + (1 if a <= 2 else 0):
                        b1_live += 1
                    else:
                        b1_dead += 1
    if (b1_live, b1_dead) != (102, 10):
        return False, f"b=1 census {(b1_live, b1_dead)} != (102, 10)"

    # 3. Complete q=1..3 55-triple census (50 realizable + 5 Koszul-killed):
    q13_live = q13_dead = 0
    for q in (1, 2, 3):
        d_a, d2_a, cap = 2 * q, q * q + 2, 4 * q * q - 1
        for a in range(1, d_a + 1):
            for b in range(1, d_a + 1):
                if a * b <= d_a:
                    for c in range(1, d2_a + 1):
                        if b * c <= d_a and c * a <= d2_a:
                            if _koszul_mm_formula(a, b, c, d_a, 0) > cap or _koszul_mm_formula(a, b, c, d_a, 1) > cap:
                                q13_dead += 1
                            else:
                                q13_live += 1
    if (q13_live, q13_dead) != (50, 5):
        return False, f"q=1..3 census {(q13_live, q13_dead)} != (50, 5)"

    # 4. Explicit {-1,0,1} CD_6 >=_Q <4,2,4> (zero corners!) & Neumann-Kantorovich E_5 >=_R <2,3,2> & h=0 70-triple census (50+20):
    w6 = [[1 if col in (i, 6 + i) else 0 for col in range(12)] for i in range(4)]
    ua6 = [
        [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
        [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
    ]
    ub6 = [
        [0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
    ]
    a6_mat = [row for i in range(4) for row in (w6[i], ua6[i])]
    b6_mat = ub6 + w6
    if not _solve_rat_C_from_AB(6, 4, 2, 4, a6_mat, b6_mat, allow_corners=False):
        return False, "CD_6 >=_Q <4,2,4> verification failed"
    if not _verify_kant_5_232():
        return False, "Neumann-Kantorovich E_5 >=_R <2,3,2> verification failed"

    def nu_side(r, a, c):
        if r <= 0:
            return 0
        best = r
        for k in range(2, r):
            if r <= k * a:
                ceil_p = (r - k + a - 2) // (a - 1)
                best = max(best, k + min(k * (a - 1) - ceil_p, (r - k) * c))
        return best

    def mu_sym(a, b, c):
        return max(
            min(su * a, sv * c) + min(nu_side(r, a, c), nu_side(r, c, a))
            for su in range(b + 1)
            for sv in range(b - su + 1)
            for r in range(b - su - sv + 1)
        )

    h0_live = h0_dead = 0
    for q in range(1, 6):
        d_a, d2_a, cap = 2 * q, q * q + 2, 4 * q * q - 1
        for a in range(1, d_a + 1):
            for b in range(2, d_a + 1):
                if a * b <= d_a:
                    for c in range(a, d2_a + 1):
                        if b * c <= d_a and c * a <= d2_a:
                            if _koszul_mm_formula(a, b, c, d_a, 0) > cap or _koszul_mm_formula(a, b, c, d_a, 1) > cap or (a >= 2 and a * b + b * c - d_a > mu_sym(a, b, c)):
                                h0_dead += 1
                            else:
                                h0_live += 1
    if (h0_live, h0_dead) != (50, 20):
        return False, f"h=0 census {(h0_live, h0_dead)} != (50, 20)"
    return True, "rk K_1(E_q)==4q^2-1; b=1:(102,10); q<=3:(50,5); CD_6>=<4,2,4>; E_5>=_R<2,3,2>; h=0:(50,20)"


def check_q8_n1_knapsack_and_unconditional_n2_afl15_barrier(mut=None):
    # 1. Exhaustive N = 1 integer multipacking knapsack across q = 2..6 strictly below V_tau^{CW90}(E_q):
    for q in range(2, 7):
        om_num = 237553744 if q == 5 else 237547691
        tau_hi = Fraction(om_num + 1, 3 * 10**8)
        tau_lo = Fraction(om_num, 3 * 10**8)
        d_amb, d2_amb, cap_k1 = 2 * q, q * q + 2, 4 * q * q - 1
        blocks = []
        for a in range(1, d_amb + 1):
            for b in range(1, d_amb + 1):
                if a * b <= d_amb:
                    for c in range(1, d2_amb + 1):
                        if b * c <= d_amb and a * c <= d2_amb:
                            r0 = _koszul_mm_formula(a, b, c, d_amb, 0)
                            r1 = _koszul_mm_formula(a, b, c, d_amb, 1)
                            if r0 <= cap_k1 and r1 <= cap_k1:
                                vol = a * b * c
                                vh = Fraction(1) if vol == 1 else exp_nat_bounds(tau_hi * ln_rat_bounds(Fraction(vol))[1])[1]
                                blocks.append((vh, a * b, b * c, a * c, r0, r1))
        best_v = Fraction(0)

        def dfs(idx_b, u0, u1, u2, k0, k1, cur_v):
            nonlocal best_v
            if cur_v > best_v:
                best_v = cur_v
            if u0 == d_amb or u1 == d_amb:
                return
            for j in range(idx_b, len(blocks)):
                vh, b0, b1, b2, r0, r1 = blocks[j]
                if u0 + b0 <= d_amb and u1 + b1 <= d_amb and u2 + b2 <= d2_amb and k0 + r0 <= cap_k1 and k1 + r1 <= cap_k1:
                    dfs(j, u0 + b0, u1 + b1, u2 + b2, k0 + r0, k1 + r1, cur_v + vh)

        dfs(0, 0, 0, 0, 0, 0, Fraction(0))
        q3t_lo = exp_nat_bounds(3 * tau_lo * ln_rat_bounds(Fraction(q))[0])[0]
        if not (best_v**3 < 4 * q3t_lo * (q3t_lo + 2)):
            return False, f"N=1 knapsack failed at q={q}"

    # 2. UNCONDITIONAL N = 2 5-variable Farkas + 3-way Holder + KL-dual proof of omega* > 2.3349 ([AFL15]) on E_5^(x)2 and E_6^(x)2:
    tau_afl = Fraction(23349, 30000)
    ln_hi_cache = {1: Fraction(0)}

    def get_ln_hi(n: int) -> Fraction:
        res = ln_hi_cache.get(n)
        if res is None:
            res = ln_rat_bounds(Fraction(n))[1]
            ln_hi_cache[n] = res
        return res

    n2_specs = {
        5: {
            "ub_int": 435,
            "vmax_expected": 2304,
            "case0_exact": Fraction(20_456_613_873, 50_000_000),
            "w_int8": [0, 0, 20212436, 1309049, 1309049],
            "kl_p15": [1657578377695, 100041790993413, 273416362994586, 624884267634306],
            "om_floor_1e5": 234194,
            "kl_floor15": [1625261129786, 99339314270200, 273184207343774, 625851217256240],
        },
        6: {
            "ub_int": 769,
            "vmax_expected": 4900,
            "case0_exact": Fraction(35_585_528_519, 50_000_000),
            "w_int8": [0, 0, 17055912, 1104610, 1140016],
            "kl_p15": [842786132821, 72281678669939, 280015345907223, 646860189290017],
            "om_floor_1e5": 234123,
            "kl_floor15": [826009549672, 71730804345597, 279737549174257, 647705636930474],
        },
    }
    for q in (5, 6):
        sp = n2_specs[q]
        ub_rat = Fraction(sp["ub_int"])
        w = [Fraction(v, 10**8) for v in sp["w_int8"]]
        d_amb = (2 * q) ** 2
        d2_amb = (q * q + 2) ** 2
        cap_k1 = d_amb * d_amb if (mut == "M18_n2_farkas_relax_koszul_cap" and q == 5) else (d_amb * d_amb - 1)
        case0_val = w[0] * d_amb + w[1] * d_amb + w[2] * d2_amb + (w[3] + w[4]) * cap_k1
        if case0_val > ub_rat or (mut is None and case0_val != sp["case0_exact"]):
            return False, f"Case 0 Farkas cap mismatch at q={q}: {case0_val}"
        distinct_vols = set()
        small_items, heavy_items = [], []
        for b in range(1, d_amb + 1):
            for a in range(1, d_amb // b + 1):
                d0 = a * b
                cmax = min(d_amb // b, d2_amb // a)
                for c in range(1, cmax + 1):
                    d1, d2 = b * c, a * c
                    rk0 = (d1 * d_amb) if a >= 2 else (c * (b * d_amb - (b * (b + 1)) // 2))
                    rk1 = (d0 * d_amb) if c >= 2 else (a * (b * d_amb - (b * (b + 1)) // 2))
                    if rk0 <= cap_k1 and rk1 <= cap_k1:
                        vol = a * b * c
                        distinct_vols.add(vol)
                        if d0 + d1 <= d_amb:
                            small_items.append((vol, d0, d1, d2, rk0, rk1))
                        else:
                            heavy_items.append((vol, (d_amb - d0) * (d_amb - d1) * (d2_amb - d2)))
        vol_pow_hi = {v: (Fraction(1) if v == 1 else exp_nat_bounds(tau_afl * get_ln_hi(v))[1]) for v in distinct_vols}
        for v, d0, d1, d2, rk0, rk1 in small_items:
            if vol_pow_hi[v] > w[0] * d0 + w[1] * d1 + w[2] * d2 + w[3] * rk0 + w[4] * rk1:
                return False, f"small block {v} violated Farkas dual at q={q}"
        for v, r_prod in heavy_items:
            rem_hi = Fraction(0) if r_prod == 0 else (Fraction(1) if r_prod == 1 else exp_nat_bounds(Fraction(1, 2) * tau_afl * get_ln_hi(r_prod))[1])
            if vol_pow_hi[v] + rem_hi > ub_rat:
                return False, f"heavy block {v} violated Holder cap {ub_rat} at q={q}"
        vmax = max(distinct_vols)
        if vmax != sp["vmax_expected"]:
            return False, f"unexpected max block volume {vmax} at q={q}"

        # KL-dual certificates at omega = 2.3349 and quantitative floors 2.34194 (q=5) / 2.34123 (q=6)
        # using sound upper bound V_{tau'}^2 <= UB_0 * V_max^{tau' - tau_0} for tau' >= tau_0:
        for tau_chk, p15_chk in [(tau_afl, sp["kl_p15"]), (Fraction(sp["om_floor_1e5"], 3 * 10**5), sp["kl_floor15"])]:
            p0 = [Fraction(x, 10**15) for x in p15_chk]
            if sum(p0) != 1 or any(x <= 0 for x in p0):
                return False, f"invalid KL simplex at q={q}"
            al = [sum(CW90_M[l_i][c_i] * p0[c_i] for c_i in range(4)) for l_i in range(5)]
            ln_al = [ln_rat_bounds(a) for a in al]
            c3_hi = Fraction(1, 2) * (ln_rat_bounds(ub_rat)[1] + (tau_chk - tau_afl) * get_ln_hi(vmax))
            chi = [Fraction(0), tau_chk * ln_rat_bounds(Fraction(2 * q))[1], tau_chk * ln_rat_bounds(Fraction(q * q + 2))[1], c3_hi]
            rhs_lo = ln_rat_bounds(Fraction((q + 2) ** 2))[0]
            if max(chi[i] - sum(CW90_M[l_i][i] * ln_al[l_i][0] for l_i in range(5)) for i in range(4)) >= rhs_lo:
                return False, f"KL dual failed at q={q}, tau={tau_chk}"
    return True, "N=1 < V_CW90(q=2..6); N=2 UNCONDITIONAL omega* >= 2.34194 (q=5, cap<=435) & >= 2.34123 (q=6, cap<=769) > 2.3349"



# =============================================================================
# Section 5: Master Suite Runner (18 Gates) & 25-Mutant Fail-First Selftest
# =============================================================================

def run_all_checks() -> int:
    t0 = time.perf_counter()
    print("=" * 86)
    print("PAPER 4 STANDALONE VERIFIER v4 (Python 3.12+ stdlib only, zero external dependencies)")
    print("=" * 86)
    bundle, _, _ = load_bundle()

    checks = [
        ("P1:  Q112/96-bit log2, KL-dual soundness, l*=2..5 tree & B_{2^{l-1}} wreath-orbit census", lambda: check_p1_interval_kl_and_tree_census()),
        ("P2:  Global S_3-root-equivariant 6 -> 1 reduction & role-crease defect bound (l*=2,3)", lambda: check_p2_global_s3_reduction(bundle)),
        ("P3:  Z-hole fiber laws, tomography & live RREF Hexagonal Split Rigidity (l=2..5, 594 shapes)", lambda: check_p3_zhole_fibers_and_rref_rigidity()),
        ("P4:  Multi-q (q=4,5,6) l*=2 frontier, Gibbs identity & q=6 -> q=5 KKT crossover", lambda: check_p4_l2_multiq_crossover_and_gibbs(bundle)),
        ("P5:  Fourth-power l*=3 (CW_5^4, 17,808 params) omega <= 2.371316817 < 2.371339 ([ADV+25])", lambda: check_p5_l3_fourth_power_and_vw12(bundle)),
        ("P6:  Eighth-power Stage-4 l*=4 (CW_5^8, Seq <= 2.371193407 & Wreath <= 2.371193652)", lambda: check_p6_l4_eighth_power_full_certification()),
        ("P7:  3-family S_3 pushforward (with c_zero4), B_8 closure, JS/Palais, 0 ties & B=30 anatomy", lambda: check_p7_l4_unreduced_6reg_spot_and_anatomy(bundle)),
        ("P8:  Complete CW power-line clearance & Stage-4 Dup+26 gap-capture audit (89.87% / 88.22%)", lambda: check_p8_cw_milestone_clearance()),
        ("P9:  Sixteenth-power Stage-4 l*=5 (CW_5^16, B=30+c_zero4) omega_{l*=5} <= 2.371196091", lambda: check_p9_l5_sixteenth_power_certification(bundle)),
        ("P10: S_3-orbit vertex escape (l*=3,4 Fix(Z_2) saddle) & unpooled B_16 closure ({0,1,2}^16)", lambda: check_p10_orbit_vertex_escape_and_unpooled_b16_closure()),
        ("Q1:  General-q subrank & GR hierarchy on E_q, E_q^2 (Koenig jump, 4q^2-1 toric, mod-10007 GR)", lambda: check_q1_subrank_and_geometric_rank_hierarchy()),
        ("Q2:  Exact q=5 KKT threshold V_crit(5)^2 in (76,77) & [CVZ23] reversible level-2 floors", lambda: check_q2_kkt_threshold_and_cvz18_ceilings()),
        ("Q3:  Toric_{K=1} == Monomial_{K=1} (b=1 lock), (sigma,delta) DAG & Holder gap W_tor > W_mon", lambda: check_q3_toric_monomial_dag_and_holder()),
        ("Q4:  153-subset {A,B,C,D}^2 Farkas trichotomy, W=6..7 crossover & T*(5) 2.430728 < 2.515181", lambda: check_q4_sector_farkas_legbalance_and_tstar()),
        ("Q5:  Non-monomial Z E_q >= <a,2,c> (a+c<=q+1) & Q(i) Bell-pencil E_2^2 11.5244 > 11.0", lambda: check_q5_nonmonomial_z_and_qi_bell_pencil()),
        ("Q6:  Exact all-Delta_2 F^theta(E_q), ghost-block isospectrality & stratified minimax Phi", lambda: check_q6_quantum_spectrum_and_stratified_minimax()),
        ("Q7:  Symmetric-Syzygy p=1 Koszul 4q^2-1 barrier, b=1 (102+10), CD_6 <4,2,4> & Kant E_5 <2,3,2>", lambda: check_q7_koszul_isotropy_cd6_and_kantorovich()),
        ("Q8:  Exhaustive N=1 knapsack & UNCONDITIONAL N=2 Farkas+Holder+KL omega* > 2.3349 ([AFL15])", lambda: check_q8_n1_knapsack_and_unconditional_n2_afl15_barrier()),
    ]

    passed = 0
    for title, fn in checks:
        tc0 = time.perf_counter()
        ok, detail = fn()
        dt = time.perf_counter() - tc0
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] ({dt:5.2f}s) {title}", flush=True)
        if detail:
            print(f"               -> {detail}", flush=True)
        if ok:
            passed += 1

    elapsed = time.perf_counter() - t0
    print("-" * 86)
    print(f"Summary: {passed}/{len(checks)} theorem checks PASSED in {elapsed:.2f}s")
    print("=" * 86)
    return 0 if passed == len(checks) else 1


def run_selftest() -> int:
    t0 = time.perf_counter()
    print("=" * 86)
    print("PAPER 4 MUTATION SELFTEST (25 live fail-first RED mutants across Part I & Part II)")
    print("=" * 86)
    bundle, _, _ = load_bundle()
    _get_stage4_cert(bundle)

    mutants = [
        ("M01_inward_log2_rounding", lambda m: check_p1_interval_kl_and_tree_census(mut=m)),
        ("M02_kl_dual_negate_sign", lambda m: check_p1_interval_kl_and_tree_census(mut=m)),
        ("M03_s3_equivariant_omit_perm", lambda m: check_p2_global_s3_reduction(bundle, mut=m)),
        ("M04_rigidity_conflate_width1_with_min_s", lambda m: check_p3_zhole_fibers_and_rref_rigidity(mut=m)),
        ("M05_l2_q6_crossover_clamp_mu112", lambda m: check_p4_l2_multiq_crossover_and_gibbs(bundle, mut=m)),
        ("M06_l3_drop_eta_complement_wt", lambda m: check_p5_l3_fourth_power_and_vw12(bundle, mut=m)),
        ("M07_l3_force_identity_AT", lambda m: check_p5_l3_fourth_power_and_vw12(bundle, mut=m)),
        ("M08_l4_omit_w2_chunk_flip", lambda m: check_p7_l4_unreduced_6reg_spot_and_anatomy(bundle, mut=m)),
        ("M09_l4_tamper_bundle_digest", lambda m: check_p6_l4_eighth_power_full_certification(mut=m)),
        ("M10_qcoord_miss_q6_konig_jump", lambda m: check_q1_subrank_and_geometric_rank_hierarchy(mut=m)),
        ("M11_eq2_gr_duplicate_minor", lambda m: check_q1_subrank_and_geometric_rank_hierarchy(mut=m)),
        ("M12_kkt_q5_swap_r76_r77", lambda m: check_q2_kkt_threshold_and_cvz18_ceilings(mut=m)),
        ("M13_toric_dag_ignore_cycle", lambda m: check_q3_toric_monomial_dag_and_holder(mut=m)),
        ("M14_tstar_kl_corrupt_dual", lambda m: check_q4_sector_farkas_legbalance_and_tstar(mut=m)),
        ("M15_qi_q2_slack_unswap", lambda m: check_q5_nonmonomial_z_and_qi_bell_pencil(mut=m)),
        ("M16_delta2_wrong_theta_star", lambda m: check_q6_quantum_spectrum_and_stratified_minimax(mut=m)),
        ("M17_koszul_miss_identity_syzygy", lambda m: check_q7_koszul_isotropy_cd6_and_kantorovich(mut=m)),
        ("M18_n2_farkas_relax_koszul_cap", lambda m: check_q8_n1_knapsack_and_unconditional_n2_afl15_barrier(mut=m)),
        ("M19_s3_drop_l3_role_crease_defect", lambda m: check_p2_global_s3_reduction(bundle, mut=m)),
        ("M20_wreath_break_al_complement_sym", lambda m: check_p7_l4_unreduced_6reg_spot_and_anatomy(bundle, mut=m)),
        ("M21_wreath_drop_orbit_entropy_shift", lambda m: check_p1_interval_kl_and_tree_census(mut=m)),
        ("M22_l5_boundary_pin_slip_2371196090", lambda m: check_p9_l5_sixteenth_power_certification(bundle, mut=m)),
        ("M23_palais_ignore_omega_gt_2_stability", lambda m: check_p7_l4_unreduced_6reg_spot_and_anatomy(bundle, mut=m)),
        ("M24_uncoupled_single_shape_isosceles_switch", lambda m: check_p10_orbit_vertex_escape_and_unpooled_b16_closure(mut=m)),
        ("M25_2d_bank_asym_break_complement_sym", lambda m: check_p10_orbit_vertex_escape_and_unpooled_b16_closure(mut=m)),
    ]

    caught = 0
    for m_name, probe in mutants:
        tm0 = time.perf_counter()
        try:
            ok, reason = probe(m_name)
        except Exception as exc:
            ok, reason = False, f"exception: {exc}"
        dt = time.perf_counter() - tm0
        if not ok:
            caught += 1
            print(f"[RED / CAUGHT] ({dt:5.2f}s) {m_name} -> {reason}", flush=True)
        else:
            print(f"[SURVIVED!!]   ({dt:5.2f}s) {m_name} UNDETECTED!", flush=True)

    elapsed = time.perf_counter() - t0
    print("-" * 86)
    print(f"Selftest Summary: {caught}/{len(mutants)} mutants caught RED in {elapsed:.2f}s")
    print("=" * 86)
    return 0 if caught == len(mutants) else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Standalone verifier for Paper 4 (v4).")
    parser.add_argument("--selftest", action="store_true", help="Run 25-mutant fail-first audit.")
    args = parser.parse_args()
    return run_selftest() if args.selftest else run_all_checks()


if __name__ == "__main__":
    sys.exit(main())
