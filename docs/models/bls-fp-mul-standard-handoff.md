# Staged BLS Fp multiplication handoff

The isolated candidate is a private entry `crypto_bls_fp_mul_standard(a, b, result) -> CRYPTO_OK`. Each region is 48 bytes, 8-byte aligned; the first input can be any 384-bit value, the second is canonical, and the result is disjoint from both inputs. Inputs may coincide. The four staged equality roots cover ARM64, RV64, baseline x86-64 and x86-64 ADX/BMI2. The latter uses the `libasm-crypto-sha.a` profile. The arithmetic body executes without a call to the legacy entry.

The existing `crypto_bls_fp_mul(result, a, b)` remains callable and its callers are unchanged. Do not register or issue a receipt for the new private contract as the existing primitive until every direct call is transitioned, calling layouts and affected caller proofs are checked, and the legacy callable entry is removed. Exported ABIs must remain unchanged. The new entry saves ABI-required registers and returns zero status. Its x86 proof is based on the standard System V model; the exact-image checker binds the x86 body in Linux, macOS and Windows artifacts, and each platform wrapper remains an integration obligation.

All sites below require argument permutation. Calls where the destination might overlap either input require a disjoint 48-byte scratch result and a copy back after the call; pointer inequality is insufficient without proving disjoint regions. Caller proofs must establish the canonical second operand, the 8-byte alignment, scratch lifetime and frame. Macros can have dynamic aliases that are not visible in their textual arguments; all direct calls must be reviewed rather than assuming only syntactically obvious aliases need scratch. The 64-byte parser specifically relies on the arbitrary first operand domain. The legacy site inventory below counts source call instructions and FMUL invocations, before expansion of surrounding assembler repetition or macros.

The source owner of `BLS_FP_MODULUS` is this lane; FP add's appended entry reuses this macro, with its local pool label 899. Multiply uses local pool label 898. Merge the assembly and the proof sources as one dependency, preserve the per-entry local pools, and rerun the exact-image and legacy binders after combining lanes. The checked baseline and ADX proof bundle before this handoff is commit `19327e55`; the combined candidate producer and selected pin are subsequent commits in the same branch. No public push is required.

The candidate producer runs the same 51 direct staged-entry vectors on x86-64 baseline and ADX, and under the pinned QEMU runner on ARM64 and RISC-V. Each run records the exact archive and extracted object hashes; the image binder separately ties those archive members to the proved bytes. Cross-target tests promote the local staged symbol in a temporary ELF object copy, preserving all executable-section bytes and updating affected relocation indices; they do not modify the archive.

## Source call-site inventory

### arm64

72 source sites; 14 FMUL sites have a textually identical destination and input.

| Caller | Source lines | Obvious in-place FMUL lines |
|---|---|---|
| `crypto_bls_fp2_inverse` | 2502, 2503, 2506, 2507 | — |
| `crypto_bls_fp2_mul_fp` | 2465, 2466 | — |
| `crypto_bls_fp2_sqrt` | 2554, 2555, 2558, 2565, 2584, 2589 | — |
| `crypto_bls_fp2_square` | 2453, 2454 | — |
| `crypto_bls_fp_canonical` | 679 | — |
| `crypto_bls_fp_from_bytes` | 664 | — |
| `crypto_bls_fp_from_bytes64` | 3179, 3183 | — |
| `crypto_bls_fp_pow` | 541, 565, 566, 567, 580 | 565, 566, 567 |
| `crypto_bls_fp_sqrt` | 620 | — |
| `crypto_bls_g1_add_affine` | 899, 900, 901, 915, 918, 921, 922, 927, 928, 932 | 901, 932 |
| `crypto_bls_g1_affine` | 1008, 1009, 1010, 1011 | — |
| `crypto_bls_g1_double` | 758, 759, 760, 762, 768, 772, 778, 821, 822, 823, 824, 825, 826, 827, 828, 831, 832, 835, 836, 841, 843, 846, 849 | 762, 826, 828, 843, 846 |
| `crypto_bls_g1_in_subgroup` | 1047, 1048, 1052, 1053, 1054, 1057, 1058, 1059, 1060 | 1053, 1057, 1058 |
| `crypto_bls_g1_uncompress` | 1116, 1117 | 1117 |

### x86_64

75 source sites; 15 FMUL sites have a textually identical destination and input.

| Caller | Source lines | Obvious in-place FMUL lines |
|---|---|---|
| `crypto_bls_fp2_inverse` | 1323, 1324, 1329, 1330 | — |
| `crypto_bls_fp2_mul` | 1263, 1264, 1267 | 1267 |
| `crypto_bls_fp2_mul_fp` | 1297, 1298 | — |
| `crypto_bls_fp2_sqrt` | 1367, 1368, 1371, 1378, 1395, 1400 | — |
| `crypto_bls_fp2_square` | 1285, 1286 | — |
| `crypto_bls_fp_canonical` | 701 | — |
| `crypto_bls_fp_from_bytes` | 682 | — |
| `crypto_bls_fp_from_bytes64` | 1969, 1973 | — |
| `crypto_bls_fp_pow` | 562, 586, 587, 588, 601 | 586, 587, 588 |
| `crypto_bls_fp_sqrt` | 641 | — |
| `crypto_bls_g1_add_affine` | 908, 909, 910, 924, 927, 930, 931, 936, 937, 941 | 910, 941 |
| `crypto_bls_g1_affine` | 1019, 1020, 1021, 1022 | — |
| `crypto_bls_g1_double` | 774, 775, 776, 778, 784, 788, 794, 830, 831, 832, 833, 834, 835, 836, 837, 840, 841, 844, 845, 850, 852, 855, 858 | 778, 835, 837, 852, 855 |
| `crypto_bls_g1_in_subgroup` | 1057, 1058, 1062, 1063, 1064, 1067, 1068, 1069, 1070 | 1063, 1067, 1068 |
| `crypto_bls_g1_uncompress` | 1129, 1130 | 1130 |

### riscv64

75 source sites; 15 FMUL sites have a textually identical destination and input.

| Caller | Source lines | Obvious in-place FMUL lines |
|---|---|---|
| `crypto_bls_fp2_inverse` | 1412, 1413, 1416, 1417 | — |
| `crypto_bls_fp2_mul` | 1341, 1342, 1345 | 1345 |
| `crypto_bls_fp2_mul_fp` | 1375, 1376 | — |
| `crypto_bls_fp2_sqrt` | 1467, 1468, 1471, 1478, 1496, 1502 | — |
| `crypto_bls_fp2_square` | 1363, 1364 | — |
| `crypto_bls_fp_canonical` | 779 | — |
| `crypto_bls_fp_from_bytes` | 761 | — |
| `crypto_bls_fp_from_bytes64` | 2133, 2137 | — |
| `crypto_bls_fp_pow` | 627, 653, 654, 655, 670 | 653, 654, 655 |
| `crypto_bls_fp_sqrt` | 713 | — |
| `crypto_bls_g1_add_affine` | 1003, 1004, 1005, 1019, 1022, 1025, 1026, 1031, 1032, 1036 | 1005, 1036 |
| `crypto_bls_g1_affine` | 1108, 1109, 1110, 1111 | — |
| `crypto_bls_g1_double` | 857, 858, 859, 861, 867, 871, 877, 927, 928, 929, 930, 931, 932, 933, 934, 937, 938, 941, 942, 947, 949, 952, 955 | 861, 932, 934, 949, 952 |
| `crypto_bls_g1_in_subgroup` | 1147, 1148, 1152, 1153, 1154, 1157, 1158, 1159, 1160 | 1153, 1157, 1158 |
| `crypto_bls_g1_uncompress` | 1205, 1206 | 1206 |
