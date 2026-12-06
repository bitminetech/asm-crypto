import Reference.BlsG1AddAffine
import Proofs.BlsFpNeg.Limbs

open Crypto.BlsG1AddAffine (AffinePoint reference)
open Crypto.BlsG1Neg (Point)
open Crypto.BlsFpNeg (Words modulus)

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

private def words (n : Nat) : Words :=
  ⟨BitVec.ofNat 64 n, BitVec.ofNat 64 (n >>> 64), BitVec.ofNat 64 (n >>> 128),
    BitVec.ofNat 64 (n >>> 192), BitVec.ofNat 64 (n >>> 256), BitVec.ofNat 64 (n >>> 320)⟩

private def montgomery (n : Nat) : Nat := n * 2^384 % modulus

private def point (p : Nat × Nat × Nat) : Point :=
  ⟨(words (montgomery p.1)).bytes, (words (montgomery p.2.1)).bytes,
    (words (montgomery p.2.2)).bytes⟩

private def encode (p : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (montgomery p.1, montgomery p.2.1, montgomery p.2.2)

private def affine (p : Nat × Nat × Nat) : AffinePoint :=
  ⟨(words (montgomery p.1)).bytes, (words (montgomery p.2.1)).bytes⟩

private def input1 : Nat × Nat × Nat :=
  (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb, 0x8b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1, 0x1)

private def input3 : Nat × Nat × Nat :=
  (0x572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e, 0x166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461f73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d28, 0x1)

private def input7 : Nat × Nat × Nat :=
  (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb, 0x114d1d6855d545a8aa7d76c8cf2e21f267816aef1db507c96655b9d5caac42364e6f38ba0ecb751bad54dcd6b939c2ca, 0x1)

private def input8 : Nat × Nat × Nat :=
  (0x1, 0x1, 0x0)

example : reference (point input1) (affine input3) =
    encode (0x3070c8a4df271660aa023463cf8a93d97c415262ceb7c650ce67f5dd6b11826fe653ad0dcc09ef70add9d1fb89d27fb, 0x5262224f91f0386c6783acacf7bd3dd91b0581f2e6e49096fdebd5bbf8b92dcfbdf1acc8deaa51f8b91b4d9681fc565, 0xf04145b306aec99591e1a2a88968ba8706134cbda70b5be12e58ad945dbdfed29cb1af48decc2a504bd38949d37e67c) := by
  decide +kernel

example : reference (point input1) (affine input1) =
    encode (0x34a6fce17d489676fb0a38892584cb4720682fe47c6dc2e058811e7ba4454300c078d0d7d8a147a294b8758ef846ccb, 0x14e4b429606d02bc3c604c0410e5fc01d6093a00bb3e2bc9395952af0b6a0dbd599a8782a1bea48a2aa4d8e1b1df7ca5, 0x1167e903c75541e3413c61dae83b15c9f9ebc12baba015ec01b63196580967dba0798e89451115c8195446528d8bcfc2) := by
  decide +kernel

example : reference (point input1) (affine input7) =
    encode (0x1, 0x1, 0x0) := by
  decide +kernel

example : reference (point input8) (affine input1) =
    encode (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb, 0x8b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1, 0x1) := by
  decide +kernel
