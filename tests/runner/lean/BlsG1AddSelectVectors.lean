import Reference.BlsG1AddSelect
import Proofs.BlsFpNeg.Limbs

open Crypto.BlsG1AddSelect (reference)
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

private def input1 : Nat × Nat × Nat :=
  (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb, 0x8b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1, 0x1)

private def input2 : Nat × Nat × Nat :=
  (0x34a6fce17d489676fb0a38892584cb4720682fe47c6dc2e058811e7ba4454300c078d0d7d8a147a294b8758ef846ccb, 0x14e4b429606d02bc3c604c0410e5fc01d6093a00bb3e2bc9395952af0b6a0dbd599a8782a1bea48a2aa4d8e1b1df7ca5, 0x1167e903c75541e3413c61dae83b15c9f9ebc12baba015ec01b63196580967dba0798e89451115c8195446528d8bcfc2)

private def input3 : Nat × Nat × Nat :=
  (0x572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e, 0x166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461f73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d28, 0x1)

private def input4 : Nat × Nat × Nat :=
  (0x3195cd46294ba3c2ebb92d16b2c8d27be0a94dd2ef31e6ebc641fc80f30b89358357479949b27fb6474f213f1b709bc, 0x14a29fba6ea8f308c1a2defc9be220e43050478d087c565f31d06c8a1f7f778c58d6fd8acd8a17ac24671c4dd34fae51, 0x7)

private def input5 : Nat × Nat × Nat :=
  (0x927a1fe97184b44f673966c8d9dc1ea9f5a39f8d3e9b5ebdb60b85e3d9e80be1702a5c75342bb954a255440bb56912b, 0x985ddf178bd03e067dffcb7641b04cd6bd51f7ce7b869c513c32ecd6e6e29d57aea9341c9dd38646ff09c727acb6acf, 0xb)

private def input6 : Nat × Nat × Nat :=
  (0x777e18ef2575f630263423cb299a5d2baf292a4b6f1eb37723977301a715dfad9a52a4a3aaaf272051a7061b43ba73b, 0xf12876fd7fde0f4cb643a2e174929425bd0820fd437f37766435c4f84652cfe25d0448e872a60fcbfab55a76e274b8, 0x3)

private def input7 : Nat × Nat × Nat :=
  (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb, 0x114d1d6855d545a8aa7d76c8cf2e21f267816aef1db507c96655b9d5caac42364e6f38ba0ecb751bad54dcd6b939c2ca, 0x1)

private def input8 : Nat × Nat × Nat :=
  (0x1, 0x1, 0x0)

-- Generic, mixed, rescaled, equal and opposite points and both infinity orders.
example : (reference (point input1) (point input2)).1 =
    encode (0x14ea4532696c6a1c15ca22f48c3f8ee9d6ebb7c6395d4720a2431d6dcb618427bcb70e89a7caf399b75ca2070cdad4b5, 0x85d58c5b5991260c5ca45e66de29722813b02ade507843214317cb2de7a1101e07865b826b7f25ff3ca4d2b1d6459e3, 0x32efaf95dd25bdbdd4353cf2e7d40a169e4385909bd950f58c63196f5138b755b0615e4a23504050583b8e468d5d6f2) := by
  decide +kernel

example : (reference (point input1) (point input3)).1 =
    encode (0x3070c8a4df271660aa023463cf8a93d97c415262ceb7c650ce67f5dd6b11826fe653ad0dcc09ef70add9d1fb89d27fb, 0x5262224f91f0386c6783acacf7bd3dd91b0581f2e6e49096fdebd5bbf8b92dcfbdf1acc8deaa51f8b91b4d9681fc565, 0xf04145b306aec99591e1a2a88968ba8706134cbda70b5be12e58ad945dbdfed29cb1af48decc2a504bd38949d37e67c) := by
  decide +kernel

example : (reference (point input4) (point input5)).1 =
    encode (0x11e7e5011fecf50f01398c43052c337aaee3a0c4823bae2c2e037c17b9de7b1e4afdb3846bc85da2b688a2a02743ddc5, 0x11046dde6290592c31a67da010592239f9c499cf87c246380f57e66983e5a4a9cf38de39f887c7186cb8a34ca0c7ee62, 0x164c9e227009f5f949d541aee9b4bd0e84a3d1f13f7866a759134a3f73118ebf82d67dea05a50e645babdc59e1197e95) := by
  decide +kernel

example : (reference (point input1) (point input1)).1 =
    encode (0x34a6fce17d489676fb0a38892584cb4720682fe47c6dc2e058811e7ba4454300c078d0d7d8a147a294b8758ef846ccb, 0x14e4b429606d02bc3c604c0410e5fc01d6093a00bb3e2bc9395952af0b6a0dbd599a8782a1bea48a2aa4d8e1b1df7ca5, 0x1167e903c75541e3413c61dae83b15c9f9ebc12baba015ec01b63196580967dba0798e89451115c8195446528d8bcfc2) := by
  decide +kernel

example : (reference (point input1) (point input6)).1 =
    encode (0x34a6fce17d489676fb0a38892584cb4720682fe47c6dc2e058811e7ba4454300c078d0d7d8a147a294b8758ef846ccb, 0x14e4b429606d02bc3c604c0410e5fc01d6093a00bb3e2bc9395952af0b6a0dbd599a8782a1bea48a2aa4d8e1b1df7ca5, 0x1167e903c75541e3413c61dae83b15c9f9ebc12baba015ec01b63196580967dba0798e89451115c8195446528d8bcfc2) := by
  decide +kernel

example : (reference (point input1) (point input7)).1 =
    encode (0x1, 0x1, 0x0) := by
  decide +kernel

example : (reference (point input8) (point input1)).1 =
    encode (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb, 0x8b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1, 0x1) := by
  decide +kernel

example : (reference (point input1) (point input8)).1 =
    encode (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb, 0x8b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1, 0x1) := by
  decide +kernel

example : (reference (point input8) (point input8)).1 =
    encode (0x1, 0x1, 0x0) := by
  decide +kernel

example : (reference (point input1) (point input2)).2 = encode (1,1,0) := by decide +kernel
