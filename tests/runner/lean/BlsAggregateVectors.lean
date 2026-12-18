import Reference.BlsAggregate
import EthLib.Base.ByteOrder

open Crypto.BlsAggregate
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Bls (BLSSignature)

-- Independent G2 affine, addition and compression vectors from test_bls_aggregate_native.py.
private def sig0 : BLSSignature := toBE 96 0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sig1 : BLSSignature := toBE 96 0x93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
private def sig2 : BLSSignature := toBE 96 0xb3e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8
private def sig3 : BLSSignature := toBE 96 0xa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
private def sig4 : BLSSignature := toBE 96 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
private def sig5 : BLSSignature := toBE 96 0xaa4edef9c1ed7f729f520e47730a124fd70662a904ba1074728114d1031e1572c6c886f6b57ec72a6178288c47c335771638533957d540a9d2370f17cc7ed5863bc0b995b8825e0ee1ea1e1e4d00dbae81f14b0bf3611b78c952aacab827a053
private def sig6 : BLSSignature := toBE 96 0x859727e43076e09324258a4c201fc04dd14896b4419b29962b6c68a5fb2af8286e725d8c3976bea7534c13e334e3643513089ccc7f5e146944311d152a805104dbe37970d3945a7ed159eb20465b539156acbb87247c1559803eb9f6e37c948e
private def sig7 : BLSSignature := toBE 96 0xb81d56a9d4d73aad2f8a46208ed0fccd0a4ccbf2cd4ea83d2f64c87111fd0793089000eca5572745c7d45ccea5238cd40458a890e90468ba097a1c7cda15cb596e1b876cc1f879f0588a7f08b18064ffe7482e61dcb30899a6799e29941d12d3
private def sig8 : BLSSignature := toBE 96 0x8a4edef9c1ed7f729f520e47730a124fd70662a904ba1074728114d1031e1572c6c886f6b57ec72a6178288c47c335771638533957d540a9d2370f17cc7ed5863bc0b995b8825e0ee1ea1e1e4d00dbae81f14b0bf3611b78c952aacab827a053
private def sig9 : BLSSignature := toBE 96 0x981d56a9d4d73aad2f8a46208ed0fccd0a4ccbf2cd4ea83d2f64c87111fd0793089000eca5572745c7d45ccea5238cd40458a890e90468ba097a1c7cda15cb596e1b876cc1f879f0588a7f08b18064ffe7482e61dcb30899a6799e29941d12d3
private def sig10 : BLSSignature := toBE 96 0xa59727e43076e09324258a4c201fc04dd14896b4419b29962b6c68a5fb2af8286e725d8c3976bea7534c13e334e3643513089ccc7f5e146944311d152a805104dbe37970d3945a7ed159eb20465b539156acbb87247c1559803eb9f6e37c948e
private def sig11 : BLSSignature := toBE 96 0x9233f2f0c1d987d267c68eff9581c5c9f986b4dd10dd26b92ea22d0a4648ac4c7bdecccbe28799996898e66666662aaa17675cec66f31c57a9ff4a24095db52840d1c3f7a7f7c412a9abf0c41138dd86e86799986c653332f4324ccccccc7fff
private def sig12 : BLSSignature := toBE 96 0xb233f2f0c1d987d267c68eff9581c5c9f986b4dd10dd26b92ea22d0a4648ac4c7bdecccbe28799996898e66666662aaa17675cec66f31c57a9ff4a24095db52840d1c3f7a7f7c412a9abf0c41138dd86e86799986c653332f4324ccccccc7fff
private def sig13 : BLSSignature := toBE 96 0x89380275bbc8e5dcea7dc4dd7e0550ff2ac480905396eda55062650f8d251c96eb480673937cc6d9d6a44aaa56ca66dc122915c824a0857e2ee414a3dccb23ae691ae54329781315a0c75df1c04d6d7a50a030fc866f09d516020ef82324afae
private def sig14 : BLSSignature := toBE 96 0x870227d3f13684fdb7ce31b8065ba3acb35f7bde6fe2ddfefa359f8b35d08a9ab9537b43e24f4ffb720b5a0bda2a82f20e7a30979a8853a077454eb63b8dcee75f106221b262886bb8e01b0abb043368da82f60899cc1412e33e4120195fc557
private def sig15 : BLSSignature := toBE 96 0x80fb837804dba8213329db46608b6c121d973363c1234a86dd183baff112709cf97096c5e9a1a770ee9d7dc641a894d60411a5de6730ffece671a9f21d65028cc0f1102378de124562cb1ff49db6f004fcd14d683024b0548eff3d1468df2688
private def sig16 : BLSSignature := toBE 96 0x83f4b4e761936d90fd5f55f99087138a07a69755ad4a46e4dd1c2cfe6d11371e1cc033111a0595e3bba98d0f538db45119e384121b7d70927c49e6d044fd8517c36bc6ed2813a8956dd64f049869e8a77f7e46930240e6984abe26fa6a89658f
private def sig17 : BLSSignature := toBE 96 0x8d0273f6bf31ed37c3b8d68083ec3d8e20b5f2cc170fa24b9b5be35b34ed013f9a921f1cad1644d4bdb14674247234c8049cd1dbb2d2c3581e54c088135fef36505a6823d61b859437bfc79b617030dc8b40e32bad1fa85b9c0f368af6d38d3c
private def sig18 : BLSSignature := toBE 96 0x92be651a5fa620340d418834526d37a8c932652345400b4cd9d43c8f41c080f41a6d9558118ebeab9d4268bb73e850e102142a58bae275564a6d63cb6bd6266ca66bef07a6ab8ca37b9d0ba2d4effbccfd89c169649f7d0e8a3eb006846579ad
private def sig19 : BLSSignature := toBE 96 0x92b410253e8906940af792ee9ca0160c3ad9b640ed6b0c8e7a2ded7af0dbba2394e797fe24100b1fe7eb99cc1942ff2500fac50a2887afe9287c0ac4fd6829ef3cf4ba3281d64e899becec2f06426209cb24b1fdcf485772fe57b263da3f760b
private def sig20 : BLSSignature := toBE 96 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sig21 : BLSSignature := toBE 96 0xc00080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sig22 : BLSSignature := toBE 96 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
private def sig23 : BLSSignature := toBE 96 0xa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def check (xs : Signatures) (code : BitVec 64) (expected : Option BLSSignature) : IO Unit := do
  unless status xs == code && (reference xs).toOption == expected do
    throw (IO.userError "BLS aggregate vector mismatch")

#eval do
  check [] 9 none
  check [sig0] 0 (.some sig0)
  check [sig1] 0 (.some sig1)
  check [sig2] 0 (.some sig2)
  check [sig3] 0 (.some sig3)
  check [sig4] 0 (.some sig4)
  check [sig0, sig0] 0 (.some sig0)
  check [sig0, sig1] 0 (.some sig1)
  check [sig0, sig2] 0 (.some sig2)
  check [sig0, sig3] 0 (.some sig3)
  check [sig0, sig4] 0 (.some sig4)
  check [sig1, sig0] 0 (.some sig1)
  check [sig1, sig1] 0 (.some sig5)
  check [sig1, sig2] 0 (.some sig0)
  check [sig1, sig3] 0 (.some sig6)
  check [sig1, sig4] 0 (.some sig7)
  check [sig2, sig0] 0 (.some sig2)
  check [sig2, sig1] 0 (.some sig0)
  check [sig2, sig2] 0 (.some sig8)
  check [sig2, sig3] 0 (.some sig9)
  check [sig2, sig4] 0 (.some sig10)
  check [sig3, sig0] 0 (.some sig3)
  check [sig3, sig1] 0 (.some sig6)
  check [sig3, sig2] 0 (.some sig9)
  check [sig3, sig3] 0 (.some sig11)
  check [sig3, sig4] 0 (.some sig0)
  check [sig4, sig0] 0 (.some sig4)
  check [sig4, sig1] 0 (.some sig7)
  check [sig4, sig2] 0 (.some sig10)
  check [sig4, sig3] 0 (.some sig0)
  check [sig4, sig4] 0 (.some sig12)
  check [sig1, sig1, sig1] 0 (.some sig13)
  check [sig1, sig1, sig1, sig1] 0 (.some sig14)
  check [sig1, sig1, sig1, sig1, sig1] 0 (.some sig15)
  check [sig1, sig1, sig1, sig1, sig1, sig1] 0 (.some sig16)
  check [sig1, sig1, sig1, sig1, sig1, sig1, sig1] 0 (.some sig17)
  check [sig1, sig1, sig1, sig1, sig1, sig1, sig1, sig1] 0 (.some sig18)
  check [sig1, sig3, sig4, sig2, sig0, sig1, sig3] 0 (.some sig6)
  check [sig3, sig3, sig3, sig3, sig3, sig3, sig3, sig3] 0 (.some sig19)
  check [sig20, sig3, sig3, sig3, sig3, sig3, sig3, sig3] 8 none
  check [sig1, sig20, sig3, sig3, sig3, sig3, sig3, sig3] 8 none
  check [sig1, sig1, sig1, sig1, sig20, sig3, sig3, sig3] 8 none
  check [sig21, sig3, sig3, sig3, sig3, sig3, sig3, sig3] 8 none
  check [sig1, sig21, sig3, sig3, sig3, sig3, sig3, sig3] 8 none
  check [sig1, sig1, sig1, sig1, sig21, sig3, sig3, sig3] 8 none
  check [sig22, sig3, sig3, sig3, sig3, sig3, sig3, sig3] 8 none
  check [sig1, sig22, sig3, sig3, sig3, sig3, sig3, sig3] 8 none
  check [sig1, sig1, sig1, sig1, sig22, sig3, sig3, sig3] 8 none
  check [sig23, sig3, sig3, sig3, sig3, sig3, sig3, sig3] 8 none
  check [sig1, sig23, sig3, sig3, sig3, sig3, sig3, sig3] 8 none
  check [sig1, sig1, sig1, sig1, sig23, sig3, sig3, sig3] 8 none
  IO.println "BLS aggregate reference vectors passed"
