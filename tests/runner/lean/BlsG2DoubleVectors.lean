import Reference.BlsG2Double
import Proofs.BlsFpNeg.Limbs

open Crypto.BlsG2Double
open Crypto.BlsG2Neg (Point)
open Crypto.BlsFpNeg (Words modulus)
open EthLib.Cryptography.Bls (G2)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private def words (n : Nat) : Words :=
  ⟨BitVec.ofNat 64 n, BitVec.ofNat 64 (n >>> 64), BitVec.ofNat 64 (n >>> 128),
    BitVec.ofNat 64 (n >>> 192), BitVec.ofNat 64 (n >>> 256), BitVec.ofNat 64 (n >>> 320)⟩

private def encoded (value : Coordinates) : Point :=
  let pair (p : Pair) := (⟨(words p.1).bytes, (words p.2).bytes⟩ : Crypto.BlsFp2Add.Element)
  ⟨pair value.1, pair value.2.1, pair value.2.2⟩

private def montgomery (n : Nat) : Nat := n * 2^384 % modulus

-- The pinned affine generator, with constants as canonical Montgomery residues.
example : reference (encoded ((montgomery G2.generatorX0, montgomery G2.generatorX1),
    (montgomery G2.generatorY0, montgomery G2.generatorY1), (montgomery 1, 0))) =
    ((0xdf8609d42969a334d8d60b3075d9489c105a4609b25ba74120ae146d6804e3afd6a011a9a9eba835caed892f5cf8719, 0x91c50f1fd99d478476d1d992171f86cb5e4363e88a1e00b9f44417efd4831e946ab41b55de3008c0e3c964e6fd69082),
    (0x431a6a8d4fef5f86504a59c01d64cce77bd3da80b21321d39208efe09e29c8d5a8233ece6d7150b5660fecd110f22a9, 0xce7c8d79d63421c4e8254ea56304526abf3c45a8d943061bfbb27fd3720da093826f30f0242b966ac2fdb8d9c83987),
    (0x107fb1cfd01b5ca0fa752ebe1de4b4577df6bd2dc1a92bfcfcd0ad95414c6b4b2f9f43ebc6d38b498e615f0c0929894, 0x16578542c7bc37e5ce2eb0a1487995daf292b89d927b46750d5b58d477c9d74031544e145628c3b95b81f925bec960ba)) := by decide +kernel

-- The same point rescaled to a Jacobian Z whose two coefficients are nonzero.
example : reference (encoded ((0xff94e0be2af8785106e1e01a13d5660aec8fd56b34c607ed835b509654a59f43081c7095f3ad81c3108d8705cd8b5c3, 0xbc7cbe56e7272d08ba26d0f2a283f57a529352717b267db47d9483973303e711c67eb3bc3395b6970b4e60bb4557f49),
    (0x7aae8ce0ff3c38ed7f8c80ea6888babbc768f0878cc22337cdb24bc90de450bc94f38d3627f41c0d719c98fbc9f4bc1, 0x24b12029e703bb2f593b5f9915159d4ddf1bdca67261feec23b99c4a987e73cd6afa08d3a87bffc6937a72ac5571a73),
    (0x17b73dc8ba06bf040ca773961fe616c9504ff0af50a7052897080d3e78fe9e67da500058e5b00012984400000016aa94, 0x19781ccd798c9974bd47cc949d75412528d1890b30fbb30bcec782259e35e414c8ac00a607540022ba7f0000002a552b))) =
    ((0x151d387e79a0346f9510bae8c7933fe6d874f784194d3a6e1f6351693bfddc697dcf4adc9fdd2ef9b2acd4313d824497, 0x14f329458fce57c4c1c4d762405c00c92507c6d067b6153fb518495a6fde099f480f2f7a0bb38248421612729afbb39a),
    (0x4c8994e4bbf4d54c53e0e0eda132a40bf81e394895f415ed5257bc599f2e82c26279b973bdd08d67be5ae85269d3df6, 0x149fc2c42a31ef210925d4f0723e066713526ee016f83feba6d2b272aecda0d25207ef7cf9dfc5ca04fe71908b203b5),
    (0x15b7d5168e6ebb08937ecdbe15e8d6ee5f7740632dc58dd1b2bd91b5bda9545315d2cd38bfd818e959c30b8445ddca35, 0x176e11c07ce5eb79047b0770c1f3b25a23888bc64ca8a24e13fd8ee04679f7653a468d3ba9b92d65c9b19ceff2f3ce8c)) := by decide +kernel

-- Both coordinates are retained at infinity, including the nonzero imaginary coefficients.
example : reference (encoded ((7, 13), (19, 23), (0, 0))) = ((7, 13), (19, 23), (0, 0)) := by decide +kernel

#eval IO.println "BLS G2 doubling reference vectors passed"
