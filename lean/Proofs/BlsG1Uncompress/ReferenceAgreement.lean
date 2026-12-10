import Proofs.BlsG1Uncompress.ReferenceEncoding

namespace Crypto.BlsG1Uncompress

open Crypto.BlsFpNeg (FieldElement)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (BlsError Fp G1 tailAllZero)

local notation "DecodeResult" => Except BlsError (G1 Fp)

private theorem root_factored (x : Fp) (sign : Prop) [Decidable sign] (root : Except BlsError Fp) :
    rootSpec x sign root =
      parseThen root (fun y => .ok ⟨x, if (y.signBit = true) = sign then y else -y, Fp.one⟩) := by
  cases root <;> rfl

private theorem raw_match (raw : Except BlsError Fp) (tail : Fp → DecodeResult) :
    G1.uncompress.match_1 (fun _ => DecodeResult) raw (fun _ => .error .invalidG1Point) tail =
      parseThen raw tail := by
  cases raw <;> rfl

private theorem flags_agree (input : Vector UInt8 48) (decode : ByteArray → Except BlsError Fp)
    (sqrt : Fp → Except BlsError Fp) :
    let head := input[0]'(G1.infinityBytes._proof_2)
    decodingFlags input decode sqrt =
      specEncoding head (tailAllZero (packBytes input) 1)
        (parseThen (decode (packBytes (input.set 0 (head &&& 0x1f) G1.infinityBytes._proof_2)))
          (fun x => rootSpec x (head &&& 0x20 ≠ 0) (sqrt (x * x * x + Fp.ofNat 4)))) := by
  simp only [decodingFlags, raw_match, root_factored, specEncoding]

private theorem parsed_agrees (input : Vector UInt8 48) :
    let head := input[0]'(G1.infinityBytes._proof_2)
    parseThen (Fp.fromBytesBE (packBytes (input.set 0 (head &&& 0x1f) G1.infinityBytes._proof_2)))
      (fun x => rootSpec x (head &&& 0x20 ≠ 0) (Fp.sqrt (x * x * x + Fp.ofNat 4))) =
      parsedSpec input := by
  rfl

private theorem spec_encoding_eq (input : FieldElement) : G1.uncompress input =
    specEncoding input[0] (tailAllZero (packBytes input) 1) (parsedSpec input) := by
  have native := congrFun uncompress_decoding_flags input
  have layout := flags_agree input Fp.fromBytesBE Fp.sqrt
  exact native.trans (layout.trans
    (congrArg (specEncoding input[0] (tailAllZero (packBytes input) 1)) (parsed_agrees input)))

theorem schedule_eq_reference (input : FieldElement) : schedule input = reference input :=
  (schedule_eq_cases input).trans (congrArg (fun out : DecodeResult => out.toOption.map encodePoint)
    (spec_encoding_eq input).symm)

end Crypto.BlsG1Uncompress
