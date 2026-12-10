import Proofs.BlsG1Uncompress.Arithmetic

namespace Crypto.BlsG1Uncompress

open Crypto.BlsFpNeg (FieldElement)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (BlsError Fp G1 tailAllZero)

local notation "DecodeResult" => Except BlsError (G1 Fp)
local notation "FieldResult" => Except BlsError Fp

def decodingFlags (bytes : Vector UInt8 48) (decode : ByteArray → FieldResult)
    (sqrt : Fp → FieldResult) : DecodeResult :=
  have head := bytes[0]'(G1.infinityBytes._proof_2)
  let isCompressed := head &&& 0x80 ≠ 0
  let isInfinity := head &&& 0x40 ≠ 0
  let ySign := head &&& 0x20 ≠ 0
  if !isCompressed then .error .invalidG1Point
  else if isInfinity then
    if ySign || head ≠ 0xc0 || !tailAllZero (packBytes bytes) 1 then .error .invalidG1Point
    else .ok G1.zero
  else
    have xBytes := bytes.set 0 (head &&& 0x1f) G1.infinityBytes._proof_2
    G1.uncompress.match_1 (fun _ => DecodeResult) (decode (packBytes xBytes))
      (fun _ => .error .invalidG1Point) (fun x =>
        have rhs := x * x * x + Fp.ofNat 4
        G1.uncompress.match_1 (fun _ => DecodeResult) (sqrt rhs)
          (fun _ => .error .invalidG1Point)
          (fun yPos =>
            have y := if (yPos.signBit = true) = ySign then yPos else -yPos
            .ok ⟨x, y, Fp.one⟩))

theorem uncompress_decoding_flags :
    G1.uncompress = fun input => decodingFlags input Fp.fromBytesBE Fp.sqrt := by
  rfl

end Crypto.BlsG1Uncompress
