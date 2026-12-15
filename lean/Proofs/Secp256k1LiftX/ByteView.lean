import Proofs.Secp256k1LiftX.Decode
import Proofs.KzgFrFromDigest.Encoding

namespace Crypto.Secp256k1.LiftX

open AES128GHASH.RV64 (octets)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digestWords digest_words_value)
open EthLib.Base.ByteOrder (ofBE)

abbrev Address := BitVec 64

def bytesAt (memory : Arm64.Memory) (address : Address) : Vector UInt8 33 :=
  ⟨(octets memory address 33).toArray, by simp [octets]⟩

private theorem split_octets (memory : Arm64.Memory) (address : Address) (firstSize size : Nat) :
    octets memory address (firstSize + size) = octets memory address firstSize ++
      octets memory (address + BitVec.ofNat 64 firstSize) size := by
  simp only [octets, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro offset _
  have shifted : address + BitVec.ofNat 64 (firstSize + offset) =
      address + BitVec.ofNat 64 firstSize + BitVec.ofNat 64 offset := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  simp only [Function.comp_apply, shifted]

theorem tag_at (memory : Arm64.Memory) (address : Address) :
    (bytesAt memory address)[0] = UInt8.ofBitVec (memory.read8 address) := by
  simp [bytesAt, octets]

theorem coordinate_at (memory : Arm64.Memory) (address : Address) :
    xValue (bytesAt memory address) = (digestWords memory (address + 1#64)).value := by
  have first := split_octets memory address 1 32
  have tagSize : (octets memory address 1).length = 1 := by simp [octets]
  have slice : (octets memory address 33).drop 1 = octets memory (address + 1#64) 32 := by
    rw [show 33 = 1 + 32 from rfl, first]
    exact tagSize ▸ List.drop_left
  change ofBE ((octets memory address 33).drop 1) = _
  rw [slice, digest_words_value]
  rfl

end Crypto.Secp256k1.LiftX
