import Reference.P256PointLoad
import Proofs.KzgFrFromDigest.Encoding

namespace Crypto.P256.PointLoad

open AES128GHASH.RV64 (octets)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digestWords digest_words_value)
open EthLib.Base.ByteOrder (ofBE)

abbrev Address := BitVec 64

def bytesAt (memory : Arm64.Memory) (address : Address) : Vector UInt8 65 :=
  ⟨(octets memory address 65).toArray, by simp [octets]⟩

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

private theorem coordinate_windows (memory : Arm64.Memory) (address : Address) :
    (bytesAt memory address).toList.drop 1 =
        octets memory (address + 1#64) 32 ++ octets memory (address + 33#64) 32 ∧
    (bytesAt memory address).toList.drop 33 = octets memory (address + 33#64) 32 := by
  have first := split_octets memory address 1 64
  have second := split_octets memory (address + 1#64) 32 32
  change octets memory address 65 = _ at first
  change octets memory (address + 1#64) 64 = _ at second
  change (octets memory address 65).drop 1 = _ ∧ (octets memory address 65).drop 33 = _
  have yAddress : address + 1#64 + 32#64 = address + 33#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [first, second, yAddress]
  have tagSize : (octets memory address 1).length = 1 := by simp [octets]
  have frontSize : (octets memory address 1 ++ octets memory (address + 1#64) 32).length = 33 := by
    simp [octets]
  constructor
  · exact tagSize ▸ List.drop_left
  · rw [← List.append_assoc]
    exact frontSize ▸ List.drop_left

theorem tag_at (memory : Arm64.Memory) (address : Address) :
    (bytesAt memory address)[0] = UInt8.ofBitVec (memory.read8 address) := by
  simp [bytesAt, octets]

theorem coordinates_at (memory : Arm64.Memory) (address : Address) :
    coordinates (bytesAt memory address) =
      ((digestWords memory (address + 1#64)).value, (digestWords memory (address + 33#64)).value) := by
  obtain ⟨x, y⟩ := coordinate_windows memory address
  have xsize : (octets memory (address + 1#64) 32).length = 32 := by simp [octets]
  unfold coordinates
  have slice : (octets memory (address + 1#64) 32 ++ octets memory (address + 33#64) 32).take 32 =
      octets memory (address + 1#64) 32 := by
    exact xsize ▸ List.take_left
  rw [x, y, slice, digest_words_value, digest_words_value]
  rfl

end Crypto.P256.PointLoad
