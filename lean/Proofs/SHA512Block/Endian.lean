import Proofs.AES128CTR.CounterEncoding
import Reference.SHA512Block

namespace Crypto.SHA512Block

open Crypto.AES128CTR (readBigEndianWord_byte)
open Crypto.Reference.SHA512Block (Word)
open EthLib.Base.ByteOrder (ofBE toBE ofBE_toBE_of_lt)

def wellOrderedBytes (m : Arm64.Memory) (address : Word) : List UInt8 :=
  (List.range 8).map (fun j => UInt8.ofBitVec (m.read8 (address + BitVec.ofNat 64 j)))

theorem reverse_read64_be (m : Arm64.Memory) (address : Word) :
    Arm64.rev64 (m.read64 address) = BitVec.ofNat 64 (ofBE (wellOrderedBytes m address)) := by
  let word := Arm64.rev64 (m.read64 address)
  have list : (toBE 8 word.toNat).toList = wellOrderedBytes m address := by
    apply List.ext_getElem
    · simp [wellOrderedBytes]
    · intro j left right
      have fit : j < 8 := by simpa using left
      unfold wellOrderedBytes
      rw [Vector.getElem_toList, List.getElem_map, List.getElem_range]
      exact readBigEndianWord_byte m address ⟨j, fit⟩
  have fit : word.toNat < 256 ^ 8 := by exact word.isLt
  rw [← list, ofBE_toBE_of_lt fit, BitVec.ofNat_toNat]
  simp [word]

end Crypto.SHA512Block
