import Proofs.AES128GCMAE.ARMByteLayout
import Proofs.AES128CTR.CounterEncoding

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (read8_write8)
open Crypto.AES128CTR (bigEndianWord_byte)
open Crypto.Reference (gcmLengths)
open EthLib.Base.ByteOrder (toBE toBE_mod)

def lengthPayload {base : Addr} (call : Invocation base) : ByteArray :=
  ⟨(gcmLengths call.associated.bytes.size call.plaintext.bytes.size).toArray⟩

theorem length_payload_size {base : Addr} (call : Invocation base) : (lengthPayload call).size = 16 := by
  exact Vector.size_toArray (gcmLengths call.associated.bytes.size call.plaintext.bytes.size)

private theorem stored_pair_byte (m : Arm64.Memory) (p : Addr) (left right : BitVec 64) (i : Fin 16) :
    ((m.write64 p left).write64 (p + 8#64) right).read8 (p + BitVec.ofNat 64 i.val) =
      if i.val < 8 then left.extractLsb' (8 * i.val) 8 else right.extractLsb' (8 * (i.val - 8)) 8 := by
  fin_cases i <;>
    simp (config := {decide := true}) [Memory.write64, read8_write8, BitVec.add_assoc, BitVec.reduceAdd]

theorem length_bits (n : Nat) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

private theorem be_modulo (n : Nat) : toBE 8 (BitVec.ofNat 64 n).toNat = toBE 8 n := by
  rw [BitVec.toNat_ofNat]
  exact toBE_mod 8 n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2700000 in
theorem stored_lengths (m : Arm64.Memory) (p : Addr) (associated text : Nat) :
    let left := rev64 (BitVec.ofNat 64 (8 * associated))
    let right := rev64 (BitVec.ofNat 64 (8 * text))
    blockAt ((m.write64 p left).write64 (p + 8#64) right) p = gcmLengths associated text := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, Vector.getElem_ofFn, stored_pair_byte _ _ _ _ ⟨i, hi⟩, gcmLengths]
  by_cases left : i < 8
  · rw [if_pos left, Vector.getElem_append_left left]
    simpa only [be_modulo] using bigEndianWord_byte (BitVec.ofNat 64 (8 * associated)) ⟨i, left⟩
  · rw [if_neg left, Vector.getElem_append_right hi (Nat.le_of_not_gt left)]
    simpa only [be_modulo] using bigEndianWord_byte (BitVec.ofNat 64 (8 * text)) ⟨i - 8, by omega⟩

end Crypto.AES128GCMAE.ARM64
