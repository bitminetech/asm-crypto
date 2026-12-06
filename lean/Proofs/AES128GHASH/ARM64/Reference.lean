import Proofs.AES128GHASH.ARM64.Boundary
import Proofs.AES128GHASH.ARM64.FullLoop

namespace AES128GHASH.ARM64

theorem SerialInvocation.message_size {base : BitVec 64} (call : SerialInvocation base) :
    call.message.size = (count call.cpu).toNat := by
  change (((List.range (count call.cpu).toNat).map (bytesAt call.cpu.mem (call.cpu.readReg64 .x2))).toArray).size = _
  simp

theorem SerialInvocation.message_byte {base : BitVec 64} (call : SerialInvocation base) (i : Nat)
    (inside : i < call.message.size) :
    call.message[i] = bytesAt call.cpu.mem (call.cpu.readReg64 .x2) i := by
  change (((List.range (count call.cpu).toNat).map (bytesAt call.cpu.mem (call.cpu.readReg64 .x2))).toArray)[i] = _
  simp

private theorem packed_lists {data : ByteArray} {offset : Nat}
    (byte : Fin 16 → UInt8)
    (agree : ∀ i : Fin 16, byte i = (data[offset + i.val]?.getD 0)) :
    blockOfBytes byte = ethPaddedBlock data offset := by
  unfold blockOfBytes ethPaddedBlock paddedBytes
  congr 2
  apply List.ext_getElem
  · simp
  intro i hi hj
  have fit : i < 16 := by simpa using hi
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact agree ⟨i, fit⟩

theorem SerialInvocation.full_block {base : BitVec 64} (call : SerialInvocation base) (i : Nat)
    (inside : 16 * (i + 1) ≤ (count call.cpu).toNat) :
    (limbsAt call.cpu.mem (call.cpu.readReg64 .x2 + BitVec.ofNat 64 (16 * i))).pack =
      ethPaddedBlock call.message (16 * i) := by
  rw [limbsAt_bytes]
  apply packed_lists
  intro j
  have fit : 16 * i + j.val < call.message.size := by
    rw [call.message_size]
    have := j.isLt
    omega
  rw [getElem?_pos call.message _ fit, Option.getD_some, call.message_byte _ fit]
  simp only [bytesAt, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem SerialInvocation.full_reference_prefix {base : BitVec 64} (call : SerialInvocation base) (y h : Block)
    (n : Nat) (inside : 16 * n ≤ (count call.cpu).toNat) :
    fullBlocksValue call.cpu.mem (call.cpu.readReg64 .x2) y h n =
      (List.range n).foldl (fun sum i => mul (sum ^^^ ethPaddedBlock call.message (16 * i)) h) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullBlocksValue, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      call.full_block n inside]

end AES128GHASH.ARM64
