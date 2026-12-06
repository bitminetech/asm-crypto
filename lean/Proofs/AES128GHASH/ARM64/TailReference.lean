import Proofs.AES128GHASH.ARM64.TailCycle
import Proofs.AES128GHASH.ARM64.Reference

namespace AES128GHASH.ARM64

theorem SerialInvocation.tail_ref {base : BitVec 64} (call : SerialInvocation base) (s : Arm64.State) (n : Nat)
    (mem : s.mem = call.cpu.mem)
    (ptr : s.readReg64 .x2 = call.cpu.readReg64 .x2 + BitVec.ofNat 64 (16 * n))
    (balance : (count s).toNat = (count call.cpu).toNat - 16 * n)
    (within : 16 * n ≤ (count call.cpu).toNat) :
    referenceTail s = ethPaddedBlock call.message (16 * n) := by
  unfold referenceTail blockOfBytes ethPaddedBlock paddedBytes
  congr 2
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  by_cases present : i < (count s).toNat
  · have actual : 16 * n + i < call.message.size := by rw [call.message_size]; omega
    rw [show (if i < (count s).toNat then bytesAt s.mem (s.readReg64 .x2) i else 0) = _ from if_pos present,
      getElem?_pos call.message _ actual, Option.getD_some, call.message_byte _ actual]
    simp only [bytesAt, mem, ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have absent : ¬ 16 * n + i < call.message.size := by rw [call.message_size]; omega
    have missing : call.message[16 * n + i]? = none := getElem?_neg call.message (16 * n + i) absent
    simp [present, missing]

theorem SerialInvocation.reference_for_split {base : BitVec 64} (call : SerialInvocation base) :
    let n := (count call.cpu).toNat / 16
    let rem := (count call.cpu).toNat % 16
    let y := (limbsAt call.cpu.mem (yRegion call.cpu).base).pack
    let h := (limbsAt call.cpu.mem (hRegion call.cpu).base).pack
    let accumulated := fullBlocksValue call.cpu.mem (call.cpu.readReg64 .x2) y h n
    call.reference =
      if rem = 0 then accumulated else mul (accumulated ^^^ ethPaddedBlock call.message (16 * n)) h := by
  dsimp only
  let size := (count call.cpu).toNat
  let n := size / 16
  let y := (limbsAt call.cpu.mem (yRegion call.cpu).base).pack
  let h := (limbsAt call.cpu.mem (hRegion call.cpu).base).pack
  have fits : 16 * n ≤ size := by dsimp [n]; omega
  have chunks : (size + 15) / 16 = n + if size % 16 = 0 then 0 else 1 := by
    dsimp [n]
    split <;> omega
  change ethUpdate y h call.message = if size % 16 = 0 then _ else _
  unfold ethUpdate
  rw [call.message_size, show (count call.cpu).toNat = size from rfl, chunks]
  rw [call.full_reference_prefix y h n fits]
  by_cases empty : size % 16 = 0
  · simp [empty]
  · simp [empty, List.range_succ, List.foldl_append] <;> rfl

end AES128GHASH.ARM64
