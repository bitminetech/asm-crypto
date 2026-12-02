import Proofs.AES128CTR.ARM64SboxLoop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.AES128CTR.ARM64

open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside writeWords_word)

def sboxSlot (sp : BitVec 64) (slot : Fin 4) : BitVec 64 := sp + BitVec.ofNat 64 (64 * slot.val)

def readPlanes (mem : Arm64.Memory) (base : BitVec 64) : Planes 64 :=
  fun i => mem.read64 (base + BitVec.ofNat 64 (8 * i.val))

def readSboxSlot (mem : Arm64.Memory) (sp : BitVec 64) (slot : Fin 4) : Planes 64 :=
  readPlanes mem (sboxSlot sp slot)

def writeSboxSlot (mem : Arm64.Memory) (sp : BitVec 64) (slot : Fin 4) (planes : Planes 64) : Arm64.Memory :=
  writeWords mem (sboxSlot sp slot) (fun i => planes (Fin.ofNat 8 i)) 8

theorem read_sbox_slot_written (mem : Arm64.Memory) (sp : BitVec 64) (slot : Fin 4) (planes : Planes 64) :
    readSboxSlot (writeSboxSlot mem sp slot planes) sp slot = planes := by
  funext i
  unfold readSboxSlot readPlanes writeSboxSlot
  rw [writeWords_word _ _ _ _ _ i.isLt (by decide)]
  exact congrArg planes (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private theorem cancel_base (base a b : BitVec 64) : (base + a) - (base + b) = a - b := by
  rw [← BitVec.sub_sub, BitVec.add_comm base a, BitVec.add_sub_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem slots_separated : ∀ (written other : Fin 4) (i k : Fin 8), written ≠ other →
    64 ≤ ((BitVec.ofNat 64 (64 * other.val) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k.val) -
      BitVec.ofNat 64 (64 * written.val)).toNat := by
  decide +kernel

theorem read_sbox_slot_other (mem : Arm64.Memory) (sp : BitVec 64) (written other : Fin 4)
    (apart : written ≠ other) (planes : Planes 64) :
    readSboxSlot (writeSboxSlot mem sp written planes) sp other = readSboxSlot mem sp other := by
  funext i
  apply read64_eq_of_cells
  intro k
  apply writeWords_outside
  change 64 ≤ ((sp + BitVec.ofNat 64 (64 * other.val) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k.val) -
    (sp + BitVec.ofNat 64 (64 * written.val))).toNat
  rw [BitVec.add_assoc sp, BitVec.add_assoc sp, cancel_base]
  simpa [BitVec.add_assoc] using slots_separated written other i k apart

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem saved_register_outside_slot (sp : BitVec 64) (word : Fin 4) (byte : Fin 8) (slot : Fin 4) :
    64 ≤ (((sp + 256#64) + BitVec.ofNat 64 (8 * word.val) + BitVec.ofNat 64 byte.val) - sboxSlot sp slot).toNat := by
  unfold sboxSlot
  rw [BitVec.add_assoc sp, BitVec.add_assoc sp, cancel_base]
  have bounds : ∀ (i j : Fin 4) (k : Fin 8),
      64 ≤ ((256#64 + (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k.val)) -
        BitVec.ofNat 64 (64 * j.val)).toNat := by
    decide +kernel
  simpa only [BitVec.add_assoc] using bounds word slot byte

def multiplySlot (site : Fin 4) : Fin 4 := (#v[0, 2, 3, 1]).get site

theorem multiply_slot_address (sp : BitVec 64) (site : Fin 4) (i : Fin 8) :
    (sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) + (BitVec.ofNat 64 i.val <<< (3 : Nat)) =
      sboxSlot sp (multiplySlot site) + BitVec.ofNat 64 (8 * i.val) := by
  unfold sboxSlot
  have displacements (s : Fin 4) : multiplyDisplacements.get s = 64 * (multiplySlot s).val := by
    revert s
    decide +kernel
  have scale (j : Fin 8) : (BitVec.ofNat 64 j.val <<< (3 : Nat)) = BitVec.ofNat 64 (8 * j.val) := by
    revert j
    decide +kernel
  rw [displacements, scale]

end Crypto.AES128CTR.ARM64
