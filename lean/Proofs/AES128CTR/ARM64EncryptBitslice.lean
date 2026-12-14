import Proofs.AES128CTR.ARM64EncryptControl
import Proofs.AES128CTR.ARM64Bitslice
import Proofs.AES128CTR.ARM64MixFinal

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.Poly1305.ARM64 (run_append)

def encryptBitsliceEntry (s : Arm64.State) (direction : BitVec 16) (displacement : BitVec 64) : Arm64.State :=
  runDecoded (bitsliceCallSetup direction ++ [.bl displacement]) s

set_option maxRecDepth 4096 in
theorem encrypt_bitslice_entry (s : Arm64.State) (direction : BitVec 16) (displacement : BitVec 64) :
    let out := encryptBitsliceEntry s direction displacement
    bitsliceBuffer out = blocksRegister s ∧ out.readReg64 .x1 = s.pc + 4#64 + encryptDirectionDisplacement direction ∧
      scheduleRegister out = scheduleRegister s ∧ blocksRegister out = blocksRegister s ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .lr = s.pc + 12#64 ∧
      out.pc = s.pc + 8#64 + displacement := by
  let prepared := runDecoded (bitsliceCallSetup direction) s
  obtain ⟨data, mode, schedule, blocks, mem, sp, status, pc⟩ := bitslice_prepare s direction
  unfold encryptBitsliceEntry
  rw [run_append, call_step]
  refine ⟨data, mode, schedule, blocks, mem, sp, status, ?_, ?_⟩
  · change prepared.pc + 4#64 = _
    rw [pc]
    simp [BitVec.add_assoc]
  · change prepared.pc + displacement = _
    rw [pc]

def encryptBitslice (s : Arm64.State) (direction : BitVec 16) (displacement : BitVec 64) : Arm64.State :=
  executeBitslice (encryptBitsliceEntry s direction displacement)

def encryptTranspose (s : Arm64.State) (direction : BitVec 16) : Words :=
  if direction = 0#16 then bitslice (planeFrom s (blocksRegister s)) else unbitslice (planeFrom s (blocksRegister s))

attribute [local irreducible] executeBitslice encryptBitsliceEntry

set_option maxRecDepth 4096 in
theorem encrypt_bitslice_effect (s : Arm64.State) (direction : BitVec 16) (displacement : BitVec 64)
    (reads : FixedBitsliceReads (encryptBitsliceEntry s direction displacement) (direction.zeroExtend 64))
    (writes : ∀ i : Fin 8, s.mem.canWrite (blocksRegister s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := encryptBitslice s direction displacement
    out.mem = writeWords s.mem (blocksRegister s) (fun i => encryptTranspose s direction (Fin.ofNat 8 i)) 8 ∧
      planeFrom out (blocksRegister s) = encryptTranspose s direction ∧ scheduleRegister out = scheduleRegister s ∧
      blocksRegister out = blocksRegister s ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12#64 := by
  let entry := encryptBitsliceEntry s direction displacement
  obtain ⟨data, mode, schedule, blocks, mem, sp, status, link, _⟩ := encrypt_bitslice_entry s direction displacement
  have allowed (i : Fin 8) : entry.mem.canWrite (bitsliceBuffer entry + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem, data]
    exact writes i
  obtain ⟨bytes, ret, stack, live⟩ := bitslice_effect entry reads.toBitsliceReads allowed
  let frame := bitslice_register_frame entry
  let out := encryptBitslice s direction displacement
  have result : out.mem = writeWords s.mem (blocksRegister s) (fun i => encryptTranspose s direction (Fin.ofNat 8 i)) 8 := by
    change (executeBitslice entry).mem = _
    rw [bytes, reads.value, mem, data, encryptTranspose]
    have zero : direction.zeroExtend 64 = 0#64 ↔ direction = 0#16 := by
      constructor
      · intro equal
        have lower := congrArg (BitVec.setWidth 16) equal
        simpa using lower
      · intro same
        simp [same]
    simp only [zero]
    rfl
  refine ⟨result, ?_, (frame.regs 19 (by decide)).trans schedule,
    (frame.regs 20 (by decide)).trans blocks, stack.trans sp, live.trans status, ret.trans link⟩
  funext i
  change out.mem.read64 (blocksRegister s + BitVec.ofNat 64 (8 * i.val)) = _
  rw [result, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  exact congrArg (encryptTranspose s direction) (Fin.ext (Nat.mod_eq_of_lt i.isLt))

end Crypto.AES128CTR.ARM64
