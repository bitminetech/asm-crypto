import Proofs.Secp256k1ModPow.ARMRounds

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState restored_register return_code savedRegister writeWords_canRead)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs ReadBlock WriteBlock)
open Crypto.Poly1305.ARM64 (run_append)

def outputCopy : List Arm64.Instr := copyWords .x19 .sp 0 32

def popLocal : List Arm64.Instr := [Crypto.X25519.Mul.ARM64.movz .x0 0, address .sp .sp 96]

theorem exit_shape : leave = (outputCopy ++ popLocal) ++ restoreCode 96 := rfl

theorem popLocal_effect (s : Arm64.State) :
    runDecoded popLocal s = (((s.writeReg64 .x0 0).advancePC).writeReg64 .sp (s.sp + 96#64)).advancePC := by
  change runDecoded [address .sp .sp 96] ((s.writeReg64 .x0 0).advancePC) = _
  simp [popLocal, address, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]

abbrev outputMemory (s : Arm64.State) : Arm64.Memory :=
  writeLimbs s.mem (s.readReg64 .x19) (readLimbs s.mem (s.sp + 32#64))

structure Left (s t : Arm64.State) : Prop where
  stack : t.sp = s.sp + 192#64
  status : t.status = s.status
  memory : t.mem = outputMemory s
  pc : t.pc = (outputMemory s).read64 (s.sp + 104#64)
  success : t.readReg64 .x0 = 0#64
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    (outputMemory s).read64 (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem leave_effect (s : Arm64.State) (r : ReadBlock s.mem (s.sp + 32#64))
    (w : WriteBlock s.mem (s.readReg64 .x19)) (aligned : (s.sp + 96#64) &&& 15#64 = 0#64)
    (savedReadable : ∀ i : Fin 12, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Left s (runDecoded leave s) := by
  let copied := runDecoded outputCopy s
  have copy := copy_effect s .x19 .sp 0 32 (by decide) (by simpa using r) (by simpa using w)
  have afterCopy : copied.mem = outputMemory s := by
    simpa [outputCopy, outputMemory] using copy.memory
  have copyStack : copied.sp = s.sp := copy.stack
  have copyStatus : copied.status = s.status := copy.status
  let returnBase := runDecoded popLocal copied
  have released := popLocal_effect copied
  have stack : returnBase.sp = s.sp + 96#64 := by
    change (runDecoded popLocal copied).sp = _
    rw [released]
    exact congrArg (fun p => p + 96#64) copyStack
  have status : returnBase.status = s.status := by
    change (runDecoded popLocal copied).status = _
    rw [released]
    exact copyStatus
  have memory : returnBase.mem = outputMemory s := by
    change (runDecoded popLocal copied).mem = _
    rw [released]
    exact afterCopy
  have alignment : returnBase.spAligned = true := by
    change (returnBase.sp &&& 15#64 == 0#64) = true
    rw [stack, aligned]
    rfl
  have permissions (i : Fin 12) : returnBase.mem.canRead (returnBase.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [memory, stack]
    exact writeWords_canRead _ _ _ _ _ _ (savedReadable i)
  rw [exit_shape, run_append, run_append]
  change Left s (runDecoded (restoreCode 96) returnBase)
  rw [return_code returnBase 96 alignment permissions]
  constructor
  · change returnBase.sp + 96#64 = _
    rw [stack, BitVec.add_assoc]
    rfl
  · exact status
  · exact memory
  · change returnBase.mem.read64 (returnBase.sp + 8#64) = _
    rw [memory, stack, BitVec.add_assoc]
    rfl
  · change returnBase.readReg64 .x0 = 0#64
    change (runDecoded popLocal copied).readReg64 .x0 = _
    rw [released]
    rfl
  · intro i
    rw [restored_register returnBase 96 i, memory, stack]

end Crypto.Secp256k1.ModPow.ARM64
