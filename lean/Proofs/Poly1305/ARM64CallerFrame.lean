import Proofs.Poly1305.ARM64Blocks
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode enteredState restoreState)

def callerEnter (locals : BitVec 12) : List Arm64.Instr := saveCode 96#64 ++ [subImm .sp .sp locals]
def callerLeave (locals : BitVec 12) : List Arm64.Instr := addImm .sp .sp locals :: restoreCode 96#64

theorem caller_frames_decoded :
    (macInstructions.take 8).mapM Crypto.Keccak256.ARM64.decodeChunk = some (callerEnter 80) ∧
    (macInstructions.drop 44).mapM Crypto.Keccak256.ARM64.decodeChunk = some (callerLeave 80) ∧
    (encryptInstructions.take 8).mapM Crypto.Keccak256.ARM64.decodeChunk = some (callerEnter 160) ∧
    (encryptInstructions.drop 69).mapM Crypto.Keccak256.ARM64.decodeChunk = some (callerLeave 160) ∧
    (decryptInstructions.take 8).mapM Crypto.Keccak256.ARM64.decodeChunk = some (callerEnter 160) ∧
    (decryptInstructions.drop 76).mapM Crypto.Keccak256.ARM64.decodeChunk = some (callerLeave 160) := by
  decide +kernel

def reserveLocals (s : Arm64.State) (n : BitVec 12) : Arm64.State :=
  (s.writeReg64 .sp (s.sp - n.zeroExtend 64)).advancePC

theorem reserve_locals (s : Arm64.State) (n : BitVec 12) : execute (subImm .sp .sp n) s = reserveLocals s n := by
  simp [execute, subImm, reserveLocals, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    addWithCarry64_sub]

theorem enter_caller (s : Arm64.State) (locals : BitVec 12)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded (callerEnter locals) s = reserveLocals (enteredState s 96#64) locals := by
  rw [callerEnter, run_append, Crypto.HMACSHA256.ARM64.enter_code _ _ aligned frameAligned canWrite]
  exact reserve_locals _ _

def releaseLocals (s : Arm64.State) (n : BitVec 12) : Arm64.State :=
  (s.writeReg64 .sp (s.sp + n.zeroExtend 64)).advancePC

theorem release_locals (s : Arm64.State) (n : BitVec 12) : execute (addImm .sp .sp n) s = releaseLocals s n := by
  simp [execute, addImm, releaseLocals, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    addWithCarry64_add]

theorem leave_caller (s : Arm64.State) (locals : BitVec 12)
    (aligned : ((s.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded (callerLeave locals) s = restoreState (releaseLocals s locals) 96#64 := by
  change runDecoded (restoreCode 96#64) (execute (addImm .sp .sp locals) s) = _
  rw [release_locals]
  exact Crypto.HMACSHA256.ARM64.return_code _ _ aligned canRead

end Crypto.Poly1305.ARM64
