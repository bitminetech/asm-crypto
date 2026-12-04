import Proofs.X25519.ARM64Outcome
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs savedRegister restored_register)

def epilogue (s : Arm64.State) : Arm64.State := runDecoded (callerLeave 512) s

theorem epilogue_bytes :
    (instructions.drop 173).mapM Crypto.Keccak256.ARM64.decodeChunk = some (callerLeave 512) := by
  decide +kernel

structure EpilogueEffect (s : Arm64.State) : Prop where
  stack : (epilogue s).sp = s.sp + 608
  memory : (epilogue s).mem = s.mem
  returnPC : (epilogue s).pc = s.mem.read64 (s.sp + 520)
  live : (epilogue s).status = s.status
  result : (epilogue s).readReg64 .x0 = s.readReg64 .x0
  restored : ∀ i : Fin 12, (epilogue s).readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 512 + BitVec.ofNat 64 (8 * i.val))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem epilogue_effect (s : Arm64.State)
    (aligned : ((s.sp + 512#64) &&& 15#64 == 0#64) = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + 512 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    EpilogueEffect s := by
  have execute : epilogue s = restoreState (releaseLocals s 512) 96 := leave_caller s 512 aligned canRead
  constructor
  case restored =>
    intro i
    rw [execute, restored_register (releaseLocals s 512) 96 i]
    simp only [releaseLocals, Arm64.State.advancePC, Arm64.State.writeReg64]
    rfl
  all_goals rw [execute]
  all_goals simp (config := {decide := true}) [restoreState, restoreRegs, releaseLocals, Arm64.State.setPC,
    Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, BitVec.add_assoc]

end Crypto.X25519.Ladder.ARM64
