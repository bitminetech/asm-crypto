import Proofs.BlsSkToPk.ARMCode
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.X25519Mul.ARM64Program
import Proofs.Poly1305.ARM64Blocks

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.BlsSkToPk.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm enter_caller run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents enteredState frameMem)
open Crypto.X25519.Mul.ARM64 (mov)

open Crypto.Poly1305.ARM64 (callerEnter callerLeave)
theorem capture_bytes :
    capture = callerEnter 320 ++ [mov .x19 .x0, mov .x20 .x1, mov .x0 .x19, addImm .x1 .sp 0] := by
  decide +kernel

theorem restore_bytes : restore = callerLeave 320 := by decide +kernel

structure Captured (s t : State) : Prop where
  stack : t.sp = s.sp - 416#64
  source : t.readReg64 .x0 = s.readReg64 .x0
  scalar : t.readReg64 .x1 = t.sp
  output : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 48#64
  live : t.status = s.status

theorem capture_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Captured s (runDecoded capture s) := by
  rw [capture_bytes, run_append, enter_caller _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [Crypto.Poly1305.ARM64.reserveLocals, enteredState,
      runDecoded, mov, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub,
      addWithCarry64_add]

end Crypto.BlsSkToPk.ARM64
