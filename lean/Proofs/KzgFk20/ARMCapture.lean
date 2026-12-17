import Proofs.KzgFk20.ARMExit
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.X25519Mul.ARM64Program
import Proofs.Poly1305.ARM64Blocks

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.Fk20.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm enter_caller run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents enteredState frameMem)
open Crypto.X25519.Mul.ARM64 (mov)

open Crypto.Poly1305.ARM64 (callerEnter callerLeave)
def capture := setupOps

theorem setup_split : setup = capture := setup_bytes

def pointers := setupOps.drop 7

theorem capture_bytes : capture = Crypto.HMACSHA256.ARM64.saveCode 96#64 ++ pointers := by decide +kernel

structure Initialized (s t : State) : Prop where
  stack : t.sp = s.sp - 96#64
  settings : t.readReg64 .x19 = s.readReg64 .x0
  coeff : t.readReg64 .x20 = s.readReg64 .x1
  work : t.readReg64 .x21 = s.readReg64 .x2
  result : t.readReg64 .x22 = s.readReg64 .x3
  proofs : t.readReg64 .x23 = s.readReg64 .x4
  first : t.readReg64 .x0 = s.readReg64 .x1
  second : t.readReg64 .x1 = s.readReg64 .x2
  third : t.readReg64 .x2 = s.readReg64 .x2 + 262144#64
  fourth : t.readReg64 .x3 = s.readReg64 .x3
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 64#64
  live : t.status = s.status

theorem initial_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Initialized s (runDecoded capture s) := by
  rw [capture_bytes, run_append, Crypto.HMACSHA256.ARM64.enter_code _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [enteredState,
      runDecoded, pointers, setupOps, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub,
      addWithCarry64_add]

end Crypto.Kzg.Fk20.ARM64
