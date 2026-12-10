import Proofs.BlsG1Mul.ARMStandardCode
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter enter_caller run_append checkStraightLine routineImage)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.BlsG1MulStandardImage

def capture := callerEnter 432 ++ [mov .x19 .x2, mov .x20 .x0, mov .x22 .x1]
def captured (s : State) := runDecoded capture s

theorem capture_code : checkStraightLine (routineImage arm64Instructions) 0 capture = true := by
  decide +kernel

structure Capture (s t : State) : Prop where
  stack : t.sp = s.sp-528#64
  result : t.readReg64 .x19 = s.readReg64 .x2
  point : t.readReg64 .x20 = s.readReg64 .x0
  scalar : t.readReg64 .x22 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc+44#64
  live : t.status = s.status

theorem capture_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8 * i.1)) 8 = true) :
    Capture s (captured s) := by
  unfold captured capture
  rw [run_append,enter_caller _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [Crypto.Poly1305.ARM64.reserveLocals,enteredState,runDecoded,mov,
      Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setMem,State.setPC,
      State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc,BitVec.sub_sub]

#print axioms capture_code
#print axioms capture_effect
end Crypto.BlsG1Mul.ARM64.Standard
