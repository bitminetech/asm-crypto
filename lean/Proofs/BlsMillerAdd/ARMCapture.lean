import Proofs.BlsMillerAdd.ARMSites
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

namespace Crypto.BlsMillerAdd.ARM64

open Crypto.BlsMiller (Layout)

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm callerEnter enter_caller reserveLocals run_append checkStraightLine)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)

def locations (s : Arm64.State) : Layout :=
  ⟨true, s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.readReg64 .x3,
    s.sp - 768#64, ⟨s.sp - 2816#64, 2048⟩⟩

def capture : List Arm64.Instr := callerEnter 672 ++
  [move .x20 .x0, move .x21 .x1, move .x22 .x2, move .x19 .x3, addImm .x23 .sp 0]

theorem capture_code : checkStraightLine program 0 capture = true := by decide +kernel

structure Pointers (l : Layout) (s : Arm64.State) : Prop where
  point : s.readReg64 .x20 = l.t
  affine : s.readReg64 .x21 = l.q
  scalar : s.readReg64 .x22 = l.p
  line : s.readReg64 .x19 = l.line
  work : s.readReg64 .x23 = l.work
  sp : s.sp = l.work

structure Captured (s t : Arm64.State) : Prop where
  pointers : Pointers (locations s) t
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 52#64
  live : t.status = s.status

theorem capture_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true) :
    Captured s (runDecoded capture s) := by
  rw [capture, run_append, enter_caller _ _ aligned frameAligned writable]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [locations, reserveLocals, enteredState, runDecoded, move, addImm,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc, BitVec.sub_sub]

#print axioms capture_code
#print axioms capture_effect

end Crypto.BlsMillerAdd.ARM64
