import Proofs.BlsPsi.ARMFragments
import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMScanLinked

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem saveCode enter_code decodedEvents)
open Crypto.BlsPsi2.ARM64 (PlatformFrame keepX18)

def captured (s : State) : State := runDecoded capture s

structure Captured (s t : State) : Prop where
  sp : t.sp = s.sp-384#64
  source : t.readReg64 .x12 = s.readReg64 .x0+192#64
  zero : t.readReg64 .x9 = 0
  input : t.readReg64 .x20 = s.readReg64 .x0
  output : t.readReg64 .x19 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc+48#64
  active : t.status = s.status
  platform : PlatformFrame s t

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem capture_effect (s : State) (aligned : s.spAligned = true)
    (savedAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (savePermits : ∀ i : Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Captured s (captured s) := by
  have save := enter_code s 96#64 aligned savedAligned savePermits
  have platform : PlatformFrame s (captured s) :=
    Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 capture s (by decide +kernel)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,platform⟩
  all_goals
    rw [captured,capture,run_append,save]
    simp (config := {decide := true}) [enteredState,runDecoded,addImm,clear,move,
      execInstWithSvc,execAddSubImm,execLogicalShift,execMoveWide,evalAddSub,evalLogical,
      shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setMem,
      State.setPC,State.advancePC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x9,Reg.x12,Reg.x19,Reg.x20,Reg.x29,
      BitVec.add_assoc,BitVec.sub_eq_add_neg]
  · change (AddWithCarry64 (s.sp + -96#64) (~~~288#64) true).1 = _
    rw [addWithCarry64_sub]
    bv_omega
  · exact addWithCarry64_add _ _

structure Masked (s out : State) : Prop where
  mask : out.readReg64 .x22 = Crypto.BlsPsi2.finiteMask (s.readReg64 .x9 != 0)
  pc : out.pc = s.pc+8#64
  stack : out.sp = s.sp
  memory : out.mem = s.mem
  active : out.status = s.status
  keeps : ∀ r, r ≠ .x22 → out.readReg64 r = s.readReg64 r

set_option maxRecDepth 16000 in
theorem mask_effect (s : State) : Masked s (runDecoded finiteMask s) := by
  let w := s.readReg64 .x9
  have word : s.regs.regs 9#5 = w := rfl
  have maskValue : (runDecoded finiteMask s).readReg64 .x22 = Crypto.BlsPsi2.finiteMask (w != 0) := by
    by_cases h : w = 0
    · simp [finiteMask,runDecoded,execute,execInstWithSvc,execAddSubImm,evalAddSub,execCondSelect,
        ConditionHolds,State.readReg,State.readReg64,State.writeReg64,State.writeReg,
        State.setPState,State.advancePC,RegFile.read,RegFile.write,Reg.x9,Reg.x22,word,h,finiteMask,Crypto.BlsPsi2.finiteMask,
        AddWithCarry64]
    · simp [finiteMask,runDecoded,execute,execInstWithSvc,execAddSubImm,evalAddSub,execCondSelect,
        ConditionHolds,State.readReg,State.readReg64,State.writeReg64,State.writeReg,
        State.setPState,State.advancePC,RegFile.read,RegFile.write,Reg.x9,Reg.x22,word,h,finiteMask,Crypto.BlsPsi2.finiteMask,
        AddWithCarry64]
      have low (x : BitVec 64) :
          BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 x)) = x := by
        bv_decide
      rw [low]
  refine ⟨maskValue,?_,?_,?_,?_,?_⟩
  · simp [finiteMask,runDecoded,execute,execInstWithSvc,execAddSubImm,evalAddSub,execCondSelect,
     State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.setPState,State.advancePC,
     RegFile.read,RegFile.write,BitVec.add_assoc]
  · rfl
  · rfl
  · rfl
  · intro r apart
    cases r <;> simp_all [finiteMask,runDecoded,execute,execInstWithSvc,execAddSubImm,evalAddSub,
      execCondSelect,State.readReg,State.readReg64,State.writeReg64,State.writeReg,
      State.setPState,State.advancePC,RegFile.read,RegFile.write,Reg.x22]

def maskEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩]

theorem mask_events (s : State) : decodedEvents finiteMask s = maskEvents s.pc s.sp := by
  simp [finiteMask,maskEvents,decodedEvents,instructionObservation,dataAccesses,execute,execInstWithSvc,
    execAddSubImm,evalAddSub,execCondSelect,State.readReg,State.readReg64,State.writeReg64,
    State.writeReg,State.setPState,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

end Crypto.BlsPsi.ARM64
