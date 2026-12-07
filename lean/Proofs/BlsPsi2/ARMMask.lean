import Proofs.BlsPsi2.ARMScanLinked

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)

def setMask : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x9 0 false, .condSelect .W64 .CSINV .x20 .xzr .xzr .EQ]

theorem mask_decoded : checkStraightLine (routineImage arm64Instructions) 116 setMask = true := by
  decide +kernel

structure Masked (s out : State) : Prop where
  mask : out.readReg64 .x20 = finiteMask (s.readReg64 .x9 != 0)
  pc : out.pc = s.pc+8#64
  stack : out.sp = s.sp
  memory : out.mem = s.mem
  active : out.status = s.status
  keeps : ∀ r, r ≠ .x20 → out.readReg64 r = s.readReg64 r

set_option maxRecDepth 16000 in
theorem mask_effect (s : State) : Masked s (runDecoded setMask s) := by
  let w := s.readReg64 .x9
  have word : s.regs.regs 9#5 = w := rfl
  have maskValue : (runDecoded setMask s).readReg64 .x20 = finiteMask (w != 0) := by
    by_cases h : w = 0
    · simp [setMask,runDecoded,execute,execInstWithSvc,execAddSubImm,evalAddSub,execCondSelect,
        ConditionHolds,State.readReg,State.readReg64,State.writeReg64,State.writeReg,
        State.setPState,State.advancePC,RegFile.read,RegFile.write,Reg.x9,Reg.x20,word,h,finiteMask,
        AddWithCarry64]
    · simp [setMask,runDecoded,execute,execInstWithSvc,execAddSubImm,evalAddSub,execCondSelect,
        ConditionHolds,State.readReg,State.readReg64,State.writeReg64,State.writeReg,
        State.setPState,State.advancePC,RegFile.read,RegFile.write,Reg.x9,Reg.x20,word,h,finiteMask,
        AddWithCarry64]
      have low (x : BitVec 64) :
          BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 x)) = x := by
        bv_decide
      rw [low]
  refine ⟨maskValue,?_,?_,?_,?_,?_⟩
  · simp [setMask,runDecoded,execute,execInstWithSvc,execAddSubImm,evalAddSub,execCondSelect,
     State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.setPState,State.advancePC,
     RegFile.read,RegFile.write,BitVec.add_assoc]
  · rfl
  · rfl
  · rfl
  · intro r apart
    cases r <;> simp_all [setMask,runDecoded,execute,execInstWithSvc,execAddSubImm,evalAddSub,
      execCondSelect,State.readReg,State.readReg64,State.writeReg64,State.writeReg,
      State.setPState,State.advancePC,RegFile.read,RegFile.write,Reg.x20]

def maskEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩]

theorem mask_events (s : State) : decodedEvents setMask s = maskEvents s.pc s.sp := by
  simp [setMask,maskEvents,decodedEvents,instructionObservation,dataAccesses,execute,execInstWithSvc,
    execAddSubImm,evalAddSub,execCondSelect,State.readReg,State.readReg64,State.writeReg64,
    State.writeReg,State.setPState,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

set_option maxRecDepth 18000 in
theorem mask_linked {base : Address} {s : State} (entry : s.pc = base+116#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (maskEvents s.pc s.sp) (runDecoded setMask s) := by
  have running : (runDecoded setMask s).status = .Running := (mask_effect s).active.trans live
  obtain ⟨events,path⟩ := fragment_replay mask_decoded entry loaded running
  rw [← mask_events,← path.decoded_events]
  exact @replay_linked Image (imageAt base) Image.wrapper s (runDecoded setMask s) setMask events path
    (checkStraightLine_permitted mask_decoded)

end Crypto.BlsPsi2.ARM64
