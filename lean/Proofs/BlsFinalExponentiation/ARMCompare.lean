import Proofs.BlsFinalExponentiation.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ChaCha20.ARM64 (execute)
open Arm64 (State)

def probe : List Arm64.Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x1 0),
   .addSubImm .W64 .SUBS .xzr .x9 2888 false]

def branch : Arm64.Instr := .bCond .CS 12

def probed (s : State) := runDecoded probe s

def checkEvents (pc sp ptr : Word) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,ptr,8⟩]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩]

def afterCheck (s : State) := execute branch (probed s)

structure Compared (s t : State) : Prop where
  pc : t.pc = s.pc + 8#64
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  live : t.status = s.status
  arg0 : t.readReg64 .x0 = s.readReg64 .x0
  arg1 : t.readReg64 .x1 = s.readReg64 .x1
  arg2 : t.readReg64 .x2 = s.readReg64 .x2
  carry : t.pstate.c = decide (2888#64 ≤ s.mem.read64 (s.readReg64 .x1))

theorem compare_effect (s : State) (r : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    Compared s (probed s) ∧
    decodedEvents probe s = checkEvents s.pc s.sp (s.readReg64 .x1) := by
  have cf := carry64_sub_ge (s.mem.read64 (s.readReg64 .x1)) 2888#64
  change (Arm64.AddWithCarry64 (s.mem.read64 (s.readReg64 .x1)) (~~~(2888#64)) true).2.c =
    decide (2888#64 ≤ s.mem.read64 (s.readReg64 .x1)) at cf
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at r cf
  constructor
  · constructor <;>
      simp (config := {decide := true}) [probed,probe,runDecoded,Arm64.execInstWithSvc,
        Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execLdr,Arm64.evalAddrMode,
        Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
        State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPState,
        Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,Arm64.Memory.readSized,
        BitVec.add_assoc,r,cf]
  · simp (config := {decide := true}) [probe,checkEvents,decodedEvents,instructionObservation,dataAccesses,
      Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execLdr,Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
      State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPState,
      Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,Arm64.Memory.readSized,
      BitVec.add_assoc,r]

def distance (n : Nat) : Word := if needed ≤ n then 20#64 else 12#64

structure Decided (s t : State) (n : Nat) : Prop where
  pc : t.pc = s.pc + distance n
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  live : t.status = s.status
  arg0 : t.readReg64 .x0 = s.readReg64 .x0
  arg1 : t.readReg64 .x1 = s.readReg64 .x1
  arg2 : t.readReg64 .x2 = s.readReg64 .x2

theorem branch_effect (s : State) (n : Nat) (h : Compared s (probed s))
    (capacityOK : 2888#64 ≤ s.mem.read64 (s.readReg64 .x1) ↔ needed ≤ n) :
    Decided s (afterCheck s) n ∧
    instructionObservation branch (probed s) =
      ⟨s.pc + 8#64,s.pc + distance n,s.sp,s.sp,[]⟩ := by
  have carry : Arm64.ConditionHolds .CS (probed s).pstate = decide (needed ≤ n) := by
    change (probed s).pstate.c = _
    rw [h.carry]
    simp only [capacityOK]
  have decision : afterCheck s = if needed ≤ n then
      (probed s).setPC ((probed s).pc + 12#64) else (probed s).advancePC := by
    simp only [afterCheck,execute,branch,Arm64.execInstWithSvc,carry,decide_eq_true_eq]
    rfl
  have d : Decided s (afterCheck s) n := by
    rw [decision]
    by_cases enough : needed ≤ n <;> simp only [enough,if_true,if_false] <;>
      refine ⟨?_,h.mem,h.sp,h.live,h.arg0,h.arg1,h.arg2⟩ <;>
      simp [State.setPC,State.advancePC,h.pc,distance,enough,BitVec.add_assoc]
  refine ⟨d,?_⟩
  change InstructionObservation.mk (probed s).pc (afterCheck s).pc (probed s).sp (afterCheck s).sp [] = _
  rw [h.pc,h.sp,d.pc,d.sp]

end Crypto.BlsFinalExponentiation.ARM64
