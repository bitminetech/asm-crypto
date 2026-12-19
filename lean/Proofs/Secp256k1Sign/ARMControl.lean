import Proofs.Secp256k1Sign.ARMExitTrace

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

def seedControl : List Instr :=
  [.moveWide .W64 .MOVZ .x23 0 0,.moveWide .W64 .MOVZ .x24 17 0,
   .moveWide .W32 .MOVZ .x10 1 0,.moveWide .W64 .MOVZ .x9 97 0]

def countControl : List Instr :=
  [.addSubImm .W64 .SUBS .x24 .x24 1 false,.bCond .EQ 0x230#64]

def retryControl : List Instr :=
  [.moveWide .W32 .MOVZ .x10 0 0,.moveWide .W64 .MOVZ .x9 33 0,.b (-0x2a8#64)]

theorem control_bytes (os) : span os 143 4 = seedControl ∧ span os 177 2 = countControl ∧
    span os 315 3 = retryControl := by cases os <;> decide +kernel

structure ControlFrame (s t : State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → i ≠ 23#5 → i ≠ 24#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure Header (s t : State) (seed : Bool) : Prop where
  frame : ControlFrame s t
  count : t.readReg64 .x24 = if seed then 17 else s.readReg64 .x24
  winner : t.readReg64 .x23 = if seed then 0 else s.readReg64 .x23
  sep : t.readReg64 .x10 = if seed then 1 else 0
  size : t.readReg64 .x9 = if seed then 97 else 33
  pc : t.pc = s.pc + if seed then 16#64 else -0x2a0#64

theorem header_effect (s : State) (seed : Bool) :
    Header s (runDecoded (if seed then seedControl else retryControl) s) seed := by
  cases seed <;> refine ⟨⟨rfl,rfl,rfl,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try
    intro i lo hi w c
    have a : i ≠ 9#5 := by bv_omega
    have b : i ≠ 10#5 := by bv_omega
  all_goals simp (config := {decide := true}) [seedControl,retryControl,runDecoded,execInstWithSvc,execMoveWide,
    State.advancePC,State.setPC,State.readReg64,State.writeReg,State.writeReg64,RegFile.read,RegFile.write,
    BitVec.add_assoc, *]

structure Counted (s t : State) (n : Nat) : Prop where
  frame : ControlFrame s t
  count : t.readReg64 .x24 = BitVec.ofNat 64 n
  winner : t.readReg64 .x23 = s.readReg64 .x23
  pc : t.pc = s.pc + if n = 0 then 0x234#64 else 8#64

private theorem counter_dec (n : Fin 17) :
    let x := AddWithCarry64 (BitVec.ofNat 64 (n.val + 1)) 18446744073709551614#64 true
    x.1 = BitVec.ofNat 64 n.val ∧ x.2.z = decide (n.val = 0) := by
  revert n; decide +kernel

theorem count_effect (s : State) (n : Fin 17) (count : s.readReg64 .x24 = BitVec.ofNat 64 (n.val+1)) :
    Counted s (runDecoded countControl s) n.val := by
  change s.regs.regs 24#5 = BitVec.ofNat 64 (n.val + 1) at count
  obtain ⟨value,flag⟩ := counter_dec n
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals try intro i lo hi w c
  all_goals simp (config := {decide := true}) [countControl,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.advancePC,State.setPC,State.setPState,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    RegFile.read,RegFile.write,ConditionHolds,BitVec.add_assoc,count,value,flag]
  all_goals by_cases h : n = 0 <;> simp (config := {decide := true}) [*]

theorem header_public (seed : Bool) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (if seed then seedControl else retryControl) s =
      decodedEvents (if seed then seedControl else retryControl) t := by
  cases seed <;> simp (config := {decide := true}) [seedControl,retryControl,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execMoveWide,State.advancePC,State.writeReg64,
    State.writeReg,State.setPC,pc,sp]

theorem count_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (count : s.readReg64 .x24 = t.readReg64 .x24) :
    decodedEvents countControl s = decodedEvents countControl t := by
  change s.regs.regs 24#5 = t.regs.regs 24#5 at count
  simp (config := {decide := true}) [countControl,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,State.advancePC,State.setPC,State.setPState,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,RegFile.read,RegFile.write,
    ConditionHolds,count,pc,sp]
  all_goals split <;> exact ⟨rfl,rfl⟩

end Crypto.Secp256k1.Sign.ARM64
