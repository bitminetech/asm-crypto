import Proofs.X25519.ARM64Calls

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine)
open Crypto.X25519.Mul.Standard.ARM64 (mov)

def rememberBit : Arm64.Instr := mov .x22 .x23

def advance : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x21 .x21 1 false, .bCond .GE (-352#64)]

def finalMask : Arm64.Instr := .addSubShift .W64 .SUB .x19 .xzr .x22 .LSL 0

set_option maxRecDepth 8192 in
theorem loop_control_bytes :
    decodeAt image 188 = some rememberBit ∧
    checkStraightLine image 476 advance = true ∧
    decodeAt image 484 = some finalMask := by decide +kernel

theorem rememberBit_effect (s : Arm64.State) :
    execute rememberBit s = (s.writeReg64 .x22 (s.readReg64 .x23)).advancePC := by
  simp [execute, rememberBit, mov, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg]

theorem finalMask_effect (s : Arm64.State) (last : Bool)
    (current : s.readReg64 .x22 = BitVec.ofNat 64 last.toNat) :
    execute finalMask s = (s.writeReg64 .x19 (if last then BitVec.allOnes 64 else 0#64)).advancePC := by
  have exactStep : execute finalMask s = (s.writeReg64 .x19 (0#64 - s.readReg64 .x22)).advancePC := by
    simp [execute, finalMask, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_sub]
  rw [exactStep, current]
  cases last <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem counter_condition (index : Fin 255) :
    Arm64.ConditionHolds .GE
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 index.val) (~~~1#64) true).2 =
      decide (0 < index.val) := by
  have bounded : ∀ n : Fin 255, Arm64.ConditionHolds .GE
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 n.val) (~~~1#64) true).2 =
      decide (0 < n.val) := by decide +kernel
  exact bounded index

set_option maxRecDepth 8192 in
theorem round_latch (s : Arm64.State) (index : Fin 255)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index.val) :
    let out := runDecoded advance s
    out.pc = (if 0 < index.val then s.pc - 348#64 else s.pc + 8#64) ∧
      out.readReg64 .x21 = s.readReg64 .x21 - 1#64 ∧
      out.mem = s.mem ∧ out.status = s.status := by
  let step := execute (.addSubImm .W64 .SUBS .x21 .x21 1 false) s
  have update : step =
      ((s.writeReg64 .x21 (s.readReg64 .x21 - 1#64)).setPState
        (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC := by
    unfold step execute
    change ((s.writeReg64 .x21 (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).1).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  have condition : Arm64.ConditionHolds .GE step.pstate = decide (0 < index.val) := by
    rw [update]
    change Arm64.ConditionHolds .GE
      (Arm64.AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2 = _
    rw [counter]
    exact counter_condition index
  dsimp only
  have sequence : runDecoded advance s = execute (.bCond .GE (-352#64)) step := rfl
  rw [sequence]
  have next : execute (.bCond .GE (-352#64)) step =
      if 0 < index.val then step.setPC (step.pc - 352#64) else step.advancePC := by
    unfold execute
    change (if Arm64.ConditionHolds .GE step.pstate then step.setPC (step.pc + (-352#64)) else step.advancePC) = _
    rw [condition, BitVec.sub_eq_add_neg]
    by_cases h : 0 < index.val <;> simp [h]
  rw [next]
  have pc : step.pc = s.pc + 4 := by rw [update, pc_advance]; rfl
  have x20 : step.readReg64 .x21 = s.readReg64 .x21 - 1#64 := by rw [update]; rfl
  have mem : step.mem = s.mem := by rw [update]; rfl
  have live : step.status = s.status := by rw [update]; rfl
  by_cases h : 0 < index.val
  · rw [if_pos h, if_pos h]
    refine ⟨?_, x20, mem, live⟩
    change step.pc - 352#64 = s.pc - 348#64
    rw [pc, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [if_neg h, if_neg h]
    refine ⟨?_, x20, mem, live⟩
    rw [pc_advance, pc, BitVec.add_assoc]
    rfl

end Crypto.X25519.Ladder.ARM64
