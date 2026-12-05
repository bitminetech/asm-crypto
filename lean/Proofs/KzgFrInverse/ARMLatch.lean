import Proofs.KzgFrInverse.ARMControl

namespace Crypto.Kzg.FrInverse.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem counter_condition (index : Fin 256) :
    Arm64.ConditionHolds .GE
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 index.val) (~~~1#64) true).2 =
      decide (0 < index.val) := by
  have bounded : ∀ n : Fin 256, Arm64.ConditionHolds .GE
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 n.val) (~~~1#64) true).2 =
      decide (0 < n.val) := by decide +kernel
  exact bounded index

theorem counter_latch (s : Arm64.State) (index : Fin 256) (back : BitVec 64)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index.val) :
    let out := runDecoded [decrement, .bCond .GE (-back)] s
    out.pc = (if 0 < index.val then s.pc + 4 - back else s.pc + 8#64) ∧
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
  have sequence : runDecoded [decrement, .bCond .GE (-back)] s = execute (.bCond .GE (-back)) step := rfl
  rw [sequence]
  have next : execute (.bCond .GE (-back)) step =
      if 0 < index.val then step.setPC (step.pc - back) else step.advancePC := by
    unfold execute
    change (if Arm64.ConditionHolds .GE step.pstate then step.setPC (step.pc + (-back)) else step.advancePC) = _
    rw [condition, BitVec.sub_eq_add_neg]
    by_cases h : 0 < index.val <;> simp [h]
  rw [next]
  have pc : step.pc = s.pc + 4 := by rw [update, pc_advance]; rfl
  have x21 : step.readReg64 .x21 = s.readReg64 .x21 - 1#64 := by rw [update]; rfl
  have mem : step.mem = s.mem := by rw [update]; rfl
  have live : step.status = s.status := by rw [update]; rfl
  by_cases h : 0 < index.val
  · rw [if_pos h, if_pos h]
    refine ⟨?_, x21, mem, live⟩
    change step.pc - back = s.pc + 4 - back
    rw [pc]
  · rw [if_neg h, if_neg h]
    refine ⟨?_, x21, mem, live⟩
    rw [pc_advance, pc, BitVec.add_assoc]
    rfl

theorem scan_latch (s : Arm64.State) (index : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index.val) :
    let out := runDecoded scanLatch s
    out.pc = (if 0 < index.val then s.pc + 4 - 20#64 else s.pc + 8#64) ∧
      out.readReg64 .x21 = s.readReg64 .x21 - 1#64 ∧
      out.mem = s.mem ∧ out.status = s.status :=
  counter_latch s index 20 counter

theorem round_latch (s : Arm64.State) (index : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index.val) :
    let out := runDecoded roundLatch s
    out.pc = (if 0 < index.val then s.pc + 4 - 52#64 else s.pc + 8#64) ∧
      out.readReg64 .x21 = s.readReg64 .x21 - 1#64 ∧
      out.mem = s.mem ∧ out.status = s.status :=
  counter_latch s index 52 counter

end Crypto.Kzg.FrInverse.ARM64
