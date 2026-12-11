import Proofs.BlsFp12Conjugate.ARMCallee

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset)
open Crypto.BlsFp6Neg (laneRegion prefix_frame prefix_can_read read_written)
open Crypto.BlsFpNeg (negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64
  (frameMem restoreCode restoreState return_code restored_register savedRegister writeWords_word read64_eq_of_cells)

def afterNeg (s : Arm64.State) := Crypto.BlsFp6NegStandard.ARM64.execute (called s)
def complete (s : Arm64.State) := runDecoded (restoreCode 96#64) (afterNeg s)

structure Returned {base : Word} (c : Invocation base) : Prop where
  memory : (afterNeg c.cpu).mem = Crypto.BlsFp6NegStandard.ARM64.prefixMemory (called c.cpu) 6
  pc : (afterNeg c.cpu).pc = base + 200#64
  stack : (afterNeg c.cpu).sp = stackBase c.cpu
  live : (afterNeg c.cpu).status = .Running
  statusCode : (afterNeg c.cpu).readReg64 .x0 = 0#64

theorem return_from_callee {base : Word} {c : Invocation base} (ready : CalleeReady c) : Returned c := by
  obtain ⟨memory, ret, stack, status, statusCode⟩ := Crypto.BlsFp6NegStandard.ARM64.native _ ready.boundary
  exact ⟨memory, ret.trans ready.link, stack.trans ready.stack, status.trans ready.boundary.live, statusCode⟩

attribute [local irreducible] afterNeg prepared called complete Crypto.BlsFp6Neg.writePrefix Crypto.BlsFp6NegStandard.ARM64.laneAnswer

set_option maxRecDepth 10000 in
theorem Returned.keeps_outside {base : Word} {c : Invocation base}
    (ready : CalleeReady c) (done : Returned c) (p : Word)
    (outside : ¬(high (targetAddr c.cpu)).Contains p) :
    (afterNeg c.cpu).mem.cells p = (prepared c.cpu).mem.cells p := by
  have outsideCalled : ¬(Crypto.BlsFp6Neg.fullRegion (targetAddr (called c.cpu))).Contains p := by
    rw [ready.target]
    exact outside
  have frame := prefix_frame (called c.cpu).mem (targetAddr (called c.cpu))
    (Crypto.BlsFp6NegStandard.ARM64.laneAnswer (called c.cpu)) ready.boundary.destination 6 p outsideCalled
  have witness : (Crypto.BlsFp6NegStandard.ARM64.prefixMemory (called c.cpu) 6).cells p = (called c.cpu).mem.cells p := by
    simpa only [Crypto.BlsFp6NegStandard.ARM64.prefixMemory] using frame
  exact (congrArg (fun m : Arm64.Memory => m.cells p) done.memory).trans
    (witness.trans (congrArg (fun m : Arm64.Memory => m.cells p) ready.memory))

set_option maxRecDepth 10000 in
theorem saved_words {base : Word} {c : Invocation base}
    (p : Prepared c.cpu (prepared c.cpu)) (ready : CalleeReady c) (done : Returned c) (i : Fin 12) :
    (afterNeg c.cpu).mem.read64 ((afterNeg c.cpu).sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  rw [done.stack]
  have same : (afterNeg c.cpu).mem.read64 (stackBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem c.cpu 96#64).read64 (stackBase c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    let addr := stackBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have inside : (frameRegion c.cpu).Contains addr := by
      dsimp [addr]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ c.frameValid
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega
    have outsideHigh : ¬(high (targetAddr c.cpu)).Contains addr := fun overlap =>
      c.frameOutput addr ⟨inside, held_high c.targetValid overlap⟩
    have outsideLow : ¬(low (targetAddr c.cpu)).Contains addr := fun overlap =>
      c.frameOutput addr ⟨inside, held_low overlap⟩
    exact (done.keeps_outside ready addr outsideHigh).trans
      (by rw [p.memory, copied_outside _ _ _ _ (low_valid c.targetValid) _ outsideLow])
  rw [same, frameMem]
  exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

set_option maxRecDepth 10000 in
theorem readable_words {base : Word} {c : Invocation base}
    (p : Prepared c.cpu (prepared c.cpu)) (ready : CalleeReady c) (done : Returned c) (i : Fin 12) :
    (afterNeg c.cpu).mem.canRead ((afterNeg c.cpu).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [done.stack, done.memory]
  unfold Crypto.BlsFp6NegStandard.ARM64.prefixMemory
  apply prefix_can_read
  rw [ready.memory]
  exact p.keeps_read _ _ (c.reads_frame i)

structure SerialABI {base : Word} (c : Invocation base) : Prop where
  statusCode : (complete c.cpu).readReg64 .x0 = 0#64
  pc : (complete c.cpu).pc = c.cpu.readReg64 .lr
  stack : (complete c.cpu).sp = c.cpu.sp
  live : (complete c.cpu).status = .Running
  memory : (complete c.cpu).mem = (afterNeg c.cpu).mem
  saved : ∀ i : Fin 12, (complete c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)

private structure Restored (start ready out : Arm64.State) : Prop where
  pc : out.pc = start.readReg64 .lr
  stack : out.sp = start.sp
  live : out.status = .Running
  memory : out.mem = ready.mem
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = start.readReg64 (savedRegister i.val)

set_option maxRecDepth 10000 in
private theorem epilogue (start ready : Arm64.State) (stack : ready.sp = start.sp - 96#64)
    (aligned : ready.spAligned = true) (live : ready.status = .Running)
    (read : ∀ i : Fin 12, ready.mem.canRead (ready.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (words : ∀ i : Fin 12, ready.mem.read64 (ready.sp + BitVec.ofNat 64 (8 * i.val)) =
      start.readReg64 (savedRegister i.val)) :
    Restored start ready (runDecoded (restoreCode 96#64) ready) := by
  rw [return_code _ _ aligned read]
  refine ⟨words 1, ?_, live, rfl, fun i => (restored_register _ _ i).trans (words i)⟩
  change ready.sp + 96#64 = start.sp
  rw [stack, BitVec.sub_add_cancel]

set_option maxRecDepth 10000 in
theorem serial_abi {base : Word} {c : Invocation base} (p : Prepared c.cpu (prepared c.cpu))
    (ready : CalleeReady c) (done : Returned c) : SerialABI c := by
  have aligned : (afterNeg c.cpu).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [done.stack, c.frameAligned]
    decide
  have restored : Restored c.cpu (afterNeg c.cpu) (complete c.cpu) := by
    unfold complete
    exact epilogue _ _ done.stack aligned done.live (readable_words p ready done) (saved_words p ready done)
  have preserved := Crypto.AES128CTR.ARM64.decoded_register_frame
    (fun r => r == 0) (restoreCode 96#64) (afterNeg c.cpu) (by decide +kernel)
  have statusCode : (complete c.cpu).readReg64 .x0 = 0#64 := by
    unfold complete
    exact (preserved.regs 0#5 (by decide)).trans done.statusCode
  exact ⟨statusCode, restored.pc, restored.stack, restored.live, restored.memory, restored.saved⟩

end Crypto.BlsFp12Conjugate.ARM64
