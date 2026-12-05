import Proofs.BlsFp12Frobenius.ARMInvocation

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.Poly1305.ARM64 (run_append callerEnter enter_caller reserveLocals addImm)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def captured (s : Arm64.State) := runDecoded capture s

structure Pointers (base : Word) (initial curr : Arm64.State) (index : Nat) : Prop where
  result : curr.readReg64 .x19 = output initial
  operand : curr.readReg64 .x20 = input initial
  gamma : curr.readReg64 .x21 = (powers base).base
  counter : curr.readReg64 .x22 = BitVec.ofNat 64 index
  stack : curr.sp = scratch initial

structure Captured (base : Word) (initial curr : Arm64.State) : Prop where
  pointers : Pointers base initial curr 0
  memory : curr.mem = frameMem initial 96#64
  pc : curr.pc = base + 48#64
  live : curr.status = initial.status

theorem spill_base (s : Arm64.State) : (spill s).base = s.sp - 96#64 := by
  change s.sp - 576#64 + 480#64 = _
  bv_omega

theorem spill_valid {base : Word} (c : Invocation base) : (spill c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 480 + 96 ≤ 576; decide) (by decide)

theorem spill_inside {base : Word} (c : Invocation base) (p : Word) :
    (spill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change 480 + 96 ≤ 576; decide) (by decide) p

theorem frame_write {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← spill_base]
  exact caller_region_write _ _ (spill_valid c) (fun p held => c.writeStack p (spill_inside c p held))
    _ _ (by change _ ≤ 96; have := i.isLt; omega)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect {base : Word} (c : Invocation base) : Captured base c.cpu (captured c.cpu) := by
  rw [captured, capture, run_append, enter_caller _ _ c.stackAligned c.saveAligned (frame_write c)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [output, input, scratch, powers, reserveLocals, enteredState, runDecoded, move,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
      BitVec.sub_sub, BitVec.add_assoc, c.pc, arm64PowersDelta]

end Crypto.BlsFp12Frobenius.ARM64
