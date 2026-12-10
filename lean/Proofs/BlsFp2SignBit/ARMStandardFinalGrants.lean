import Proofs.BlsFp2SignBit.ARMStandardPreparation
import Proofs.BlsFp2SignBit.ARMStandardFinish
import Proofs.BlsFp2SignBit.ARMStandardScratch

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister)

variable {base : Word} {c : Invocation base} {u : State} {seen : List InstructionObservation}

theorem locals_read (path : LinkedExecution (imageAt base) c.cpu seen u) (off bytes : Nat)
    (fits : off + bytes ≤ 112) : u.mem.canRead (c.cpu.sp - 112#64 + BitVec.ofNat 64 off) bytes = true := by
  apply keeps_readable path
  have position : c.cpu.sp - 112#64 = (stackRegion c.cpu).base + 320#64 := by
    simp [stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [position, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ c.stackValid c.readStack _ _ (by
    change 320 + off + bytes ≤ 432
    omega)

theorem final_grants (path : LinkedExecution (imageAt base) c.cpu seen u)
    (stack : u.sp = c.cpu.sp - 112#64) (source : u.readReg64 .x20 = c.cpu.readReg64 .x0)
    (target : u.readReg64 .x19 = c.cpu.readReg64 .x1) : SelectGrants u := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have byte (off : Nat) (fits : off + 8 ≤ 96) :
        u.mem.canRead ((inputRegion c.cpu).base + BitVec.ofNat 64 off) 8 = true :=
      keeps_readable path _ _ (caller_region_read _ _ c.inputValid c.readInput _ _ fits)
    rw [source]
    constructor
    · simpa [inputRegion, BitVec.add_assoc] using byte 48 (by decide)
    · simpa [inputRegion, BitVec.add_assoc] using byte 56 (by decide)
    · simpa [inputRegion, BitVec.add_assoc] using byte 64 (by decide)
    · simpa [inputRegion, BitVec.add_assoc] using byte 72 (by decide)
    · simpa [inputRegion, BitVec.add_assoc] using byte 80 (by decide)
    · simpa [inputRegion, BitVec.add_assoc] using byte 88 (by decide)
  · unfold State.spAligned
    rw [stack, c.frame_aligned]
    rfl
  · rw [stack]
    exact locals_read path 96 8 (by decide)
  · rw [stack]
    exact locals_read path 104 8 (by decide)
  · rw [target, keeps_writable path]
    have out := caller_region_write _ _ c.outputValid c.writeOutput 0 8 (by change 0 + 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using out

theorem return_ready (path : LinkedExecution (imageAt base) c.cpu seen u) (grants : SelectGrants u)
    (stack : u.sp = c.cpu.sp - 112#64) (target : u.readReg64 .x19 = c.cpu.readReg64 .x1)
    (original : ∀ i : Fin 12, u.mem.read64 (u.sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val)) :
    Crypto.BlsFpCanonical.ARM64.FrameRestored c.cpu (selected u) (finished u) := by
  have selectedFacts := select_effect u grants
  apply finish_frame c.cpu u grants stack
  · intro i
    rw [selectedFacts.stack, selectedFacts.memory, stack]
    exact canRead_write64 _ _ _ _ _ (locals_read path _ _ (by have := i.isLt; omega))
  · intro i
    rw [selectedFacts.stack, ← original i]
    apply read64_eq_of_cells
    intro byte
    let p := u.sp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 byte.val
    have within : (savedFrame c.cpu).Contains p := by
      unfold p
      rw [stack, ← saved_frame_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (frame_extent c) _ (by
        change 8 * i.val + byte.val < 96
        have := i.isLt
        have := byte.isLt
        omega)
    have inStack : (stackRegion c.cpu).Contains p :=
      slice_subset c.stackValid (by decide) (by change 320 + 96 ≤ 432; decide) p within
    have apart : ¬(outputRegion c.cpu).Contains p := fun out => c.stackOutput p ⟨inStack, out⟩
    rw [selectedFacts.memory, target]
    exact write64_cells_outside _ _ _ _ (caller_outside_delta _ c.outputValid p apart)

theorem return_status (path : LinkedExecution (imageAt base) c.cpu seen u) (grants : SelectGrants u)
    (stack : u.sp = c.cpu.sp - 112#64) : (finished u).readReg64 .x0 = 0 := by
  have selectedFacts := select_effect u grants
  apply finish_status u
  · unfold State.spAligned
    rw [selectedFacts.stack]
    exact grants.aligned
  · intro i
    rw [selectedFacts.stack, selectedFacts.memory, stack]
    exact canRead_write64 _ _ _ _ _ (locals_read path _ _ (by have := i.isLt; omega))

end Crypto.BlsFp2SignBit.ARM64.StandardCall
