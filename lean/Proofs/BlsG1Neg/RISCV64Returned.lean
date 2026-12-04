import Proofs.BlsG1Neg.RISCV64CallReady

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU InRegion)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside)
open Crypto.BlsFpNeg (Words negateWords)
open Crypto.BlsFpNeg.RISCV64 (memoryWords writeResult)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_canRead read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

def answerY (s : CPU) : Words := negateWords (memoryWords s (coordinate (source s) 1))

structure Returned {base : Addr} (c : Invocation base) : Prop where
  pc : (afterFp c.cpu).pc = resume base
  stack : (afterFp c.cpu).reg 2#5 = frameBase c.cpu
  memory : (afterFp c.cpu).mem = writeResult (prepared c.cpu).mem
    (coordinate (destination c.cpu) 1) (answerY c.cpu)
  reference : Crypto.BlsFpNeg.Result (memoryWords c.cpu (coordinate (source c.cpu) 1)).bytes (answerY c.cpu).bytes

theorem resume_aligned {base : Addr} (c : Invocation base) : (resume base).toNat % 2 = 0 := by
  have offset : (BitVec.ofNat 64 (riscvCallOffset + 4)).toNat % 2 = 0 := by decide +kernel
  have aligned : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  rw [resume, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, aligned, offset]

theorem callee_returned {base : Addr} (c : Invocation base) (r : Ready c) : Returned c := by
  have output : (⟨(called c.cpu).reg 10#5, 48⟩ : Region).Valid := r.destination ▸ coordinate_valid c.outputExtent 1
  have pool : (⟨(called c.cpu).pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset, 48⟩ : Region).Valid := by
    rw [r.pc]
    exact c.poolExtent
  have separate : (⟨(called c.cpu).reg 10#5, 48⟩ : Region).Disjoint
      ⟨(called c.cpu).pc + BitVec.ofNat 64 Crypto.BlsFpNeg.riscvModulusOffset, 48⟩ := by
    rw [r.destination, r.pc]
    intro p h
    exact c.separation p (.inr (.inr (.inl h.2))) (.inl (coordinate_inside c.outputExtent 1 h.1))
  have effect := fp_effect (called c.cpu) (by rw [r.link]; exact resume_aligned c)
    (by rw [r.pc]; exact r.constant) r.canonical output pool separate
  have memory := effect.memory
  have reference := effect.reference
  rw [r.input, r.destination, r.memory] at memory
  rw [r.input] at reference
  exact ⟨effect.returns.trans r.link, effect.stack.trans r.stack, memory, reference⟩

theorem Returned.frame_bytes {base p : Addr} {c : Invocation base} (r : Returned c)
    (stack : (frameRegion c.cpu).Contains p) :
    (afterFp c.cpu).mem.cells p = (frameMemory c.cpu).cells p := by
  have outside (i : Fin 3) : ¬(coordinateRegion (destination c.cpu) i).Contains p :=
    fun goal => c.frameDestination p ⟨stack, coordinate_inside c.outputExtent i goal⟩
  have zValid : (copyRegion (destination c.cpu + 96#64) 6).Valid := coordinate_valid c.outputExtent 2
  have zOutside : ¬(copyRegion (destination c.cpu + 96#64) 6).Contains p := outside 2
  rw [r.memory, writeResult, written_cells_outside (n := 6) _ (coordinate_valid c.outputExtent 1) (outside 1),
    c.memory_prepared, writeCoordinate, written_cells_outside _ zValid zOutside]
  have zero : coordinate (destination c.cpu) 0 = destination c.cpu := BitVec.add_zero _
  exact written_cells_outside (n := 6) _ (by simpa only [coordinateRegion, zero] using coordinate_valid c.outputExtent 0)
    (by simpa only [coordinateRegion, zero] using outside 0)

theorem Returned.stack_word {base : Addr} {c : Invocation base} (r : Returned c) (i : Fin 13) :
    (afterFp c.cpu).mem.read64 ((afterFp c.cpu).reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (savedReg i) := by
  rw [r.stack]
  have same : (afterFp c.cpu).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      (frameMemory c.cpu).read64 (frameBase c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply r.frame_bytes
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.frameExtent _ (by
      have vi := i.isLt
      have vj := j.isLt
      change 8 * i.val + j.val < 112
      omega)
  rw [same, frameMemory]
  exact writeWords_word _ _ _ 13 _ i.isLt (by decide)

theorem Returned.stack_readable {base : Addr} {c : Invocation base} (r : Returned c) :
    (afterFp c.cpu).mem.canRead ((afterFp c.cpu).reg 2#5) 112 = true := by
  have before : c.cpu.mem.canRead (frameBase c.cpu) 112 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.frameExtent
      (fun p h => c.readable p (.inr (.inl h))) 0 112 (show 0 + 112 ≤ 112 by decide)
  rw [r.stack, r.memory, writeResult, c.memory_prepared, writeCoordinate, writeCoordinate, frameMemory]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
    (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ before)))

end Crypto.BlsG1Neg.RISCV64
