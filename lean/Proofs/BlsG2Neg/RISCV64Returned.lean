import Proofs.BlsG2Neg.RISCV64Callee

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU InRegion Reg)
open Crypto.BlsG2Neg.ARM64 (writeCoordinate_outside)
open Crypto.BlsG1Neg (copyRegion written_cells_outside)
open Crypto.BlsG1Neg.RISCV64 (frameBase frameMemory savedReg)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
open Crypto.BlsFp2Neg (negateCoefficients coefficients_reference)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_canRead read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

def answerY (s : CPU) : Coefficients := negateCoefficients
  (readCoefficients s.mem (coordinate (source s) 1))

structure Returned {base : Addr} (c : Invocation base) : Prop where
  pc : (afterFp2 c.cpu).pc = resume base
  stack : (afterFp2 c.cpu).reg 2#5 = frameBase c.cpu
  status : (afterFp2 c.cpu).reg 10#5 = 0#64
  fixed : ∀ reg ∈ ([3#5, 4#5] : List Reg), (afterFp2 c.cpu).reg reg = (called c.cpu).reg reg
  memory : (afterFp2 c.cpu).mem = Crypto.BlsG2Neg.ARM64.writeCoordinate (reservedMemory (called c.cpu))
    (coordinate (destination c.cpu) 1) (answerY c.cpu)
  reference : (answerY c.cpu).values = Crypto.BlsFp2Neg.reference
    (readCoefficients c.cpu.mem (coordinate (source c.cpu) 1)).bytes

set_option maxRecDepth 8192 in
theorem callee_returned {base : Addr} (c : Invocation base) (r : Ready c) : Returned c := by
  have facts := Crypto.BlsFp2NegStandard.RISCV64.serial (called c.cpu) r.boundary
  have memory := facts.memory
  change (afterFp2 c.cpu).mem = Crypto.BlsG2Neg.ARM64.writeCoordinate (reservedMemory (called c.cpu))
    ((called c.cpu).reg 11#5) (negateCoefficients (readCoefficients (called c.cpu).mem ((called c.cpu).reg 10#5))) at memory
  rw [r.destination, r.input] at memory
  exact ⟨facts.pc.trans r.link, facts.stack.trans r.stack, facts.statusCode, facts.fixed, memory, coefficients_reference _
    (by rw [← r.input]; exact r.canonical)⟩

theorem Returned.frame_callee {base p : Addr} {c : Invocation base} (ready : Ready c) (r : Returned c)
    (noY : ¬(coordinateRegion (destination c.cpu) 1).Contains p)
    (noScratch : ¬(Crypto.BlsFp2NegStandard.RISCV64.stack (called c.cpu)).Contains p) :
    (afterFp2 c.cpu).mem.cells p = (prepared c.cpu).mem.cells p := by
  rw [r.memory, writeCoordinate_outside _ (coordinate_valid c.outputExtent 1) noY]
  have valid := ready.boundary.stackValid
  have apart := Crypto.ARM64.Imported.caller_outside_delta _ valid p noScratch
  change 112 ≤ (p - Crypto.Poly1305.RISCV64.savedBase (called c.cpu)).toNat at apart
  rw [← ready.memory]
  unfold reservedMemory
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (by omega)

theorem Returned.frame_bytes {base p : Addr} {c : Invocation base} (ready : Ready c) (r : Returned c)
    (stack : (ownFrame c.cpu).Contains p) :
    (afterFp2 c.cpu).mem.cells p = (frameMemory c.cpu).cells p := by
  have outside (i : Fin 3) : ¬(coordinateRegion (destination c.cpu) i).Contains p :=
    fun goal => c.frameDestination p ⟨c.ownFrameInside stack, coordinate_inside c.outputExtent i goal⟩
  have zValid : (copyRegion (destination c.cpu + 192#64) 12).Valid := coordinate_valid c.outputExtent 2
  have zOutside : ¬(copyRegion (destination c.cpu + 192#64) 12).Contains p := outside 2
  have noScratch := fun h => ready.stack_disjoint_own p ⟨h, stack⟩
  rw [r.frame_callee ready (outside 1) noScratch,
    c.memory_prepared, writeCoordinate, written_cells_outside _ zValid zOutside]
  have zero : coordinate (destination c.cpu) 0 = destination c.cpu := BitVec.add_zero _
  exact written_cells_outside (n := 12) _ (by simpa only [coordinateRegion, zero] using coordinate_valid c.outputExtent 0)
    (by simpa only [coordinateRegion, zero] using outside 0)

theorem Returned.stack_word {base : Addr} {c : Invocation base} (ready : Ready c) (r : Returned c) (i : Fin 13) :
    (afterFp2 c.cpu).mem.read64 ((afterFp2 c.cpu).reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (savedReg i) := by
  rw [r.stack]
  have same : (afterFp2 c.cpu).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      (frameMemory c.cpu).read64 (frameBase c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply r.frame_bytes ready
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.ownFrameValid _ (by
      have vi := i.isLt
      have vj := j.isLt
      change 8 * i.val + j.val < 112
      omega)
  rw [same, frameMemory]
  exact writeWords_word _ _ _ 13 _ i.isLt (by decide)

theorem Returned.stack_readable {base : Addr} {c : Invocation base} (ready : Ready c) (r : Returned c) :
    (afterFp2 c.cpu).mem.canRead ((afterFp2 c.cpu).reg 2#5) 112 = true := by
  have before : c.cpu.mem.canRead (frameBase c.cpu) 112 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.ownFrameValid
      (fun p h => c.readable p (.inr (.inl (c.ownFrameInside h)))) 0 112 (show 0 + 112 ≤ 112 by decide)
  rw [r.stack, r.memory, Crypto.BlsG2Neg.ARM64.writeCoordinate, Crypto.BlsFpNeg.ARM64.writeWords,
    reservedMemory, ready.memory, c.memory_prepared, writeCoordinate, writeCoordinate, frameMemory]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
    (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ before)))))

end Crypto.BlsG2Neg.RISCV64
