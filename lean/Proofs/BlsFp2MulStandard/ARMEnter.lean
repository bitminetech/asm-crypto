import Proofs.BlsFp2MulStandard.ARMInvocation
import Proofs.BlsFp2MulStandard.ARMProducts

namespace Crypto.BlsFp2MulStandard.ARM64

open Crypto.BlsFp2Mul.ARM64 (wordRegion enterFrame entered savedAddress savedValue prologue allocated
  workRegion coefficient readWords ReadWords WriteWords readWords_of_cells)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def savedRegion (s : Arm64.State) : Region := wordRegion (savedAddress s) 10

theorem saved_valid {base : Word} (c : Invocation base) : (savedRegion c.cpu).Valid :=
  slice_valid (stackRegion c.cpu) 288 80 c.stackValid (by change _ ≤ 384; decide) (by decide)

theorem saved_in_stack {base : Word} (c : Invocation base) (p : Word) :
    (savedRegion c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside (stackRegion c.cpu) 288 80 c.stackValid (by change _ ≤ 384; decide) (by decide) p

theorem enter_call {base : Word} (c : Invocation base) :
    runDecoded enterFrame c.cpu = entered c.cpu := by
  apply prologue _ c.stackAlignment
  apply region_write _ _ _ (saved_valid c)
  exact fun p inside => c.writeStack p (saved_in_stack c p inside)

theorem entered_read (s : Arm64.State) {p : Word} {n : Nat}
    (grant : ReadWords s.mem p n) : ReadWords (entered s).mem p n := by
  intro i hi
  exact writeWords_canRead _ _ _ _ _ _ (grant i hi)

theorem entered_write (s : Arm64.State) {p : Word} {n : Nat}
    (grant : WriteWords s.mem p n) : WriteWords (entered s).mem p n := by
  intro i hi
  change (writeWords s.mem (savedAddress s) (savedValue s) 10).canWrite _ _ = true
  rw [writeWords_canWrite]
  exact grant i hi

theorem entered_frame {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬ (stackRegion c.cpu).Contains p) :
    (entered c.cpu).mem.cells p = c.cpu.mem.cells p := by
  apply writeWords_outside
  exact caller_outside_delta _ (saved_valid c) _ (fun inside => outside (saved_in_stack c p inside))

theorem work_in_stack {base : Word} (c : Invocation base) (p : Word) :
    (workRegion (entered c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  intro inside
  exact slice_inside (stackRegion c.cpu) 0 288 c.stackValid (by change _ ≤ 384; decide) (by decide) p
    (by simpa only [slice, stackRegion, BitVec.add_zero] using inside)

private theorem entered_input (s : Arm64.State) (r : BitVec 5) :
    (entered s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [entered, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.State.setMem]

theorem input_boundary {base : Word} (c : Invocation base) : ProductBoundary (entered c.cpu) := by
  have stack : (wordRegion (allocated c.cpu) 48).Valid := c.stackValid
  have work : (workRegion (entered c.cpu)).Valid := by
    have sub := slice_valid (stackRegion c.cpu) 0 288 c.stackValid (by change _ ≤ 384; decide) (by decide)
    simpa only [slice, stackRegion, BitVec.add_zero] using sub
  have readyRead := entered_read c.cpu (region_read _ _ _ stack c.readStack)
  have readyWrite := entered_write c.cpu (region_write _ _ _ stack c.writeStack)
  have leftReg : (entered c.cpu).readReg64 .x0 = c.cpu.readReg64 .x0 := entered_input c.cpu 0
  have rightReg : (entered c.cpu).readReg64 .x1 = c.cpu.readReg64 .x1 := entered_input c.cpu 1
  refine ⟨work, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ hi => readyRead _ (by omega), fun _ hi => readyWrite _ (by omega), c.stackAlignment⟩
  · rw [leftReg]; exact c.leftValid
  · rw [rightReg]; exact c.rightValid
  · rw [leftReg]; exact fun p both => c.stackLeft p ⟨work_in_stack c p both.1, both.2⟩
  · rw [rightReg]; exact fun p both => c.stackRight p ⟨work_in_stack c p both.1, both.2⟩
  · rw [leftReg]; exact entered_read c.cpu (region_read _ _ _ c.leftValid c.readLeft)
  · rw [rightReg]; exact entered_read c.cpu (region_read _ _ _ c.rightValid c.readRight)

theorem entry_operand {base : Word} (c : Invocation base) (p : Word)
    (valid : (wordRegion p 6).Valid)
    (apart : (stackRegion c.cpu).Disjoint (wordRegion p 6)) :
    readWords (entered c.cpu).mem p 6 = readWords c.cpu.mem p 6 := by
  apply readWords_of_cells _ _ valid
  intro q inside
  exact entered_frame c q (fun bad => apart _ ⟨bad, inside⟩)

private theorem input_preserved {base : Word} (c : Invocation base) (p : Word)
    (whole : (wordRegion p 12).Valid)
    (disjoint : (stackRegion c.cpu).Disjoint (wordRegion p 12)) (i : Fin 2) :
    coefficient (entered c.cpu).mem p i = coefficient c.cpu.mem p i := by
  have bounds : 48*i.val+48 ≤ 96 := by have := i.isLt; omega
  apply entry_operand c _ (slice_valid (wordRegion p 12) (48*i.val) 48 whole bounds (by decide))
  intro q ⟨inStack, inPiece⟩
  exact disjoint q ⟨inStack, slice_inside (wordRegion p 12) (48*i.val) 48 whole bounds (by decide) q inPiece⟩

theorem left_preserved {base : Word} (c : Invocation base) (i : Fin 2) :
    coefficient (entered c.cpu).mem ((entered c.cpu).readReg64 .x0) i =
      coefficient c.cpu.mem ((left c.cpu).base) i := by
  rw [show (entered c.cpu).readReg64 .x0 = c.cpu.readReg64 .x0 from entered_input c.cpu 0]
  exact input_preserved c _ c.leftValid c.stackLeft i

theorem right_preserved {base : Word} (c : Invocation base) (i : Fin 2) :
    coefficient (entered c.cpu).mem ((entered c.cpu).readReg64 .x1) i =
      coefficient c.cpu.mem ((right c.cpu).base) i := by
  rw [show (entered c.cpu).readReg64 .x1 = c.cpu.readReg64 .x1 from entered_input c.cpu 1]
  exact input_preserved c _ c.rightValid c.stackRight i

end Crypto.BlsFp2MulStandard.ARM64
