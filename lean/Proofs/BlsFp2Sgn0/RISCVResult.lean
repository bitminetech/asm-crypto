import Proofs.BlsFp2Sgn0.RISCVSecond

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU Reg)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpCanonical.RISCV64 (frameBase savedReg frameMemory frame_words reserve saved)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)

variable {base : Addr} {c : Invocation base}

structure BeforeEmit (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 82#64
  stack : s.reg 2#5 = frameBase c.cpu
  output : s.reg 9#5 = (outputRegion c.cpu).base
  value : s.reg 19#5 ||| (s.mem.read64 (s.reg 2#5) &&& s.reg 20#5) =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes

theorem second_returns {s t : CPU} {g : ChildPoint c false (calledFirst c)} {h : ChildPoint c true (calledSecond c s)}
    {a b : List (List Access)} (facts : SecondFacts c s)
    (lo : ComponentResult g s) (hi : ComponentResult h t)
    (first : LinkedRun base c.cpu a (calledFirst c)) (second : LinkedRun base c.cpu b (calledSecond c s)) :
    BeforeEmit c t := by
  have stack := hi.stack.trans h.sp
  refine ⟨hi.returns.trans h.link, stack, (hi.saved 2).trans facts.output, ?_⟩
  have low := lo.bytes
  have high := hi.bytes
  rw [c.keeps_coefficient first false] at low
  rw [c.keeps_coefficient second true] at high
  have parity : t.reg 19#5 = parityBit (readLimbs s.mem (scratch c.cpu).base) := (hi.saved 4).trans facts.parity
  have zero : t.reg 20#5 = zeroBit (readLimbs s.mem (scratch c.cpu).base) := (hi.saved 5).trans facts.zero
  have position : frameBase c.cpu = (scratch c.cpu).base := (scratch_location c.cpu).symm
  rw [parity, zero, stack, position]
  change parityBit (readLimbs s.mem (scratch c.cpu).base) |||
    ((readLimbs t.mem (scratch c.cpu).base).w0 &&& zeroBit (readLimbs s.mem (scratch c.cpu).base)) = _
  rw [combine, low, high, reference_normalized]
  · exact (Crypto.BlsFpNeg.ofLE_words _).trans_lt c.lowCanonical
  · exact (Crypto.BlsFpNeg.ofLE_words _).trans_lt c.highCanonical

def emitted (s : CPU) := execute emit s

theorem emitted_effect (s : CPU) : Emitted s (emitted s) := emit_effect s

theorem saved_address (s : CPU) : (savedFrame s).base = frameBase s + 48#64 := by
  simp [savedFrame, regionSlice, stackRegion, frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem saved_valid (c : Invocation base) : (savedFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by decide : 288 + 104 ≤ 400)

private theorem component_saved {upper : Bool} {s t : CPU} {g : ChildPoint c upper s}
    (run : ComponentResult g t) (p : Addr) (held : (savedFrame c.cpu).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply run.frame
  rintro (slot | stack)
  · rw [g.output_region] at slot
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 240 + 48 ≤ 288)
      (by decide : 288 + 104 ≤ 400) p ⟨slot, held⟩
  · rw [g.stack_region] at stack
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 0 + 240 ≤ 288)
      (by decide : 288 + 104 ≤ 400) p ⟨stack, held⟩

theorem saved_correct {s t : CPU} {g : ChildPoint c false (calledFirst c)} {h : ChildPoint c true (calledSecond c s)}
    (lo : ComponentResult g s) (hi : ComponentResult h t) (ready : BeforeEmit c t) (i : Fin 13) :
    (emitted t).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) = c.cpu.reg (savedReg i) := by
  have same : (emitted t).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      (frameMemory c.cpu).read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    let p := frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val) + BitVec.ofNat 64 j.val
    have held : (savedFrame c.cpu).Contains p := by
      unfold p
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _ (by
        change 8 * i.val + j.val < 104
        have := i.isLt
        have := j.isLt
        omega)
    have parentStack : (stackRegion c.cpu).Contains p :=
      regionSlice_inside _ _ _ c.stackValid (by decide : 288 + 104 ≤ 400) p held
    have outside : ¬(outputRegion c.cpu).Contains p := fun out => c.stackOutput p ⟨parentStack, out⟩
    have emit := emitted_effect t
    have emitUnchanged : (emitted t).mem.cells p = t.mem.cells p := by
      rw [emit.result, ready.output]
      exact write64_cells_outside _ _ _ _ (caller_outside_delta _ c.outputValid p outside)
    exact emitUnchanged.trans ((component_saved hi p held).trans (by
      rw [second_memory]
      exact (component_saved lo p held).trans (congrArg (fun m : Arm64.Memory => m.cells p) (first_memory c))))
  rw [same, frame_words, BitVec.ofNat_add, ← BitVec.add_assoc, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  change (c.cpu.put 2#5 (frameBase c.cpu)).reg (savedReg i) = _
  have nonzero := (show ∀ i : Fin 13, savedReg i ≠ 0#5 by decide +kernel) i
  have notSP := (show ∀ i : Fin 13, savedReg i ≠ 2#5 by decide +kernel) i
  change savedReg i ≠ (0 : Reg) at nonzero
  rw [Crypto.RISCV64.reg_put, if_neg nonzero, if_neg notSP]

end Crypto.BlsFp2Sgn0.RISCV64
