import Proofs.BlsFp6Inverse.RISCVSquare
import Proofs.BlsFp6Inverse.RISCVInverseStage

namespace Crypto.BlsFp6Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_read_coefficients view_register view_mem)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

theorem kept_of_saved {s t : CPU}
    (platform : t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4)
    (saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) :
    Kept s t := by
  intro r held
  have located : ∀ r : Reg, r ∈ AbiRegs →
      r = 3 ∨ r = 4 ∨ ∃ i : Fin 13, r = (frameSlot i.val).register := by decide +kernel
  rcases located r held with rfl | rfl | ⟨i, rfl⟩
  · exact platform.1
  · exact platform.2
  · exact saved i

theorem square_run {base : Addr} (c : Invocation base) {s : CPU} {off : Nat}
    (i : Fin 8) (src : Operand) (entry : Entered c.cpu s ⟨i, .square src⟩ off)
    (ctx : Context c s) (even : off % 2 = 0) (source : Operand.work i ≠ src)
    (ready : reduced (read (layout c.cpu) s.mem src)) :
    let cpu := view (Square.parameters s) s
    ∃ out, ChildResult c s out ⟨i, .square src⟩ (Crypto.BlsFp2SquareStandard.RISCV64.trace cpu) := by
  let call := square_invocation c i src entry ctx even source ready
  let cpu := view (Square.parameters s) s
  have located : s.pc = (anchor c.cpu riscvSquareDelta).pc := entry.pc
  obtain ⟨path, result⟩ := Crypto.BlsFp2SquareStandard.RISCV64.full_execution call
  obtain ⟨out, replay, viewOut, ctxOut, frame⟩ := restore_square c path located s rfl ctx
  have x0 := entry.argument1 (.work i) rfl
  have x1 := entry.argument0 src rfl
  have untouched (p : Addr) (outside : ¬(layout c.cpu).child.Contains p)
      (except : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      out.mem.cells p = s.mem.cells p := by
    apply frame
    intro written
    rcases written with dst | child
    · change (⟨s.reg 11#5, 96⟩ : Region).Contains p at dst
      rw [x0] at dst
      exact except dst
    · rw [square_stack entry] at child
      exact outside (child_frame_inside c (by decide) p child)
  have kept (r : Reg) : out.reg r = (Crypto.BlsFp2SquareStandard.RISCV64.complete cpu).reg r :=
    (view_register _ _ _).symm.trans (congrArg (fun q : CPU => q.reg r) viewOut.symm)
  refine ⟨out, ⟨replay, ctxOut, ⟨?_, ?_⟩, untouched,
    (congrArg CPU.pc viewOut).symm.trans result.returns,
    (kept _).trans result.stack, ?_⟩⟩
  · have eq := result.value
    change (Crypto.BlsFp6Neg.readFp2 (Crypto.BlsFp2SquareStandard.RISCV64.complete cpu).mem (s.reg 11#5)).values =
      Crypto.BlsFp2SquareStandard.ethlibReference (Crypto.BlsFp6Neg.readFp2 (restrictMem (Square.parameters s) s.mem) (s.reg 10#5)).bytes at eq
    have mem : (Crypto.BlsFp2SquareStandard.RISCV64.complete cpu).mem =
        (view (Square.parameters s) out).mem := congrArg CPU.mem viewOut
    rw [mem, view_mem, view_read_coefficients, view_read_coefficients, x0, x1, Crypto.BlsFp2SquareStandard.ethlib_agreement _ (by rw [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]; exact ready.1) (by rw [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]; exact ready.2), square_agrees] at eq
    simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at eq
    exact eq
  · intro a different
    exact preserved_read (valid_layout c) different.symm untouched
  · exact kept_of_saved ⟨(kept _).trans result.platform.1, (kept _).trans result.platform.2⟩
      (fun j => (kept _).trans (result.saved j))

private theorem square_trace_across {a b : Addr} (one : a = b)
    (s : Square.Invocation a) (t : Square.Invocation b)
    (same : Crypto.BlsFp2SquareStandard.RISCV64.SamePublic s.cpu t.cpu) :
    Crypto.BlsFp2SquareStandard.RISCV64.trace s.cpu = Crypto.BlsFp2SquareStandard.RISCV64.trace t.cpu := by
  cases one
  exact Crypto.BlsFp2SquareStandard.RISCV64.public_trace s t same

theorem square_pair {base : Addr} (c d : Invocation base) {s t : CPU} {off : Nat}
    (i : Fin 8) (src : Operand) (left : Entered c.cpu s ⟨i, .square src⟩ off)
    (right : Entered d.cpu t ⟨i, .square src⟩ off) (sc : Context c s) (tc : Context d t)
    (even : off % 2 = 0) (source : Operand.work i ≠ src)
    (ls : reduced (read (layout c.cpu) s.mem src)) (rs : reduced (read (layout d.cpu) t.mem src))
    (pc : c.cpu.pc = d.cpu.pc) (layoutEq : layout c.cpu = layout d.cpu) :
    let trace := Crypto.BlsFp2SquareStandard.RISCV64.trace (view (Square.parameters s) s)
    ∃ outL outR, ChildResult c s outL ⟨i, .square src⟩ trace ∧
      ChildResult d t outR ⟨i, .square src⟩ trace := by
  let a := square_invocation c i src left sc even source ls
  let b := square_invocation d i src right tc even source rs
  have shared : Crypto.BlsFp2SquareStandard.RISCV64.SamePublic a.cpu b.cpu := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change s.pc = t.pc
      rw [left.pc, right.pc]
      exact congrArg (fun p => p + BitVec.ofInt 64 riscvSquareDelta) pc
    · change s.reg 2#5 = t.reg 2#5
      rw [left.pointers.work, right.pointers.work, layoutEq]
    · change s.reg 11#5 = t.reg 11#5
      rw [left.argument1 (.work i) rfl, right.argument1 (.work i) rfl, layoutEq]
    · change s.reg 10#5 = t.reg 10#5
      rw [left.argument0 src rfl, right.argument0 src rfl, layoutEq]
    · change s.reg 1#5 = t.reg 1#5
      rw [left.link, right.link, pc]
  have one : (Image.square .wrapper).address c.cpu = (Image.square .wrapper).address d.cpu :=
    congrArg (fun p => p + BitVec.ofInt 64 riscvSquareDelta) pc
  have trace := square_trace_across one a b shared
  obtain ⟨outL, stepL⟩ := square_run c i src left sc even source ls
  obtain ⟨outR, stepR⟩ := square_run d i src right tc even source rs
  exact ⟨outL, outR, stepL, trace.symm ▸ stepR⟩

end Crypto.BlsFp6Inverse.RISCV64
