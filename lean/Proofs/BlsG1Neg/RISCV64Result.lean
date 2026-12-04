import Proofs.BlsG1Neg.RISCV64Epilogue
import Proofs.BlsG1Neg.WordOutput

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg BorrowAgreement)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.RISCV64 (writeResult)
open Crypto.BlsG1Neg.ARM64 (pointAt coordinate coordinate_valid coordinate_inside coordinateRegion copied_words words_from_cells)
open Crypto.Poly1305.RISCV64 (align_link)

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  reference : Crypto.BlsG1Neg.Result (pointAt c.cpu.mem (source c.cpu)) (pointAt out.mem (destination c.cpu))
  status : out.reg 10#5 = 0#64
  stack : out.reg 2#5 = c.cpu.reg 2#5
  returns : out.pc = c.cpu.reg 1#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  unchanged : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem complete_frame (s : CPU) :
    complete s = afterFrame (clearStatus (afterFp s)) := return_effect _

private theorem first_saved : savedReg 0 = 1#5 := rfl

private theorem frame_inc (s : CPU) : frameBase s + 112#64 = s.reg 2#5 :=
  BitVec.sub_add_cancel _ _

private theorem status_frame (s : CPU) : (clearStatus s).reg 2#5 = s.reg 2#5 := by
  change (s.put 10#5 0#64).reg 2#5 = _
  simp (config := {decide := true})

private theorem updated_stack (s : CPU) (sp pc : Addr) :
    ({s.put 2#5 sp with pc} : CPU).reg 2#5 = sp := by
  change (s.put 2#5 sp).reg 2#5 = sp
  simp (config := {decide := true})

private theorem returned_stack (s : CPU) : (afterFrame s).reg 2#5 = s.reg 2#5 + 112#64 :=
  updated_stack (restoredWords s) _ _

private theorem returned_pc (s : CPU) :
    (afterFrame s).pc = s.mem.read64 (s.reg 2#5) &&& ~~~(1#64) := by
  change s.mem.read64 (s.reg 2#5) &&& (-2#64) = _
  rw [show (-2#64) = ~~~(1#64) by decide +kernel]

private theorem clear_memory (s : CPU) : (clearStatus s).mem = s.mem := rfl

private theorem complete_memory (s : CPU) : (complete s).mem = (afterFp s).mem :=
  (congrArg CPU.mem (complete_frame s)).trans
    ((after_frame_memory (clearStatus (afterFp s))).trans (clear_memory (afterFp s)))

private theorem result_words (m : Arm64.Memory) (p : Addr) (value : Words) :
    readWords (writeResult m p value) p = value := by
  cases value
  exact fp_words_written _ _ _

private theorem coordinate_zero (p : Addr) : coordinate p 0 = p := BitVec.add_zero p

private theorem copied_point (input framed : Arm64.Memory) (src dst : Addr) (y : Words)
    (srcExtent : (Crypto.BlsG1Neg.ARM64.wholePoint src).Valid)
    (dstExtent : (Crypto.BlsG1Neg.ARM64.wholePoint dst).Valid)
    (xzSeparate : (coordinateRegion src 2).Disjoint (coordinateRegion dst 0))
    (preserved : ∀ i : Fin 3, readWords framed (coordinate src i) = readWords input (coordinate src i))
    (yValue : Crypto.BlsFpNeg.Result (readWords input (coordinate src 1)).bytes y.bytes) :
    Crypto.BlsG1Neg.Result (pointAt input src)
      (pointAt (writeResult
        (writeCoordinate (writeCoordinate framed src dst) (coordinate src 2) (coordinate dst 2))
        (coordinate dst 1) y) dst) := by
  apply result_of_coordinates
  · unfold pointAt
    apply congrArg Words.bytes
    rw [writeResult, other_coordinate_words _ dstExtent (by decide : (0 : Fin 3) ≠ 1),
      writeCoordinate, other_coordinate_words _ dstExtent (by decide : (0 : Fin 3) ≠ 2)]
    rw [coordinate_zero, writeCoordinate, copied_words]
    simpa only [coordinate_zero] using preserved 0
  · unfold pointAt
    rw [result_words]
    exact yValue
  · unfold pointAt
    apply congrArg Words.bytes
    rw [writeResult, other_coordinate_words _ dstExtent (by decide : (2 : Fin 3) ≠ 1),
      writeCoordinate, copied_words, writeCoordinate]
    have kept := separate_words (m := framed) (dst := dst) (n := 6)
      (fun i => framed.read64 (src + BitVec.ofNat 64 (8 * i))) (coordinate_valid srcExtent 2)
      (by simpa only [coordinateRegion, coordinate_zero] using coordinate_valid dstExtent 0)
      (by simpa only [coordinateRegion, coordinate_zero] using xzSeparate)
    exact kept.trans (preserved 2)

private theorem Invocation.saved_input {base : Addr} (c : Invocation base) (i : Fin 3) :
    readWords (frameMemory c.cpu) (coordinate (source c.cpu) i) =
      readWords c.cpu.mem (coordinate (source c.cpu) i) := by
  have saveExtent : (copyRegion (frameBase c.cpu) 13).Valid := by
    have frame := c.frameExtent
    change (frameBase c.cpu).toNat + 112 ≤ 2^64 at frame
    change (frameBase c.cpu).toNat + 104 ≤ 2^64
    omega
  unfold frameMemory
  apply separate_words (n := 13) _ (coordinate_valid c.inputExtent i) saveExtent
  intro p ⟨input, saved⟩
  have inFrame : (frameRegion c.cpu).Contains p := by
    change (frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 104 at saved
    change (frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 112
    omega
  exact c.separation p (.inr (.inr (.inr (coordinate_inside c.inputExtent i input)))) (.inr inFrame)

theorem native_value {base : Addr} (c : Invocation base) (r : Returned c) :
    Crypto.BlsG1Neg.Result (pointAt c.cpu.mem (source c.cpu)) (pointAt (complete c.cpu).mem (destination c.cpu)) := by
  have xOther : (coordinateRegion (source c.cpu) 2).Disjoint (coordinateRegion (destination c.cpu) 0) :=
    fun p h => c.disjoint p ⟨coordinate_inside c.inputExtent 2 h.1, coordinate_inside c.outputExtent 0 h.2⟩
  have result := copied_point c.cpu.mem (frameMemory c.cpu) (source c.cpu) (destination c.cpu) (answerY c.cpu)
    c.inputExtent c.outputExtent xOther c.saved_input (by simpa only [memory_words_view] using r.reference)
  rw [complete_memory, r.memory, c.memory_prepared]
  exact result

set_option maxRecDepth 8192 in
theorem native_result {base : Addr} (c : Invocation base) (r : Returned c) : Result c (complete c.cpu) := by
  refine ⟨native_value c r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [complete_frame]
    exact return_status _
  · rw [complete_frame, returned_stack, status_frame, r.stack]
    exact frame_inc _
  · rw [complete_frame, returned_pc, clear_memory, status_frame]
    have link := r.stack_word 0
    rw [first_saved, show BitVec.ofNat 64 (8 * (0 : Fin 13).val) = 0#64 from rfl, BitVec.add_zero] at link
    rw [link, align_link _ c.returnAligned]
  · intro i
    rw [complete_frame, saved_register_restored, clear_memory, status_frame]
    exact r.stack_word i
  · intro p _ separate
    have other (i : Fin 3) : ¬(coordinateRegion (destination c.cpu) i).Contains p :=
      fun h => separate (.inl (coordinate_inside c.outputExtent i h))
    have effect := congrArg (fun m : Arm64.Memory => m.cells p)
      ((complete_memory c.cpu).trans r.memory)
    have frame : (writeResult (prepared c.cpu).mem (coordinate (destination c.cpu) 1) (answerY c.cpu)).cells p =
        (prepared c.cpu).mem.cells p :=
      written_cells_outside (m := (prepared c.cpu).mem) (n := 6)
        (Crypto.BlsFpNeg.RISCV64.nthWord (answerY c.cpu)) (coordinate_valid c.outputExtent 1) (other 1)
    exact effect.trans (frame.trans (c.prepared_preserves (fun h => separate (.inr h)) (other 0) (other 2)))

private theorem point_agrees {base : Addr} {c : Invocation base} {s out : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s out) :
    pointAt s.mem (destination c.cpu) = pointAt out.mem (destination c.cpu) := by
  have coordinateSame (i : Fin 3) := words_from_cells (m := s.mem) (n := out.mem)
    (coordinate_valid c.outputExtent i)
    (fun p h => same.memory p (.inr (.inl (coordinate_inside c.outputExtent i h))))
  unfold pointAt
  rw [coordinateSame 0, coordinateSame 1, coordinateSame 2]

theorem transport_result {base : Addr} {c : Invocation base} {s out : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s out) (serial : Result c s) :
    Result c out := by
  have regs (r : Reg) : out.reg r = s.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨?_, (regs _).trans serial.status, (regs _).trans serial.stack, same.pc.symm.trans serial.returns,
    fun i => (regs _).trans (serial.saved i), ?_⟩
  · have reference := serial.reference
    rw [point_agrees (c := c) same] at reference
    exact reference
  · exact fun p owned separate => (same.memory p owned).symm.trans (serial.unchanged p owned separate)

end Crypto.BlsG1Neg.RISCV64
