import Proofs.BlsG2Neg.RISCV64Schedule

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg BorrowAgreement)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.BlsG2Neg.ARM64 (coefficients_from_cells read_copied read_disjoint read_written_coordinate)
open Crypto.BlsG1Neg (written_cells_outside)
open Crypto.BlsG1Neg.RISCV64 (frameBase frameMemory savedReg afterFrame frame_exit after_frame_memory saved_register_restored)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (execute align_link)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : Crypto.BlsG2Neg.Result (pointAt c.cpu.mem (source c.cpu)) (pointAt out.mem (destination c.cpu))
  statusCode : out.reg 10#5 = 0#64
  fixed : ∀ reg ∈ ([3#5, 4#5] : List Reg), out.reg reg = c.cpu.reg reg
  ethlib : EthLibResult (pointAt c.cpu.mem (source c.cpu)) (pointAt out.mem (destination c.cpu))
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  outside : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem final_effect (s : CPU) : complete s = afterFrame (afterFp2 s) :=
  frame_exit _

private theorem restored_stack (s : CPU) : (afterFrame s).reg 2#5 = s.reg 2#5 + 112#64 := by
  unfold afterFrame
  simp (config := {decide := true}) [CPU.reg, CPU.put]

private theorem source_read {base : Addr} (c : Invocation base) (i : Fin 3) :
    readCoefficients (frameMemory c.cpu) (coordinate (source c.cpu) i) =
      readCoefficients c.cpu.mem (coordinate (source c.cpu) i) := by
  apply coefficients_from_cells (coordinate_valid c.inputExtent i)
  intro p inside
  have extent : (Crypto.BlsG1Neg.copyRegion (frameBase c.cpu) 13).Valid := by
    have bound := c.ownFrameValid
    change (frameBase c.cpu).toNat + 112 ≤ 2 ^ 64 at bound
    change (frameBase c.cpu).toNat + 104 ≤ 2 ^ 64
    omega
  exact written_cells_outside _ extent (by
    intro overlap
    apply c.frameSource p ⟨c.ownFrameInside ?_, coordinate_inside c.inputExtent i inside⟩
    change (frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 112
    change (frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 104 at overlap
    omega)

private theorem output_read {base : Addr} (c : Invocation base) (r : Ready c) (f : Returned c)
    (i : Fin 3) (outsideY : i ≠ 1) :
    readCoefficients (afterFp2 c.cpu).mem (coordinate (destination c.cpu) i) =
      readCoefficients (prepared c.cpu).mem (coordinate (destination c.cpu) i) := by
  apply coefficients_from_cells (coordinate_valid c.outputExtent i)
  intro p inside
  exact f.frame_callee r
    (fun h => coordinate_disjoint c.outputExtent c.outputExtent (.inl rfl) outsideY p ⟨inside, h⟩)
    (fun h => c.frameDestination p ⟨r.stack_inside h, coordinate_inside c.outputExtent i inside⟩)

private theorem copied_read (m : Arm64.Memory) (src dst : Addr) :
    readCoefficients (writeCoordinate m src dst) dst = readCoefficients m src := read_copied _ _ _

attribute [local irreducible] afterFp2 complete prepared called

set_option maxRecDepth 8192 in
theorem serial_value {base : Addr} (c : Invocation base) (r : Ready c) (f : Returned c) :
    Crypto.BlsG2Neg.Result (pointAt c.cpu.mem (source c.cpu)) (pointAt (afterFp2 c.cpu).mem (destination c.cpu)) := by
  have zero (a : Addr) : coordinate a 0 = a := BitVec.add_zero a
  have two (a : Addr) : coordinate a 2 = a + 192#64 := rfl
  let m := frameMemory c.cpu
  let x := writeCoordinate m (source c.cpu) (destination c.cpu)
  have readX :
      readCoefficients (writeCoordinate x (coordinate (source c.cpu) 2) (coordinate (destination c.cpu) 2))
        (coordinate (destination c.cpu) 0) = readCoefficients x (coordinate (destination c.cpu) 0) :=
    read_disjoint (m := x) (a := coordinateRegion (destination c.cpu) 0)
      (b := coordinateRegion (destination c.cpu) 2) (n := 12) _ rfl rfl
      (coordinate_valid c.outputExtent 0) (coordinate_valid c.outputExtent 2)
      (coordinate_disjoint c.outputExtent c.outputExtent (.inl rfl) (by decide))
  have readZ : readCoefficients x (coordinate (source c.cpu) 2) =
      readCoefficients m (coordinate (source c.cpu) 2) := by
    have fact := read_disjoint (m := m) (a := coordinateRegion (source c.cpu) 2)
      (b := coordinateRegion (destination c.cpu) 0) (n := 12)
      (fun i => m.read64 (source c.cpu + BitVec.ofNat 64 (8 * i))) rfl rfl
      (coordinate_valid c.inputExtent 2) (coordinate_valid c.outputExtent 0)
      (coordinate_disjoint c.inputExtent c.outputExtent c.sameOrDisjoint (by decide))
    simpa only [x, writeCoordinate, coordinateRegion, zero] using fact
  apply result_of_coordinates
  · change (readCoefficients (afterFp2 c.cpu).mem (coordinate (destination c.cpu) 0)).bytes =
      (readCoefficients c.cpu.mem (coordinate (source c.cpu) 0)).bytes
    apply congrArg Coefficients.bytes
    rw [output_read c r f 0 (by decide), c.memory_prepared, ← two, ← two]
    change readCoefficients (writeCoordinate x (coordinate (source c.cpu) 2) (coordinate (destination c.cpu) 2))
      (coordinate (destination c.cpu) 0) = _
    rw [readX, zero, copied_read]
    simpa only [zero] using source_read c 0
  · unfold pointAt
    rw [f.memory, read_written_coordinate]
    simpa only [Coefficients.values, Coefficients.bytes, ofLE_words] using f.reference
  · change (readCoefficients (afterFp2 c.cpu).mem (coordinate (destination c.cpu) 2)).bytes =
      (readCoefficients c.cpu.mem (coordinate (source c.cpu) 2)).bytes
    apply congrArg Coefficients.bytes
    rw [output_read c r f 2 (by decide), c.memory_prepared, ← two, ← two, copied_read]
    exact readZ.trans (source_read c 2)

private theorem registers_kept (s : CPU) (reg : Reg)
    (fixed : reg = 3#5 ∨ reg = 4#5 ∨ reg = 10#5) :
    (execute afterCall s).reg reg = s.reg reg := by
  apply execute_keeps
  have safe : (afterCall.all fun op => decide (op.target ≠ some reg)) = true := by
    rcases fixed with rfl | rfl | rfl <;> decide +kernel
  intro op seen
  have tested : decide (op.target ≠ some reg) = true := (List.all_eq_true.mp safe) op seen
  exact of_decide_eq_true tested

set_option maxRecDepth 8192 in
private theorem entry_fixed (s : CPU) (reg : Reg) (fixed : reg = 3#5 ∨ reg = 4#5) :
    (called s).reg reg = s.reg reg := by
  have wraps : called s = execute (wrapperPrefix ++ [call]) s := by
    rw [Crypto.X25519.Add.RISCV64.execute_append, prefix_effect, called]
    simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [wraps]
  apply execute_keeps
  have safe : ((wrapperPrefix ++ [call]).all fun op => decide (op.target ≠ some reg)) = true := by
    rcases fixed with rfl | rfl <;> decide +kernel
  intro op seen
  have tested : decide (op.target ≠ some reg) = true := (List.all_eq_true.mp safe) op seen
  exact of_decide_eq_true tested

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem native_result {base : Addr} (c : Invocation base) (ready : Ready c) (r : Returned c) :
    Result c (complete c.cpu) := by
  have mem := (congrArg CPU.mem (final_effect c.cpu)).trans (after_frame_memory (afterFp2 c.cpu))
  have value : Crypto.BlsG2Neg.Result (pointAt c.cpu.mem (source c.cpu))
      (pointAt (complete c.cpu).mem (destination c.cpu)) := by
    rw [mem]
    exact serial_value c ready r
  refine ⟨value, ?_, ?_, result_eq_ethlib c.point value, ?_, ?_, ?_, ?_⟩
  · rw [complete, registers_kept _ _ (Or.inr (Or.inr rfl))]
    exact r.status
  · intro reg member
    have fixed : reg = 3#5 ∨ reg = 4#5 := by simpa using member
    rw [complete, registers_kept _ _ (fixed.imp_right Or.inl), r.fixed reg member]
    exact entry_fixed _ _ fixed
  · rw [final_effect]
    change (afterFp2 c.cpu).mem.read64 ((afterFp2 c.cpu).reg 2#5) &&& (-2#64) = c.cpu.reg 1#5
    have link := r.stack_word ready 0
    change (afterFp2 c.cpu).mem.read64 ((afterFp2 c.cpu).reg 2#5 + 0#64) = c.cpu.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact align_link _ c.returnAligned
  · rw [final_effect, restored_stack, r.stack, frameBase, BitVec.sub_add_cancel]
  · intro i
    rw [final_effect, saved_register_restored]
    exact r.stack_word ready i
  · intro p _ outside
    have frame : ¬(frameRegion c.cpu).Contains p := fun h => outside (.inr h)
    have noOutput (i : Fin 3) : ¬(coordinateRegion (destination c.cpu) i).Contains p :=
      fun h => outside (.inl (coordinate_inside c.outputExtent i h))
    rw [mem, r.frame_callee ready (noOutput 1) (fun h => frame (ready.stack_inside h))]
    exact c.prepared_preserves frame (noOutput 0) (noOutput 2)

theorem transport_result {base : Addr} {c : Invocation base} {s t : CPU}
    (agree : BorrowAgreement (scope base c.cpu).protected s t) (serial : Result c s) :
    Result c t := by
  have point : pointAt s.mem (destination c.cpu) = pointAt t.mem (destination c.cpu) := by
    have words (i : Fin 3) := coefficients_from_cells (m := s.mem) (n := t.mem) (coordinate_valid c.outputExtent i)
      (fun p h => agree.memory p (.inr (.inl (coordinate_inside c.outputExtent i h))))
    unfold pointAt
    rw [words 0, words 1, words 2]
  have reg (r : Reg) : t.reg r = s.reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨?_, (reg _).trans serial.statusCode, fun i h => (reg _).trans (serial.fixed i h), ?_, agree.pc.symm.trans serial.returns, (reg _).trans serial.stack,
    fun i => (reg _).trans (serial.saved i), ?_⟩
  · rw [← point]
    exact serial.value
  · rw [← point]
    exact serial.ethlib
  · exact fun p h out => (agree.memory p h).symm.trans (serial.outside p h out)

end Crypto.BlsG2Neg.RISCV64
