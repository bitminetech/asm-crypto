import Proofs.BlsG1Add.ARMStandardResources
import Proofs.BlsFp2Mul.ScalarMemory

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.ARM64 (layout Pointers)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFpMul.ARM64 (TableReads tableInput)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion fieldValue read_field_agree)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells writeWords_perm writeWords_canRead)

def child : Operation → Image
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def childCode : Operation → List Arm64.Instr
  | .add => Crypto.BlsFpAdd.ARM64.Standard.standardCode
  | .sub => Crypto.BlsFpSub.ARM64.Standard.standardCode
  | .mul => Crypto.BlsFpMul.ARM64.stagedCode

theorem child_base (base : Word) (op : Operation) :
    ((child op).program base).base = base + BitVec.ofInt 64 (delta op) := by
  cases op <;> rfl

structure AtChild (base : Word) (l : Layout) (stage : Stage) (s : Arm64.State) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (delta stage.operation)
  pointers : Pointers l s
  output : s.readReg64 .x2 = (workSlot l stage.output).base
  left : s.readReg64 .x0 = (stage.left.region l).base
  right : s.readReg64 .x1 = (stage.right.region l).base

private theorem table_reads {m : Arm64.Memory} {p : Word} (h : Reads m p) : TableReads m p := by
  have zero : m.canRead (p + 0#64) 8 = true := h 0
  rw [BitVec.add_zero] at zero
  exact ⟨zero, h 1, h 2, h 3, h 4, h 5⟩

theorem tight_table (m : Arm64.Memory) (p : Word) : tableInput m p = readWords m p := rfl

theorem input_registers {base : Word} {stage : Stage} {s : Arm64.State}
    (c : Invocation base) (place : AtChild base (layout c.cpu) stage s)
    (ctx : Context base c.cpu s) :
    Reads s.mem (s.readReg64 .x0) ∧ Reads s.mem (s.readReg64 .x1) ∧ Writes s.mem (s.readReg64 .x2) := by
  rw [place.left, place.right, place.output]
  exact ⟨read_operand c ctx stage.left, read_operand c ctx stage.right, write_work c ctx stage.output⟩

theorem frame_at {base : Word} {s : Arm64.State} {stage : Stage}
    (c : Invocation base) (place : AtChild base (layout c.cpu) stage s) :
    Crypto.BlsFpMul.ARM64.frameAddress s = (layout c.cpu).spill.base := by
  rw [Crypto.BlsFpMul.ARM64.frameAddress, place.pointers.work]
  change c.cpu.sp - 816#64 - 32#64 = c.cpu.sp - 848#64
  bv_omega

private theorem preserves_stack_alignment (sp : Word) (safe : sp &&& 15#64 = 0#64) :
    (sp - 848#64) &&& 15#64 = 0#64 := by
  exact aligned_sub sp 848#64 safe (by decide +kernel)

theorem mul_operands {base : Word} {s : Arm64.State} {stage : Stage}
    (c : Invocation base) (place : AtChild base (layout c.cpu) stage s) (op : stage.operation = .mul)
    (ctx : Context base c.cpu s) (right : operandValue (layout c.cpu) s.mem stage.right < modulus) :
    Crypto.BlsFpMul.ARM64.StagedOperands s := by
  obtain ⟨leftRead, rightRead, stores⟩ := input_registers c place ctx
  have table : Crypto.BlsFpMul.ARM64.stagedTableAddress s = (constantPool base .mul).base := by
    rw [Crypto.BlsFpMul.ARM64.stagedTableAddress, place.pc, op, BitVec.add_assoc]
    rfl
  have frame := frame_at c place
  refine ⟨table_reads leftRead, ?_, ?_, ?_, ?_, ?_, ?_, stores, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off member
    simp only [Crypto.BlsFpMul.ARM64.offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain rfl | rfl | rfl | rfl | rfl | rfl := member
    exacts [rightRead 0, rightRead 1, rightRead 2, rightRead 3, rightRead 4, rightRead 5]
  · rw [tight_table, place.right]
    exact right
  · rw [table]
    exact table_reads (read_modulus c ctx .mul)
  · rw [table]
    exact ctx.readable _ _ (caller_region_read _ _ (c.poolValid .mul) (c.readPool .mul) 48 8 (by change 56 ≤ 56; decide))
  · rw [table]
    exact ctx.inverse
  · rw [table, tight_table]
    exact ctx.modulus .mul
  · rw [frame]
    change (c.cpu.sp - 848#64) &&& 15#64 = 0#64
    have h := c.aligned
    simp only [Arm64.State.spAligned, beq_iff_eq] at h
    exact preserves_stack_alignment _ h
  · intro i
    rw [frame]
    apply ctx.readable
    exact caller_region_read _ _ (spill_valid c) (fun p hit => c.readStack p (spill_inside c p hit)) _ _
      (by change _ ≤ 32; have := i.isLt; omega)
  · intro i
    rw [frame]
    apply ctx.writable
    exact caller_region_write _ _ (spill_valid c) (fun p hit => c.writeStack p (spill_inside c p hit)) _ _
      (by change _ ≤ 32; have := i.isLt; omega)
  · rw [frame, place.left]
    have apart := local_apart _ _ (spill_valid c) (operand_valid c stage.left) (operand_spill c stage.left)
    have width : (stage.left.region (layout c.cpu)).bytes = 48 := by cases stage.left <;> rfl
    rw [width] at apart
    exact apart
  · rw [frame, place.right]
    have apart := local_apart _ _ (spill_valid c) (operand_valid c stage.right) (operand_spill c stage.right)
    have width : (stage.right.region (layout c.cpu)).bytes = 48 := by cases stage.right <;> rfl
    rw [width] at apart
    exact apart
  · rw [frame, table]
    exact local_apart _ _ (spill_valid c) (c.poolValid .mul) (fun p h => c.stackPool .mul p ⟨spill_inside c p h.1, h.2⟩)
  · rw [frame, place.output]
    exact local_apart _ _ (workSlot_valid (layout_valid c) _) (spill_valid c)
      (fun p h => operand_spill c (.temporary stage.output) p h.symm)

structure ChildResult (l : Layout) (stage : Stage) (start finish : Arm64.State) : Prop where
  effect : StageEffect l stage start.mem finish.mem
  pointers : Pointers l finish
  returned : finish.pc = start.readReg64 .lr
  live : finish.status = start.status
  perms : ∀ p, finish.mem.perm p = start.mem.perm p
  reads : ∀ p size, start.mem.canRead p size = true → finish.mem.canRead p size = true
  zero : finish.readReg64 .x0 = 0#64

theorem child_result {l : Layout} {stage : Stage} {start finish : Arm64.State} {mem : Arm64.Memory} {words : Words}
    (valid : l.Valid) (dst : start.readReg64 .x2 = (workSlot l stage.output).base)
    (numeric : words.value = stage.operation.residue (operandValue l start.mem stage.left) (operandValue l start.mem stage.right))
    (stored : finish.mem = writeWords mem (start.readReg64 .x2) words)
    (frame : ∀ p, ¬l.spill.Contains p → mem.cells p = start.mem.cells p)
    (perms : ∀ p, mem.perm p = start.mem.perm p)
    (reads : ∀ p size, start.mem.canRead p size = true → mem.canRead p size = true)
    (ret : finish.pc = start.readReg64 .lr) (live : finish.status = start.status)
    (points : Pointers l finish) (zero : finish.readReg64 .x0 = 0#64) :
    ChildResult l stage start finish := by
  rw [dst] at stored
  have changeWords : FieldWrite mem finish.mem (workSlot l stage.output).base words := by
    rw [stored]
    exact FieldWrite.of_store _ _ _ (workSlot_valid valid _)
  refine ⟨⟨?_, ?_⟩, points, ret, live, ?_, ?_, zero⟩
  · change fieldValue finish.mem (workSlot l stage.output).base = _
    unfold fieldValue
    rw [changeWords.result, numeric]
  · intro p spill work
    exact (changeWords.outside p work).trans (frame p spill)
  · intro p
    rw [stored, BlsFpNeg.ARM64.writeWords, writeWords_perm]
    exact perms p
  · intro p size grant
    rw [stored, BlsFpNeg.ARM64.writeWords]
    exact writeWords_canRead _ _ _ _ _ _ (reads p size grant)

end Crypto.BlsG1Add.Standard.ARM64
