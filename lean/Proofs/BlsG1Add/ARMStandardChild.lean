import Proofs.BlsG1Add.ARMStandardDispatch
import Proofs.BlsFp2Mul.ScalarMemory

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000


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

attribute [local irreducible] runDecoded readWords Crypto.BlsFpNeg.Words.value

private theorem add_leaf_frame (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s (runDecoded Crypto.BlsFpAdd.ARM64.Standard.fullCode s) :=
  Crypto.AES128CTR.ARM64.decoded_register_frame Crypto.AES128CTR.ARM64.nativeSaved Crypto.BlsFpAdd.ARM64.Standard.fullCode s (by decide +kernel)

private theorem sub_leaf_frame (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s (runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode s) :=
  Crypto.AES128CTR.ARM64.decoded_register_frame Crypto.AES128CTR.ARM64.nativeSaved Crypto.BlsFpSub.ARM64.Standard.fullCode s (by decide +kernel)

private theorem finish_leaf {base : Word} {stage : Stage} {s t : Arm64.State} {words : Words}
    (c : Invocation base) (place : AtChild base (layout c.cpu) stage s)
    (numeric : words.value = stage.operation.residue (operandValue (layout c.cpu) s.mem stage.left)
        (operandValue (layout c.cpu) s.mem stage.right))
    (stored : t.mem = writeWords s.mem (s.readReg64 .x2) words)
    (ret : t.pc = s.readReg64 .lr) (stack : t.sp = s.sp) (live : t.status = s.status)
    (zero : t.readReg64 .x0 = 0#64)
    (saved : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s t) :
    ChildResult (layout c.cpu) stage s t := by
  have regs : Pointers (layout c.cpu) t := ⟨(saved.regs 19 (by decide)).trans place.pointers.first,
    (saved.regs 20 (by decide)).trans place.pointers.second,
    (saved.regs 21 (by decide)).trans place.pointers.dst, stack.trans place.pointers.work⟩
  exact child_result (stage := stage) (start := s) (finish := t) (mem := s.mem)
    (layout_valid c) place.output numeric stored (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ h => h) ret live regs zero


private theorem add_result {base : Word} {output : Fin 15} {lhs rhs : Operand} {s : Arm64.State}
    (c : Invocation base) (place : AtChild base (layout c.cpu) ⟨.add, output, lhs, rhs⟩ s)
    (ctx : Context base c.cpu s)
    (left : operandValue (layout c.cpu) s.mem lhs < modulus)
    (right : operandValue (layout c.cpu) s.mem rhs < modulus) :
    ChildResult (layout c.cpu) ⟨.add, output, lhs, rhs⟩ s (runDecoded Crypto.BlsFpAdd.ARM64.Standard.fullCode s) := by
  let mid := runDecoded Crypto.BlsFpAdd.ARM64.Standard.entryMoves s
  have effects := Crypto.BlsFpAdd.ARM64.Standard.prefix_effect s
  obtain ⟨out, l, r, link, mem, stack, live, pc⟩ := effects
  obtain ⟨allowedLeft, allowedRight, allowedOut⟩ := input_registers c place ctx
  have pool : Crypto.BlsFpAdd.ARM64.Standard.constantAddr mid = (constantPool base .add).base := by
    unfold Crypto.BlsFpAdd.ARM64.Standard.constantAddr mid
    rw [pc, place.pc]
    simp only [delta, constantPool, Crypto.BlsG1Add.StandardImage.arm64AddDelta,
      Crypto.BlsG1Add.StandardImage.arm64SubDelta, Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset,
      Crypto.BlsFpSub.StandardImage.arm64ModulusOffset]
    bv_omega
  have ops : Crypto.BlsFpAdd.ARM64.Standard.Operands mid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem, l]; exact allowedLeft
    · rw [mem, r]; exact allowedRight
    · rw [mem, pool]; exact read_modulus c ctx .add
    · rw [mem, pool]; exact ctx.modulus .add
    · rw [mem, out]; exact allowedOut
    · rw [mem, l, place.left]; exact left
    · rw [mem, r, place.right]; exact right
  have outcome := Crypto.BlsFpAdd.ARM64.Standard.entry_serial s ops
  let words := Crypto.BlsFpAdd.addResidues (readWords s.mem (s.readReg64 .x0)) (readWords s.mem (s.readReg64 .x1))
  have repr : words.value = ((readWords s.mem (s.readReg64 .x0)).value + (readWords s.mem (s.readReg64 .x1)).value) % modulus := by
    refine (Crypto.BlsFpAdd.residues_reference _ _ ?_ ?_).trans ?_
    · rw [place.left]; exact left
    · rw [place.right]; exact right
    · rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words]
  have numeric : words.value = Operation.residue .add (operandValue (layout c.cpu) s.mem lhs) (operandValue (layout c.cpu) s.mem rhs) := by
    unfold operandValue
    rw [← place.left, ← place.right]
    exact repr
  exact finish_leaf c place numeric outcome.1 outcome.2.1 outcome.2.2.1 outcome.2.2.2.1 outcome.2.2.2.2 (add_leaf_frame s)

private theorem sub_result {base : Word} {output : Fin 15} {lhs rhs : Operand} {s : Arm64.State}
    (c : Invocation base) (place : AtChild base (layout c.cpu) ⟨.sub, output, lhs, rhs⟩ s)
    (ctx : Context base c.cpu s)
    (left : operandValue (layout c.cpu) s.mem lhs < modulus)
    (right : operandValue (layout c.cpu) s.mem rhs < modulus) :
    ChildResult (layout c.cpu) ⟨.sub, output, lhs, rhs⟩ s (runDecoded Crypto.BlsFpSub.ARM64.Standard.fullCode s) := by
  let mid := runDecoded Crypto.BlsFpSub.ARM64.Standard.entryMoves s
  have effects := Crypto.BlsFpSub.ARM64.Standard.prefix_effect s
  obtain ⟨out, l, r, link, mem, stack, live, pc⟩ := effects
  obtain ⟨allowedLeft, allowedRight, allowedOut⟩ := input_registers c place ctx
  have pool : Crypto.BlsFpSub.ARM64.Standard.constantAddr mid = (constantPool base .sub).base := by
    unfold Crypto.BlsFpSub.ARM64.Standard.constantAddr mid
    rw [pc, place.pc]
    simp only [delta, constantPool, Crypto.BlsG1Add.StandardImage.arm64AddDelta,
      Crypto.BlsG1Add.StandardImage.arm64SubDelta, Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset,
      Crypto.BlsFpSub.StandardImage.arm64ModulusOffset]
    bv_omega
  have ops : Crypto.BlsFpSub.ARM64.Standard.Operands mid := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mem, l]; exact allowedLeft
    · rw [mem, r]; exact allowedRight
    · rw [mem, pool]; exact read_modulus c ctx .sub
    · rw [mem, pool]; exact ctx.modulus .sub
    · rw [mem, out]; exact allowedOut
  have outcome := Crypto.BlsFpSub.ARM64.Standard.entry_serial s ops
  let words := Crypto.BlsFpSub.subtractResidues (readWords s.mem (s.readReg64 .x0)) (readWords s.mem (s.readReg64 .x1))
  have repr : words.value = ((readWords s.mem (s.readReg64 .x0)).value + modulus - (readWords s.mem (s.readReg64 .x1)).value) % modulus := by
    refine (Crypto.BlsFpSub.residues_reference _ _ ?_ ?_).trans ?_
    · rw [place.left]; exact left
    · rw [place.right]; exact right
    · rw [Crypto.BlsFpSub.reference, ofLE_words, ofLE_words]
  have numeric : words.value = Operation.residue .sub (operandValue (layout c.cpu) s.mem lhs) (operandValue (layout c.cpu) s.mem rhs) := by
    unfold operandValue
    rw [← place.left, ← place.right]
    exact repr
  exact finish_leaf c place numeric outcome.1 outcome.2.1 outcome.2.2.1 outcome.2.2.2.1 outcome.2.2.2.2 (sub_leaf_frame s)

private theorem mul_result {base : Word} {output : Fin 15} {lhs rhs : Operand} {s : Arm64.State}
    (c : Invocation base) (place : AtChild base (layout c.cpu) ⟨.mul, output, lhs, rhs⟩ s)
    (ctx : Context base c.cpu s)
    (right : operandValue (layout c.cpu) s.mem rhs < modulus) :
    ChildResult (layout c.cpu) ⟨.mul, output, lhs, rhs⟩ s (runDecoded Crypto.BlsFpMul.ARM64.stagedCode s) := by
  obtain ⟨words, numeric, stored, returned, stack, live, zero, r19, r20, r21, _⟩ :=
    Crypto.BlsFpMul.ARM64.staged_serial s (mul_operands c place rfl ctx right)
  rw [tight_table, tight_table, place.left, place.right] at numeric
  refine child_result (stage := ⟨.mul, output, lhs, rhs⟩) (start := s)
    (finish := runDecoded Crypto.BlsFpMul.ARM64.stagedCode s) (mem := Crypto.BlsFpMul.ARM64.frameMemory s)
    (layout_valid c) place.output numeric stored ?_ ?_ ?_ returned live
    ⟨r19.trans place.pointers.first, r20.trans place.pointers.second, r21.trans place.pointers.dst, stack.trans place.pointers.work⟩ zero
  · intro p outside
    have away := caller_outside_delta _ (spill_valid c) p outside
    have frame := frame_at c place
    unfold Crypto.BlsFpMul.ARM64.frameMemory
    change 8 * 4 ≤ (p - (layout c.cpu).spill.base).toNat at away
    rw [← frame] at away
    exact writeWords_outside _ _ _ _ p away
  · exact writeWords_perm _ _ _ _
  · exact writeWords_canRead _ _ _ _


theorem run_child {base : Word} {stage : Stage} {s : Arm64.State}
    (c : Invocation base) (place : AtChild base (layout c.cpu) stage s)
    (ctx : Context base c.cpu s)
    (left : operandValue (layout c.cpu) s.mem stage.left < modulus)
    (right : operandValue (layout c.cpu) s.mem stage.right < modulus) :
    ChildResult (layout c.cpu) stage s (runDecoded (childCode stage.operation) s) := by
  rcases stage with ⟨op, output, lhs, rhs⟩
  cases op with
  | add => exact add_result c place ctx left right
  | sub => exact sub_result c place ctx left right
  | mul => exact mul_result c place ctx right

end Crypto.BlsG1Add.Standard.ARM64
