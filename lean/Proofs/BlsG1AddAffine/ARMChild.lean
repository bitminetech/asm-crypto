import Proofs.BlsG1AddAffine.ARMDispatch
import Proofs.BlsFp2Mul.ScalarMemory

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000


namespace Crypto.BlsG1AddAffine.ARM64

open Crypto.BlsG1Double (Operation)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFpMul.ARM64 (TableReads tableInput)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion fieldValue read_field_agree)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells writeWords_perm writeWords_canRead)

attribute [local irreducible] runDecoded readWords Crypto.BlsFpNeg.Words.value

private theorem add_leaf_frame (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s (Crypto.BlsFpAdd.ARM64.execute s) :=
  Crypto.AES128CTR.ARM64.decoded_register_frame Crypto.AES128CTR.ARM64.nativeSaved Crypto.BlsFpAdd.ARM64.code s (by decide +kernel)

private theorem sub_leaf_frame (s : Arm64.State) :
    Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s (Crypto.BlsFpSub.ARM64.execute s) :=
  Crypto.AES128CTR.ARM64.decoded_register_frame Crypto.AES128CTR.ARM64.nativeSaved Crypto.BlsFpSub.ARM64.code s (by decide +kernel)

private theorem finish_leaf {base : Word} {stage : Stage} {s t : Arm64.State} {words : Words}
    (c : Invocation base) (place : AtChild base (layout c.cpu) stage s)
    (numeric : words.value = stage.operation.residue (operandValue (layout c.cpu) s.mem stage.left)
        (operandValue (layout c.cpu) s.mem stage.right))
    (stored : t.mem = writeWords s.mem (s.readReg64 .x0) words)
    (ret : t.pc = s.readReg64 .lr) (stack : t.sp = s.sp) (live : t.status = s.status)
    (saved : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s t) :
    ChildResult (layout c.cpu) stage s t := by
  have regs : Pointers (layout c.cpu) t := ⟨(saved.regs 20 (by decide)).trans place.pointers.first,
    (saved.regs 21 (by decide)).trans place.pointers.second,
    (saved.regs 19 (by decide)).trans place.pointers.dst, stack.trans place.pointers.work⟩
  exact child_result (stage := stage) (start := s) (finish := t) (mem := s.mem)
    (layout_valid c) place.output numeric stored (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ h => h) ret live regs

private theorem add_result {base : Word} {output : Fin 13} {lhs rhs : Operand} {s : Arm64.State}
    (c : Invocation base) (place : AtChild base (layout c.cpu) ⟨.add, output, lhs, rhs⟩ s)
    (ctx : Context base c.cpu s)
    (left : operandValue (layout c.cpu) s.mem lhs < modulus)
    (right : operandValue (layout c.cpu) s.mem rhs < modulus) :
    ChildResult (layout c.cpu) ⟨.add, output, lhs, rhs⟩ s (Crypto.BlsFpAdd.ARM64.execute s) := by
  have leftWord : (readWords s.mem (s.readReg64 .x1)).value < modulus := by rw [place.left]; exact left
  have rightWord : (readWords s.mem (s.readReg64 .x2)).value < modulus := by rw [place.right]; exact right
  obtain ⟨allowedLeft, allowedRight, allowedOut⟩ := input_registers c place ctx
  have pool : Crypto.BlsFpAdd.ARM64.constantAddr s = (constantPool base).base := by
    unfold Crypto.BlsFpAdd.ARM64.constantAddr
    rw [place.pc, BitVec.add_assoc]
    change base + (BitVec.ofInt 64 arm64AddDelta + 57352#64) = base + 52920#64
    rw [show BitVec.ofInt 64 arm64AddDelta + 57352#64 = 52920#64 by decide +kernel]
  have poolRead : Reads s.mem (Crypto.BlsFpAdd.ARM64.constantAddr s) := by
    rw [pool]; exact read_modulus c ctx
  have poolValue : readWords s.mem (Crypto.BlsFpAdd.ARM64.constantAddr s) = Crypto.BlsFpNeg.modulusWords := by
    rw [pool]; exact ctx.modulus
  let a := readWords s.mem (s.readReg64 .x1)
  let b := readWords s.mem (s.readReg64 .x2)
  let out := Crypto.BlsFpAdd.ARM64.execute s
  let words := Crypto.BlsFpAdd.addResidues a b
  have outcome : out.mem = writeWords s.mem (s.readReg64 .x0) words ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status :=
    Crypto.BlsFpAdd.ARM64.serial s
      ⟨allowedLeft, allowedRight, poolRead, poolValue, allowedOut, leftWord, rightWord⟩
  have repr : words.value = (a.value+b.value) % modulus := by
    refine (Crypto.BlsFpAdd.residues_reference a b leftWord rightWord).trans ?_
    rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words]
  have l : a.value = operandValue (layout c.cpu) s.mem lhs := by
    unfold a operandValue
    rw [place.left]
    rfl
  have r : b.value = operandValue (layout c.cpu) s.mem rhs := by
    unfold b operandValue
    rw [place.right]
    rfl
  have numeric : words.value = BlsG1Double.Operation.residue .add (operandValue (layout c.cpu) s.mem lhs)
      (operandValue (layout c.cpu) s.mem rhs) := by
    rw [← l, ← r]
    exact repr
  exact finish_leaf (t := out) (words := words) c place numeric outcome.1 outcome.2.1
    outcome.2.2.1 outcome.2.2.2 (add_leaf_frame s)

private theorem sub_result {base : Word} {output : Fin 13} {lhs rhs : Operand} {s : Arm64.State}
    (c : Invocation base) (place : AtChild base (layout c.cpu) ⟨.sub, output, lhs, rhs⟩ s)
    (ctx : Context base c.cpu s)
    (left : operandValue (layout c.cpu) s.mem lhs < modulus)
    (right : operandValue (layout c.cpu) s.mem rhs < modulus) :
    ChildResult (layout c.cpu) ⟨.sub, output, lhs, rhs⟩ s (Crypto.BlsFpSub.ARM64.execute s) := by
  have leftWord : (readWords s.mem (s.readReg64 .x1)).value < modulus := by rw [place.left]; exact left
  have rightWord : (readWords s.mem (s.readReg64 .x2)).value < modulus := by rw [place.right]; exact right
  obtain ⟨allowedLeft, allowedRight, allowedOut⟩ := input_registers c place ctx
  have pool : Crypto.BlsFpSub.ARM64.constantAddr s = (constantPool base).base := by
    unfold Crypto.BlsFpSub.ARM64.constantAddr
    rw [place.pc, BitVec.add_assoc]
    change base + (BitVec.ofInt 64 arm64SubDelta + 57208#64) = base + 52920#64
    rw [show BitVec.ofInt 64 arm64SubDelta + 57208#64 = 52920#64 by decide +kernel]
  have poolRead : Reads s.mem (Crypto.BlsFpSub.ARM64.constantAddr s) := by
    rw [pool]; exact read_modulus c ctx
  have poolValue : readWords s.mem (Crypto.BlsFpSub.ARM64.constantAddr s) = Crypto.BlsFpNeg.modulusWords := by
    rw [pool]; exact ctx.modulus
  let a := readWords s.mem (s.readReg64 .x1)
  let b := readWords s.mem (s.readReg64 .x2)
  let out := Crypto.BlsFpSub.ARM64.execute s
  let words := Crypto.BlsFpSub.subtractResidues a b
  have outcome : out.mem = writeWords s.mem (s.readReg64 .x0) words ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status :=
    Crypto.BlsFpSub.ARM64.serial s
      ⟨allowedLeft, allowedRight, poolRead, poolValue, allowedOut⟩
  have repr : words.value = (a.value+modulus-b.value) % modulus := by
    refine (Crypto.BlsFpSub.residues_reference a b leftWord rightWord).trans ?_
    rw [Crypto.BlsFpSub.reference, ofLE_words, ofLE_words]
  have l : a.value = operandValue (layout c.cpu) s.mem lhs := by
    unfold a operandValue
    rw [place.left]
    rfl
  have r : b.value = operandValue (layout c.cpu) s.mem rhs := by
    unfold b operandValue
    rw [place.right]
    rfl
  have numeric : words.value = BlsG1Double.Operation.residue .sub (operandValue (layout c.cpu) s.mem lhs)
      (operandValue (layout c.cpu) s.mem rhs) := by
    rw [← l, ← r]
    exact repr
  exact finish_leaf (t := out) (words := words) c place numeric outcome.1 outcome.2.1
    outcome.2.2.1 outcome.2.2.2 (sub_leaf_frame s)

private theorem mul_result {base : Word} {output : Fin 13} {lhs rhs : Operand} {s : Arm64.State}
    (c : Invocation base) (place : AtChild base (layout c.cpu) ⟨.mul, output, lhs, rhs⟩ s)
    (ctx : Context base c.cpu s)
    (right : operandValue (layout c.cpu) s.mem rhs < modulus) :
    ChildResult (layout c.cpu) ⟨.mul, output, lhs, rhs⟩ s (runDecoded Crypto.BlsFpMul.ARM64.code s) := by
  obtain ⟨words, numeric, stored, returned, stack, live, keeps19, keeps20, keeps21, _⟩ :=
    Crypto.BlsFpMul.ARM64.serial s (mul_operands c place rfl ctx right)
  rw [tight_table, tight_table, place.left, place.right] at numeric
  refine child_result (stage := ⟨.mul, output, lhs, rhs⟩) (start := s)
    (finish := runDecoded Crypto.BlsFpMul.ARM64.code s) (mem := Crypto.BlsFpMul.ARM64.frameMemory s)
    (layout_valid c) place.output numeric stored ?_ ?_ ?_ returned live
    ⟨keeps20.trans place.pointers.first, keeps21.trans place.pointers.second, keeps19.trans place.pointers.dst, stack.trans place.pointers.work⟩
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

end Crypto.BlsG1AddAffine.ARM64
