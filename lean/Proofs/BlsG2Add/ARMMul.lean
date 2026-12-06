import Proofs.BlsG2Add.ARMWindows
import Proofs.BlsFp6Mul.ARMLeafMul

set_option autoImplicit false

namespace Crypto.BlsG2Add.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients encoded_representation)
open Crypto.BlsFp6Mul.ARM64.LeafMul (full_serial)
open Crypto.BlsG2Double (Pair residue bytes_value square_reference)
open Crypto.Kzg.FrMul (pack)
open Crypto.Poly1305.ARM64 (Replay)

def multiply_inputs {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (different : a ≠ b)
    (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.mul, i, a, b⟩ s)
    (canA : reduced (operandValue (layout c.cpu) s.mem a)) (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    Crypto.BlsFp6Mul.ARM64.LeafMul.Invocation (doubleBase base + BitVec.ofInt 64 (BlsG2Double.ARM64.Callee.delta .mul)) := by
  let address := doubleBase base + BitVec.ofInt 64 (BlsG2Double.ARM64.Callee.delta .mul)
  have operation : (Stage.mk .mul i a b).callee = .mul := by
    simp [Stage.callee, different]
  have pc : s.pc = address := by
    have actual := go.pc
    rw [operation] at actual
    exact actual.trans (callee_location base .mul).symm
  have d : s.readReg64 .x0 = (workSlot (layout c.cpu) i).base := go.output
  have x : s.readReg64 .x1 = (operandRegion (layout c.cpu) a).base := go.left
  have y : s.readReg64 .x2 = (operandRegion (layout c.cpu) b).base := go.right (by rw [operation]; decide)
  have child := child_allocated c go.pointers.work
  have areaD : BlsFp2Mul.ARM64.result s = workSlot (layout c.cpu) i := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [d]
    rfl
  have areaA : BlsFp2Mul.ARM64.left s = operandRegion (layout c.cpu) a := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x]
    cases a <;> rfl
  have areaB : BlsFp2Mul.ARM64.right s = operandRegion (layout c.cpu) b := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [y]
    cases b <;> rfl
  have aBounds : BlsFp2Mul.ARM64.values s.mem ((operandRegion (layout c.cpu) a).base) = operandValue (layout c.cpu) s.mem a :=
    packed_coefficients _ _
  have bBounds : BlsFp2Mul.ARM64.values s.mem ((operandRegion (layout c.cpu) b).base) = operandValue (layout c.cpu) s.mem b :=
    packed_coefficients _ _
  refine {
    cpu := s
    pc := pc
    running := go.running
    codeLoaded := placed (Image.ofCallee .mul)
    codeValid := c.codeValid (Image.ofCallee .mul)
    constantsValid := c.poolValid
    squaredValid := c.squaredValid
    leftValid := areaA.symm ▸ operand_valid c a
    rightValid := areaB.symm ▸ operand_valid c b
    resultValid := areaD.symm ▸ workSlot_valid (layout_valid c) i
    stackValid := child.symm ▸ spill_valid c
    leftAlias := ?_
    rightAlias := ?_
    stackCode := ?_
    stackConstant := ?_
    stackSquared := ?_
    stackLeft := by rw [child, areaA]; exact operand_spill c a
    stackRight := by rw [child, areaB]; exact operand_spill c b
    stackOutput := by rw [child, areaD]; exact operand_spill c (.temporary i)
    outputCode := by rw [areaD]; exact result_code c i (Image.ofCallee .mul)
    outputConstants := by rw [areaD]; exact result_constants c i
    outputSquared := by rw [areaD]; exact result_squared c i
    stackAlignment := child_alignment c go.pointers.work
    resultAlignment := by rw [areaD]; exact area_aligned c (.temporary i)
    leftAlignment := by rw [areaA]; exact area_aligned c a
    rightAlignment := by rw [areaB]; exact area_aligned c b
    linkAlignment := go.link
    readLeft := by rw [areaA]; exact area_read c ctx a
    readRight := by rw [areaB]; exact area_read c ctx b
    readPool := fun p h => ctx.readable p 1 (c.readPool p h)
    readSquare := fun p h => ctx.readable p 1 (c.readSquared p h)
    writeOutput := by rw [areaD]; exact area_write c ctx i
    readStack := by rw [child]; exact fun p h => ctx.readable p 1 (c.readStack p (spill_inside c p h))
    writeStack := by rw [child]; exact fun p h => ctx.writable p 1 (c.writeStack p (spill_inside c p h))
    leftLow := ?_
    leftHigh := ?_
    rightLow := ?_
    rightHigh := ?_
    modulusValue := by
      change pack (BlsFp2Mul.ARM64.readWords s.mem (constantPool base).base 6) = _
      rw [packed_words, ctx.modulus, BlsFpNeg.modulusWords_value]
    inverseValue := ctx.inverse
    squareValue := ctx.squared
  }
  · rw [areaD, areaA]; exact area_alias c i a
  · rw [areaD, areaB]; exact area_alias c i b
  · rw [child]; exact fun p both => c.stackCode (Image.ofCallee .mul) p ⟨spill_inside c p both.1, both.2⟩
  · rw [child]; exact fun p both => c.stackPool p ⟨spill_inside c p both.1, both.2⟩
  · rw [child]; exact fun p both => c.stackSquared p ⟨spill_inside c p both.1, both.2⟩
  · rw [areaA]
    exact (congrArg (fun pair : Pair => pair.1 < BlsFpNeg.modulus) aBounds).mpr canA.1
  · rw [areaA]
    exact (congrArg (fun pair : Pair => pair.2 < BlsFpNeg.modulus) aBounds).mpr canA.2
  · rw [areaB]
    exact (congrArg (fun pair : Pair => pair.1 < BlsFpNeg.modulus) bBounds).mpr canB.1
  · rw [areaB]
    exact (congrArg (fun pair : Pair => pair.2 < BlsFpNeg.modulus) bBounds).mpr canB.2

attribute [local irreducible] runDecoded

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
theorem multiply_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (different : a ≠ b) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.mul, i, a, b⟩ s)
    (canA : reduced (operandValue (layout c.cpu) s.mem a)) (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    let out := runDecoded BlsFp2Mul.ARM64.code s
    ∃ events, LinkedExecution base s events out ∧
      StageEffect (layout c.cpu) ⟨.mul, i, a, b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI s out ∧
      Replay ((Image.ofCallee .mul).program base) s BlsFp2Mul.ARM64.code events out := by
  let child := multiply_inputs c i a b different placed ctx go canA canB
  have operation : (Stage.mk .mul i a b).callee = .mul := by
    simp [Stage.callee, different]
  have cpu : child.cpu = s := rfl
  obtain ⟨answer, ret, live, abi, frame⟩ := full_serial child
  change BlsFp2Mul.ARM64.values (runDecoded BlsFp2Mul.ARM64.code s).mem (s.readReg64 .x0) =
    BlsFp2Mul.reference (BlsFp2Mul.ARM64.encoded s.mem (s.readReg64 .x1))
      (BlsFp2Mul.ARM64.encoded s.mem (s.readReg64 .x2)) at answer
  rw [packed_coefficients, ← product_reference, encoded_representation, encoded_representation,
    go.output, go.left, go.right (by rw [operation]; decide)] at answer
  obtain ⟨events, replay⟩ :=
    BlsFp2Mul.ARM64.path_of_running child.pc (placed (Image.ofCallee .mul)) live
  have trace : Replay ((Image.ofCallee .mul).program base) s BlsFp2Mul.ARM64.code events
      (runDecoded BlsFp2Mul.ARM64.code s) := replay
  refine ⟨events, replay_linked trace BlsFp2Mul.ARM64.allowedCode, ⟨answer, ?_⟩, ret, live, abi, trace⟩
  intro p spill written
  apply frame p
  · change ¬(⟨s.readReg64 .x0, 96⟩ : Region).Contains p
    exact go.output.symm ▸ written
  · change ¬(BlsFp2Mul.ARM64.stackRegion s).Contains p
    rwa [child_allocated c go.pointers.work]

end Crypto.BlsG2Add.ARM64
