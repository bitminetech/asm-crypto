import Proofs.BlsFp6Mul.ARMBoundary
import Proofs.BlsFp6Mul.ARMWordValue

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.Kzg.FrMul (pack)
open Crypto.Poly1305.ARM64 (Replay)

def multiply_inputs {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 8) (a b : Operand)
    (placed : Loaded base s) (ctx : Context base c.cpu s)
    (go : Located base c.cpu s ⟨i, .multiply a b⟩)
    (canA : reduced (read (layout c.cpu) s.mem a)) (canB : reduced (read (layout c.cpu) s.mem b)) :
    LeafMul.Invocation (base + BitVec.ofInt 64 arm64MulDelta) := by
  let callee := base + BitVec.ofInt 64 arm64MulDelta
  have pc : s.pc = callee := go.pc
  have d : s.readReg64 .x0 = workAddress (layout c.cpu) i := go.output
  have x : s.readReg64 .x1 = a.resolve (layout c.cpu) := go.first
  have y : s.readReg64 .x2 = b.resolve (layout c.cpu) := go.second b rfl
  have child := child_allocated c go.stack
  have areaD : BlsFp2Mul.ARM64.result s = fp2Region (workAddress (layout c.cpu) i) := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [d]
    rfl
  have areaA : BlsFp2Mul.ARM64.left s = fp2Region (a.resolve (layout c.cpu)) := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x]
    rfl
  have areaB : BlsFp2Mul.ARM64.right s = fp2Region (b.resolve (layout c.cpu)) := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [y]
    rfl
  have aBounds : BlsFp2Mul.ARM64.values s.mem (a.resolve (layout c.cpu)) = read (layout c.cpu) s.mem a :=
    packed_coefficients _ _
  have bBounds : BlsFp2Mul.ARM64.values s.mem (b.resolve (layout c.cpu)) = read (layout c.cpu) s.mem b :=
    packed_coefficients _ _
  refine {
    cpu := s
    pc := pc
    running := go.live
    codeLoaded := placed.images .multiply
    codeValid := c.codeValid .multiply
    constantsValid := c.constantsValid
    squaredValid := c.squaredValid
    leftValid := areaA.symm ▸ operand_valid (layout_valid c) a
    rightValid := areaB.symm ▸ operand_valid (layout_valid c) b
    resultValid := areaD.symm ▸ operand_valid (layout_valid c) (.scratch i)
    stackValid := child.symm ▸ child_valid c
    leftAlias := ?_
    rightAlias := ?_
    stackCode := ?_
    stackConstant := ?_
    stackSquared := ?_
    stackLeft := by rw [child, areaA]; exact child_separate c a
    stackRight := by rw [child, areaB]; exact child_separate c b
    stackOutput := by rw [child, areaD]; exact child_separate c (.scratch i)
    outputCode := by rw [areaD]; exact result_code c i .multiply
    outputConstants := by rw [areaD]; exact result_constants c i
    outputSquared := by rw [areaD]; exact result_squared c i
    stackAlignment := child_alignment c go.stack
    resultAlignment := by rw [areaD]; exact area_aligned c (.scratch i)
    leftAlignment := by rw [areaA]; exact area_aligned c a
    rightAlignment := by rw [areaB]; exact area_aligned c b
    linkAlignment := go.link
    readLeft := by rw [areaA]; exact area_read c ctx a
    readRight := by rw [areaB]; exact area_read c ctx b
    readPool := fun p h => ctx.readable p 1 (c.readConstants p h)
    readSquare := fun p h => ctx.readable p 1 (c.readSquared p h)
    writeOutput := by rw [areaD]; exact area_write c ctx i
    readStack := by rw [child]; exact fun p h => ctx.readable p 1 (c.readStack p (child_inside c p h))
    writeStack := by rw [child]; exact fun p h => write_ok ctx p 1 (c.writeStack p (child_inside c p h))
    leftLow := ?_
    leftHigh := ?_
    rightLow := ?_
    rightHigh := ?_
    modulusValue := ctx.modulus
    inverseValue := ctx.inverse
    squareValue := ctx.square
  }
  · rw [areaD, areaA]; exact area_alias c i a
  · rw [areaD, areaB]; exact area_alias c i b
  · rw [child]; exact fun p both => c.stackCode .multiply p ⟨child_inside c p both.1, both.2⟩
  · rw [child]; exact fun p both => c.stackConstants p ⟨child_inside c p both.1, both.2⟩
  · rw [child]; exact fun p both => c.stackSquared p ⟨child_inside c p both.1, both.2⟩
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
    (i : Fin 8) (a b : Operand) (placed : Loaded base s) (ctx : Context base c.cpu s)
    (go : Located base c.cpu s ⟨i, .multiply a b⟩)
    (canA : reduced (read (layout c.cpu) s.mem a)) (canB : reduced (read (layout c.cpu) s.mem b)) :
    let out := runDecoded BlsFp2Mul.ARM64.code s
    ∃ events, LinkedExecution base s events out ∧
      Step (layout c.cpu) ⟨i, .multiply a b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI s out ∧
      Replay (Image.multiply.program base) s BlsFp2Mul.ARM64.code events out := by
  let callee := base + BitVec.ofInt 64 arm64MulDelta
  let child := multiply_inputs c i a b placed ctx go canA canB
  have cpu : child.cpu = s := rfl
  obtain ⟨answer, ret, live, abi, frame⟩ := LeafMul.full_serial child
  change BlsFp2Mul.ARM64.values (runDecoded BlsFp2Mul.ARM64.code s).mem (s.readReg64 .x0) =
    BlsFp2Mul.reference (BlsFp2Mul.ARM64.encoded s.mem (s.readReg64 .x1))
      (BlsFp2Mul.ARM64.encoded s.mem (s.readReg64 .x2)) at answer
  rw [packed_coefficients, ← product_reference, encoded_representation, encoded_representation,
    go.output, go.first, go.second b rfl] at answer
  obtain ⟨events, replay⟩ :=
    BlsFp2Mul.ARM64.path_of_running (show s.pc = callee from go.pc) (placed.images .multiply) live
  have trace : Replay (Image.multiply.program base) s BlsFp2Mul.ARM64.code events
      (runDecoded BlsFp2Mul.ARM64.code s) := replay
  refine ⟨events, replay_linked trace BlsFp2Mul.ARM64.allowedCode, ⟨answer, ?_⟩, ret, live, abi, trace⟩
  intro p spill written
  apply frame p
  · change ¬(⟨s.readReg64 .x0, 96⟩ : Region).Contains p
    exact go.output.symm ▸ written
  · change ¬(BlsFp2Mul.ARM64.stackRegion s).Contains p
    rwa [child_allocated c go.stack]

end Crypto.BlsFp6Mul.ARM64
