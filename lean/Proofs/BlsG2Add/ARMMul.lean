import Proofs.BlsG2Add.ARMWindows
import Proofs.BlsFp6Mul.ARMLeafMul
import Proofs.BlsFp2MulStandard.ARMFinish
import Proofs.BlsPsi.ARMMulChild

set_option autoImplicit false

namespace Crypto.BlsG2Add.ARM64

open Crypto.BlsG2Double (Callee residue pointRegion Pair bytes_value square_reference)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients encoded_representation)
namespace Mul
export Crypto.BlsFp2MulStandard.ARM64 (Invocation result left right stackRegion code full_serial path_of_running allowedCode)
export Crypto.BlsFp2Mul.ARM64 (values)
end Mul
open Crypto.Kzg.FrMul (pack)
open Crypto.Poly1305.ARM64 (Replay)

def multiply_inputs {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (different : a ≠ b) (fresh : (⟨.mul, i, a, b⟩ : Stage).fresh)
    (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.mul, i, a, b⟩ s)
    (canA : reduced (operandValue (layout c.cpu) s.mem a)) (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    Mul.Invocation (doubleBase base + BitVec.ofInt 64 BlsG2Double.arm64MulDelta) := by
  let address := doubleBase base + BitVec.ofInt 64 BlsG2Double.arm64MulDelta
  have operation : Stage.callee ⟨.mul, i, a, b⟩ = .mul := by
    simp [Stage.callee, different]
  have pc : s.pc = address := by simpa only [operation, BlsG2Double.ARM64.Callee.delta] using go.pc
  have d : s.readReg64 .x2 = (workSlot (layout c.cpu) i).base := by
    have h := go.output
    rwa [operation, if_neg (by decide : Callee.mul ≠ .square)] at h
  have x : s.readReg64 .x0 = (operandRegion (layout c.cpu) a).base := go.left
  have y : s.readReg64 .x1 = (operandRegion (layout c.cpu) b).base := go.right (by rw [operation]; decide)
  have child : Mul.stackRegion s = (layout c.cpu).spill :=
    child_allocated c go.pointers.work
  have areaD : Mul.result s = workSlot (layout c.cpu) i := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [d]
    rfl
  have areaA : Mul.left s = operandRegion (layout c.cpu) a := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [x]
    cases a <;> rfl
  have areaB : Mul.right s = operandRegion (layout c.cpu) b := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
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
    codeLoaded := placed (.child .mul)
    codeValid := c.codeValid (.child .mul)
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
    outputCode := by rw [areaD]; exact result_code c i (.child .mul)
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
  · rw [areaD, areaA]; exact area_separate c i a fresh.1
  · rw [areaD, areaB]; exact area_separate c i b fresh.2
  · rw [child]; exact fun p both => c.stackCode (.child .mul) p ⟨spill_inside c p both.1, both.2⟩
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
    (i : Fin 11) (a b : Operand) (different : a ≠ b) (fresh : (⟨.mul, i, a, b⟩ : Stage).fresh) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.mul, i, a, b⟩ s)
    (canA : reduced (operandValue (layout c.cpu) s.mem a)) (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    let out := runDecoded Mul.code s
    ∃ events, LinkedExecution base s events out ∧
      StageEffect (layout c.cpu) ⟨.mul, i, a, b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI s out ∧
      Replay ((Image.child .mul).program base) s Mul.code events out := by
  let child := multiply_inputs c i a b different fresh placed ctx go canA canB
  have cpu : child.cpu = s := rfl
  have effect := Crypto.BlsPsi.ARM64.mul_effect_at child
  rw [cpu] at effect
  have operation : Stage.callee ⟨.mul, i, a, b⟩ = .mul := by simp [Stage.callee, different]
  have dest : s.readReg64 .x2 = (workSlot (layout c.cpu) i).base := by
    have h := go.output
    rwa [operation, if_neg (by decide : Callee.mul ≠ .square)] at h
  obtain ⟨events, replay⟩ := Mul.path_of_running (by simpa only [cpu] using child.pc) (placed (.child .mul)) effect.live
  refine ⟨events, replay_linked (routine := (.child .mul)) replay Mul.allowedCode, ⟨?_, ?_⟩, effect.ret, effect.live, effect.abi, replay⟩
  · have answer := effect.value
    change (readFp2 (runDecoded Mul.code s).mem (s.readReg64 .x2)).values =
      Crypto.BlsFp6Mul.product (readFp2 s.mem (s.readReg64 .x0)).values (readFp2 s.mem (s.readReg64 .x1)).values at answer
    rwa [dest, go.left, go.right (by rw [operation]; decide)] at answer
  · intro p spill written
    apply effect.outside p
    · change ¬(⟨s.readReg64 .x2, 96⟩ : Region).Contains p
      simpa only [dest] using written
    · change ¬(Mul.stackRegion s).Contains p
      have region : Mul.stackRegion s = (layout c.cpu).spill := child_allocated c go.pointers.work
      rw [region]
      exact spill

end Crypto.BlsG2Add.ARM64
