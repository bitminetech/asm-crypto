import Proofs.BlsFp12Frobenius.ARMGeometry

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFp6Mul.ARM64 (packed_words)
open Crypto.Kzg.FrMul (pack)

structure MultiplyReady (base : Word) (initial curr : Arm64.State) (i : Fin 6) : Prop where
  pc : curr.pc = multiplyBase base
  live : curr.status = .Running
  placed : (Image.multiply.program base).CodeLoaded curr.mem
  dst : curr.readReg64 .x2 = laneAddr (output initial) i
  src : curr.readReg64 .x0 = scratch initial
  factor : curr.readReg64 .x1 = laneAddr (powers base).base (degree i)
  stack : curr.sp = scratch initial
  link : (curr.readReg64 .lr).toNat % 4 = 0
  read : ∀ p, initial.mem.canRead p 1 = true → curr.mem.canRead p 1 = true
  write : ∀ p, initial.mem.canWrite p 1 = true → curr.mem.canWrite p 1 = true
  conjugate : (readFp2 curr.mem (scratch initial)).canonical
  factorValue : readFp2 curr.mem (laneAddr (powers base).base (degree i)) = table (degree i)
  modulus : pack (BlsFp2Mul.ARM64.readWords curr.mem (constants base).base 6) = BlsFpNeg.modulus
  inverse : curr.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  square : pack (BlsFp2Mul.ARM64.readWords curr.mem (squared base).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus

def multiply_args {base : Word} (c : Invocation base) {s : Arm64.State} (i : Fin 6)
    (ready : MultiplyReady base c.cpu s i) : BlsFp2MulStandard.ARM64.Invocation (multiplyBase base) := by
  have areaD : BlsFp2MulStandard.ARM64.result s = fp2Region (laneAddr (output c.cpu) i) := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [ready.dst]; rfl
  have areaA : BlsFp2MulStandard.ARM64.left s = work c.cpu := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [ready.src, work_region]; rfl
  have areaB : BlsFp2MulStandard.ARM64.right s = fp2Region (laneAddr (powers base).base (degree i)) := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [ready.factor]; rfl
  have below := child_allocated ready.stack
  have outputHeld := lane_inside c.outputValid i
  have factorHeld := powers_inside c (degree i)
  have factorCanonical : (readFp2 s.mem (laneAddr (powers base).base (degree i))).canonical := by
    rw [ready.factorValue]
    exact table_canonical (degree i)
  have alignment : BlsFp2Mul.ARM64.allocated s &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change _ &&& (2^4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change (s.sp - 384#64).toNat % 16 = 0
    rw [ready.stack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
    rw [show (384#64).toNat = 384 by decide, Nat.add_mod, c.workAligned]
  refine {
    cpu := s
    pc := ready.pc
    running := ready.live
    codeLoaded := ready.placed
    codeValid := c.codeValid .multiply
    constantsValid := c.tablesValid .modulus
    squaredValid := c.tablesValid .squared
    leftValid := by rw [areaA]; exact work_valid c
    rightValid := by rw [areaB]; exact powers_valid c _
    resultValid := by rw [areaD]; exact lane_valid c.outputValid _
    stackValid := by rw [below]; exact child_valid c
    leftAlias := (by rw [areaD, areaA]; exact fun p h => c.stackOutput p ⟨work_inside c p h.2, outputHeld p h.1⟩)
    rightAlias := (by rw [areaD, areaB]; exact fun p h => c.outputTable .powers p ⟨outputHeld p h.1, factorHeld p h.2⟩)
    stackCode := by rw [below]; exact fun p h => c.stackCode .multiply p ⟨child_inside c p h.1, h.2⟩
    stackConstant := by rw [below]; exact fun p h => c.stackTable .modulus p ⟨child_inside c p h.1, h.2⟩
    stackSquared := by rw [below]; exact fun p h => c.stackTable .squared p ⟨child_inside c p h.1, h.2⟩
    stackLeft := by rw [below, areaA]; exact child_work c
    stackRight := by rw [below, areaB]; exact fun p h => c.stackTable .powers p ⟨child_inside c p h.1, factorHeld p h.2⟩
    stackOutput := by rw [below, areaD]; exact fun p h => c.stackOutput p ⟨child_inside c p h.1, outputHeld p h.2⟩
    outputCode := by rw [areaD]; exact fun p h => c.outputCode .multiply p ⟨outputHeld p h.1, h.2⟩
    outputConstants := by rw [areaD]; exact fun p h => c.outputTable .modulus p ⟨outputHeld p h.1, h.2⟩
    outputSquared := by rw [areaD]; exact fun p h => c.outputTable .squared p ⟨outputHeld p h.1, h.2⟩
    stackAlignment := alignment
    resultAlignment := by rw [areaD]; exact lane_aligned c.outputAligned _
    leftAlignment := by
      rw [areaA, work_base]
      rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), c.workAligned]
    rightAlignment := by rw [areaB]; exact lane_aligned c.powersAligned _
    linkAlignment := ready.link
    readLeft := by rw [areaA]; exact fun p h => ready.read p (c.readStack p (work_inside c p h))
    readRight := by rw [areaB]; exact fun p h => ready.read p (c.readTable .powers p (factorHeld p h))
    readPool := fun p h => ready.read p (c.readTable .modulus p h)
    readSquare := fun p h => ready.read p (c.readTable .squared p h)
    writeOutput := by rw [areaD]; exact fun p h => ready.write p (c.writeOutput p (outputHeld p h))
    readStack := by rw [below]; exact fun p h => ready.read p (c.readStack p (child_inside c p h))
    writeStack := by rw [below]; exact fun p h => ready.write p (c.writeStack p (child_inside c p h))
    leftLow := by rw [packed_words, areaA, work_base]; exact ready.conjugate.1
    leftHigh := by rw [packed_words, areaA, work_base]; exact ready.conjugate.2
    rightLow := by rw [packed_words, areaB]; exact factorCanonical.1
    rightHigh := by rw [packed_words, areaB]; exact factorCanonical.2
    modulusValue := ready.modulus
    inverseValue := ready.inverse
    squareValue := ready.square
  }

end Crypto.BlsFp12Frobenius.ARM64
