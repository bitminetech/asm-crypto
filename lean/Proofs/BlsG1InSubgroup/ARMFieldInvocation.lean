import Proofs.BlsG1InSubgroup.ARMFieldMemory

set_option maxRecDepth 14000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline

structure FieldAlignment (s : State) : Prop where
  output : (s.readReg64 .x2).toNat % 8 = 0
  left : (s.readReg64 .x0).toNat % 8 = 0
  right : (s.readReg64 .x1).toNat % 8 = 0
  stack : s.spAligned = true
  ret : (s.readReg64 .lr).toNat % 4 = 0

namespace FieldMul

open Crypto.BlsFpMul (negInverse)
open Crypto.BlsFpMul.ARM64 (frameAddress tableInput)
open Crypto.BlsFpMul.ARM64.StandardCall
open Crypto.BlsFpNeg (modulus modulusWords)

structure Resources (base : Word) (initial current : State) : Prop where
  code : (wrapperImageAt base .product).CodeLoaded current.mem
  imageValid : (imageRegion (productBase base)).Valid
  imageAway : (fullStack initial).Disjoint (imageRegion (productBase base))
  constantsValid : (modulusRegion (productBase base)).Valid
  constantsAway : (fullStack initial).Disjoint (modulusRegion (productBase base))
  constantsRead : ∀ a, (modulusRegion (productBase base)).Contains a → current.mem.canRead a 1 = true
  modulusBytes : tableInput current.mem (modulusRegion (productBase base)).base = modulusWords
  inverseBytes : current.mem.read64 ((modulusRegion (productBase base)).base + 48#64) = BitVec.ofNat 64 negInverse

def invocation {base : Word} {step : FieldStep} {site : Nat} {initial current entered : State}
    (entry : FieldEntered step site base current entered) (mul : step.add = false)
    (live : current.status = .Running) (mem : FieldMemoryAtEntry initial entered)
    (resources : Resources base initial current) (align : FieldAlignment entered)
    (canonical : (tableInput entered.mem (rightAddr entered)).value < modulus) :
    Call (productBase base) where
  cpu := entered
  pc := by rw [entry.pc, mul]; rfl
  live := entry.live.trans live
  codeLoaded := by rw [entry.mem]; exact resources.code
  codeExtent := resources.imageValid
  constantsExtent := resources.constantsValid
  constantsMatch := by rw [entry.mem]; exact resources.modulusBytes
  inverseMatch := by rw [entry.mem]; exact resources.inverseBytes
  valid := canonical
  resultExtent := mem.resultValid
  leftExtent := mem.leftValid
  rightExtent := mem.rightValid
  stackExtent := mem.stackValid
  codeDisjoint := fun p h => resources.imageAway p ⟨mem.outputWithin p h.1, h.2⟩
  constantsDisjoint := fun p h => resources.constantsAway p ⟨mem.outputWithin p h.1, h.2⟩
  leftDisjoint := mem.resultLeft
  rightDisjoint := mem.resultRight
  stackCode := fun p h => resources.imageAway p ⟨mem.stackWithin p h.1, h.2⟩
  stackConstants := fun p h => resources.constantsAway p ⟨mem.stackWithin p h.1, h.2⟩
  stackLeft := mem.stackLeft
  stackRight := mem.stackRight
  stackOutput := mem.stackOutput
  alignedResult := align.output
  alignedLeft := align.left
  alignedRight := align.right
  alignedStack := by
    apply BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp align.stack)
    decide
  alignedReturn := align.ret
  readLeft := mem.readLeft
  readRight := mem.readRight
  readConstants := by rw [entry.mem]; exact resources.constantsRead
  writeResult := mem.writeOutput
  readStack := mem.readStack
  writeStack := mem.writeStack

end FieldMul

namespace FieldAdd

open Crypto.BlsFpAdd.ARM64.Standard
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure Resources (base : Word) (initial current : State) : Prop where
  code : (wrapperImageAt base .sum).CodeLoaded current.mem
  imageValid : (imageRegion (sumBase base)).Valid
  imageAway : (fullStack initial).Disjoint (imageRegion (sumBase base))
  constantsValid : (modulusRegion (sumBase base)).Valid
  constantsAway : (fullStack initial).Disjoint (modulusRegion (sumBase base))
  constantsRead : ∀ a, (modulusRegion (sumBase base)).Contains a → current.mem.canRead a 1 = true
  constantsAligned : (modulusRegion (sumBase base)).base.toNat % 8 = 0
  modulusBytes : readWords current.mem (modulusRegion (sumBase base)).base = modulusWords

def invocation {base : Word} {step : FieldStep} {site : Nat} {initial current entered : State}
    (entry : FieldEntered step site base current entered) (add : step.add = true)
    (live : current.status = .Running) (mem : FieldMemoryAtEntry initial entered)
    (resources : Resources base initial current) (align : FieldAlignment entered)
    (canonicalLeft : (readWords entered.mem (leftAddr entered)).value < modulus)
    (canonicalRight : (readWords entered.mem (rightAddr entered)).value < modulus) :
    Call (sumBase base) where
  cpu := entered
  pc := by rw [entry.pc, add]; rfl
  live := entry.live.trans live
  standardCode := by rw [entry.mem]; exact resources.code
  codeExtent := resources.imageValid
  constantsExtent := resources.constantsValid
  constantsMatch := by rw [entry.mem]; exact resources.modulusBytes
  leftValid := canonicalLeft
  rightValid := canonicalRight
  resultExtent := mem.resultValid
  leftExtent := mem.leftValid
  rightExtent := mem.rightValid
  resultLeftDisjoint := mem.resultLeft
  resultRightDisjoint := mem.resultRight
  codeDisjoint := fun p h => resources.imageAway p ⟨mem.outputWithin p h.1, h.2⟩
  constantsDisjoint := fun p h => resources.constantsAway p ⟨mem.outputWithin p h.1, h.2⟩
  alignedResult := align.output
  alignedLeft := align.left
  alignedRight := align.right
  alignedConstants := resources.constantsAligned
  alignedStack := align.stack
  alignedReturn := align.ret
  readLeft := mem.readLeft
  readRight := mem.readRight
  readConstants := by rw [entry.mem]; exact resources.constantsRead
  writeResult := mem.writeOutput

end FieldAdd

end Crypto.BlsG1InSubgroup.ARM64
