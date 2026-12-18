import Proofs.BlsHashToG2.Area
import Proofs.BlsG2Affine.ARMPaired

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Affine.ARM64.HashCaller

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsHashToG2 (Area area canonical_point)
open Crypto.BlsG2Double (pointRegion readPoint)


/-- Stable installation of the child program, constants and access rights. -/
structure Install (base : BitVec 64) (cpu : Arm64.State) : Prop where
  alignedPC : base.toNat % 4 = 0
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  mulPoolValid : (mulPool base).Valid
  validSquare : (mulConstants base).Valid
  exponentValid : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  exponentAligned : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base.toNat % 8 = 0
  oneValid : (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  modulusValid : (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  inverseAddValid : (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).Valid
  squarePoolValid : ∀ op, (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).Valid
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬ codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬ constantMember base p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → cpu.mem.canRead p 1 = true
  exponentValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base = modulusWords
  inverseAddValue : readWords cpu.mem (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).base = modulusWords
  inverseNegateValue : readWords cpu.mem (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).base = modulusWords
  squarePoolValue : ∀ op, readWords cpu.mem (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).base = modulusWords
  inverseValue : cpu.mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  mulPoolValue : readWords cpu.mem (mulPool base).base = modulusWords
  mulPoolInverse : cpu.mem.read64 ((mulPool base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareValue : Crypto.Kzg.FrMul.pack
    (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (mulConstants base).base 12) = modulus * modulus

structure Ready (l : Crypto.BlsHashToG2.Layout) (top base : BitVec 64) (s : Arm64.State) : Prop where
  geometry : Area l top 3296 96 288 0 1552
  pc : s.pc = base
  first : s.readReg64 .x0 = l.temp
  second : s.readReg64 .x1 = savedAt top 288
  stack : s.sp = savedAt top 288
  canonical : Crypto.BlsG2Mul.Canonical s.mem l.temp
  aligned : s.spAligned = true
  destination : (savedAt top 288).toNat % 8 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  live : s.status = .Running
  install : Install base s

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {s : Arm64.State}

namespace Ready

variable (h : Ready l top base s)
include h

theorem input : inputArea s = pointRegion l.temp := by
  change (⟨s.readReg64 .x0,288⟩ : Region) = _
  rw [h.first]
  rfl

theorem output : outputArea s = area top 288 := by
  change (⟨s.readReg64 .x1,192⟩ : Region) = _
  rw [h.second]
  rfl

theorem frameEq : frame s = Crypto.HMACSHA256.stackRegion (savedAt top 288) 1552 := by
  change (⟨s.sp - 1552#64,1552⟩ : Region) = _
  rw [h.stack]
  rfl

theorem source : l.temp.toNat % 8 = 0 :=
  (h.geometry.room.valid.child h.geometry.fits).pointAligned

theorem srcAlign : (layout s).inputBase.toNat % 8 = 0 := by
  change (s.readReg64 .x0).toNat % 8 = 0
  rw [h.first]
  exact h.source

theorem dstAlign : (layout s).outputBase.toNat % 8 = 0 := by
  change (s.readReg64 .x1).toNat % 8 = 0
  rw [h.second]
  exact h.destination

theorem value : inputPoint s = readPoint s.mem l.temp := by
  have zero (p : BitVec 64) : (Crypto.BlsFp6Neg.coefficientRegion p 0).base = p := by
    change p + 0#64 = p
    rw [BitVec.add_zero]
  simp only [inputPoint,Crypto.BlsFp6Neg.readFp6,
    Crypto.BlsFp6Neg.gatherFp6,zero,layout,h.first]
  rfl

noncomputable def invoke (h : Ready l top base s) : Invocation base where
  cpu := s
  pc := h.pc
  live := h.live
  alignedPC := h.install.alignedPC
  alignedSP := h.aligned
  alignedReturn := h.link
  alignedInput := h.srcAlign
  alignedOutput := h.dstAlign
  stackAvailable := by rw [show s.sp = savedAt top 288 from h.stack]; exact h.geometry.available
  validInput := by rw [h.input];exact (h.geometry.room.valid.child h.geometry.fits).point
  validOutput := by rw [h.output];exact h.geometry.valid
  inputOutput := by rw [h.input,h.output]; exact h.geometry.input_output
  inputStack := by rw [h.input,h.frameEq]; exact h.geometry.input_stack
  outputStack := by rw [h.output,h.frameEq]; exact h.geometry.output_stack
  validCode := h.install.validCode
  loaded := h.install.loaded
  mulPoolValid := h.install.mulPoolValid
  validSquare := h.install.validSquare
  exponentValid := h.install.exponentValid
  exponentAligned := h.install.exponentAligned
  oneValid := h.install.oneValid
  modulusValid := h.install.modulusValid
  inverseAddValid := h.install.inverseAddValid
  inverseNegateValid := h.install.inverseNegateValid
  squarePoolValid := h.install.squarePoolValid
  noCodeWrite := h.install.noCodeWrite
  noConstantWrite := h.install.noConstantWrite
  readInput := h.install.readInput
  writeOutput := h.install.writeOutput
  readStack := h.install.readStack
  writeStack := h.install.writeStack
  readConstants := h.install.readConstants
  canonical := by rw [h.value]; exact canonical_point h.canonical
  exponentValue := h.install.exponentValue
  oneValue := h.install.oneValue
  modulusValue := h.install.modulusValue
  inverseAddValue := h.install.inverseAddValue
  inverseNegateValue := h.install.inverseNegateValue
  squarePoolValue := h.install.squarePoolValue
  inverseValue := h.install.inverseValue
  mulPoolValue := h.install.mulPoolValue
  mulPoolInverse := h.install.mulPoolInverse
  squareValue := h.install.squareValue

end Ready

#print axioms Ready.input
#print axioms Ready.output
#print axioms Ready.frameEq
#print axioms Ready.source
#print axioms Ready.srcAlign
#print axioms Ready.dstAlign
#print axioms Ready.value

end Crypto.BlsG2Affine.ARM64.HashCaller
