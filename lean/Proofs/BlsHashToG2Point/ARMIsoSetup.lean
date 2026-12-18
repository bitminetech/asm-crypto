import Proofs.BlsHashToG2Point.IsoData
import Proofs.BlsIsoMapG2.ARMPaired

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.IsoCall

open Crypto.BlsIsoMapG2.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

structure Setup (l : Layout) (k : Fin 2) (base : Address) (s : State) : Prop where
  room : Room l (s.sp) 1744
  src : s.readReg64 .x0 = l.addr (.xy k)
  dst : s.readReg64 .x1 = l.addr (.q k)
  data : Reduced s.mem (l.addr (.xy k))
  curve : Table (inputValue s)
  curveValid : (inputArea s true).Valid
  curveAligned : ((layout s).inputBase true).toNat % 8 = 0
  curveWork : (inputArea s true).Disjoint l.work
  curveStack : (inputArea s true).Disjoint (frame s)

  workRead : ∀ p, l.work.Contains p → s.mem.canRead p 1 = true
  workWrite : ∀ p, l.work.Contains p → s.mem.canWrite p 1 = true
  curveRead : ∀ p, (inputArea s true).Contains p → s.mem.canRead p 1 = true
  noCode : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ codeMember base p
  noLiteral : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ constantMember base p
  pc : s.pc = base
  live : s.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : s.spAligned = true
  alignedReturn : (s.readReg64 .lr).toNat % 4 = 0
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded s.mem
  alignedBase : base.toNat % 8 = 0
  poolValid : (constantPool base).Valid
  squarePoolValid : ∀ op, (squarePool base op).Valid
  squarePoolAligned : ∀ op, (squarePool base op).base.toNat % 8 = 0
  squareModuli : ∀ op, readWords s.mem (squarePool base op).base = modulusWords
  squareInverse : s.mem.read64 ((squarePool base .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  poolModulus : readWords s.mem (constantPool base).base = modulusWords
  poolInverse : s.mem.read64 ((constantPool base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  validSquare : (mulConstants base).Valid
  exponentValid : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  exponentAligned : (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base.toNat % 8 = 0
  oneValid : (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  modulusValid : (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).Valid
  addConstantsValid : (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).Valid
  negateConstantsValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).Valid
  addConstantsValue : readWords s.mem (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).base = modulusWords
  negateConstantsValue : readWords s.mem (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).base = modulusWords
  readStack : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → s.mem.canRead p 1 = true
  exponentValue : (readWords s.mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords s.mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords s.mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base = modulusWords
  inverseValue : s.mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareValue : Crypto.Kzg.FrMul.pack
    (Crypto.BlsFp2Mul.ARM64.readWords s.mem (mulConstants base).base 12) = modulus * modulus

variable {l : Layout} {k : Fin 2} {base : Address} {s : State}
namespace Setup
variable (h : Setup l k base s)
include h

theorem input_base : (layout s).inputBase false = l.addr (.xy k) := h.src
theorem output_base : (layout s).resultBase = l.addr (.q k) := h.dst

theorem input_eq : inputArea s false = l.area (.xy k) := by
  change (⟨s.readReg64 .x0,192⟩ : Region) = _
  rw [h.src]
  rfl

theorem output_eq : outputArea s = l.area (.q k) := by
  change (⟨s.readReg64 .x1,288⟩ : Region) = _
  rw [h.dst]
  rfl

theorem exclusive (p : Address) (e : (scope base s).exclusive p) :
    l.work.Contains p ∨ (frame s).Contains p := by
  rcases e with out | stack
  · rw [h.output_eq] at out
    exact .inl (h.room.valid.inside _ _ out)
  · exact .inr stack

theorem canonical : BlsIsoMapG2.canonicalInputs (inputValue s) := by
  exact iso_parameters h.input_base h.data h.curve

end Setup

noncomputable def invoke (h : Setup l k base s) : Invocation base where
  cpu := s
  pc := h.pc
  live := h.live
  alignedPC := h.alignedPC
  alignedSP := h.alignedSP
  alignedReturn := h.alignedReturn
  alignedInput := by
    rintro (_|_)
    · rw [h.input_base]; exact h.room.valid.aligned _
    · exact h.curveAligned
  alignedOutput := by rw [h.output_base]; exact h.room.valid.aligned _
  stackAvailable := h.room.available
  validInput := by
    rintro (_|_)
    · rw [h.input_eq]; exact h.room.valid.area _
    · exact h.curveValid
  validOutput := by rw [h.output_eq]; exact h.room.valid.area _
  inputOutput := by
    rintro (_|_) <;> rw [h.output_eq]
    · rw [h.input_eq]; exact fun p hit => h.room.valid.iso_input k k p ⟨hit.2,hit.1⟩
    · exact fun p hit => h.curveWork p ⟨hit.1,h.room.valid.inside _ _ hit.2⟩
  inputStack := by
    rintro (_|_)
    · rw [h.input_eq]; exact fun p hit => h.room.area _ p ⟨hit.2,hit.1⟩
    · exact h.curveStack
  outputStack := by rw [h.output_eq]; exact fun p hit => h.room.area _ p ⟨hit.2,hit.1⟩
  validCode := h.validCode
  loaded := h.loaded
  alignedBase := h.alignedBase
  poolValid := h.poolValid
  squarePoolValid := h.squarePoolValid
  squarePoolAligned := h.squarePoolAligned
  squareModuli := h.squareModuli
  squareInverse := h.squareInverse
  poolModulus := h.poolModulus
  poolInverse := h.poolInverse
  validSquare := h.validSquare
  exponentValid := h.exponentValid
  exponentAligned := h.exponentAligned
  oneValid := h.oneValid
  modulusValid := h.modulusValid
  noCodeWrite := fun p e => h.noCode p (h.exclusive p e)
  noConstantWrite := fun p e => h.noLiteral p (h.exclusive p e)
  addConstantsValid := h.addConstantsValid
  negateConstantsValid := h.negateConstantsValid
  addConstantsValue := h.addConstantsValue
  negateConstantsValue := h.negateConstantsValue
  readInput := by
    rintro (_|_)
    · rw [h.input_eq]; exact fun p hit => h.workRead p (h.room.valid.inside _ _ hit)
    · exact h.curveRead
  writeOutput := by rw [h.output_eq]; exact fun p hit => h.workWrite p (h.room.valid.inside _ _ hit)
  readOutput := by rw [h.output_eq]; exact fun p hit => h.workRead p (h.room.valid.inside _ _ hit)
  readStack := h.readStack
  writeStack := h.writeStack
  readConstants := h.readConstants
  parameters := h.canonical
  exponentValue := h.exponentValue
  oneValue := h.oneValue
  modulusValue := h.modulusValue
  inverseValue := h.inverseValue
  squareValue := h.squareValue

#print axioms Setup.input_base
#print axioms Setup.output_base
#print axioms Setup.input_eq
#print axioms Setup.output_eq
#print axioms Setup.exclusive
#print axioms Setup.canonical

end Crypto.BlsHashToG2Point.ARM64.IsoCall
