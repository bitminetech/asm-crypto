import Proofs.BlsIsoMapG2.ARMLinked
import Proofs.BlsIsoMapG2.Layout
import Proofs.BlsFp2Mul.ARMInvocation

namespace Crypto.BlsIsoMapG2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

abbrev Inverse := Crypto.BlsFp2Inverse.ARM64.Image

def stackBytes : Nat := 1744

def frame (s : State) : Region := stackRegion s.sp stackBytes

def layout (s : State) : Layout :=
  ⟨(fun b => if b then s.pc + BitVec.ofInt 64 arm64CurveDelta else s.readReg64 .x0), s.sp - 576#64, s.readReg64 .x1, regionSlice (frame s) 0 1168⟩

def saved (s : State) : Region := regionSlice (frame s) 1648 96

def inputArea (s : State) (b : Bool) : Region := (layout s).group (.input b)
def outputArea (s : State) : Region := (layout s).group .result

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def mulConstants (base : Address) : Region :=
  Crypto.BlsFp2MulStandard.ARM64.squared (childBase base arm64MulDelta)

def inverseBase (base : Address) : Address := childBase base arm64InverseDelta

def constantPool (base : Address) : Region :=
  Crypto.BlsFp2MulStandard.ARM64.constants (childBase base arm64MulDelta)

def squareBase (base : Address) : Address := childBase base arm64SquareDelta

def squarePool (base : Address) (op : Crypto.BlsFp2SquareStandard.Operation) : Region :=
  Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op

def constantMember (base p : Address) : Prop :=
  Crypto.BlsFp2Inverse.ARM64.constantsMember (inverseBase base) p ∨
    (mulConstants base).Contains p ∨ (constantPool base).Contains p ∨
    ∃ op, (squarePool base op).Contains p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantMember base p ∨ ∃ b, (inputArea s b).Contains p
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Address) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : ∀ b, ((layout cpu).inputBase b).toNat % 8 = 0
  alignedOutput : (layout cpu).resultBase.toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  validInput : ∀ b, (inputArea cpu b).Valid
  validOutput : (outputArea cpu).Valid
  inputOutput : ∀ b, (inputArea cpu b).Disjoint (outputArea cpu)
  inputStack : ∀ b, (inputArea cpu b).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  validCode : ∀ i, (codeArea base i).Valid
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  alignedBase : base.toNat % 8 = 0
  poolValid : (constantPool base).Valid
  squarePoolValid : ∀ op, (squarePool base op).Valid
  squarePoolAligned : ∀ op, (squarePool base op).base.toNat % 8 = 0
  squareModuli : ∀ op, readWords cpu.mem (squarePool base op).base = modulusWords
  squareInverse : cpu.mem.read64 ((squarePool base .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  poolModulus : readWords cpu.mem (constantPool base).base = modulusWords
  poolInverse : cpu.mem.read64 ((constantPool base).base + 48#64) =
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
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬ codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬ constantMember base p
  addConstantsValid : (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).Valid
  negateConstantsValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).Valid
  addConstantsValue : readWords cpu.mem (Crypto.BlsFp2Inverse.ARM64.addConstants (inverseBase base)).base = modulusWords
  negateConstantsValue : readWords cpu.mem (Crypto.BlsFp2Inverse.ARM64.negateConstants (inverseBase base)).base = modulusWords
  readInput : ∀ b p, (inputArea cpu b).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base p → cpu.mem.canRead p 1 = true
  parameters : canonicalInputs (fun i => read (layout cpu) cpu.mem (.input i))
  exponentValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.exponentArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.oneArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords cpu.mem (Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base = modulusWords
  inverseValue : cpu.mem.read64 ((Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareValue : Crypto.Kzg.FrMul.pack
    (Crypto.BlsFp2Mul.ARM64.readWords cpu.mem (mulConstants base).base 12) = modulus * modulus

structure ClosedInvocation (base : Address) extends Invocation base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : State) : (layout s).group .work = regionSlice (frame s) 1168 480 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem child_inside {base : Address} (c : Invocation base) (p : Address)
    (member : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1168 ≤ 1744; decide) p member

theorem work_inside {base : Address} (c : Invocation base) (p : Address)
    (member : ((layout c.cpu).group .work).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at member
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1168 + 480 ≤ 1744; decide) p member

theorem valid_layout {base : Address} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.validInput _
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1168 + 480 ≤ 1744; decide)
    · exact c.validOutput
  · intro g h write ne p both
    cases g with
    | input b => exact write b rfl
    | work =>
      cases h with
      | input b => exact c.inputStack b p ⟨both.2, work_inside c p both.1⟩
      | work => exact ne rfl
      | result => exact c.outputStack p ⟨both.2, work_inside c p both.1⟩
    | result =>
      cases h with
      | input b => exact c.inputOutput b p both.symm
      | work => exact c.outputStack p ⟨both.1, work_inside c p both.2⟩
      | result => exact ne rfl
  · intro g p both
    cases g
    · exact c.inputStack _ p ⟨both.2, child_inside c p both.1⟩
    · rw [work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1168 + 480 ≤ 1744; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

end Crypto.BlsIsoMapG2.ARM64
