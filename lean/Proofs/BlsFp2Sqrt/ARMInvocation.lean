import Proofs.BlsFp2Sqrt.ARMLinked
import Proofs.BlsFp2Sqrt.Formula
import Proofs.BlsFpInverse.ARMStandardInvocation
import Proofs.HMACSHA256.RegionSlice
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

def stackBytes : Nat := 1328

def inputArea (s : State) : Region := ⟨s.readReg64 .x0, 96⟩
def outputArea (s : State) : Region := ⟨s.readReg64 .x1, 96⟩
def inputValue (s : State) := (readFp2 s.mem (inputArea s).base).bytes
def accepted (s : State) : Bool := (reference (inputValue s)).isSome

def frame (s : State) : Region := ⟨s.sp - BitVec.ofNat 64 stackBytes, stackBytes⟩
def childArea (s : State) : Region := regionSlice (frame s) 0 1040
def workArea (s : State) : Region := regionSlice (frame s) 1040 192
def slot (s : State) (lane : Fin 4) : Region := regionSlice (frame s) (1040 + 48 * lane.val) 48
def savedArea (s : State) : Region := regionSlice (frame s) 1232 96

def exponentArea (base : Address) : Region := ⟨atDelta base arm64ExponentDelta, 48⟩
def halfArea (base : Address) : Region := ⟨atDelta base arm64HalfDelta, 48⟩
def inverseExponent (base : Address) : Region := BlsFpInverse.ARM64.Standard.exponentArea (inverseAt base)
def oneArea (base : Address) : Region := BlsFpPow.ARM64.Standard.oneArea (powerAt base)
def directPool (base : Address) : Region := BlsFpAdd.ARM64.Standard.modulusRegion (addAt base)
def modulusArea (base : Address) : Region := BlsFpMul.ARM64.StandardCall.modulusRegion (nestedMulAt base)

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 508⟩
  | .power => BlsFpPow.ARM64.Standard.wrapperArea (powerAt base)
  | .inverse => BlsFpInverse.ARM64.Standard.codeArea (inverseAt base) .inverse
  | .multiply => BlsFpMul.ARM64.StandardCall.imageRegion (mulAt base)
  | .addition => BlsFpAdd.ARM64.Standard.imageRegion (addAt base)

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def constantsMember (base p : Address) : Prop :=
  (exponentArea base).Contains p ∨ (halfArea base).Contains p ∨ (inverseExponent base).Contains p ∨
    (oneArea base).Contains p ∨ (modulusArea base).Contains p ∨ (directPool base).Contains p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantsMember base p ∨
    ((inputArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Address) where
  cpu : State
  active : cpu.status = .Running
  pc : cpu.pc = base
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  inputValid : (inputArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  codeValid : ∀ i, (codeArea base i).Valid
  constantsValid : (exponentArea base).Valid ∧ (halfArea base).Valid ∧ (inverseExponent base).Valid ∧
    (oneArea base).Valid ∧ (modulusArea base).Valid
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  halfAligned : (halfArea base).base.toNat % 8 = 0
  inverseExponentAligned : (inverseExponent base).base.toNat % 8 = 0
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  codeDisjoint : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  constantsDisjoint : ∀ p, (scope base cpu).exclusive p → ¬constantsMember base p
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : accepted cpu = true → ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantsMember base p → cpu.mem.canRead p 1 = true
  inputCanonical : (readFp2 cpu.mem (inputArea cpu).base).canonical
  exponentValue : (readWords cpu.mem (exponentArea base).base).value = BlsFpSqrt.exponent
  halfValue : (readWords cpu.mem (halfArea base).base).value = fromFp ((EthLib.Cryptography.Bls.Fp.ofNat 2).inverse)
  oneValue : (readWords cpu.mem (oneArea base).base).value = BlsFpPow.montgomeryOne
  inverseExponentValue : (readWords cpu.mem (inverseExponent base).base).value = modulus - 2
  directValid : (directPool base).Valid
  directModulus : readWords cpu.mem (directPool base).base = modulusWords
  modulusValue : readWords cpu.mem (modulusArea base).base = modulusWords
  inverseValue : cpu.mem.read64 ((modulusArea base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem slot_valid {base : Address} (c : Invocation base) (i : Fin 4) : (slot c.cpu i).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1040 + 48 * i.val + 48 ≤ 1328; omega)

theorem slot_inside {base : Address} (c : Invocation base) (i : Fin 4) (p : Address) :
    (slot c.cpu i).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1040 + 48 * i.val + 48 ≤ 1328; omega) p

theorem work_base (s : State) : (workArea s).base = s.sp - 288#64 := by
  change s.sp - 1328#64 + 1040#64 = s.sp - 288#64
  bv_omega

end Crypto.BlsFp2Sqrt.ARM64
