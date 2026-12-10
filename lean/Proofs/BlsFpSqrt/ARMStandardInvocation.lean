import Proofs.BlsFpSqrt.ARMStandardLinked
import Reference.BlsFpSqrt
import Proofs.BlsFpPow.ARMStandardAuthority
import Proofs.HMACSHA256.RegionSlice
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpMul (negInverse)

def stackBytes : Nat := 1136

def inputArea (s : State) : Region := ⟨s.readReg64 .x0, 48⟩
def inputValue (s : State) : Nat := (readWords s.mem (inputArea s).base).value
def accepted (s : State) : Bool := (reference (inputValue s)).isSome

def outputArea (s : State) : Region := ⟨s.readReg64 .x1, 48⟩
def frame (s : State) : Region := ⟨s.sp - BitVec.ofNat 64 stackBytes, stackBytes⟩
def ownArea (s : State) : Region := regionSlice (frame s) 944 192
def candidateArea (s : State) : Region := regionSlice (frame s) 944 48
def squareArea (s : State) : Region := regionSlice (frame s) 992 48
def savedArea (s : State) : Region := regionSlice (frame s) 1040 96
def exponentArea (base : Address) : Region := ⟨exponentAt base, 48⟩
def oneArea (base : Address) : Region := Crypto.BlsFpPow.ARM64.Standard.oneArea (powAt base)
def modulusArea (base : Address) : Region := Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion (mulAt base)

def codeArea (base : Address) : Image → Region
  | .sqrt => ⟨base, 268⟩
  | .power => Crypto.BlsFpPow.ARM64.Standard.wrapperArea (powAt base)
  | .multiply => Crypto.BlsFpMul.ARM64.StandardCall.imageRegion (mulAt base)

def codeMember (base p : Address) : Prop := ∃ i, (codeArea base i).Contains p

def constantsMember (base p : Address) : Prop :=
  (exponentArea base).Contains p ∨ (oneArea base).Contains p ∨ (modulusArea base).Contains p

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ constantsMember base p ∨
    ((inputArea s).Contains p ∧ ¬ (outputArea s).Contains p)
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Address) where
  cpu : State
  active : cpu.status = .Running
  pc : cpu.pc = base
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  stackAvailable : stackBytes ≤ cpu.sp.toNat
  inputValid : (inputArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  stackValid : (frame cpu).Valid
  codeValid : ∀ i, (codeArea base i).Valid
  exponentValid : (exponentArea base).Valid
  oneValid : (oneArea base).Valid
  modulusValid : (modulusArea base).Valid
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  codeDisjoint : ∀ p, (scope base cpu).exclusive p → ¬ codeMember base p
  constantsDisjoint : ∀ p, (scope base cpu).exclusive p → ¬ constantsMember base p
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  permissions : ScopedPermissions (scope base cpu) cpu.mem
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantsMember base p → cpu.mem.canRead p 1 = true
  inputReduced : (readWords cpu.mem (inputArea cpu).base).value < modulus
  exponentValue : (readWords cpu.mem (exponentArea base).base).value = exponent
  oneValue : (readWords cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords cpu.mem (modulusArea base).base = modulusWords
  inverseValue : cpu.mem.read64 ((modulusArea base).base + 48#64) = BitVec.ofNat 64 negInverse

theorem candidate_base (s : State) : (candidateArea s).base = candidateAt s := by
  change s.sp - 1136#64 + 944#64 = s.sp - 192#64
  bv_omega

theorem square_base (s : State) : (squareArea s).base = squareAt s := by
  change s.sp - 1136#64 + 992#64 = s.sp - 192#64 + 48#64
  bv_omega

theorem saved_base (s : State) : (savedArea s).base = s.sp - 96#64 := by
  change s.sp - 1136#64 + 1040#64 = s.sp - 96#64
  bv_omega

theorem stack_subset {base : Address} (c : Invocation base) (off bytes : Nat)
    (fits : off + bytes ≤ stackBytes) :
    (regionSlice (frame c.cpu) off bytes).Valid ∧
      ∀ p, (regionSlice (frame c.cpu) off bytes).Contains p → (frame c.cpu).Contains p :=
  ⟨regionSlice_valid _ _ _ c.stackValid fits, regionSlice_inside _ _ _ c.stackValid fits⟩

end Crypto.BlsFpSqrt.ARM64.Standard
