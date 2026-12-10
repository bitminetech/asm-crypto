import Proofs.BlsFpPow.ARMStandardArguments
import Proofs.BlsFpPow.StandardSlots
import Proofs.BlsFpPow.ARMProductOperands

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.BlsFpPow.ARM64 (fullStack localBase)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrInverse.ARM64 (subregion subregion_valid subregion_member)

-- Entry follows the standard argument order; inputs may overlap each other.
def inputArea (s : State) : Region := ⟨s.readReg64 .x0, 48⟩
def exponentArea (s : State) : Region := ⟨s.readReg64 .x1, 48⟩
def outputArea (s : State) : Region := ⟨s.readReg64 .x2, 48⟩
def wrapperArea (base : Word) : Region := ⟨base, 504⟩
def productArea (base : Word) : Region := Crypto.BlsFpMul.ARM64.StandardCall.imageRegion (productBase base)
def poolArea (base : Word) : Region := Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion (productBase base)
def oneArea (base : Word) : Region := ⟨base + BitVec.ofInt 64 Crypto.BlsFpPow.Standard.arm64OneDelta, 48⟩
def workArea (s : State) : Region := subregion (fullStack s) 32 816
def calleeArea (s : State) : Region := subregion (fullStack s) 0 32

def codeMember (base p : Word) : Prop := (wrapperArea base).Contains p ∨ (productArea base).Contains p
def literalMember (base p : Word) : Prop := (oneArea base).Contains p ∨ (poolArea base).Contains p

def scope (base : Word) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ literalMember base p ∨ (exponentArea s).Contains p ∨ (inputArea s).Contains p
  exclusive p := (outputArea s).Contains p ∨ (fullStack s).Contains p

structure Invocation (base : Word) where
  cpu : State
  live : cpu.status = .Running
  pc : cpu.pc = base
  wrapperLoaded : (imageAt base .wrapper).CodeLoaded cpu.mem
  productLoaded : (imageAt base .product).CodeLoaded cpu.mem
  validWrapper : (wrapperArea base).Valid
  validProduct : (productArea base).Valid
  validOne : (oneArea base).Valid
  validPool : (poolArea base).Valid
  validInput : (inputArea cpu).Valid
  validOutput : (outputArea cpu).Valid
  validExponent : (exponentArea cpu).Valid
  validStack : (fullStack cpu).Valid
  stackNonwrapping : 944 ≤ cpu.sp.toNat
  stackAligned : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea cpu).base.toNat % 8 = 0
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  stackInput : (fullStack cpu).Disjoint (inputArea cpu)
  stackOutput : (fullStack cpu).Disjoint (outputArea cpu)
  stackExponent : (fullStack cpu).Disjoint (exponentArea cpu)
  codeDisjoint : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  constantsDisjoint : ∀ p, (scope base cpu).exclusive p → ¬literalMember base p
  inputRead : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  exponentRead : ∀ p, (exponentArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (fullStack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (fullStack cpu).Contains p → cpu.mem.canWrite p 1 = true
  oneRead : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  oneMatch : (tableInput cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : tableInput cpu.mem (poolArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 negInverse
  canonical : (tableInput cpu.mem (inputArea cpu).base).value < modulus
  permissions : ScopedPermissions (scope base cpu) cpu.mem

namespace Invocation
variable {base : Word} (c : Invocation base)

theorem work_valid : (workArea c.cpu).Valid :=
  subregion_valid c.validStack (by change 32 + 816 ≤ 944; decide)

theorem callee_valid : (calleeArea c.cpu).Valid :=
  subregion_valid c.validStack (by change 0 + 32 ≤ 944; decide)

theorem accumulator_scratch :
    (Crypto.BlsFpPow.Standard.slot (workArea c.cpu) 0).Disjoint
      (Crypto.BlsFpPow.Standard.slot (workArea c.cpu) 1) :=
  Crypto.BlsFpPow.Standard.accumulator_scratch _ c.work_valid (by change 816 ≤ 816; decide)

theorem digit_scratch {digit : Nat} (positive : 0 < digit) (bound : digit < 16) :
    (Crypto.BlsFpPow.Standard.slot (workArea c.cpu) 1).Disjoint
      (Crypto.BlsFpPow.Standard.slot (workArea c.cpu) (digit + 1)) :=
  Crypto.BlsFpPow.Standard.digit_scratch _ c.work_valid (by change 816 ≤ 816; decide) positive bound

end Invocation
end Crypto.BlsFpPow.ARM64.Standard
