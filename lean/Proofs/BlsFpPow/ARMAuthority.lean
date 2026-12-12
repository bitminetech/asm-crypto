import Proofs.BlsFpPow.ARMLinked
import Proofs.BlsFpToBytes.ARMCall
import Proofs.KzgFrInverse.RegionSlice

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.BlsFpMul.ARM64 (tableInput imageRegion modulusRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrInverse.ARM64 (subregion subregion_valid subregion_member)

def inputArea (s : State) : Region := ⟨s.readReg64 .x1, 48⟩
def outputArea (s : State) : Region := ⟨s.readReg64 .x0, 48⟩
def exponentArea (s : State) : Region := ⟨s.readReg64 .x2, 48⟩
def oneArea (base : Word) : Region := ⟨oneBase base, 48⟩
def wrapperArea (base : Word) : Region := ⟨base, 468⟩
def productArea (base : Word) : Region := imageRegion (productBase base)
def poolArea (base : Word) : Region := modulusRegion (productBase base)
def savedArea (s : State) : Region := subregion (fullStack s) 848 96
def tableArea (s : State) : Region := subregion (fullStack s) 32 816
def calleeArea (s : State) : Region := subregion (fullStack s) 0 32

def codeMember (base p : Word) : Prop := (wrapperArea base).Contains p ∨ (productArea base).Contains p

def literalMember (base p : Word) : Prop := (oneArea base).Contains p ∨ (poolArea base).Contains p

def scope (base : Word) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ literalMember base p ∨ (exponentArea s).Contains p ∨
    ((inputArea s).Contains p ∧ ¬(outputArea s).Contains p)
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
  aliases : (outputArea cpu).base = (inputArea cpu).base ∨ (outputArea cpu).Disjoint (inputArea cpu)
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
  oneMatch : (tableInput cpu.mem (oneArea base).base).value = montgomeryOne
  poolMatch : tableInput cpu.mem (poolArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 negInverse
  canonical : (tableInput cpu.mem (inputArea cpu).base).value < modulus
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem saved_base (s : State) : (savedArea s).base = s.sp - 96#64 := by
  change s.sp - 944#64 + 848#64 = s.sp - 96#64
  bv_omega

theorem table_base (s : State) : (tableArea s).base = localBase s := by
  change s.sp - 944#64 + 32#64 = s.sp - 912#64
  bv_omega

theorem callee_top (s : State) : (calleeArea s).base = localBase s - 32#64 := by
  change s.sp - 944#64 + 0#64 = s.sp - 912#64 - 32#64
  bv_omega

namespace Invocation

variable {base : Word} (c : Invocation base)

theorem save_valid : (savedArea c.cpu).Valid :=
  subregion_valid c.validStack (by change _ ≤ 944; decide)

theorem table_valid : (tableArea c.cpu).Valid :=
  subregion_valid c.validStack (by change _ ≤ 944; decide)

theorem callee_valid : (calleeArea c.cpu).Valid :=
  subregion_valid c.validStack (by change _ ≤ 944; decide)

theorem save_aligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 := by
  exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64
    (beq_iff_eq.mp c.stackAligned) (by decide)

theorem save_write (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← saved_base]
  apply caller_region_write _ _ c.save_valid
    (fun p h => c.stackWrite p (subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) h))
  change 8 * i.val + 8 ≤ 96
  have := i.isLt
  omega

end Invocation
end Crypto.BlsFpPow.ARM64
