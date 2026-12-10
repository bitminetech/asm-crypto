import Proofs.BlsFpSignBit.ARMStandardEntry
import Proofs.BlsFpCanonical.ARMStandardCall

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.BlsFpSignBit.Standard
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem writeWords_canRead writeWords_canWrite writeWords_outside
  read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul (negInverse)

def codeImage (base : Word) : Arm64.Program := routineImage arm64Instructions base
def codeRegion (base : Word) : Region := ⟨base, 164⟩
def stackRegion (s : State) : Region := ⟨s.sp - 320#64, 320⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 48⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 8⟩
def canonicalRegion (base : Word) := Crypto.BlsFpCanonical.ARM64.StandardCall.codeRegion (canonicalBase base)
def multiplyRegion (base : Word) := Crypto.BlsFpCanonical.ARM64.StandardCall.multiplyRegion (canonicalBase base)
def constantsRegion (base : Word) : Region := ⟨base + BitVec.ofInt 64 arm64ModulusDelta, 56⟩
def childConstantsRegion (base : Word) := Crypto.BlsFpCanonical.ARM64.StandardCall.constantsRegion (canonicalBase base)

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (canonicalRegion base).Contains p ∨ (multiplyRegion base).Contains p ∨
    (constantsRegion base).Contains p ∨ (childConstantsRegion base).Contains p ∨ ((inputRegion s).Contains p ∧ ¬(outputRegion s).Contains p)
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Word) where
  cpu : State
  live : cpu.status = .Running
  pc : cpu.pc = base
  image : (codeImage base).CodeLoaded cpu.mem
  canonicalImage : (Crypto.BlsFpCanonical.ARM64.StandardCall.codeImage (canonicalBase base)).CodeLoaded cpu.mem
  multiplyImage : (Crypto.BlsFpMul.ARM64.StandardPublic.program (Crypto.BlsFpCanonical.ARM64.StandardCall.multiplyBase (canonicalBase base))).CodeLoaded cpu.mem
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackAligned : cpu.spAligned = true
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  childConstantAligned : (childConstantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  canonicalValid : (canonicalRegion base).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  childConstantsValid : (childConstantsRegion base).Valid
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackCanonical : (stackRegion cpu).Disjoint (canonicalRegion base)
  stackMultiply : (stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (stackRegion cpu).Disjoint (constantsRegion base)
  stackChildConstants : (stackRegion cpu).Disjoint (childConstantsRegion base)
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCanonical : (outputRegion cpu).Disjoint (canonicalRegion base)
  outputMultiply : (outputRegion cpu).Disjoint (multiplyRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  outputChildConstants : (outputRegion cpu).Disjoint (childConstantsRegion base)
  readChildConstants : ∀ p, (childConstantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  inputCanonical : (readWords cpu.mem (inputRegion cpu).base).value < modulus
  constantsMatch : readWords cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 48#64) = BitVec.ofNat 64 negInverse
  childConstantsMatch : readWords cpu.mem (childConstantsRegion base).base = modulusWords
  childInverseMatch : cpu.mem.read64 ((childConstantsRegion base).base + 48#64) = BitVec.ofNat 64 negInverse
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Word} (c : Invocation base) := BorrowEnvironment (scope base c.cpu) (fun _ => True)

theorem prefix_decodes : checkStraightLine (routineImage arm64Instructions) 0 beforeCall = true := by decide +kernel
theorem body_decodes : checkStraightLine (routineImage arm64Instructions) 44 body = true := by decide +kernel
theorem restore_decodes : checkStraightLine (routineImage arm64Instructions) 128 restore = true := by decide +kernel

private theorem saved_region (s : State) : s.sp - 96#64 = (stackRegion s).base + 224#64 := by
  simp only [stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem stack_aligned_sub (sp n : Word) (aligned : sp &&& 15#64 = 0#64)
    (low : n &&& 15#64 = 0#64) : (sp - n) &&& 15#64 = 0#64 := by
  have p := congrArg BitVec.toNat aligned
  have q := congrArg BitVec.toNat low
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and] at p q ⊢
  change sp.toNat &&& (2 ^ 4 - 1) = 0 at p
  change n.toNat &&& (2 ^ 4 - 1) = 0 at q
  change (sp - n).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod] at p q ⊢
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 64)]
  have upper := n.isLt
  omega

theorem Invocation.saved_aligned {base : Word} (c : Invocation base) :
    (c.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
  stack_aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.stackAligned) (by decide)

theorem Invocation.frame_writable {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [saved_region, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_write _ _ c.stackValid c.writeStack _ _ (by change 224 + 8 * i.val + 8 ≤ 320; have := i.isLt; omega)

theorem Invocation.enters {base : Word} (c : Invocation base) : runDecoded beforeCall c.cpu = entered c.cpu :=
  entry_effect _ c.stackAligned c.saved_aligned c.frame_writable

end Crypto.BlsFpSignBit.ARM64.StandardCall
