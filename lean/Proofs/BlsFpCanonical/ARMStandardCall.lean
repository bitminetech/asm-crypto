import Proofs.BlsFpMul.ARMStandardAuthority
import Proofs.BlsFpCanonical.ARMStandardEntry
import Reference.BlsFpCanonical

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.BlsFpCanonical.Standard

abbrev Word := BitVec 64

def codeImage (base : Word) := routineImage arm64Instructions base
def multiplyBase (base : Word) := base + BitVec.ofInt 64 arm64MulDelta
def codeRegion (base : Word) : Region := ⟨base, 92⟩
def stackRegion (s : State) : Region := ⟨s.sp - 176#64, 176⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 48⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 48⟩
def multiplyRegion (base : Word) := Crypto.BlsFpMul.ARM64.StandardCall.imageRegion (multiplyBase base)
def constantsRegion (base : Word) := Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion (multiplyBase base)

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (multiplyRegion base).Contains p ∨ (constantsRegion base).Contains p ∨
    ((inputRegion s).Contains p ∧ ¬(outputRegion s).Contains p)
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Word) where
  cpu : State
  live : cpu.status = .Running
  pc : cpu.pc = base
  image : (codeImage base).CodeLoaded cpu.mem
  multiplyImage : (Crypto.BlsFpMul.ARM64.StandardPublic.program (multiplyBase base)).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  localAligned : locals cpu &&& 15#64 = 0#64
  leafAligned : (stackRegion cpu).base &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackMultiply : (stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (stackRegion cpu).Disjoint (constantsRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputMultiply : (outputRegion cpu).Disjoint (multiplyRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  disjoint : (outputRegion cpu).Disjoint (inputRegion cpu)
  inputCanonical : (readWords cpu.mem (inputRegion cpu).base).value < modulus
  constantsMatch : readWords cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 48#64) = BitVec.ofNat 64 negInverse

structure BorrowedInvocation (base : Word) where
  serial : Invocation base
  permissions : ScopedPermissions (scope base serial.cpu) serial.cpu.mem

def BorrowedInvocation.Environment {base : Word} (c : BorrowedInvocation base) :=
  BorrowEnvironment (scope base c.serial.cpu) (fun _ => True)

theorem prefix_decodes : checkStraightLine (routineImage arm64Instructions) 0 beforeCall = true := by
  decide +kernel

theorem suffix_decodes : checkStraightLine (routineImage arm64Instructions) 60 afterCall = true := by
  decide +kernel

theorem saved_address (s : State) : s.sp - 96#64 = (stackRegion s).base + 80#64 := by
  change s.sp - 96#64 = s.sp - 176#64 + 80#64
  bv_omega

theorem local_address (s : State) : locals s = (stackRegion s).base + 32#64 := by
  change s.sp - 144#64 = s.sp - 176#64 + 32#64
  bv_omega

theorem Invocation.entryGrants {base : Word} (c : Invocation base) : EntryGrants c.cpu := by
  refine ⟨c.stackAligned, c.savedAligned, c.localAligned, ?_, ?_⟩
  · intro i
    rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write c.cpu.mem (stackRegion c.cpu) c.stackValid c.writeStack _ _
      (by change 80 + 8 * i.val + 8 ≤ 176; have := i.isLt; omega)
  · intro i
    rw [local_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write c.cpu.mem (stackRegion c.cpu) c.stackValid c.writeStack _ _
      (by change 32 + 8 * i.val + 8 ≤ 176; have := i.isLt; omega)

end Crypto.BlsFpCanonical.ARM64.StandardCall
