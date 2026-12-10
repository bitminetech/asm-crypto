import Proofs.BlsFpFromBytes.ARMStandardCompare
import Proofs.BlsFpCanonical.ARMEntry
import Proofs.BlsFpMul.ARMStandardAuthority

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpCanonical.ARM64 (EntryGrants locals)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

abbrev Word := BitVec 64

def codeImage (base : Word) := routineImage arm64Instructions base
def multiplyBase (base : Word) := base + BitVec.ofInt 64 arm64MulDelta
def codeRegion (base : Word) : Region := ⟨base, 216⟩
def stackRegion (s : State) : Region := ⟨s.sp - 176#64, 176⟩
def radixRegion (base : Word) : Region := ⟨base + BitVec.ofNat 64 (arm64PoolDelta + 104), 48⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 48⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 48⟩
def multiplyRegion (base : Word) := Crypto.BlsFpMul.ARM64.StandardCall.imageRegion (multiplyBase base)
def constantsRegion (base : Word) := Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion (multiplyBase base)

def parserConstants (base : Word) : Region := ⟨base + BitVec.ofNat 64 arm64PoolDelta, 48⟩

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (multiplyRegion base).Contains p ∨ (constantsRegion base).Contains p ∨
    (radixRegion base).Contains p ∨ (parserConstants base).Contains p ∨ (inputRegion s).Contains p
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
  radixAligned : (radixRegion base).base.toNat % 8 = 0
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  parserAligned : (parserConstants base).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  multiplyValid : (multiplyRegion base).Valid
  parserValid : (parserConstants base).Valid
  constantsValid : (constantsRegion base).Valid
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  separated : ∀ p, (scope base cpu).exclusive p → (scope base cpu).shared p → False
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readParser : ∀ p, (parserConstants base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radixMatch : (readWords cpu.mem (radixRegion base).base).value = radixSquared
  parserMatch : readWords cpu.mem (parserConstants base).base = modulusWords
  constantsMatch : readWords cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

def Invocation.bytes {base : Word} (c : Invocation base) :=
  (readWords c.cpu.mem (inputRegion c.cpu).base).bytes

def Invocation.valid {base : Word} (c : Invocation base) := inputValue c.bytes < Crypto.BlsFpNeg.modulus

theorem prefix_decodes : checkStraightLine (routineImage arm64Instructions) 0 (beforeTest ++ [test]) = true := by
  decide +kernel

theorem setup_decodes : checkStraightLine (routineImage arm64Instructions) 116 validSetup = true := by
  decide +kernel

theorem accept_decodes : checkStraightLine (routineImage arm64Instructions) 144 (tail 0) = true := by
  decide +kernel

theorem reject_decodes : checkStraightLine (routineImage arm64Instructions) 180 (tail 10) = true := by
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

theorem Invocation.reads {base : Word} (c : Invocation base) : Reads c.cpu.mem (c.cpu.readReg64 .x0) := by
  intro i
  exact caller_region_read _ _ c.inputValid c.readInput _ _
    (by have := i.isLt; change i.val * 8 + 8 ≤ 48; omega)

end Crypto.BlsFpFromBytes.StandardARM64
