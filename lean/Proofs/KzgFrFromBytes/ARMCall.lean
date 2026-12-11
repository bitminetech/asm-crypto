import Proofs.KzgFrFromBytes.ARMCompare
import Reference.KzgFrFromBytes
import Proofs.KzgFrMul.ARMEqual

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromDigest (radixSquared digestAt)
open Crypto.Kzg.FrFromDigest.ARM64 (locals)

abbrev Word := BitVec 64

def codeImage (base : Word) := routineImage arm64Instructions base
def multiplyBase (base : Word) := base + BitVec.ofInt 64 arm64FrMulDelta
def codeRegion (base : Word) : Region := ⟨base, 188⟩
def stackRegion (s : State) : Region := ⟨locals s, 128⟩
def radixRegion (base : Word) : Region := ⟨base + BitVec.ofNat 64 arm64R2Offset, 32⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def multiplyRegion (base : Word) := Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base)
def constantsRegion (base : Word) := Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base)

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (multiplyRegion base).Contains p ∨ (constantsRegion base).Contains p ∨
    (radixRegion base).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Word) where
  cpu : State
  live : cpu.status = .Running
  pc : cpu.pc = base
  image : (codeImage base).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  localAligned : locals cpu &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  radixAligned : (radixRegion base).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (stackRegion cpu).Disjoint (radixRegion base)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackMultiply : (stackRegion cpu).Disjoint (multiplyRegion base)
  stackConstants : (stackRegion cpu).Disjoint (constantsRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputMultiply : (outputRegion cpu).Disjoint (multiplyRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radixMatch : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

theorem compare_prefix_decodes : checkStraightLine (routineImage arm64Instructions) 0 (beforeTest ++ [test]) = true := by
  decide +kernel

theorem setup_decodes : checkStraightLine (routineImage arm64Instructions) 92 validSetup = true := by
  decide +kernel

theorem accept_decodes : checkStraightLine (routineImage arm64Instructions) 116 (tail 0) = true := by
  decide +kernel

theorem reject_decodes : checkStraightLine (routineImage arm64Instructions) 152 (tail 10) = true := by
  decide +kernel

private theorem saved_address (s : State) : s.sp - 96#64 = locals s + 32#64 := by
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

structure ParserEntryGrants (s : State) : Prop where
  stackAligned : s.spAligned = true
  savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  localAligned : locals s &&& 15#64 = 0#64
  saved : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  sourceRead : DigestGrant s
  localWrite : ∀ i : Fin 4, s.mem.canWrite (locals s + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem Invocation.entryGrants {base : Word} (c : Invocation base) : ParserEntryGrants c.cpu := by
  refine ⟨c.stackAligned, c.savedAligned, c.localAligned, ?_, ?_, ?_⟩
  · intro i
    rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write c.cpu.mem (stackRegion c.cpu) c.stackValid c.writeStack _ _
      (by change 32 + 8 * i.val + 8 ≤ 128; have := i.isLt; omega)
  · have word (off : Nat) (fits : off + 8 ≤ 32) :
        c.cpu.mem.canRead ((inputRegion c.cpu).base + BitVec.ofNat 64 off) 8 = true :=
      caller_region_read _ _ c.inputValid c.readInput off 8 fits
    exact ⟨by simpa using word 0 (by decide), word 8 (by decide), word 16 (by decide), word 24 (by decide)⟩
  · intro i
    exact caller_region_write c.cpu.mem (stackRegion c.cpu) c.stackValid c.writeStack _ _
      (by change 8 * i.val + 8 ≤ 128; have := i.isLt; omega)

end Crypto.Kzg.FrFromBytes.ARM64
