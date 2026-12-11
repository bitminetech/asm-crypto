import Proofs.KzgFrFromU64.ARMEntry
import Reference.KzgFrFromU64

namespace Crypto.Kzg.FrFromU64.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)

abbrev Word := BitVec 64

def codeImage (base : Word) := routineImage arm64Instructions base
def multiplyBase (base : Word) := base + BitVec.ofInt 64 arm64FrMulDelta
def codeRegion (base : Word) : Region := ⟨base, 96⟩
def stackRegion (s : State) : Region := ⟨locals s, 128⟩
def radixRegion (base : Word) : Region := ⟨base + BitVec.ofNat 64 arm64R2Offset, 32⟩
def inputRegion (s : State) : Region := ⟨s.readReg64 .x0, 8⟩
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
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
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

theorem prefix_decodes : checkStraightLine (routineImage arm64Instructions) 0 beforeCall = true := by
  decide +kernel

theorem suffix_decodes : checkStraightLine (routineImage arm64Instructions) 60 afterCall = true := by
  decide +kernel

private theorem saved_address (s : State) : s.sp - 96#64 = locals s + 32#64 := by
  simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.entryGrants {base : Word} (c : Invocation base) : EntryGrants c.cpu := by
  refine ⟨c.stackAligned, c.savedAligned, c.localAligned, ?_, ?_, ?_⟩
  · intro i
    rw [saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write c.cpu.mem (stackRegion c.cpu) c.stackValid c.writeStack _ _
      (by change 32 + 8 * i.val + 8 ≤ 128; have := i.isLt; omega)
  · have grant := caller_region_read _ _ c.inputValid c.readInput 0 8 (by change 8 ≤ 8; exact le_rfl)
    simpa [inputRegion] using grant
  · intro i
    exact caller_region_write c.cpu.mem (stackRegion c.cpu) c.stackValid c.writeStack _ _
      (by change 8 * i.val + 8 ≤ 128; have := i.isLt; omega)

private theorem after_saved (s : State) (p : Word) (past : 128 ≤ (p - locals s).toNat) :
    96 ≤ (p - (s.sp - 96#64)).toNat := by
  have address : s.sp - 96#64 = locals s + 32#64 := by
    simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [address, ← BitVec.sub_sub, BitVec.toNat_sub]
  have width := (p - locals s).isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ← BitVec.sub_sub]
  omega

theorem frame_keeps {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p = c.cpu.mem.cells p := by
  have past : 128 ≤ (p - locals c.cpu).toNat := caller_outside_delta _ c.stackValid p outside
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (after_saved _ _ past)

theorem input_preserved {base : Word} (c : Invocation base) :
    inputValue (Crypto.HMACSHA256.ARM64.enteredState c.cpu 96#64) = inputValue c.cpu := by
  have source : (Crypto.HMACSHA256.ARM64.enteredState c.cpu 96#64).readReg64 .x0 = c.cpu.readReg64 .x0 := rfl
  unfold inputValue
  rw [source]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  apply frame_keeps c
  intro stack
  exact c.stackInput _ ⟨stack, caller_region_contains_offset _ c.inputValid i.val i.isLt⟩

end Crypto.Kzg.FrFromU64.ARM64
