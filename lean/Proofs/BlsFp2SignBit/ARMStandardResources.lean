import Proofs.BlsFp2SignBit.ARMStandardGeometry
import Proofs.BlsFp2SignBit.ARMStandardBorrow

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (negInverse)
open Crypto.Poly1305.ARM64 (routineImage)

abbrev signCode (base : Word) := Crypto.BlsFpSignBit.ARM64.StandardCall.codeRegion (signBase base)
abbrev canonicalCode (base : Word) := Crypto.BlsFpSignBit.ARM64.StandardCall.canonicalRegion (signBase base)
abbrev multiplyCode (base : Word) := Crypto.BlsFpSignBit.ARM64.StandardCall.multiplyRegion (signBase base)
abbrev constantPool (base : Word) := Crypto.BlsFpSignBit.ARM64.StandardCall.constantsRegion (signBase base)
abbrev childPool (base : Word) := Crypto.BlsFpSignBit.ARM64.StandardCall.childConstantsRegion (signBase base)

abbrev signImage (base : Word) := Crypto.BlsFpSignBit.ARM64.StandardCall.codeImage (signBase base)
abbrev canonicalImage (base : Word) := Crypto.BlsFpCanonical.ARM64.StandardCall.codeImage
  (Crypto.BlsFpSignBit.ARM64.StandardCall.canonicalBase (signBase base))
abbrev multiplyImage (base : Word) := Crypto.BlsFpMul.ARM64.StandardPublic.program
  (Crypto.BlsFpCanonical.ARM64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.ARM64.StandardCall.canonicalBase (signBase base)))

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (signCode base).Contains p ∨ (canonicalCode base).Contains p ∨
    (multiplyCode base).Contains p ∨ (constantPool base).Contains p ∨ (inputRegion s).Contains p ∨ (childPool base).Contains p
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Word) where
  cpu : State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperLoaded : (routineImage arm64Instructions base).CodeLoaded cpu.mem
  signLoaded : (signImage base).CodeLoaded cpu.mem
  canonicalLoaded : (canonicalImage base).CodeLoaded cpu.mem
  multiplyLoaded : (multiplyImage base).CodeLoaded cpu.mem
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackAligned : cpu.spAligned = true
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  poolAligned : (constantPool base).base.toNat % 8 = 0
  childPoolAligned : (childPool base).base.toNat % 8 = 0
  wrapperValid : (codeRegion base).Valid
  signValid : (signCode base).Valid
  canonicalValid : (canonicalCode base).Valid
  multiplyValid : (multiplyCode base).Valid
  poolValid : (constantPool base).Valid
  childPoolValid : (childPool base).Valid
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  separated : ∀ p, (scope base cpu).exclusive p → (scope base cpu).shared p → False
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readChildPool : ∀ p, (childPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  lowCanonical : (readWords cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readWords cpu.mem (coefficient cpu true).base).value < modulus
  modulusMatch : readWords cpu.mem (constantPool base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 negInverse
  childModulusMatch : readWords cpu.mem (childPool base).base = modulusWords
  childInverseMatch : cpu.mem.read64 ((childPool base).base + 48#64) = BitVec.ofNat 64 negInverse
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Word} (c : Invocation base) := BorrowEnvironment (scope base c.cpu) (fun _ => True)

theorem Invocation.frame_aligned {base : Word} (c : Invocation base) : (c.cpu.sp - 112#64) &&& 15#64 = 0#64 :=
  Crypto.BlsFpSignBit.ARM64.StandardCall.stack_aligned_sub _ 112#64 (beq_iff_eq.mp c.stackAligned) (by decide)

theorem Invocation.frame_write {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have frame : c.cpu.sp - 112#64 = (stackRegion c.cpu).base + BitVec.ofNat 64 320 := by
    simp [stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [frame, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_write _ _ c.stackValid c.writeStack _ _ (by
    change 320 + 8 * i.val + 8 ≤ 432
    have fit := i.isLt
    omega)

theorem Invocation.enters {base : Word} (c : Invocation base) : runDecoded beforeFirst c.cpu = readyFirst c.cpu :=
  first_entry c.cpu c.stackAligned c.frame_aligned c.frame_write

structure ChildPoint {base : Word} (parent : Invocation base) (upper : Bool) (actual : State) : Prop where
  running : actual.status = .Running
  callPC : actual.pc = signBase base
  stack : actual.sp = parent.cpu.sp - 112#64
  link : actual.readReg64 .lr = base + (if upper then 60#64 else 48#64)
  input : actual.readReg64 .x0 = (coefficient parent.cpu upper).base
  output : actual.readReg64 .x1 = (signSlot parent.cpu upper).base
  signLoaded : (signImage base).CodeLoaded actual.mem
  canonicalLoaded : (canonicalImage base).CodeLoaded actual.mem
  multiplyLoaded : (multiplyImage base).CodeLoaded actual.mem
  actualPerms : ∀ p, actual.mem.perm p = parent.cpu.mem.perm p
  inputRead : ∀ p, (coefficient parent.cpu upper).Contains p → actual.mem.canRead p 1 = true
  poolRead : ∀ p, (constantPool base).Contains p → actual.mem.canRead p 1 = true
  childPoolRead : ∀ p, (childPool base).Contains p → actual.mem.canRead p 1 = true
  stackRead : ∀ p, (stackRegion parent.cpu).Contains p → actual.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion parent.cpu).Contains p → actual.mem.canWrite p 1 = true
  canonical : (readWords actual.mem (coefficient parent.cpu upper).base).value < modulus
  modulusMatch : readWords actual.mem (constantPool base).base = modulusWords
  inverseMatch : actual.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 negInverse
  childModulusMatch : readWords actual.mem (childPool base).base = modulusWords
  childInverseMatch : actual.mem.read64 ((childPool base).base + 48#64) = BitVec.ofNat 64 negInverse

end Crypto.BlsFp2SignBit.ARM64.StandardCall
