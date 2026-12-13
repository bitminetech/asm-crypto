import Proofs.BlsFp2MulStandard.RISCVFragments
import Proofs.BlsFp2MulStandard.RISCVMontgomery
import Proofs.BlsFp2MulStandard.RISCVAddSub
import Proofs.BlsFp2MulStandard.Storage
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Access Addr Memory)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

def extent (s : CPU) (r : Image) : Region := ⟨r.addr s, byteLength r.bytes + 2⟩

def parameters (s : CPU) : BorrowScope where
  shared p := (∃ r : Image, (extent s r).Contains p) ∨ (∃ op : Operation, (constants s op).Contains p) ∨
    (leftInput s).Contains p ∨ (rightInput s).Contains p
  exclusive p := (destination s).Contains p ∨ (stack s).Contains p

def inputCoefficients (mem : Memory) (p : Addr) : Coefficients :=
  ⟨readLimbs mem p, readLimbs mem (p + 48#64)⟩

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  grants : Permissions cpu cpu
  codeValid : ∀ r : Image, (extent cpu r).Valid
  constantValid : ∀ op : Operation, (constants cpu op).Valid
  leftValid : (leftInput cpu).Valid
  rightValid : (rightInput cpu).Valid
  resultValid : (destination cpu).Valid
  stackValid : (stack cpu).Valid
  stackSepCode : ∀ r : Image, (stack cpu).Disjoint (extent cpu r)
  stackSepPool : ∀ op : Operation, (stack cpu).Disjoint (constants cpu op)
  stackSepLeft : (stack cpu).Disjoint (leftInput cpu)
  stackSepRight : (stack cpu).Disjoint (rightInput cpu)
  stackSepResult : (stack cpu).Disjoint (destination cpu)
  resultSepCode : ∀ r : Image, (destination cpu).Disjoint (extent cpu r)
  resultSepPool : ∀ op : Operation, (destination cpu).Disjoint (constants cpu op)
  outputLeft : (destination cpu).Disjoint (leftInput cpu)
  outputRight : (destination cpu).Disjoint (rightInput cpu)
  leftCanonical : (inputCoefficients cpu.mem (leftInput cpu).base).canonical
  rightCanonical : (inputCoefficients cpu.mem (rightInput cpu).base).canonical
  alignedStack : (cpu.reg 2).toNat % 16 = 0
  alignedReturn : (cpu.reg 1).toNat % 2 = 0
  alignedResult : (destination cpu).base.toNat % 8 = 0
  alignedLeft : (leftInput cpu).base.toNat % 8 = 0
  alignedRight : (rightInput cpu).base.toNat % 8 = 0
  modulusValue : ∀ op : Operation, readLimbs cpu.mem (constants cpu op).base = modulusWords
  negInverseValue : cpu.mem.read64 ((constants cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (base : Addr) extends Resources base where
  authority : ScopedPermissions (parameters cpu) cpu.mem

theorem exact_constants (s : CPU) :
    (constants s .add).base = Image.addition.addr s + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset ∧
    (constants s .subtract).base = Image.subtract.addr s + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset ∧
    (constants s .multiply).base = Image.montgomery.addr s + BitVec.ofNat 64 Crypto.BlsFpMul.Standard.riscvModulusOffset :=
  ⟨rfl, rfl, rfl⟩

theorem code_borrowed {base : Addr} (call : Resources base)
    (r : Image) (i : Nat) (fits : i < (extent call.cpu r).bytes) :
    (parameters call.cpu).protected (r.addr call.cpu + BitVec.ofNat 64 i) := by
  exact Or.inl (Or.inl ⟨r, caller_region_contains_offset _ (call.codeValid r) _ fits⟩)

end Crypto.BlsFp2MulStandard.RISCV64
