import Proofs.BlsFp2Mul.RISCVFragments
import Proofs.BlsFp2Mul.RISCVMontgomery
import Proofs.BlsFp2Mul.RISCVAddSub
import Proofs.BlsFp2Mul.ScalarPlan
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2Mul.RISCV64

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
  shared p := (∃ r : Image, (extent s r).Contains p) ∨ (constants s).Contains p ∨
    (((left s).Contains p ∨ (right s).Contains p) ∧ ¬ (destination s).Contains p)
  exclusive p := (destination s).Contains p ∨ (stack s).Contains p

def inputCoefficients (mem : Memory) (p : Addr) : Coefficients :=
  ⟨readLimbs mem p, readLimbs mem (p + 48#64)⟩

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  grants : Permissions cpu cpu
  authority : ScopedPermissions (parameters cpu) cpu.mem
  codeValid : ∀ r : Image, (extent cpu r).Valid
  constantValid : (constants cpu).Valid
  leftValid : (left cpu).Valid
  rightValid : (right cpu).Valid
  resultValid : (destination cpu).Valid
  stackValid : (stack cpu).Valid
  stackSepCode : ∀ r : Image, (stack cpu).Disjoint (extent cpu r)
  stackSepPool : (stack cpu).Disjoint (constants cpu)
  stackSepLeft : (stack cpu).Disjoint (left cpu)
  stackSepRight : (stack cpu).Disjoint (right cpu)
  stackSepResult : (stack cpu).Disjoint (destination cpu)
  resultSepCode : ∀ r : Image, (destination cpu).Disjoint (extent cpu r)
  resultSepPool : (destination cpu).Disjoint (constants cpu)
  leftAlias : (destination cpu).base = (left cpu).base ∨ (destination cpu).Disjoint (left cpu)
  rightAlias : (destination cpu).base = (right cpu).base ∨ (destination cpu).Disjoint (right cpu)
  leftCanonical : (inputCoefficients cpu.mem (left cpu).base).canonical
  rightCanonical : (inputCoefficients cpu.mem (right cpu).base).canonical
  alignedStack : (cpu.reg 2).toNat % 16 = 0
  alignedReturn : (cpu.reg 1).toNat % 2 = 0
  alignedResult : (destination cpu).base.toNat % 8 = 0
  alignedLeft : (left cpu).base.toNat % 8 = 0
  alignedRight : (right cpu).base.toNat % 8 = 0
  modulusValue : readLimbs cpu.mem (constants cpu).base = modulusWords
  negInverseValue : cpu.mem.read64 ((constants cpu).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem exact_constants (s : CPU) :
    (constants s).base = Crypto.BlsFpAdd.RISCV64.constantAddr (Image.addition.addr s) ∧
    (constants s).base = Crypto.BlsFpSub.RISCV64.constantAddr (Image.subtract.addr s) ∧
    (constants s).base = (Image.montgomery.addr s) + BitVec.ofNat 64 Crypto.BlsFpMul.riscvModulusOffset := by
  simp only [constants, Crypto.BlsFpAdd.RISCV64.constantAddr, Crypto.BlsFpSub.RISCV64.constantAddr,
    Image.addr, riscvCallee, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

theorem code_borrowed {base : Addr} (call : Invocation base)
    (r : Image) (i : Nat) (fits : i < (extent call.cpu r).bytes) :
    (parameters call.cpu).protected (r.addr call.cpu + BitVec.ofNat 64 i) := by
  exact Or.inl (Or.inl ⟨r, caller_region_contains_offset _ (call.codeValid r) _ fits⟩)

end Crypto.BlsFp2Mul.RISCV64
