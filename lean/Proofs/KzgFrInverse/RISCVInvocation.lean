import Proofs.KzgFrInverse.RISCVRoundResources
import Proofs.KzgFrInverse.RISCVFrameBridge
import Proofs.KzgFrInverse.RISCVSailLinked
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def sourceArea (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def resultArea (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def totalStack (s : CPU) : Region := stackRegion (s.reg 2#5) 368
def inverseSaved (s : CPU) : Region := regionSlice (totalStack s) 256 104
def powerSaved (s : CPU) : Region := regionSlice (totalStack s) 144 104
def operandSlots (s : CPU) : Region := regionSlice (totalStack s) 0 144

def codeArea (base : Addr) (r : Routine) : Region := ⟨r.address base, byteLength r.bytes + 2⟩
def linkedExponent (base : Addr) : Region := ⟨base + BitVec.ofNat 64 riscvExponentOffset, 32⟩
def linkedOne (base : Addr) : Region := ⟨powerBase base + BitVec.ofNat 64 riscvOneOffset, 32⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ r : Routine, (codeArea base r).Contains p) ∨
    (linkedExponent base).Contains p ∨ (linkedOne base).Contains p ∨ (modulusArea base).Contains p ∨
    ((sourceArea s).Contains p ∧ ¬(resultArea s).Contains p)
  exclusive p := (totalStack s).Contains p ∨ (resultArea s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : LinkedCodeLoaded base cpu.mem
  codeValid : ∀ r : Routine, (codeArea base r).Valid
  exec : ∀ r : Routine, cpu.mem.canExec (codeArea base r).base (codeArea base r).bytes = true
  codeAlignment : ∀ r : Routine, (r.address base).toNat % 2 = 0
  stackAvailable : 368 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  sourceExtent : (sourceArea cpu).Valid
  resultExtent : (resultArea cpu).Valid
  sourceAligned : (sourceArea cpu).base.toNat % 8 = 0
  resultAligned : (resultArea cpu).base.toNat % 8 = 0
  sourceRead : ∀ p, (sourceArea cpu).Contains p → cpu.mem.canRead p 1 = true
  resultWrite : ∀ p, (resultArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (totalStack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (totalStack cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackSource : (totalStack cpu).Disjoint (sourceArea cpu)
  stackResult : (totalStack cpu).Disjoint (resultArea cpu)
  exponentExtent : (linkedExponent base).Valid
  exponentAligned : (linkedExponent base).base.toNat % 8 = 0
  exponentRead : ∀ p, (linkedExponent base).Contains p → cpu.mem.canRead p 1 = true
  exponentMatch : ∀ i : Fin 4, cpu.mem.read64 ((linkedExponent base).base + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val
  stackExponent : (totalStack cpu).Disjoint (linkedExponent base)
  oneExtent : (linkedOne base).Valid
  oneAligned : (linkedOne base).base.toNat % 8 = 0
  oneRead : ∀ p, (linkedOne base).Contains p → cpu.mem.canRead p 1 = true
  oneMatch : readLimbs cpu.mem (linkedOne base).base = oneWords
  stackOne : (totalStack cpu).Disjoint (linkedOne base)
  poolExtent : (modulusArea base).Valid
  poolAligned : (modulusArea base).base.toNat % 8 = 0
  poolRead : ∀ p, (modulusArea base).Contains p → cpu.mem.canRead p 1 = true
  modulusMatch : readLimbs cpu.mem (modulusArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((modulusArea base).base + 32#64) = BitVec.ofNat 64 negInverse
  stackPool : (totalStack cpu).Disjoint (modulusArea base)
  canonical : (readLimbs cpu.mem (sourceArea cpu).base).value < modulus
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem Invocation.stack_extent {base : Addr} (c : Invocation base) : (totalStack c.cpu).Valid :=
  Crypto.HMACSHA256.stackRegion_valid (c.cpu.reg 2#5) 368 c.stackAvailable

theorem Invocation.code_grants {base : Addr} (c : Invocation base) (r : Routine) :
    CodeGrants r.bytes (r.address base) c.cpu := by
  refine ⟨c.codeAlignment r, ?_⟩
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
  intro j within
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (c.exec r) j (by change j < byteLength r.bytes + 2; omega)

theorem Invocation.code_held {base : Addr} (c : Invocation base) (p : Addr) (inside : codeBytes base p) :
    (scope base c.cpu).protected p := by
  obtain ⟨r, i, span, rfl⟩ := inside
  exact .inl (.inl ⟨r, Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid r) i span⟩)

end Crypto.Kzg.FrInverse.RISCV64
