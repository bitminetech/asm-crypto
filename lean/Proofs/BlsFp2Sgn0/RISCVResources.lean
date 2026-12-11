import Proofs.BlsFp2Sgn0.RISCVImages
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

def imageRegion (base : Addr) (r : Image) : Region := ⟨r.address base, byteLength r.bytes + 2⟩
def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 400#64, 400⟩
def componentStack (s : CPU) := regionSlice (stackRegion s) 0 240
def scratch (s : CPU) := regionSlice (stackRegion s) 240 48
def savedFrame (s : CPU) := regionSlice (stackRegion s) 288 104

def inputRegion (s : CPU) : Region := ⟨s.reg 10#5, 96⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 11#5, 8⟩
def coefficient (s : CPU) (upper : Bool) := regionSlice (inputRegion s) (if upper then 48 else 0) 48
abbrev constantPool (base : Addr) := Crypto.BlsFpCanonical.RISCV64.StandardCall.constantRegion (canonicalBase base)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ r, (imageRegion base r).Contains p) ∨ (constantPool base).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (outputRegion s).Contains p ∨ (stackRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r, (imageRegion base r).Valid
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantPool base).base.toNat % 8 = 0
  stackRoom : 400 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantPool base).Valid
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  lowCanonical : (readLimbs cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readLimbs cpu.mem (coefficient cpu true).base).value < modulus
  constants : readLimbs cpu.mem (constantPool base).base = modulusWords
  inverse : cpu.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  permissions : ScopedPermissions (scope base cpu) cpu.mem

structure AmbientInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r, (imageRegion base r).Valid
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantPool base).base.toNat % 8 = 0
  stackRoom : 400 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantPool base).Valid
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantPool base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  lowCanonical : (readLimbs cpu.mem (coefficient cpu false).base).value < modulus
  highCanonical : (readLimbs cpu.mem (coefficient cpu true).base).value < modulus
  constants : readLimbs cpu.mem (constantPool base).base = modulusWords
  inverse : cpu.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure AmbientInvocation.Environment {base : Addr} (c : AmbientInvocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  reference : Machine
  board : ScalarBoard reference
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base c.cpu) (event tick s)
  initial : StateAgrees reference c.cpu
  placement : ∀ r : Image, ChunkCodePlacement r.bytes (r.address base) c.cpu.mem
  countValid : ∀ (r : Image) tick s, s.mem.canExec (r.address base) (byteLength r.bytes + 2) = true →
    (schedule.advance tick s).canExec (r.address base) (byteLength r.bytes + 2) = true

theorem Invocation.code_grants {base : Addr} (c : Invocation base) (r : Image) :
    CodeGrants r.bytes (r.address base) c.cpu := by
  refine ⟨c.imageAlign r, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  exact fun i inside => (allPerm_true_iff _ _ _ _).mp (c.executable r) i (by omega)

theorem Invocation.image_held {base : Addr} (c : Invocation base) (r : Image) (off : Nat)
    (inside : off < byteLength r.bytes + 2) : (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) off inside⟩)

theorem component_sp (s t : CPU) (sp : t.reg 2#5 = s.reg 2#5 - 160#64) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion t = componentStack s := by
  unfold Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion componentStack stackRegion regionSlice
  rw [sp, BitVec.sub_sub]
  simp

theorem scratch_location (s : CPU) : (scratch s).base = s.reg 2#5 - 160#64 := by
  simp [scratch, regionSlice, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.BlsFp2Sgn0.RISCV64
