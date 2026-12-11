import Proofs.KzgFrToBytes.RISCVEncoding
import Proofs.KzgFrCanonical.RISCVSchedule

namespace Crypto.Kzg.FrToBytes.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

inductive Image
  | wrapper
  | child (r : Crypto.Kzg.FrCanonical.RISCV64.Image)

def Image.address (base : Addr) : Image → Addr
  | .wrapper => base
  | .child r => r.address (canonicalBase base)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .child r => r.bytes

def Image.suffix : Image → Array UInt8
  | .wrapper => riscvSuffix.toArray
  | .child r => r.fetchSuffix

def imageRegion (base : Addr) (r : Image) : Region := ⟨r.address base, byteLength r.bytes + 2⟩
def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 368#64, 368⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def constantsRegion (base : Addr) : Region := Crypto.Kzg.FrCanonical.RISCV64.constantRegion (canonicalBase base)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ r, (imageRegion base r).Contains p) ∨ (constantsRegion base).Contains p ∨
    (inputRegion s).Contains p
  exclusive p := (outputRegion s).Contains p ∨ (stackRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  fetchSuffix : ∀ (r : Image) (j : Fin 2),
    cpu.mem.read8 (r.address base + BitVec.ofNat 64 (byteLength r.bytes + j.val)) = r.suffix[j.val]!.toBitVec
  imageValid : ∀ r, (imageRegion base r).Valid
  executable : ∀ r : Image, cpu.mem.canExec (r.address base) (byteLength r.bytes + 2) = true
  imageAlign : ∀ r : Image, (r.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  stackRoom : 368 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantsRegion base).Valid
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constants : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base c.cpu) (event tick s)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ r : Image, ChunkCodePlacement r.bytes (r.address base) c.cpu.mem
  executable : ∀ (r : Image) tick s, s.mem.canExec (r.address base) (byteLength r.bytes + 2) = true →
    (schedule.advance tick s).canExec (r.address base) (byteLength r.bytes + 2) = true
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

theorem Invocation.code_grant {base : Addr} (c : Invocation base) (r : Image) :
    CodeGrants r.bytes (r.address base) c.cpu := by
  refine ⟨c.imageAlign r, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  exact fun i inside => (allPerm_true_iff _ _ _ _).mp (c.executable r) i (by omega)

theorem Invocation.image_held {base : Addr} (c : Invocation base) (r : Image) (off : Nat)
    (inside : off < byteLength r.bytes + 2) : (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) off inside⟩)

end Crypto.Kzg.FrToBytes.RISCV64
