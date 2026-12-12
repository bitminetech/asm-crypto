import Proofs.KzgBlobToPoly.RISCVSail
import Proofs.KzgBlobToPoly.Regions
import Proofs.KzgFrMul.RISCVEqual
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.KzgFrFromBytes.RISCVInvocation

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

namespace Child
export Crypto.Kzg.FrFromBytes.RISCV64 (constantRegion radixRegion)
end Child

inductive Image where
  | wrapper
  | child (which : Crypto.Kzg.FrFromBytes.RISCV64.Image)

def Image.address (base : Addr) : Image → Addr
  | .wrapper => base
  | .child which => which.address (parserBase base)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .child which => which.bytes

def imageArea (base : Addr) (i : Image) : Region := ⟨i.address base, byteLength i.bytes + 2⟩
def stackArea (s : CPU) : Region := ⟨s.reg 2#5 - 336#64, 336⟩
def savedArea (s : CPU) : Region := ⟨s.reg 2#5 - 112#64, 112⟩
def inputArea (s : CPU) (n : Nat) : Region := valuesArea (s.reg 10#5) n
def outputArea (s : CPU) (n : Nat) : Region := valuesArea (s.reg 12#5) n

def countArea (s : CPU) : Region := ⟨s.reg 11#5, 8⟩

def countWord (s : CPU) : Addr := s.mem.read64 (countArea s).base

def poolArea (base : Addr) := Child.constantRegion (parserBase base)
def radixArea (base : Addr) := Child.radixRegion (parserBase base)

def scope (base : Addr) (s : CPU) (n : Nat) : BorrowScope where
  shared p := (∃ i, (imageArea base i).Contains p) ∨ (poolArea base).Contains p ∨
    (radixArea base).Contains p ∨ (inputArea s n).Contains p ∨ (countArea s).Contains p
  exclusive p := (stackArea s).Contains p ∨ (outputArea s n).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  n : Nat
  pc : cpu.pc = base
  count : countWord cpu = BitVec.ofNat 64 n
  countAlign : (countArea cpu).base.toNat % 8 = 0
  countValid : (countArea cpu).Valid
  countRead : ∀ p, (countArea cpu).Contains p → cpu.mem.canRead p 1 = true
  images : ∀ i : Image, loaded i.bytes (i.address base) cpu
  imageValid : ∀ i : Image, (imageArea base i).Valid
  executable : ∀ i : Image, cpu.mem.canExec (i.address base) (imageArea base i).bytes = true
  codeAlign : ∀ i : Image, (i.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  outputAlign : (cpu.reg 12#5).toNat % 8 = 0
  poolAlign : (poolArea base).base.toNat % 8 = 0
  radixAlign : (radixArea base).base.toNat % 8 = 0
  stackRoom : 336 ≤ (cpu.reg 2#5).toNat
  outputValid : (outputArea cpu n).Valid
  inputValid : (inputArea cpu n).Valid
  poolValid : (poolArea base).Valid
  radixValid : (radixArea base).Valid
  stackOutput : (stackArea cpu).Disjoint (outputArea cpu n)
  separated : ∀ p, (scope base cpu n).shared p → ¬(scope base cpu n).exclusive p
  stackRead : ∀ p, (stackArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputArea cpu n).Contains p → cpu.mem.canWrite p 1 = true
  inputRead : ∀ p, (inputArea cpu n).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  radixRead : ∀ p, (radixArea base).Contains p → cpu.mem.canRead p 1 = true
  radix : (readLimbs cpu.mem (radixArea base).base).value = radixSquared
  constants : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverse : cpu.mem.read64 ((poolArea base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu c.n).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu c.n) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base) c.cpu.mem
  executable : ∀ (i : Image) tick s, s.mem.canExec (i.address base) (imageArea base i).bytes = true →
    (schedule.advance tick s).canExec (i.address base) (imageArea base i).bytes = true
  ram : ∀ p, (scope base c.cpu c.n).protected p → RAMWindow p 1

theorem Invocation.code_rights {base : Addr} (c : Invocation base) (image : Image) :
    CodeGrants image.bytes (image.address base) c.cpu := by
  refine ⟨c.codeAlign image, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro off fit
  exact (allPerm_true_iff _ _ _ _).mp (c.executable image) off (by change off < byteLength image.bytes + 2; omega)

theorem Invocation.code_held {base : Addr} (c : Invocation base) (image : Image) (off : Nat)
    (fit : off < byteLength image.bytes) :
    (scope base c.cpu c.n).protected (image.address base + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨image, caller_region_contains_offset _ (c.imageValid image) _ (by
    change off < byteLength image.bytes + 2; omega)⟩)

end Crypto.Kzg.BlobToPoly.RISCV64
