import Proofs.KzgFrFromBytes.RISCVStart
import Reference.KzgFrFromBytes
import Proofs.KzgFrMul.RISCVEqual
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.Kzg.FrFromBytes.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest (radixSquared digestAt digestValue)
open Crypto.Kzg.FrFromDigest.RISCV64 (frameBase)

def multiplyBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvFrMulDelta

inductive Image
  | parser | multiply

def Image.address (base : Addr) : Image → Addr
  | .parser => base
  | .multiply => multiplyBase base

def Image.bytes : Image → List (Array UInt8)
  | .parser => riscvInstructions
  | .multiply => Crypto.Kzg.FrMul.riscvInstructions

def imageRegion (base : Addr) (image : Image) : Region :=
  ⟨image.address base, byteLength image.bytes + 2⟩

def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 224#64, 224⟩
def localRegion (s : CPU) : Region := ⟨frameBase s, 144⟩
def radixRegion (base : Addr) : Region := ⟨base + BitVec.ofNat 64 riscvR2Offset, 32⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 11#5,32⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def constantRegion (base : Addr) : Region :=
  ⟨multiplyBase base + BitVec.ofNat 64 Crypto.Kzg.FrMul.riscvModulusOffset, 40⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ image, (imageRegion base image).Contains p) ∨ (constantRegion base).Contains p ∨
    (radixRegion base).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (outputRegion s).Contains p ∨ (stackRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  image : ∀ i : Image, Crypto.Poly1305.RISCV64.loaded i.bytes (i.address base) cpu
  imageValid : ∀ i : Image, (imageRegion base i).Valid
  executable : ∀ i : Image, cpu.mem.canExec (i.address base) (byteLength i.bytes + 2) = true
  codeAlign : base.toNat % 2 = 0
  multiplyAlign : (multiplyBase base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantAlign : (constantRegion base).base.toNat % 8 = 0
  stackRoom : 224 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  constantValid : (constantRegion base).Valid
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (stackRegion cpu).Disjoint (radixRegion base)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  scopeSeparated : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radix : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constants : readLimbs cpu.mem (constantRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  permissionScope : ScopedPermissions (scope base cpu) cpu.mem

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base) c.cpu.mem
  executable : ∀ (i : Image) tick s, s.mem.canExec (i.address base) (byteLength i.bytes + 2) = true →
    (schedule.advance tick s).canExec (i.address base) (byteLength i.bytes + 2) = true
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

theorem Invocation.code_grant {base : Addr} (c : Invocation base) (i : Image) :
    CodeGrants i.bytes (i.address base) c.cpu := by
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · cases i
    · exact c.codeAlign
    · exact c.multiplyAlign
  · exact fun j hj => (allPerm_true_iff _ _ _ _).mp (c.executable i) j (by omega)

theorem Invocation.image_held {base : Addr} (c : Invocation base) (i : Image) (off : Nat)
    (inside : off < byteLength i.bytes + 2) :
    (scope base c.cpu).protected (i.address base + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨i, caller_region_contains_offset _ (c.imageValid i) _ inside⟩)

theorem stack_sub {value : Addr} (width : Nat) (room : width ≤ value.toNat) :
    (value - BitVec.ofNat 64 width).toNat = value.toNat - width := by
  have bound := value.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : width < 2 ^ 64)]
  omega

theorem Invocation.local_region {base : Addr} (c : Invocation base) :
    (localRegion c.cpu).Valid ∧ (∀ p, (localRegion c.cpu).Contains p → (stackRegion c.cpu).Contains p) := by
  have room := c.stackRoom
  have outer : (stackRegion c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 224 := stack_sub 224 room
  have inner : (localRegion c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 144 := stack_sub 144 (by omega)
  have limit := (c.cpu.reg 2#5).isLt
  constructor
  · change (localRegion c.cpu).base.toNat + 144 ≤ 2 ^ 64
    omega
  · intro p inside
    change (localRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (localRegion c.cpu).base.toNat + 144 at inside
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 224
    omega

def Invocation.valid {base : Addr} (c : Invocation base) : Prop :=
  digestValue (digestAt c.cpu.mem (c.cpu.reg 11#5)) < Crypto.Kzg.FrSub.modulus

theorem constants_at (base : Addr) : (constantRegion base).base = modulusAt base := by
  unfold constantRegion multiplyBase modulusAt
  change (base + _) + _ = base + _
  rw [BitVec.add_assoc]; rfl

theorem Invocation.stackConstants {base : Addr} (c : Invocation base) :
    (stackRegion c.cpu).Disjoint (constantRegion base) := by
  intro p both
  exact c.scopeSeparated p (.inr (.inl both.2)) (.inr both.1)

end Crypto.Kzg.FrFromBytes.RISCV64
