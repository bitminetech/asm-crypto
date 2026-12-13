import Proofs.KzgShiftVals.RISCVControl
import Proofs.KzgShiftVals.RISCVSail
import Proofs.KzgShiftVals.Regions
import Proofs.KzgShiftVals.Arithmetic
import Proofs.KzgFrMul.RISCVEqual
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.KzgFrInverse.Literals

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

inductive Image
  | shift | product

def Image.address (base : Addr) : Image → Addr
  | .shift => base
  | .product => multiplyBase base

def Image.bytes : Image → List (Array UInt8)
  | .shift => riscvInstructions
  | .product => Crypto.Kzg.FrMul.riscvInstructions

def imageArea (base : Addr) (i : Image) : Region := ⟨i.address base, byteLength i.bytes + 2⟩

def stackArea (s : CPU) : Region := ⟨s.reg 2#5 - 256#64, 256⟩

def localPower (s : CPU) : Region := ⟨s.reg 2#5 - 176#64, 32⟩

def savedArea (s : CPU) : Region := ⟨s.reg 2#5 - 112#64, 112⟩

def temporaryArea (s : CPU) : Region := ⟨s.reg 2#5 - 144#64, 32⟩

def countArea (s : CPU) : Region := ⟨s.reg 11#5, 8⟩

def factorArea (s : CPU) : Region := ⟨s.reg 12#5, 32⟩

def poolArea (base : Addr) : Region :=
  ⟨multiplyBase base + BitVec.ofNat 64 Crypto.Kzg.FrMul.riscvModulusOffset, 40⟩

def oneArea (base : Addr) : Region := ⟨base + BitVec.ofNat 64 riscvOneOffset, 32⟩

def scope (base : Addr) (s : CPU) (n : Nat) : BorrowScope where
  shared p := (∃ i, (imageArea base i).Contains p) ∨ (poolArea base).Contains p ∨
    (oneArea base).Contains p ∨ (factorArea s).Contains p ∨ (countArea s).Contains p
  exclusive p := (stackArea s).Contains p ∨ (valuesArea (s.reg 10#5) n).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  n : Nat
  pc : cpu.pc = base
  count : cpu.mem.read64 (countArea cpu).base = BitVec.ofNat 64 n
  images : ∀ i : Image, loaded i.bytes (i.address base) cpu
  imageValid : ∀ i : Image, (imageArea base i).Valid
  executable : ∀ i : Image, cpu.mem.canExec (i.address base) (imageArea base i).bytes = true
  codeAlign : ∀ i : Image, (i.address base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  valuesAlign : (cpu.reg 10#5).toNat % 8 = 0
  countAlign : (countArea cpu).base.toNat % 8 = 0
  factorAlign : (factorArea cpu).base.toNat % 8 = 0
  poolAlign : (poolArea base).base.toNat % 8 = 0
  oneAlign : (oneArea base).base.toNat % 8 = 0
  stackRoom : 256 ≤ (cpu.reg 2#5).toNat
  valuesValid : (valuesArea (cpu.reg 10#5) n).Valid
  countValid : (countArea cpu).Valid
  factorValid : (factorArea cpu).Valid
  poolValid : (poolArea base).Valid
  oneValid : (oneArea base).Valid
  stackValues : (stackArea cpu).Disjoint (valuesArea (cpu.reg 10#5) n)
  separated : ∀ p, (scope base cpu n).shared p → ¬(scope base cpu n).exclusive p
  stackRead : ∀ p, (stackArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  valuesRead : ∀ p, (valuesArea (cpu.reg 10#5) n).Contains p → cpu.mem.canRead p 1 = true
  valuesWrite : ∀ p, (valuesArea (cpu.reg 10#5) n).Contains p → cpu.mem.canWrite p 1 = true
  countRead : ∀ p, (countArea cpu).Contains p → cpu.mem.canRead p 1 = true
  factorRead : ∀ p, (factorArea cpu).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  oneRead : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  factorCanonical : (readLimbs cpu.mem (factorArea cpu).base).value < modulus
  valuesCanonical : ∀ i < n, (readLimbs cpu.mem (valueArea (cpu.reg 10#5) n i).base).value < modulus
  montgomeryOne : readLimbs cpu.mem (oneArea base).base = oneWords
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

end Crypto.Kzg.ShiftVals.RISCV64
