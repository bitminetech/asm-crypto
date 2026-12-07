import Proofs.P256PointLoad.RISCVImagesSail
import Proofs.P256PointLoad.Constants

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def inputAt (s : CPU) : Region := ⟨s.reg 10, 65⟩
def outputAt (s : CPU) : Region := ⟨s.reg 11, 96⟩
def stackAt (s : CPU) : Region := ⟨s.reg 2 - 272#64, 272⟩
def tableAt (base : Addr) : Region := ⟨base + 0x12e8#64, 304⟩

def Image.region (base : Addr) (i : Image) : Region := ⟨i.address base, byteLength i.bytes + 2⟩

def borrowScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ i : Image, (i.region base).Contains p) ∨ (tableAt base).Contains p ∨ (inputAt s).Contains p
  exclusive p := (outputAt s).Contains p ∨ (stackAt s).Contains p

structure ImageMap (base : Addr) (s : CPU) : Prop where
  code : ∀ i : Image, Loaded i.bytes (i.address base) s.mem
  executable : ∀ i : Image, s.mem.canExec (i.address base) (byteLength i.bytes + 2) = true

structure Invocation (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  image : ImageMap base cpu
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base) cpu.mem
  codeAligned : base.toNat % 2 = 0
  stackAvailable : 272 ≤ (cpu.reg 2).toNat
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  inputAligned : (inputAt cpu).base.toNat % 8 = 0
  outputAligned : (outputAt cpu).base.toNat % 8 = 0
  tableAligned : (tableAt base).base.toNat % 8 = 0
  inputValid : (inputAt cpu).Valid
  outputValid : (outputAt cpu).Valid
  tableValid : (tableAt base).Valid
  stackOutput : (stackAt cpu).Disjoint (outputAt cpu)
  separated : ∀ p, (borrowScope base cpu).exclusive p → ¬(borrowScope base cpu).shared p
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem
  readInput : ∀ p, (inputAt cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (outputAt cpu).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackAt cpu).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (tableAt base).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputAt cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeStack : ∀ p, (stackAt cpu).Contains p → cpu.mem.canWrite p 1 = true
  prime : readLimbs cpu.mem (tableAt base).base = primeWords
  inverse : cpu.mem.read64 ((tableAt base).base + 32#64) = 1#64
  one : readLimbs cpu.mem ((tableAt base).base + 40#64) = oneWords
  encoding : readLimbs cpu.mem ((tableAt base).base + 72#64) = encodingWords
  coefficient : readLimbs cpu.mem ((tableAt base).base + 272#64) = coefficientWords

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (borrowScope base c.cpu).protected
  ram : ∀ p, (borrowScope base c.cpu).protected p → RAMWindow p 1
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (borrowScope base c.cpu) (event tick state)

theorem image_held {base : Addr} (c : Invocation base) (i : Image) (off : Nat)
    (valid : off < byteLength i.bytes + 2) :
    (borrowScope base c.cpu).protected (i.address base + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨i, caller_region_contains_offset (i.region base) (c.placement i).window.noWrap off valid⟩)

end Crypto.P256.PointLoad.RISCV64
