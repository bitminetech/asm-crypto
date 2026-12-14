import Proofs.BlsFp6Mul.RISCVViewReplay
import Reference.P256PointLoadEthLib
import Proofs.P256PointLoad.RISCVPaired
import Proofs.P256PointLoad.RISCVScheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

structure Resources (base : Addr) where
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

open Crypto.BlsFp6Mul.RISCV64
  (view view_mem restrictMem restricted_read8 restricted_read64 restricted_scope
    restricted_read restricted_write restricted_exec)

private theorem clip_read {borrow : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : borrow.protected p) (allow : m.canRead p 1 = true) :
    (restrictMem borrow m).canRead p 1 = true := by
  refine (restricted_read (n := 1) ?_).trans allow
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using inside

private theorem clip_write {borrow : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : borrow.exclusive p) (allow : m.canWrite p 1 = true) :
    (restrictMem borrow m).canWrite p 1 = true := by
  refine (restricted_write (n := 1) ?_).trans allow
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using inside

theorem readLimbs_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  simp only [view_mem, readLimbs, restricted_read64]


theorem resources_code_held {base : Addr} (c : Resources base) (i : Image) (j : Nat)
    (fits : j < byteLength i.bytes + 2) :
    (borrowScope base c.cpu).protected (i.address base + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset (i.region base) (c.placement i).window.noWrap j fits⟩)

noncomputable def clipped {base : Addr} (c : Resources base) : Invocation base :=
  { c with
    cpu := view (borrowScope base c.cpu) c.cpu
    image := ⟨fun i j h => by
      change UInt8.ofBitVec ((view (borrowScope base c.cpu) c.cpu).mem.read8
        (i.address base + BitVec.ofNat 64 j)) = _
      simpa only [view_mem, restricted_read8] using c.image.code i j h,
      fun i => (restricted_exec (resources_code_held c i)).trans (c.image.executable i)⟩
    placement := fun i =>
      ⟨(c.placement i).window,
        (restricted_exec (resources_code_held c i)).trans (c.placement i).executable,
        (c.placement i).packed⟩
    readInput := fun p h => clip_read (.inl (.inr (.inr h))) (c.readInput p h)
    readOutput := fun p h => clip_read (.inr (.inl h)) (c.readOutput p h)
    readStack := fun p h => clip_read (.inr (.inr h)) (c.readStack p h)
    readConstants := fun p h => clip_read (.inl (.inr (.inl h))) (c.readConstants p h)
    writeOutput := fun p h => clip_write (.inl h) (c.writeOutput p h)
    writeStack := fun p h => clip_write (.inr h) (c.writeStack p h)
    prime := by simpa only [readLimbs_view] using c.prime
    one := by simpa only [readLimbs_view] using c.one
    encoding := by simpa only [readLimbs_view] using c.encoding
    coefficient := by simpa only [readLimbs_view] using c.coefficient
    inverse := by simpa only [view_mem, restricted_read64] using c.inverse
    permissions := restricted_scope _ _ }

end Crypto.P256.PointLoad.RISCV64
