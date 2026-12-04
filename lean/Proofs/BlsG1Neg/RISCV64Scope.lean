import Proofs.BlsG1Neg.ARM64Layout
import Proofs.BlsG1Neg.RISCV64Prepared
import Proofs.BlsG1Neg.RISCV64Sail
import Proofs.BlsFpNeg.RISCV64Equal

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt)
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open LeanRV64D

def frameRegion (s : CPU) : Region := ⟨frameBase s, 112⟩
def wrapperRegion (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩
def fpCodeRegion (base : Addr) : Region := Crypto.BlsFpNeg.RISCV64.codeRegion (calleeBase base)
def poolRegion (base : Addr) : Region := Crypto.BlsFpNeg.RISCV64.constantRegion (calleeBase base)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (fpCodeRegion base).Contains p ∨
    (poolRegion base).Contains p ∨ (wholePoint (source s)).Contains p
  exclusive p := (wholePoint (destination s)).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  wrapperLoaded : loaded riscvInstructions base cpu
  calleeLoaded : loaded fpCode (calleeBase base) cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  inputAligned : (source cpu).toNat % 8 = 0
  outputAligned : (destination cpu).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  inputExtent : (wholePoint (source cpu)).Valid
  outputExtent : (wholePoint (destination cpu)).Valid
  frameExtent : (frameRegion cpu).Valid
  wrapperExtent : (wrapperRegion base).Valid
  fpCodeExtent : (fpCodeRegion base).Valid
  poolExtent : (poolRegion base).Valid
  point : Valid (pointAt cpu.mem (source cpu))
  pool : Crypto.BlsFpNeg.RISCV64.memoryWords cpu (poolRegion base).base = Crypto.BlsFpNeg.modulusWords
  disjoint : (wholePoint (source cpu)).Disjoint (wholePoint (destination cpu))
  frameDestination : (frameRegion cpu).Disjoint (wholePoint (destination cpu))
  separation : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  wrapperExecutable : cpu.mem.canExec base (byteLength riscvInstructions + 2) = true
  fpExecutable : cpu.mem.canExec (calleeBase base) (byteLength fpCode + 2) = true
  readable : ∀ p, (wholePoint (source cpu)).Contains p ∨ (frameRegion cpu).Contains p ∨ (poolRegion base).Contains p →
    cpu.mem.canRead p 1 = true
  writable : ∀ p, (scope base cpu).exclusive p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scope base cpu) cpu.mem

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  entry : StateAgrees machine c.cpu
  wrapperPlacement : ChunkCodePlacement riscvInstructions base c.cpu.mem
  calleePlacement : ChunkCodePlacement fpCode (calleeBase base) c.cpu.mem
  wrapperExecutable : ∀ tick s, s.mem.canExec base (byteLength riscvInstructions + 2) = true →
    (schedule.advance tick s).canExec base (byteLength riscvInstructions + 2) = true
  calleeExecutable : ∀ tick s, s.mem.canExec (calleeBase base) (byteLength fpCode + 2) = true →
    (schedule.advance tick s).canExec (calleeBase base) (byteLength fpCode + 2) = true
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

theorem Invocation.code_grants {base : Addr} (c : Invocation base) :
    CodeGrants riscvInstructions base c.cpu := by
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · have aligned := c.baseAligned
    omega
  · exact fun j hj => (allPerm_true_iff _ _ _ _).mp c.wrapperExecutable j (by omega)

theorem Invocation.wrapper_held {base : Addr} (c : Invocation base) (i : Nat)
    (hi : i < byteLength riscvInstructions + 2) : (scope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (caller_region_contains_offset _ c.wrapperExtent _ hi))

theorem Invocation.callee_held {base : Addr} (c : Invocation base) (i : Nat)
    (hi : i < byteLength fpCode + 2) : (scope base c.cpu).protected (calleeBase base + BitVec.ofNat 64 i) := by
  have size : byteLength fpCode + 2 = 252 := by decide +kernel
  exact .inl (.inr (.inl (caller_region_contains_offset _ c.fpCodeExtent _ (by simpa only [size] using hi))))

end Crypto.BlsG1Neg.RISCV64
