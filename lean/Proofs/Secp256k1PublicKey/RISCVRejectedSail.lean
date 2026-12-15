import Proofs.Secp256k1PublicKey.RISCVRejectReplay
import Proofs.Secp256k1PublicKey.RISCVSail
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope frameSlot)
open Crypto.Secp256k1.PointMul.RISCV64 (restoreCode)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def rejectedEvents (s : CPU) : List (List Access) :=
  (observations entryCode s ++ observations gate (entered s)) ++ observations restoreCode (tested s)

structure SailCall (base : Addr) where
  cpu : CPU
  invocation : Invocation base cpu
  permissions : ScopedPermissions (scope base cpu) cpu.mem
  placement : ∀ i : Image, ChunkCodePlacement ((imagesAt base).bytes i) ((imagesAt base).address i) cpu.mem

structure SailEnvironment {base : Addr} (c : SailCall base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

structure RejectedSail {base : Addr} (c : SailCall base) (actual : CPU) : Prop where
  status : actual.reg 10#5 = 4#64
  stack : actual.reg 2#5 = c.cpu.reg 2#5
  pc : actual.pc = c.cpu.reg 1#5
  savedRegs : ∀ i : Fin 13, actual.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  protectedOutsideFrame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    actual.mem.cells p = c.cpu.mem.cells p

theorem reject_on_sail {base : Addr} (c : SailCall base) (env : SailEnvironment c)
    (bad : valid (inputValue c.cpu) = false) :
    ∃ actual machine, SailRun env.schedule 0 env.machine c.cpu (rejectedEvents c.cpu) machine actual ∧
      StateAgrees machine actual ∧ SystemRegistersAgree env.machine machine ∧ RejectedSail c actual ∧
      (∀ p, (output c.cpu).Contains p → actual.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ rejectedEvents c.cpu, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  obtain ⟨path, result⟩ := rejected_replay c.invocation bad
  have borrowed := path.borrowed_accesses c.permissions
  have held (r : Image) (j : Nat) (fit : j < byteLength ((imagesAt base).bytes r) + 2) :
      (scope base c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr ⟨r, caller_region_contains_offset (codeRegion base r) (c.invocation.codeExtent r) j fit⟩))
  obtain ⟨actual, scheduled, agreement⟩ := path.scheduled env.schedule 0
    (BorrowAgreement.refl _ _) (fun e he a ha => within_scope (borrowed e he a ha))
    (fun r j fit => held r j (by omega))
  obtain ⟨machine, ran, agrees, system⟩ := scheduled_transfer_preserves_system scheduled c.invocation.loaded
    c.placement held env.ram borrowed env.board env.initial
  have reg r : actual.reg r = (rejected c.cpu).reg r := by
    simp only [Crypto.RISCV64.CPU.reg, agreement.registers]
  have stable p (inside : (scope base c.cpu).protected p) (outside : ¬(frame c.cpu).Contains p) :
      actual.mem.cells p = c.cpu.mem.cells p :=
    (agreement.memory p inside).symm.trans (result.outside p outside)
  exact ⟨actual, machine, ran, agrees, system,
    ⟨(reg _).trans result.status, (reg _).trans result.stack, agreement.pc.symm.trans result.pc,
      fun i => (reg _).trans (result.savedRegs i), stable⟩,
    fun p out => stable p (.inr (.inr out)) (fun inside => c.invocation.frameOutput p ⟨inside, out⟩), borrowed⟩

#print axioms reject_on_sail

end Crypto.Secp256k1.PublicKey.RISCV64
