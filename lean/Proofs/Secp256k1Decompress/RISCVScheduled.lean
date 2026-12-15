import Proofs.Secp256k1Decompress.RISCVPlatform
import Proofs.Secp256k1Decompress.RISCVOutcome

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay Scheduled)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer within_scope frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 19500
set_option maxHeartbeats 240000

attribute [local irreducible] agrees


theorem schedule {base : Addr} (c : Call base) (env : c.Environment)
    {serial : CPU} {events} (path : Replay (imagesAt base) c.cpu events serial) :
    ∃ actual, Scheduled (imagesAt base) env.schedule 0 c.cpu events actual ∧
      BorrowAgreement (borrowScope base c.cpu).protected serial actual ∧
      ∀ step ∈ events, ∀ a ∈ step.map memoryEvent, CallAccess (borrowScope base c.cpu) a := by
  have rights := path.borrowed_accesses c.permissions
  obtain ⟨out,run,same⟩ := path.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e seen a present => within_scope (rights e seen a present)) (fun r i inside => code_held c r i (by omega))
  refine ⟨out,run,same,?_⟩
  intro step seen a granted
  obtain ⟨event,h,rfl⟩ := List.mem_map.mp granted
  exact rights step seen event h

theorem scheduled_outcome {base : Addr} (c : Call base) {u serial out : CPU} {events}
    (path : Replay (imagesAt base) c.cpu events serial) (d : Result base c.cpu u)
    (r : Returned c.cpu u serial)
    (same : BorrowAgreement (borrowScope base c.cpu).protected serial out) : Outcome c out := by
  have regs (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg,same.registers]
  have mem (p) (h : (borrowScope base c.cpu).protected p) : out.mem.cells p = u.mem.cells p :=
    (same.memory p h).symm.trans (by rw [r.memory])
  refine ⟨?_,same.pc.symm.trans r.pc,(regs _).trans r.stack,
    fun i => (regs _).trans (r.restored i),fun j h => (regs _).trans (keeps_platform path c.invocation.code j h),?_⟩
  · exact d.value.transfer ((regs _).trans r.status) c.invocation.output.extent
      (fun p h => mem p (.inr (.inr h)))
  · intro p held ex
    exact (mem p held).trans (d.unchanged p (fun h => ex (.inl h)) (fun h => ex (.inr h)))

end Crypto.Secp256k1.Decompress.RISCV64
