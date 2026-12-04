import Proofs.X25519Invert.RISCV64SailLinked
import Proofs.X25519Invert.RISCV64Regions

namespace Crypto.X25519.Invert.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Keccak256 (byteLength)

def exponentRegion (base : Addr) : Region := ⟨tableBase base, 32⟩

def callScope (base : Addr) (s : CPU) : BorrowScope where
  shared p :=
    codeBytes base p ∨ (exponentRegion base).Contains p ∨
      ((inputRegion s).Contains p ∧ ¬(resultRegion s).Contains p)
  exclusive p := (resultRegion s).Contains p ∨ (fullStack s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  aligned : base.toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  regions : EntryRegions cpu
  code : LinkedCodeLoaded base cpu.mem
  placement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) cpu.mem
  table : TableLoaded base cpu.mem
  tableValid : (exponentRegion base).Valid
  permissions : ScopedPermissions (callScope base cpu) cpu.mem
  window : ∀ p, (callScope base cpu).protected p → RAMWindow p 1

theorem Invocation.code_rights {base : Addr} (call : Invocation base) : CodeRights base call.cpu := by
  constructor
  intro r
  refine ⟨?_, ?_⟩
  · change (base + BitVec.ofNat 64 r.offset).toNat % 2 = 0
    have even : base.toNat % 2 = 0 := by have := call.aligned; omega
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : (2 : Nat) ∣ 2^64), Nat.add_mod, even]
    cases r <;> decide +kernel
  · exact (allPerm_true_iff _ _ _ _).mpr (fun i hi =>
      (allPerm_true_iff _ _ _ _).mp (call.placement r).executable i (by omega))

theorem Invocation.holds_code {base : Addr} (call : Invocation base) {p : Addr}
    (inside : codeBytes base p) : (callScope base call.cpu).protected p := Or.inl (Or.inl inside)

theorem Invocation.schedule_replay {base : Addr} (call : Invocation base)
    {serial : CPU} {trace : List (List Access)} (path : LinkedReplay base call.cpu trace serial)
    (env : MemorySchedule (callScope base call.cpu).protected)
    {machine : Machine} (board : ScalarBoard machine) (view : StateAgrees machine call.cpu) :
    ∃ out final, SailRun env 0 machine call.cpu trace final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement (callScope base call.cpu).protected serial out ∧
      ∀ e ∈ trace, ∀ a ∈ e, CallAccess (callScope base call.cpu) (memoryEvent a) := by
  have accesses := path.borrowed_accesses call.permissions
  obtain ⟨out, checked, agreement⟩ := path.scheduled env 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (accesses e he a ha))
    (fun r i hi => call.holds_code ⟨r, i, by omega, rfl⟩)
  obtain ⟨final, retires, agrees, system⟩ := scheduled_transfer_preserves_system checked call.code call.placement
    (fun _ => call.holds_code) call.window accesses board view
  exact ⟨out, final, retires, agrees, system, agreement, accesses⟩

end Crypto.X25519.Invert.RISCV64
