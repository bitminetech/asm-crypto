import Proofs.KzgRootsOfUnity.Qualified.RISCVBorrow
import Proofs.KzgRootsOfUnity.Qualified.RISCVPlatform
import Proofs.KzgRootsOfUnity.Qualified.RISCVSailLinked

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement Reg memoryEvent)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.FrPow.RISCV64 (saved block_read_same)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_mem restricted_read64)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs wordAt)
open Crypto.RISCV64.SailPort

structure Result {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) (out : CPU) : Prop where
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  status : out.reg 10#5 = 0
  saved : ∀ i : Fin 13, out.reg (saved[i.val]?.getD 0) = s.reg (saved[i.val]?.getD 0)
  globalPointer : out.reg 3#5 = s.reg 3#5
  threadPointer : out.reg 4#5 = s.reg 4#5
  value : Prefix out.mem (s.reg 11#5) order order
  frame : ∀ p, (scope base s order).protected p → ¬(scope base s order).exclusive p → out.mem.cells p = s.mem.cells p

theorem scheduled_owned {base : Addr} {s modeled : CPU} {order : Nat} (c : Invocation base s order)
    (env : Environment base s order) {events : List (List Access)}
    (path : LinkedReplay base (view (scope base s order) s) events modeled) :
    ∃ actual out, LinkedReplay base s events actual ∧ modeled = view (scope base s order) actual ∧
      LinkedSchedule base env.schedule 0 s events out ∧ BorrowAgreement (scope base s order).protected actual out ∧
      (∀ p, ¬(scope base s order).exclusive p → actual.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base s order) (memoryEvent a) := by
  have rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base s order) (memoryEvent a) :=
    path.borrowed_accesses c.borrowed.permissions
  have code (r : Routine) (i : Nat) (inside : i < byteLength r.bytes) :
      (scope base s order).protected (r.address base + BitVec.ofNat 64 i) := c.code_held _ ⟨r, i, by omega, rfl⟩
  obtain ⟨actual, walk, shape, frame⟩ := path.restore (scope base s order) s rfl
  obtain ⟨out, run, agrees⟩ := walk.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e seen a member => within_scope (rights e seen a member)) code
  exact ⟨actual, out, walk, shape, run, agrees, frame, rights⟩

theorem verified_sail_schedule {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order)
    (env : Environment base s order) :
    ∃ (out : CPU) (events : List (List Access)) (final : Machine),
      events.length ≤ stepBound order ∧ SailRun env.schedule 0 env.machine s events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree env.machine final ∧ Result c out ∧
      ∀ event ∈ events, ∀ a ∈ event, CallAccess (scope base s order) (memoryEvent a) := by
  obtain ⟨modeled, outcome⟩ := serial c.borrowed
  obtain ⟨events, bound, path⟩ := outcome.path
  obtain ⟨actual, out, walk, shape, scheduled, agreement, frame, rights⟩ := scheduled_owned c env path
  have regs (r : Reg) : out.reg r = actual.reg r := by unfold CPU.reg; rw [agreement.registers]
  have modelRegs (r : Reg) : modeled.reg r = actual.reg r := by rw [shape, view_register]
  obtain ⟨gp, tp⟩ := walk.keeps_global_registers c.code
  obtain ⟨final, run, machineView, system⟩ :=
    scheduled_transfer_preserves_system scheduled c.code env.placement c.code_held env.ram rights env.board env.initial
  refine ⟨out, events, final, bound, run, machineView, system, ⟨?_, ?_, ?_, ?_, (regs _).trans gp, (regs _).trans tp, ?_, ?_⟩, rights⟩
  · exact agreement.pc.symm.trans ((congrArg CPU.pc shape).symm.trans outcome.pc)
  · exact (regs _).trans ((modelRegs _).symm.trans outcome.stack)
  · exact (regs _).trans ((modelRegs _).symm.trans outcome.status)
  · exact fun i => (regs _).trans ((modelRegs _).symm.trans (outcome.saved i))
  · intro i hit
    have words := block_read_same (element (s.reg 11#5) i) (element_valid c.tableValid hit) (by rfl)
      (fun p inside => agreement.memory p (.inr (.inr (element_contains c.tableValid hit inside))))
    have value := outcome.written i hit
    rw [shape] at value
    rw [← words]
    simpa only [view_mem, view_register, readLimbs, wordAt, restricted_read64] using value
  · intro p held noWrite
    exact (agreement.memory p held).symm.trans (frame p noWrite)

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
