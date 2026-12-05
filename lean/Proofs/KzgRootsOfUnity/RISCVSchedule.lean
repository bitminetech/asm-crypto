import Proofs.KzgRootsOfUnity.RISCVSerial
import Proofs.KzgRootsOfUnity.RISCVPlatform

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement Reg memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.Kzg.FrInverse.RISCV64 (block_read_same)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure Result {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) (out : CPU) : Prop where
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  globalPointer : out.reg 3#5 = s.reg 3#5
  threadPointer : out.reg 4#5 = s.reg 4#5
  value : ∀ i : Fin order, toLE 32 (readLimbs out.mem (element (s.reg 10#5) i.val).base).value =
    (reference order)[i.val]'(by rw [size_reference]; exact i.isLt)
  frame : ∀ p, (scope base s order).protected p → ¬(scope base s order).exclusive p → out.mem.cells p = s.mem.cells p

theorem result_of_schedule {base : Addr} {s t out : CPU} {order : Nat} (c : Invocation base s order)
    {events : List (List Access)} (path : LinkedReplay base s events t)
    (actual : Returned base s t order) (agreement : BorrowAgreement (scope base s order).protected t out) :
    Result c out := by
  have regs (r : Reg) : out.reg r = t.reg r := by unfold CPU.reg; rw [agreement.registers]
  obtain ⟨gp, tp⟩ := path.keeps_global_registers c.code
  refine ⟨agreement.pc.symm.trans actual.pc, (regs _).trans actual.stack, fun i => (regs _).trans (actual.saved i),
    (regs _).trans gp, (regs _).trans tp, ?_, ?_⟩
  · intro i
    have words : readLimbs t.mem (element (s.reg 10#5) i.val).base =
        readLimbs out.mem (element (s.reg 10#5) i.val).base :=
      block_read_same _ (element_valid c.tableValid i.isLt) (by rfl)
        (fun p inside => agreement.memory p (.inr (.inr (element_contains c.tableValid i.isLt inside))))
    rw [← words]
    exact prefix_reference actual.written i
  · intro p held nonexclusive
    have noWrite : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases w : ((s.mem.perm p).w && !(s.mem.perm p).x)
      · rfl
      · exact (nonexclusive (c.permissions.write p w)).elim
    exact (agreement.memory p held).symm.trans (path.keeps_fixed p noWrite)

theorem schedule {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (actual : Returned base s t order) (env : Environment base s order) :
    ∃ (out : CPU) (observations : List (List Access)), observations.length ≤ stepBound order ∧ LinkedSchedule base env.schedule 0 s observations out ∧ Result c out ∧
      ∀ event ∈ observations, ∀ a ∈ event, CallAccess (scope base s order) (memoryEvent a) := by
  obtain ⟨observations, bound, path⟩ := actual.path
  have rights := path.borrowed_accesses c.permissions
  have code (r : Routine) (i : Nat) (inside : i < byteLength r.bytes) :
      (scope base s order).protected (r.address base + BitVec.ofNat 64 i) := c.code_held _ ⟨r, i, by omega, rfl⟩
  obtain ⟨out, executed, agreement⟩ := path.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun event hit a member => within_scope (rights event hit a member)) code
  exact ⟨out, observations, bound, executed, result_of_schedule c path actual agreement, rights⟩

theorem verified_sail_schedule {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order)
    (env : Environment base s order) :
    ∃ (out : CPU) (observations : List (List Access)) (final : Machine), observations.length ≤ stepBound order ∧ SailRun env.schedule 0 env.machine s observations final out ∧ StateAgrees final out ∧
      SystemRegistersAgree env.machine final ∧ Result c out ∧
      ∀ event ∈ observations, ∀ a ∈ event, CallAccess (scope base s order) (memoryEvent a) := by
  obtain ⟨_, serialResult⟩ := serial c
  obtain ⟨out, observations, bound, scheduled, result, rights⟩ := schedule c serialResult env
  obtain ⟨final, run, view, system⟩ :=
    scheduled_transfer_preserves_system scheduled c.code env.placement c.code_held env.ram rights env.board env.initial
  exact ⟨out, observations, final, bound, run, view, system, result, rights⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
