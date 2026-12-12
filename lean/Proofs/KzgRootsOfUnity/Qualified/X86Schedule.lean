import Proofs.KzgRootsOfUnity.Qualified.X86Borrow
import Proofs.KzgRootsOfUnity.Qualified.X86Finish
import Proofs.KzgRootsOfUnity.Qualified.X86Platform

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess savedReg byteView)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform same_cell_of_read)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)

structure Result {base : Val} {s : Cpu} {order : Nat} (_ : Invocation base s order) (out : Cpu) : Prop where
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : abiPlatform out = abiPlatform s
  written : Prefix (byteView out.mem) (s.regs.get .rsi) order order
  frame : ∀ p, (scope base s order).protected p → ¬(scope base s order).exclusive p →
    out.mem.read p = s.mem.read p

theorem schedule {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    (facts : Returned c.borrowed t) (env : Environment (scope base s order)) :
    ∃ (out : Cpu) (events : List Event), events.length ≤ stepBound order ∧ LinkedSchedule base c.authority env 0 s events out ∧ Result c out ∧
      (∀ e ∈ events, CallAccess (scope base s order) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∀ p, ¬(scope base s order).exclusive p → t.mem.read p = s.mem.read p) := by
  obtain ⟨events, bound, path⟩ := facts.path
  obtain ⟨m, actual, held⟩ := path.scheduled env c.borrowed.permissions
    (fun r j h => .inl (c.wrapper_shared r j h))
    (fun j h => .inl (c.multiply_shared j h)) 0 s.mem (KeepsBorrowed.refl _ _)
  have entry : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  have native : LinkedSchedule base c.authority env 0 s events {t with mem := m} := by
    apply Eq.mp (congrArg (fun q : Cpu => LinkedSchedule base c.authority env 0 q events {t with mem := m}) entry)
    exact LinkedSchedule.widen actual
  have frame : ∀ p, ¬(scope base s order).exclusive p → t.mem.read p = s.mem.read p :=
    fun p outside => path.keeps_unwritable p (fun h => outside h.2)
  refine ⟨_, events, bound, native, ⟨facts.pc, facts.stack, facts.live, facts.status, facts.saved, path.keeps_platform, ?_, ?_⟩,
    path.borrowed_accesses c.borrowed.permissions, frame⟩
  · intro i index
    have words := block_read_same (element (s.regs.get .rsi) i)
      (element_valid c.tableValid index) (by rfl : 32 ≤ (element (s.regs.get .rsi) i).bytes)
      (m := byteView m) (n := byteView t.mem) (fun p inside => by
        exact same_cell_of_read (held p (.inr (.inr (element_contains c.tableValid index inside)))))
    rw [words]
    exact facts.written i index
  · intro p heldP outside
    exact (held p heldP).trans (frame p outside)

theorem verified_schedule {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order)
    (env : Environment (scope base s order)) :
    ∃ (out : Cpu) (events : List Event), events.length ≤ stepBound order ∧ LinkedSchedule base c.authority env 0 s events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base s order) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨_, reference⟩ := serial c.borrowed
  obtain ⟨out, events, bound, actual, result, owned, _⟩ := schedule c reference env
  exact ⟨out, events, bound, actual, result, owned⟩

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
