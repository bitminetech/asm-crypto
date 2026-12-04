import Proofs.X25519.RISCV64Return
import Proofs.X25519.RISCV64PublicCalls

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Reg Access)

structure PublicRegisters (s t : CPU) : Prop where
  sp : s.reg 2 = t.reg 2
  scalar : s.reg 10 = t.reg 10
  coordinate : s.reg 11 = t.reg 11
  destination : s.reg 12 = t.reg 12

theorem Invocation.publicRegisters {base : BitVec 64} {a b : Invocation base}
    (agree : a.publiclyAgrees b) : PublicRegisters a.cpu b.cpu :=
  ⟨congrArg PublicBoundary.stackPointer agree.1, congrArg PublicBoundary.scalarAddress agree.1,
    congrArg PublicBoundary.coordinateAddress agree.1, congrArg PublicBoundary.resultAddress agree.1⟩

set_option maxRecDepth 8192 in
theorem prologue_events_agree {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    symbolicTrace prologue s = symbolicTrace prologue t := by
  have readPC : (allocate.step s).pc = (allocate.step t).pc := by
    change s.pc + 4#64 = t.pc + 4#64
    rw [pc]
  have stack : (allocate.step s).reg 2#5 = (allocate.step t).reg 2#5 :=
    (allocate_stack s).trans ((congrArg (· + (-624#64)) sp).trans (allocate_stack t).symm)
  have rest := fixed_trace (regs := [2#5]) (ops := saveCode) (off := 4) (by decide +kernel)
    (by decide +kernel) readPC (fun r hit => List.mem_singleton.mp hit ▸ stack)
  change [Access.fetch s.pc 4] :: symbolicTrace saveCode (allocate.step s) =
    [Access.fetch t.pc 4] :: symbolicTrace saveCode (allocate.step t)
  rw [pc, rest]

theorem input_events_agree {s t : CPU} (pc : s.pc = t.pc) (addresses : PublicRegisters s t) :
    symbolicTrace inputSetup s = symbolicTrace inputSetup t := by
  apply fixed_trace (regs := [2#5,10#5,11#5]) (off := 56) (by decide +kernel) (by decide +kernel) pc
  intro r found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl
  · exact addresses.sp
  · exact addresses.scalar
  · exact addresses.coordinate

theorem PublicRegisters.entered {s t : CPU} (addresses : PublicRegisters s t) :
    PublicRegisters (entered s) (entered t) := by
  obtain ⟨spA, regsA, _, _⟩ := entered_frame s
  obtain ⟨spB, regsB, _, _⟩ := entered_frame t
  exact ⟨spA.trans ((congrArg (· - 624#64) addresses.sp).trans spB.symm),
    (regsA 10 (by decide)).trans (addresses.scalar.trans (regsB 10 (by decide)).symm),
    (regsA 11 (by decide)).trans (addresses.coordinate.trans (regsB 11 (by decide)).symm),
    (regsA 12 (by decide)).trans (addresses.destination.trans (regsB 12 (by decide)).symm)⟩

theorem return_events_agree {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    symbolicTrace epilogue s = symbolicTrace epilogue t := by
  have head := fixed_trace (regs := [2#5]) (ops := reloads) (off := 652) (by decide +kernel)
    (by decide +kernel) pc (fun r seen => List.mem_singleton.mp seen ▸ sp)
  have after : (run reloads s).pc = (run reloads t).pc := by
    rw [run_linear_pc s (ops := reloads) (by decide +kernel), run_linear_pc t (ops := reloads) (by decide +kernel), pc]
  have tail := pure_trace_agrees (off := 704) (ops := release) (by decide +kernel) after
    (no_memory (by decide +kernel))
  rw [epilogue_parts, symbolicTrace_append, symbolicTrace_append, head, tail]

end Crypto.X25519.Ladder.RISCV64
