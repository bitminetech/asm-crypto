import Proofs.P256PointLoad.RISCVOrdinary

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

structure SailEnvironment {base : Addr} (c : Invocation base) extends c.Environment where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

def SailExecution {base : Addr} {c : Invocation base} (env : SailEnvironment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailPath env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, (borrowScope base c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p
  functional : match reference (bytesAt c.cpu.mem (inputAt c.cpu).base) with
    | none => out.reg 10 = 5#64
    | some expected => out.reg 10 = 0#64 ∧ output_bytes out.mem (outputAt c.cpu).base = expected

theorem output_agreement {base : Addr} (c : Invocation base) {s t : CPU}
    (same : BorrowAgreement (borrowScope base c.cpu).protected s t) :
    output_bytes s.mem (outputAt c.cpu).base = output_bytes t.mem (outputAt c.cpu).base := by
  have point p (inside : (outputAt c.cpu).Contains p) := same.memory p (.inr (.inl inside))
  have x := read_limbs_on c.outputValid point 0 (by change 32 ≤ 96; decide)
  have y := read_limbs_on c.outputValid point 32 (by change 64 ≤ 96; decide)
  have z := read_limbs_on c.outputValid point 64 (by change 96 ≤ 96; decide)
  rw [BitVec.add_zero] at x
  simp only [output_bytes, x, y, z]

theorem realize {base : Addr} (c : Invocation base) (env : SailEnvironment c)
    {out : CPU} {events : List (List Access)} (run : Native c c.cpu events out) (result : OrdinaryReturn c out) :
    ∃ actual, SailExecution env events actual ∧ Result c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (borrowScope base c.cpu) a := by
  obtain ⟨machine, actual, execution, related, system, agrees⟩ :=
    run.scheduled env.toEnvironment 0 env.board env.initial (BorrowAgreement.refl _ _)
  obtain ⟨_, frame⟩ := result.frame
  have reg (r : Reg) : actual.reg r = out.reg r := by simp only [CPU.reg, agrees.registers]
  have cells (p : Addr) (shared : (borrowScope base c.cpu).shared p) :
      actual.mem.cells p = c.cpu.mem.cells p :=
    (agrees.memory p (.inl shared)).symm.trans (run.frame.2 p (fun exclusive => c.separated p exclusive shared))
  refine ⟨actual, ⟨machine, execution, related, system⟩,
    ⟨agrees.pc.symm.trans frame.pc, (reg 2).trans frame.stack, fun i => (reg _).trans (frame.restored i), cells, ?_⟩, ?_⟩
  · rw [reg 10, ← output_agreement c agrees]
    exact result.functional
  · intro step member access present
    obtain ⟨a, occurs, rfl⟩ := List.mem_map.mp present
    exact run.borrowed step member a occurs

end Crypto.P256.PointLoad.RISCV64
