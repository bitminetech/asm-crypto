import Proofs.Ed25519ScalarReduce.RISCVClipped

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append run_core run_keeps_register)

private def linkedProgram : List Op :=
  Fragment.first.code.map Op.core ++ ScalarMul.RISCV64.program.map Op.core ++
  Fragment.second.code.map Op.core ++ ScalarMul.RISCV64.program.map Op.core ++
  Fragment.add.code.map Op.core ++ Crypto.Ed25519.ScalarAdd.RISCV64.code ++
  Fragment.final.code.map Op.core ++ ScalarMul.RISCV64.program.map Op.core ++ Fragment.restore.code.map Op.core

private theorem program_result (s : CPU) : runDecoded linkedProgram s = returned s := by
  simp only [linkedProgram, run_append, run_core, first_fragment_state_ambient, lower_execution, upper_fragment,
    upper_execution, sum_fragment]
  have sumRun : runDecoded Crypto.Ed25519.ScalarAdd.RISCV64.code (sumEntry s) = afterSum s := sum_execution s
  rw [sumRun, final_fragment, final_execution]
  rfl

private theorem global_registers (s : CPU) :
    (returned s).reg 3 = s.reg 3 ∧ (returned s).reg 4 = s.reg 4 := by
  rw [← program_result]
  exact ⟨run_keeps_register _ _ 3 (by decide +kernel), run_keeps_register _ _ 4 (by decide +kernel)⟩

def execution {base : Addr} (call : Invocation base) (env : call.SailEnvironment)
    (events : List (List Access)) (state : CPU × Machine) : Prop :=
  ScheduledPath base env.legacy.schedule 0 call.cpu events state.1 ∧
  SailRun env.legacy.schedule 0 env.machine call.cpu events state.2 state.1 ∧
  StateAgrees state.2 state.1 ∧ SystemRegistersAgree env.machine state.2 ∧
  readGpr state.2 3 = readGpr env.machine 3 ∧
  readGpr state.2 4 = readGpr env.machine 4

private theorem Invocation.run {base : Addr} (call : Invocation base) (env : call.SailEnvironment) :
    ∃ state, execution call env (trace call.cpu) state ∧ Result call state.1 := by
  obtain ⟨out, native, agreement⟩ := call.serial_path.scheduled env.legacy.schedule 0 call.placed call.holds_text
    (Crypto.RISCV64.BorrowAgreement.refl _ _) call.borrowed_trace_ambient
  obtain ⟨machine, official, state, system⟩ := native.to_sail env.placement call.borrowed_trace_ambient env.board env.initial
  have result := call.result_from_agreement (global_registers _) agreement
  have gp := (state.regs.gprs 3).trans ((congrArg some result.globalPointer).trans (env.initial.regs.gprs 3).symm)
  have tp := (state.regs.gprs 4).trans ((congrArg some result.threadPointer).trans (env.initial.regs.gprs 4).symm)
  exact ⟨(out, machine), ⟨native, official, state, system, gp, tp⟩, result⟩

def specification : BorrowedNative where
  State := CPU × Machine
  Event := List Access
  Call := Invocation
  Environment := Invocation.SailEnvironment
  Profile := fun _ => Unit
  scope := fun {base} call => scopeAt base call.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick state := env.legacy.event tick state.1
  permittedEnvironment env tick state := env.legacy.permitted tick state.1
  result call state := Result call state.1
  stepBound _ := instructionCount
  scheduled := execution
  costed call env _ events state cost := execution call env events state ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace ed25519_scalar_reduce

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun run => run.1)
  · intro base call env
    obtain ⟨out, checked, result⟩ := call.run env
    refine ⟨out, trace call.cpu, checked, (trace_length _).le, result, ?_⟩
    intro step hit access member
    obtain ⟨actual, participated, rfl⟩ := List.mem_map.mp member
    exact call.borrowed_trace_ambient step hit actual participated
  · intro base a b envA envB same _
    obtain ⟨outA, checkedA, _⟩ := a.run envA
    obtain ⟨outB, checkedB, _⟩ := b.run envB
    rw [← whole_trace_public a b same] at checkedB
    exact ⟨outA, outB, trace a.cpu, (trace a.cpu).length, ⟨checkedA, rfl⟩, ⟨checkedB, rfl⟩⟩

end ed25519_scalar_reduce
end Crypto.Ed25519.ScalarReduce.RISCV64

#print axioms Crypto.Ed25519.ScalarReduce.RISCV64.ed25519_scalar_reduce.equal
