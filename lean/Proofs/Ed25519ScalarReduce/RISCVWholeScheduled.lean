import Proofs.Ed25519ScalarReduce.RISCVWholePath

namespace Crypto.Ed25519.ScalarReduce.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.AES128CTR.RISCV64 (observations_length)

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scopeAt base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt base call.cpu) (event tick state)

structure Invocation.SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : SailPlacement base (scopeAt base call.cpu)

def instructionCount : Nat := code.length + 3 * ScalarMul.RISCV64.program.length + Crypto.Ed25519.ScalarAdd.RISCV64.code.length

theorem trace_length (cpu : CPU) : (trace cpu).length = instructionCount := by
  simp only [trace, wrapperTrace, mulTrace, addTrace, List.length_append, observations_length, List.length_map]
  decide +kernel

theorem Invocation.borrowed_trace {base : Addr} (call : Invocation base)
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) :
    ∀ step ∈ trace call.cpu, ∀ a ∈ step, CallAccess (scopeAt base call.cpu) (memoryEvent a) :=
  call.serial_path.borrowed_accesses permissions

theorem Invocation.scheduled {base : Addr} (call : Invocation base) (env : call.Environment)
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) :
    ∃ out, ScheduledPath base env.schedule 0 call.cpu (trace call.cpu) out ∧
      BorrowAgreement (scopeAt base call.cpu).protected (returned call.cpu) out :=
  call.serial_path.scheduled env.schedule 0 call.placed call.holds_text (BorrowAgreement.refl _ _) (call.borrowed_trace permissions)

theorem Invocation.sail_scheduled {base : Addr} (call : Invocation base) (env : call.SailEnvironment)
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scopeAt base call.cpu) call.cpu.mem)
    {out : CPU} (native : ScheduledPath base env.legacy.schedule 0 call.cpu (trace call.cpu) out) :
    ∃ machine, SailRun env.legacy.schedule 0 env.machine call.cpu (trace call.cpu) machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine :=
  native.to_sail env.placement (call.borrowed_trace permissions) env.board env.initial

theorem Invocation.scheduled_with_sail {base : Addr} (call : Invocation base) (env : call.SailEnvironment)
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) :
    ∃ out machine, BorrowAgreement (scopeAt base call.cpu).protected (returned call.cpu) out ∧
      SailRun env.legacy.schedule 0 env.machine call.cpu (trace call.cpu) machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine := by
  obtain ⟨out, native, agreement⟩ := call.scheduled env.legacy permissions
  obtain ⟨machine, official, state, system⟩ := call.sail_scheduled env permissions native
  exact ⟨out, machine, agreement, official, state, system⟩

end Crypto.Ed25519.ScalarReduce.RISCV64

#print axioms Crypto.Ed25519.ScalarReduce.RISCV64.Invocation.scheduled_with_sail
