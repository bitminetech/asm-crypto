import Proofs.Ed25519FePow.RISCV64Return
import Proofs.Ed25519FePow.RISCV64Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction PermittedNativeTrace
  PointCoreABI fieldAt fieldAt_agrees)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base call.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  value : RepresentsPower (fieldAt call.cpu (call.cpu.reg 10#5)) (fieldAt call.cpu (call.cpu.reg 11#5))
    (fieldAt out (call.cpu.reg 12#5))
  status : out.reg 10#5 = 0#64
  abi : PointCoreABI call.cpu out
  shared : ∀ p, (scope base call.cpu).shared p → ¬(scope base call.cpu).exclusive p →
    out.mem.cells p = call.cpu.mem.cells p

private def scheduled {base : Addr} (call : Invocation base) (env : call.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
      env.machine call.cpu events next out ∧
    StateAgrees next out ∧ SystemRegistersAgree env.machine next

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scope base call.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := scheduled
  costed := fun call env _ events out units => scheduled call env events out ∧ units = events.length
  samePublic := SamePublic

private theorem permission_trace {p : Addr → Prop} {s out : CPU} {events}
    (trace : BorrowedSailTrace p s events out) : PermittedNativeTrace s events out := by
  induction trace with
  | nil => exact .nil _
  | step one rest ih => exact .step _ one.permitted.permitted ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem lift_result {base : Addr} (call : Invocation base) (env : call.Environment)
    {serial : CPU} {events} (trace : BorrowedSailTrace (scope base call.cpu).protected call.cpu events serial)
    (abi : PointCoreABI call.cpu serial) (status : serial.reg 10#5 = 0#64)
    (value : RepresentsPower (fieldAt call.cpu (call.cpu.reg 10#5)) (fieldAt call.cpu (call.cpu.reg 11#5))
      (fieldAt serial (call.cpu.reg 12#5))) : ∃ out, scheduled call env events out ∧ Result call out := by
  obtain ⟨next, out, run, initial, same, system⟩ :=
    trace.schedule env.schedule 0 call.cpu (BorrowAgreement.refl _ _) env.machine env.board env.initial
  have regs (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [same.registers]
  have output : fieldAt out (call.cpu.reg 12#5) = fieldAt serial (call.cpu.reg 12#5) :=
    fieldAt_agrees serial out _ (fun j =>
      (same.memory _ (.inr (.inr (caller_region_contains_offset _ call.outputRAM.noWrap j.val j.isLt)))).symm)
  have stays (p : Addr) (shared : (scope base call.cpu).shared p) (outside : ¬(scope base call.cpu).exclusive p) :
      out.mem.cells p = call.cpu.mem.cells p := by
    have readonly : ((call.cpu.mem.perm p).w && !(call.cpu.mem.perm p).x) = false := by
      cases h : ((call.cpu.mem.perm p).w && !(call.cpu.mem.perm p).x)
      · rfl
      · exact (outside (call.permissions.write p h)).elim
    exact (same.memory p (.inl shared)).symm.trans ((permission_trace trace).readOnly p readonly)
  have goal := (congrArg (RepresentsPower (fieldAt call.cpu (call.cpu.reg 10#5))
    (fieldAt call.cpu (call.cpu.reg 11#5))) output).mpr value
  exact ⟨out, ⟨next, run, initial, system⟩, goal, (regs _).trans status,
    ⟨(regs _).trans abi.stack, same.pc.symm.trans abi.returns, fun i => (regs _).trans (abi.regs i)⟩, stays⟩

attribute [local irreducible] powerComputed powerReturned

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  have self : SamePublic call call := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, path, _, bound⟩ := matched_call self (run_power call) (run_power call)
  let result := complete_run call
  obtain ⟨out, ran, holds⟩ := lift_result call env path result.abi result.status result.value
  refine ⟨out, events, ran, bound, holds, ?_⟩
  intro e found access member
  have mapped : access ∈ e.map memoryEvent := member
  obtain ⟨native, inStep, rfl⟩ := List.mem_map.mp mapped
  exact path.accesses call.permissions e found native inStep

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, left, right, _⟩ := matched_call same (run_power a) (run_power b)
  obtain ⟨m, outA, runA, agreesA, _, systemA⟩ :=
    left.schedule envA.schedule 0 a.cpu (BorrowAgreement.refl _ _) envA.machine envA.board envA.initial
  obtain ⟨n, outB, runB, agreesB, _, systemB⟩ :=
    right.schedule envB.schedule 0 b.cpu (BorrowAgreement.refl _ _) envB.machine envB.board envB.initial
  exact ⟨outA, outB, events, events.length, ⟨⟨m, runA, agreesA, systemA⟩, rfl⟩,
    ⟨⟨n, runB, agreesB, systemB⟩, rfl⟩⟩

namespace ed25519_fe_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end ed25519_fe_pow
end Crypto.Ed25519.FePow.RISCV64
