import Proofs.Ed25519FePow.ARM64Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.FePow.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent caller_region_contains_offset projection_read64 CPUProjection SameCellsOn)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedSchedule fieldAt fieldAt_agrees)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Result {base : Word} (call : Invocation base) (out : State) : Prop where
  value : RepresentsPower (fieldAt call.cpu (call.cpu.readReg64 .x0)) (fieldAt call.cpu (call.cpu.readReg64 .x1))
    (fieldAt out (call.cpu.readReg64 .x2))
  status : out.readReg64 .x0 = 0#64
  pc : out.pc = call.cpu.readReg64 .lr
  stack : out.sp = call.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = call.cpu.readReg64 (savedRegister i.val)
  shared : ∀ p, (scope base call.cpu).shared p → ¬(scope base call.cpu).exclusive p →
    out.mem.cells p = call.cpu.mem.cells p

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scope base call.cpu
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun call env events out => LinkedSchedule env 0 call.cpu events out
  costed := fun call env _ events out units => LinkedSchedule env 0 call.cpu events out ∧ units = events.length
  samePublic := SamePublic

private theorem projected_register {s t : State} (states : CPUProjection s = CPUProjection t) (r : Reg) :
    s.readReg64 r = t.readReg64 r := by
  simpa only [projection_read64] using congrArg (fun cpu : State => cpu.readReg64 r) states

private theorem output_agrees {base : Word} (call : Invocation base) {s t : State}
    (cells : SameCellsOn (scope base call.cpu).protected s.mem t.mem) :
    fieldAt t (call.cpu.readReg64 .x2) = fieldAt s (call.cpu.readReg64 .x2) := by
  refine fieldAt_agrees s t _ (fun j => ?_)
  have held := caller_region_contains_offset (outputRegion call.cpu) call.outputExtent j.val j.isLt
  exact (cells _ (.inr (.inr held))).symm

attribute [local irreducible] powerLoop powerRound powerReturned powerFinished

private theorem scheduled_result {base : Word} (call : Invocation base) {serial out : State}
    (value : RepresentsPower (fieldAt call.cpu (call.cpu.readReg64 .x0))
      (fieldAt call.cpu (call.cpu.readReg64 .x1)) (fieldAt serial (call.cpu.readReg64 .x2)))
    (status : serial.readReg64 .x0 = 0#64) (pc : serial.pc = call.cpu.readReg64 .lr)
    (stack : serial.sp = call.cpu.sp) (live : serial.status = .Running)
    (saved : ∀ i : Fin 12, serial.readReg64 (savedRegister i.val) = call.cpu.readReg64 (savedRegister i.val))
    (registers : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scope base call.cpu).protected serial.mem out.mem)
    (frame : ∀ p, (scope base call.cpu).protected p → ¬(scope base call.cpu).exclusive p →
      out.mem.cells p = call.cpu.mem.cells p) : Result call out := by
  let relation := RepresentsPower (fieldAt call.cpu (call.cpu.readReg64 .x0)) (fieldAt call.cpu (call.cpu.readReg64 .x1))
  have output := output_agrees call (s := serial) (t := out) cells
  exact ⟨(congrArg relation output).mpr value, (projected_register registers .x0).symm.trans status,
    (congrArg State.pc registers).symm.trans pc, (congrArg State.sp registers).symm.trans stack,
    (congrArg State.status registers).symm.trans live,
    fun i => (projected_register registers _).symm.trans (saved i),
    fun p shared outside => frame p (.inl shared) outside⟩

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  have result := finish call
  have self : SamePublic call call := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, trace, _, bound⟩ := whole_trace self result result
  obtain ⟨out, executed, registers, cells, frame⟩ := trace.scheduledFrame call.permissions env
  let serial := powerReturned (powerFinished base call.cpu)
  have projected : Result call out := scheduled_result call (serial := serial) (out := out) result.result
    result.status result.pc result.stack result.live result.saved registers cells frame
  exact ⟨out, events, executed, bound, projected,
    fun event seen access picked =>
      (List.mem_singleton.mp picked).symm ▸ trace.borrowed_accesses call.permissions event seen⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, left, right, _⟩ := whole_trace same (finish a) (finish b)
  obtain ⟨outA, runA, _, _, _⟩ := left.scheduledFrame a.permissions envA
  obtain ⟨outB, runB, _, _, _⟩ := right.scheduledFrame b.permissions envB
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace ed25519_fe_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end ed25519_fe_pow

end Crypto.Ed25519.FePow.ARM64
