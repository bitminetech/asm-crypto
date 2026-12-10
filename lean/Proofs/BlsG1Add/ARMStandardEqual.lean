import Proofs.BlsG1Add.ARMStandardSerialTrace
import Proofs.BlsG1Add.ARMStandardPlatform
import Proofs.BlsG1Add.Curve
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

structure Call (base : Word) where
  invocation : Invocation base
  curveFirst : onCurve (decode (firstPoint invocation.cpu))
  curveSecond : onCurve (decode (secondPoint invocation.cpu))

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.invocation.cpu) (fun _ => True)

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination =
    reference (firstPoint c.cpu) (secondPoint c.cpu)
  status : out.readReg64 .x0 = 0#64
  caller : BlsG1Double.ARM64.ReturnFacts c.cpu out
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem event_length (code : List Arm64.Instr) (s : State) :
    (decodedEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons _ rest ih => simp only [decodedEvents, List.length_cons, ih]

private def fieldCost : List (Stage × Nat) → Nat
  | [] => 0
  | (stage, _) :: tail =>
    (arguments stage).length+1+(childCode stage.operation).length+fieldCost tail

private theorem field_count {base : Word} {initial s t : State} {plan : List (Stage × Nat)}
    {events : List InstructionObservation} (path : StagesReplay base initial plan s events t) :
    events.length = fieldCost plan := by
  induction path with
  | nil => rfl
  | cons _ _ step _ ih =>
    obtain ⟨_, _, first, last, rfl⟩ := step.fragments
    simp only [List.length_append, List.length_singleton, first.event_count, last.event_count, ih, fieldCost]

private theorem loop_count (s : State) (n : Nat) :
    (loopTrace s n).length = n * selectionIteration.length := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [loopTrace, List.length_append, event_length, ih, Nat.succ_mul]

def stepsBound : Nat := capture.length+fieldCost sites+doubleArgs.length+1+
  BlsG1Double.Standard.ARM64.stepsBound+selectArgs.length+1+selectorEntryCode.length+predicateCode.length+poolLoad.length+
  materialize.length+loopSetup.length+9*selectionIteration.length+selectorReturnCode.length+selectorResultCopy.length+release.length

theorem serial_count {base : Word} {s t : State} {events : List InstructionObservation}
    (head : SerialTranscript base s t events) : events.length = stepsBound := by
  obtain ⟨_,_,_,_,_,_,_,front,_,emitted,_,copied,_,returned,rfl⟩ := head.parts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, before, fields, _, _, _, _, _, doubled, argsD, argsS, rfl⟩ := front.fragments
  obtain ⟨_, _, _, prep, control, tail, rfl⟩ := emitted.stages
  obtain ⟨_, _, _, _, scan, pool, fill, setup, rfl⟩ := prep.stages
  simp only [List.length_append, List.length_singleton, before.event_count, field_count fields,
    argsD, argsS, event_length, BlsG1Double.Standard.ARM64.transcript_count doubled, scan.event_count,
    pool.event_count, fill.event_count, setup.event_count, control, tail, loop_count,
    copied.event_count,returned.event_count, stepsBound]
  omega

private theorem transport {base : Word} (c : Invocation base) {serialOut actual : State}
    (cpu : CPUProjection serialOut = CPUProjection actual)
    (memory : SameCellsOn (scopeAt base c.cpu).protected serialOut.mem actual.mem)
    (result : SerialResult c serialOut)
    (platform : Crypto.AES128CTR.ARM64.RegisterFrame protectedRegister c.cpu serialOut) :
    Result c actual := by
  have read (reg : Arm64.Reg) : actual.readReg64 reg = serialOut.readReg64 reg := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 reg) cpu).symm
  have output := point_agrees serialOut.mem actual.mem _ c.outputValid
    (fun p hit => memory p (.inr (.inl hit)))
  refine ⟨output.symm.trans result.value, (read .x0).trans result.status,
    ⟨(congrArg State.pc cpu).symm.trans result.caller.returns,
      (congrArg State.sp cpu).symm.trans result.caller.stack,
      (congrArg State.status cpu).symm.trans result.caller.live,
      fun i => (read _).trans (result.caller.saved i)⟩,
    ⟨(read .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩, ?_⟩
  intro p protectedByte notWritten
  exact (memory p protectedByte).symm.trans
    (result.exterior p (fun h => notWritten (.inr h)) (fun h => notWritten (.inl h)))

private theorem run_call {base : Word} (c : Call base) (env : c.Environment) :
    ∃ serialOut out events, SerialTranscript base c.invocation.cpu serialOut events ∧
      Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.invocation.cpu events out ∧
      Result c.invocation out ∧ ∀ e ∈ events, CallAccess (scopeAt base c.invocation.cpu) (observedAccessEvent e) := by
  obtain ⟨serialOut, events, path, transcript, result⟩ := serial c.invocation
  obtain ⟨out, schedule, cpu, mem⟩ :=
    path.scheduled env c.invocation.permissions 0 c.invocation.cpu rfl (fun _ _ => rfl)
  exact ⟨serialOut, out, events, transcript, schedule,
    transport c.invocation cpu mem result (family_platform path), path.borrowed_accesses c.invocation.permissions⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt _ c.invocation.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c.invocation
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out =>
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.invocation.cpu events out
  costed := fun {base} c env _ events out cost =>
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.invocation.cpu events out ∧
      cost = events.length
  samePublic a b := SamePublic a.invocation.cpu b.invocation.cpu

namespace bls_g1_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_, out, events, transcript, schedule, result, grants⟩ := run_call c env
    exact ⟨out, events, schedule, (serial_count transcript).le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ grants e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, outA, e, traceA, runA, _, _⟩ := run_call a envA
    obtain ⟨_, outB, f, traceB, runB, _, _⟩ := run_call b envB
    rw [← serial_public a.invocation b.invocation same traceA traceB] at runB
    exact ⟨outA, outB, e, e.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_g1_add
end Crypto.BlsG1Add.Standard.ARM64
