import Proofs.HMACSHA256.RISCV64EntrySailPlacement
import Proofs.HMACSHA256.RISCV64EntryPlatform
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.RISCV64.hmac_sha256

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference Crypto.Baseline

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

structure SailInvocation (base : Addr) where
  state : CPU
  machine : Machine
  input : ByteList
  message : ByteList
  keyExtent : Nat
  messageExtent : Nat
  capacity : Nat
  caller : EntryCall base state input message keyExtent messageExtent capacity
  board : ScalarBoard machine
  original : StateAgrees machine state
  text : EntrySailText base state
  placement : EntrySailPlacement base
  ram : ∀ p, (entrySailBorrow base state keyExtent messageExtent capacity).protected p →
    0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000

def SailInvocation.scope {base : Addr} (c : SailInvocation base) : BorrowScope :=
  entrySailBorrow base c.state c.keyExtent c.messageExtent c.capacity

structure SailEnvironment (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  effect : Nat → CPU → AccessEvent
  allowed : ∀ tick state, EnvironmentAccess scope (effect tick state)

abbrev SailInvocation.Environment {base : Addr} (c : SailInvocation base) := SailEnvironment c.scope

def SailInvocation.Execution {base : Addr} (c : SailInvocation base)
    (env : c.Environment) (tick : Nat) (out : CPU) (machine : Machine) (trace : List (List Access)) : Prop :=
  LinkedSailRun base env.schedule tick c.machine c.state trace machine out ∧
    (∀ event ∈ trace, ∀ a ∈ event, CallAccess c.scope (memoryEvent a)) ∧
    EntryTrace base c.state c.input c.message c.capacity trace ∧
    trace.getLast? = some [.fetch (routineAddress base entry + 0x12e#64) 2]

def SailInvocation.Result {base : Addr} (c : SailInvocation base) (out : CPU) (machine : Machine) : Prop :=
  ProtectedEntryResult c.state out (entryBorrow base c.state c.keyExtent c.messageExtent c.capacity)
    c.capacity (hmacSha256 c.input c.message c.capacity) ∧
    StateAgrees machine out ∧ SystemRegistersAgree c.machine machine ∧ PreservesPointers c.state out

def serialEnvironment {base : Addr} (c : SailInvocation base) : c.Environment where
  schedule := ⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩
  effect _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  allowed _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def SamePublic {base : Addr} (c d : SailInvocation base) : Prop :=
  c.capacity = d.capacity ∧ EntryPublic c.state d.state c.input d.input c.message d.message

def SailReference : Prop :=
  ∀ {base} (c : SailInvocation base),
    ∃ out machine trace, c.Execution (serialEnvironment c) 0 out machine trace ∧
      c.Result out machine ∧ trace.length ≤ entryStepBound c.input.bytes.size c.message.bytes.size c.capacity ∧
      EntryResult c.state out c.capacity (hmacSha256 c.input c.message c.capacity)

def SailConcurrency : Prop :=
  ∀ {base} (c : SailInvocation base) (env : c.Environment) (tick : Nat),
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine

def SailPublicPair : Prop :=
  ∀ {base} (c d : SailInvocation base) (_ : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD finalC finalD trace, c.Execution envC tickC outC finalC trace ∧
      d.Execution envD tickD outD finalD trace ∧
      c.Result outC finalC ∧ d.Result outD finalD ∧ outC.pc = outD.pc

def SailCount : Prop :=
  ∀ {base} (c : SailInvocation base),
    ∃ steps : Nat, steps ≤ entryStepBound c.input.bytes.size c.message.bytes.size c.capacity ∧
      ∀ (d : SailInvocation base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out machine trace, d.Execution env tick out machine trace ∧ trace.length = steps

def SailDisclosure : Prop :=
  ∀ {base} (c : SailInvocation base) (env : c.Environment) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event, CallAccess c.scope (memoryEvent a)

def SailEffects : Prop :=
  ∀ {base} (c : SailInvocation base) (env : c.Environment) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event,
      (∀ s i, ¬DataRace (memoryEvent a) (env.effect i s)) ∧
      (∀ p, ¬(memoryEvent a).releases p ∧ ¬(memoryEvent a).changesProtection p)

def sailRequirements : Stateless.Requirements where
  referenceAndSafety := SailReference
  concurrentExecution := SailConcurrency
  publicControlAndAddresses := SailPublicPair
  permittedDisclosures := SailDisclosure
  instructionTiming := SailPublicPair ∧ SailCount
  leafAndEffects := SailEffects

private theorem place {base : Addr} (c : SailInvocation base) (env : c.Environment)
    {tick : Nat} {out : CPU} {trace : List (List Access)}
    (scheduled : ScheduledExecution base env.schedule tick c.state trace out)
    (shape : EntryTrace base c.state c.input c.message c.capacity trace) :
    ∃ actual, c.Execution env tick out actual trace ∧ StateAgrees actual out ∧ SystemRegistersAgree c.machine actual := by
  have owned (event : List Access) (present : event ∈ trace) (a : Access) (ha : a ∈ event) : CallAccess c.scope (memoryEvent a) := by
    have h := entry_trace_owned c.caller shape event present a ha
    exact ⟨fun p read => entry_borrow_embeds _ _ _ _ _ (h.1 p read), h.2⟩
  have placed := scheduled.entry_placed c.board c.text c.placement (fun _ h => .inl (.inl (.inl (.inl h))))
    (fun _ h => .inl (.inr h)) c.ram owned (entry_linked_fetches c.caller shape)
  obtain ⟨machine, actual, view, system⟩ := placed.observed c.board (fun _ _ => rfl) c.original
  exact ⟨machine, ⟨actual, owned, shape, entry_first_return_observation shape⟩, view, system⟩

private theorem real_run {base : Addr} (c : SailInvocation base) (env : c.Environment) (tick : Nat) :
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine ∧
      EntryTrace base c.state c.input c.message c.capacity trace ∧
      trace.length ≤ entryStepBound c.input.bytes.size c.message.bytes.size c.capacity := by
  obtain ⟨serial, trace, ran, bound, result, shape, pointers⟩ := entry_execution_with_pointers c.caller
  have owned := entry_trace_owned c.caller shape
  have widen {p : Addr} (here : (entryBorrow base c.state c.keyExtent c.messageExtent c.capacity).protected p) :
      c.scope.protected p := entry_borrow_embeds _ _ _ _ _ here
  obtain ⟨out, scheduled, agree⟩ := ran.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun e he a ha j hj => widen (within_scope (owned e he a ha) j hj))
    (fun j hj => widen (entry_sha_borrowed c.caller j hj))
  obtain ⟨machine, actual, view, system⟩ := place c env scheduled shape
  have same : BorrowAgreement (entryBorrow base c.state c.keyExtent c.messageExtent c.capacity).protected serial out :=
    ⟨agree.pc, agree.registers, fun p hp => agree.memory p (widen hp)⟩
  have keeps : PreservesPointers c.state out := fun r h =>
    (show out.reg r = serial.reg r from by unfold CPU.reg; rw [← agree.registers]).trans (pointers r h)
  exact ⟨out, machine, trace, actual, ⟨entry_result_under_borrow c.caller result same, view, system, keeps⟩, shape, bound⟩

private theorem matching_trace {base : Addr} {c d : SailInvocation base} {traceC traceD : List (List Access)}
    (same : SamePublic c d) (l : EntryTrace base c.state c.input c.message c.capacity traceC)
    (r : EntryTrace base d.state d.input d.message d.capacity traceD) : traceC = traceD :=
  entry_same_trace l (same.1.symm ▸ r) same.2

private theorem public_pair : SailPublicPair := by
  intro base c d same envC envD tickC tickD
  obtain ⟨outC, finalC, traceC, left, resultC, shapeC, _⟩ := real_run c envC tickC
  obtain ⟨outD, finalD, traceD, right, resultD, shapeD, _⟩ := real_run d envD tickD
  have equal := matching_trace same shapeC shapeD
  subst traceD
  exact ⟨outC, outD, finalC, finalD, traceC, left, right, resultC, resultD,
    resultC.1.2.2.1.trans (same.2.link.trans resultD.1.2.2.1.symm)⟩

private theorem serial_steps {base : Addr} {s out : CPU} {trace : List (List Access)}
    (run : ProgramExecution base s trace out) {scope : BorrowScope} (env : SailEnvironment scope)
    (identity : ∀ tick st, env.schedule.advance tick st = st.mem) (tick : Nat) :
    ScheduledExecution base env.schedule tick s trace out := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | @cons s next out event trace head _ ih =>
    have unchanged : s.write (env.schedule.advance tick s) = s := by
      rw [identity]
      cases s
      rfl
    exact .cons (unchanged.symm ▸ head) (ih (tick + 1))

private theorem full_reference : SailReference := by
  intro base c
  obtain ⟨out, trace, ran, bound, result, shape, pointers⟩ := entry_execution_with_pointers c.caller
  have scheduled := serial_steps ran (serialEnvironment c) (fun _ _ => rfl) 0
  obtain ⟨machine, actual, view, system⟩ := place c (serialEnvironment c) scheduled shape
  have framed := entry_result_under_borrow c.caller result (BorrowAgreement.refl _ _)
  exact ⟨out, machine, trace, actual, ⟨framed, view, system, pointers⟩, bound, result⟩

theorem sail_equal : Stateless.Equal sailRequirements where
  referenceAndSafety := full_reference
  concurrentExecution := by
    intro base c env tick
    obtain ⟨out, machine, trace, run, result, _, _⟩ := real_run c env tick
    exact ⟨out, machine, trace, run, result⟩
  publicControlAndAddresses := public_pair
  permittedDisclosures := by
    intro base c env tick out machine trace run event member a present
    exact run.2.1 event member a present
  instructionTiming := by
    refine ⟨public_pair, ?_⟩
    intro base c
    obtain ⟨_, _, trace, _, _, shape, bound⟩ := real_run c (serialEnvironment c) 0
    refine ⟨trace.length, bound, ?_⟩
    intro d same env tick
    obtain ⟨out, machine, otherTrace, run, _, otherShape, _⟩ := real_run d env tick
    exact ⟨out, machine, otherTrace, run, congrArg List.length (matching_trace same shape otherShape).symm⟩
  leafAndEffects := by
    intro base c env tick out machine trace run event member a present
    have owned := run.2.1 event member a present
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.allowed i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HMACSHA256.RISCV64.hmac_sha256
