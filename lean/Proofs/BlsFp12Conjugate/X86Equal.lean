import Proofs.BlsFp12Conjugate.X86Trace
import Proofs.BlsFp12Conjugate.X86Result
import Proofs.BlsFp12Conjugate.Values
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12Conjugate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Environment Event platformState savedReg ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def AmbientSchedule {base : Val} (c : Invocation base) (env : c.Environment)
    (seen : List Event) (out : Cpu) : Prop :=
  ScheduledPath c.cpu c.borrowed env 0 c.cpu seen out ∧
    ∃ serial, Path c.cpu c.borrowed c.cpu seen serial ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  exactWords : readLimbs (byteView out.mem) (output c.cpu) =
    conjugated (readLimbs (byteView c.cpu.mem) (input c.cpu))
  value : (readLimbs (byteView out.mem) (output c.cpu)).values =
    ethlibReference (readLimbs (byteView c.cpu.mem) (input c.cpu)).bytes
  canonical : (readLimbs (byteView out.mem) (output c.cpu)).canonical
  statusCode : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem protected_outputs {base : Val} (c : Invocation base) {m n : Mem}
    (agree : KeepsBorrowed (scopeAt c.cpu) m.read n.read) :
    readLimbs (byteView n) (output c.cpu) = readLimbs (byteView m) (output c.cpu) := by
  unfold readLimbs
  apply congrArg₂ Limbs.mk
  · rw [readFp6_common (byteView n), readFp6_common (byteView m)]
    apply readFp6_agree _ _ _ (low_valid c.boundary.outputValid)
    exact fun addr held => congrArg (fun value => some (none, value)) (agree addr (.inr (.inl (held_low held))))
  · rw [readFp6_common (byteView n), readFp6_common (byteView m)]
    apply readFp6_agree _ _ _ (high_valid c.boundary.outputValid)
    exact fun addr held => congrArg (fun value => some (none, value))
      (agree addr (.inr (.inl (held_high c.boundary.outputValid held))))

set_option maxRecDepth 20000 in
private theorem Routes.count {s : Cpu} {a : Authority} {trace : Trace} (r : Routes s a trace) :
    trace.events.length = 483 := by
  simp only [Trace.events, List.length_append, List.length_singleton, r.start.event_count, r.inner.count,
    r.finish.event_count]
  decide +kernel

attribute [local irreducible] complete

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
private theorem complete_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ trace out, Routes c.cpu c.borrowed trace ∧ AmbientSchedule c env trace.events out ∧
      Result c out ∧ ∀ e ∈ trace.events, CallAccess (scopeAt c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have p := prepared_effect_of c.cpu c.boundary
  have ready := ready_callee c.cpu c.boundary p
  have done := after_neg c.cpu ready
  have fin := serial_abi c.cpu c.boundary p ready done
  obtain ⟨trace, routes, path⟩ := native_path c.cpu c.boundary c.grants c.mapped p ready done fin
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.scope c.held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  have words := (protected_outputs c agree).trans (serial_words c.cpu c.boundary p ready done fin)
  have value := (congrArg Limbs.values words).trans (conjugated_value _ c.boundary.canonicalInput)
  have frame (addr : Val) (outside : ¬(scopeAt c.cpu).exclusive addr) :
      (complete c.cpu).mem.read addr = c.cpu.mem.read addr := by
    have sameByte := serial_outside c.cpu c.boundary p ready done fin addr outside
    simpa only [byteView, Arm64.Memory.ofFn, Option.some.injEq, Prod.mk.injEq, true_and] using sameByte
  exact ⟨trace, _, routes, ⟨scheduled, _, path, frame⟩,
    ⟨words, value, words.symm ▸ conjugated_canonical _ c.boundary.canonicalInput,
      fin.statusCode, fin.pc, fin.stack, fin.live, fin.saved, path.platform,
      fun addr held outside => (agree addr held).trans (frame addr outside)⟩,
    path.rights c.scope⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {_base} c => scopeAt c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 483
  scheduled := fun c env events out => AmbientSchedule c env events out
  costed := fun c env profile events out cost =>
    AmbientSchedule c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp12_conjugate

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 16000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨trace, out, routes, scheduled, result, rights⟩ := complete_call c env
    refine ⟨out, trace.events, scheduled, ?_, result, ?_⟩
    · change trace.events.length ≤ 483
      rw [routes.count]
    · intro e he a ha
      rw [List.mem_singleton.mp ha]
      exact rights e he
  · intro base a b envA envB same _
    obtain ⟨traceA, outA, routesA, scheduledA, _, _⟩ := complete_call a envA
    obtain ⟨traceB, outB, routesB, scheduledB, _, _⟩ := complete_call b envB
    have observed := public_trace routesA routesB a.boundary b.boundary same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, traceA.events, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost native
    exact native.1

#print axioms equal
end bls_fp12_conjugate
end Crypto.BlsFp12Conjugate.X86_64
