import Proofs.BlsFp12Conjugate.X86Trace
import Proofs.BlsFp12Conjugate.X86Result
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12Conjugate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Environment Event platformState savedReg ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scopeAt c.cpu)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : (readLimbs (byteView out.mem) (output c.cpu)).values =
    reference (readLimbs (byteView c.cpu.mem) (input c.cpu)).bytes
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
    trace.events.length = 459 := by
  simp only [Trace.events, List.length_append, List.length_singleton, r.start.event_count, r.inner.count,
    r.finish.event_count]
  decide +kernel

attribute [local irreducible] complete

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
private theorem complete_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ trace out, Routes c.cpu c.authority trace ∧ ScheduledPath c.cpu c.authority env 0 c.cpu trace.events out ∧
      Result c out ∧ ∀ e ∈ trace.events, CallAccess (scopeAt c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have p := prepared_effect_of c.cpu c.boundary
  have ready := ready_callee c.cpu c.boundary p
  have done := after_neg c.cpu ready
  have fin := serial_abi c.cpu c.boundary p ready done
  obtain ⟨trace, routes, path⟩ := native_path c.cpu c.boundary c.allowed c.placement p ready done fin
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.permissions c.images 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  have same := protected_outputs c agree
  have value := (congrArg Limbs.values same).trans (serial_value c.cpu c.boundary p ready done fin)
  refine ⟨trace, _, routes, scheduled, ⟨value, fin.pc, fin.stack, fin.live, fin.saved, path.platform, ?_⟩,
    path.rights c.permissions⟩
  intro addr held outside
  apply (agree addr held).trans
  have sameByte := serial_outside c.cpu c.boundary p ready done fin addr outside
  simpa only [byteView, Arm64.Memory.ofFn, Option.some.injEq, Prod.mk.injEq, true_and] using sameByte

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => scopeAt c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 459
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu c.authority env 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp12_conjugate

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 16000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨trace, out, routes, scheduled, result, rights⟩ := complete_call c env
    refine ⟨out, trace.events, scheduled, ?_, result, ?_⟩
    · change trace.events.length ≤ 459
      rw [routes.count]
    · intro e he a ha
      rw [List.mem_singleton.mp ha]
      exact rights e he
  · intro base a b envA envB same _
    obtain ⟨traceA, outA, routesA, scheduledA, _, _⟩ := complete_call a envA
    obtain ⟨traceB, outB, routesB, scheduledB, _, _⟩ := complete_call b envB
    have observed := public_trace routesA routesB a.boundary b.boundary same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, traceA.events, traceA.events.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost native
    exact native.1

#print axioms equal
end bls_fp12_conjugate
end Crypto.BlsFp12Conjugate.X86_64
