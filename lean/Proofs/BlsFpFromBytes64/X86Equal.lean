import Proofs.BlsFpFromBytes64.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrFromDigest.X86_64 (observe)

structure NativeResult {base : Val} (c : Invocation profile base) (out : Cpu) : Prop where
  value : (readWords (byteView out.mem) (output c.cpu).base).value =
    representative (reference (inputAt (byteView c.cpu.mem) (input c.cpu).base))
  status : out.regs.get .rax = 0
  live : out.ms = none
  pc : out.rip = c.cpu.mem.readSize .q (link c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  shared : ∀ p, (scopeAt profile base c.cpu).protected p → ¬(scopeAt profile base c.cpu).exclusive p →
    (byteView out.mem).cells p = (byteView c.cpu.mem).cells p

structure CallTrace {base : Val} (c : Invocation profile base) (events : List Event) : Prop where
  observed : ∃ front tail, BodyObservation c front ∧
    observe (returnCode 152 7) (afterSum profile c.cpu) = some tail ∧ events = front ++ tail
  body : BodyResult c (afterSum profile c.cpu)

theorem full_execution {base : Val} (c : Invocation profile base) :
    ∃ events, LinkedReplay (family profile base) c.authority c.cpu events (returned profile c.cpu) ∧
      NativeResult c (returned profile c.cpu) ∧ CallTrace c events := by
  obtain ⟨front, bodyRun, body, frontSeen⟩ := body_run c
  obtain ⟨tail, tailRun, finish, tailSeen⟩ := tail_path c bodyRun body
  let run := bodyRun.append tailRun
  have value : (readWords (byteView (returned profile c.cpu).mem) (output c.cpu).base).value =
      representative (reference (inputAt (byteView c.cpu.mem) (input c.cpu).base)) := by
    rw [finish.memory]
    exact body.value
  have frame (p : Val) (outside : ¬(scopeAt profile base c.cpu).exclusive p) :
      (byteView (returned profile c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
    have keep := run.keeps_unwritable p (fun write => outside (c.permissions.write p write))
    change some (none, (returned profile c.cpu).mem.read p) = some (none, c.cpu.mem.read p)
    rw [keep]
  exact ⟨_, run, ⟨value, finish.status, finish.live, finish.pc, finish.stack, finish.saved, run.keeps_platform,
    fun p _ outside => frame p outside⟩, ⟨⟨_, _, frontSeen, tailSeen, rfl⟩, body⟩⟩

def Caller.Environment {base : Val} (c : Caller profile base) := Crypto.X86_64.Environment (scopeAt profile base c.cpu)

private theorem cells_agree {m n : Mem} {scope : BorrowScope}
    (h : KeepsBorrowed scope m.read n.read) (p : Val) (held : scope.protected p) :
    (byteView n).cells p = (byteView m).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, h p held]

private theorem transported {base : Val} (c : Invocation profile base) {out : Cpu} {m : Mem}
    (native : NativeResult c out) (agree : KeepsBorrowed (scopeAt profile base c.cpu) out.mem.read m.read) :
    NativeResult c {out with mem := m} := by
  have value := read_field_agree (m := byteView m) (n := byteView out.mem) (output c.cpu).base c.outputValid
    (fun p held => cells_agree agree p (.inr (.inl held)))
  exact ⟨(congrArg Crypto.BlsFpNeg.Words.value value).trans native.value,
    native.status, native.live, native.pc, native.stack, native.saved, native.platform,
    fun p held outside => (cells_agree agree p held).trans (native.shared p held outside)⟩

private theorem scheduled_authority {base : Val} {c : Caller profile base} (env : c.Environment)
    {tick : Nat} {s t : Cpu} {seen : List Event}
    (run : LinkedSchedule (family profile base) c.clipped.authority env tick s seen t) :
    LinkedSchedule (family profile base) c.authority env tick s seen t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    refine .step live fetched form observed ⟨fun p h => ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩, ?_⟩ ih
    intro a seen p inside
    obtain ⟨address, rights⟩ := grants.2 a seen p inside
    refine ⟨address, ?_⟩
    cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true] at rights ⊢
    all_goals exact rights.1

private theorem complete_call {base : Val} (c : Caller profile base) (env : c.Environment) :
    ∃ events out, LinkedSchedule (family profile base) c.authority env 0 c.cpu events out ∧
      NativeResult c.clipped out ∧ CallTrace c.clipped events ∧
      ∀ e ∈ events, CallAccess (scopeAt profile base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, run, native, observed⟩ := full_execution c.clipped
  have code (i : Image) (off : Nat) (h : off < Crypto.Keccak256.byteLength (i.bytes profile)) :
      (scopeAt profile base c.cpu).protected (i.address base + BitVec.ofNat 64 off) :=
    .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ h⟩)
  obtain ⟨m, scheduled, agreement⟩ :=
    run.scheduled env c.clipped.permissions code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change LinkedSchedule (family profile base) c.clipped.authority env 0
    {c.cpu with mem := c.cpu.mem} events _ at scheduled
  rw [start] at scheduled
  exact ⟨events, _, scheduled_authority env scheduled, transported c.clipped native agreement, observed, run.borrowed_accesses c.clipped.permissions⟩

def pairCount (profile : Profile) (i : Stage) : Nat := i.arguments.length + 1 + profile.mulCode.length

def traceCount (profile : Profile) : Nat := (capture ++ loadInput).length + pairCount profile .low + pairCount profile .high +
  (Stage.sum.arguments.length + 1) + addCode.length + (returnCode 152 7).length

private theorem dispatch_count (i : Stage) {s : Cpu} {events : List Event} (h : DispatchTrace i s events) :
    events.length = i.arguments.length + 1 := by
  obtain ⟨first, firstSeen, rfl⟩ := h
  rw [List.length_append, observed_length firstSeen]
  rfl

private theorem multiply_count {base : Val} (i : Stage) {s : Cpu} {events : List Event}
    (h : MulObservation profile base i s events) : events.length = pairCount profile i := by
  obtain ⟨front, tail, reached, computed, rfl⟩ := h.observed
  rw [pairCount, List.length_append, dispatch_count i reached, computed, Profile.observe_length]

theorem call_count {base : Val} (c : Invocation profile base) {events : List Event} (h : CallTrace c events) :
    events.length = traceCount profile := by
  obtain ⟨front, tail, body, observedTail, rfl⟩ := h.observed
  obtain ⟨initial, low, high, called, added, observedInit, observedLow, observedHigh, observedCall, addRun, rfl⟩ :=
    body.observed
  simp only [traceCount, List.length_append, observed_length observedInit, multiply_count _ observedLow,
    multiply_count _ observedHigh, dispatch_count _ observedCall, observed_length observedTail, addRun.event_count]

def specification (profile : Profile) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller profile
  Environment := Caller.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt profile base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c out => NativeResult c.clipped out
  stepBound := fun _ => traceCount profile
  scheduled := fun {base} c env events out => LinkedSchedule (family profile base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family profile base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem complete_execution : (specification profile).Complete := by
  intro base c env
  obtain ⟨events, out, scheduled, result, observed, rights⟩ := complete_call c env
  refine ⟨out, events, scheduled, (call_count c.clipped observed).le, result, ?_⟩
  intro e he a ha
  rw [List.mem_singleton.mp ha]
  exact rights e he

private theorem timing : (specification profile).Timing := by
  intro base a b envA envB same _
  obtain ⟨e, outA, sa, _, ea, _⟩ := complete_call a envA
  obtain ⟨f, outB, sb, _, eb, _⟩ := complete_call b envB
  obtain ⟨eBody, eTail, ebA, etA, eEq⟩ := ea.observed
  obtain ⟨fBody, fTail, ebB, etB, fEq⟩ := eb.observed
  have equal : e = f := by
    rw [eEq, fEq, body_public a.clipped b.clipped same ebA ebB, tail_public a.clipped b.clipped same ea.body eb.body etA etB]
  rw [← equal] at sb
  exact ⟨outA, outB, e, e.length, ⟨sa, rfl⟩, ⟨sb, rfl⟩⟩

theorem equal_profile (p : Profile) : Stateless.Equal (specification p).requirements :=
  (specification p).equal complete_execution timing (fun _ => ()) (fun h => h.1)

namespace bls_fp_from_bytes64

def requirements : Stateless.Requirements := (specification .baseline).requirements

theorem equal : Stateless.Equal requirements :=
  (specification .baseline).equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp_from_bytes64
end Crypto.BlsFpFromBytes64.X86_64
