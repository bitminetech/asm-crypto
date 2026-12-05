import Proofs.BlsFp12CyclotomicSquare.X86Trace
import Proofs.BlsFp2Mul.X86Equal
import Proofs.BlsFp2MulNr.X86Equal
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12CyclotomicSquare.ARM64 (entryValue)
open Crypto.BlsFp12Mul (whole element values fp6_bytes_agree coefficientAt coefficient_valid coefficient_inside)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp6Neg (fullRegion readFp6 gatherFp6 readFp2 coefficientRegion fp2_boundary
  fp2_bytes_agree coefficient_in_full)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

abbrev Call (base : Val) := {invocation : Invocation base //
  InSubgroup (entryValue (layout invocation.cpu) (byteView invocation.cpu.mem))}

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (parameters c.1.cpu)

def childCount : Callee → Nat
  | .multiply => BlsFp2Mul.X86_64.traceCount
  | .add => 104
  | .subtract => 122
  | .nonresidue => 138
def siteCount (site : Site) := (arguments site).length + 1 + childCount site.operation.callee

def traceCount : Nat := capture.length + ((stages.map (siteCount ∘ Prod.fst)).sum +
  (returnCode 776#64 7).length)

private theorem child_length {s : Cpu} {auth : Authority} {site : Site} {e : List Event}
    (h : ChildTrace s auth site e) : e.length = childCount site.operation.callee := by
  cases h with
  | multiply _ _ _ proof => exact BlsFp2Mul.X86_64.call_length proof
  | add _ r =>
    simp only [Operation.callee, childCount, BlsFp2Add.X86_64.Trace.events, List.length_append,
      List.length_singleton, r.enter.event_count, r.first.event_count, r.prepare.event_count,
      r.last.event_count, r.leave.event_count]
    decide +kernel
  | subtract _ r =>
    simp only [Operation.callee, childCount, BlsFp2Sub.X86_64.Trace.events, List.length_append,
      List.length_singleton, r.enter.event_count, r.first.event_count, r.prepare.event_count,
      r.last.event_count, r.leave.event_count]
    decide +kernel
  | twist _ r =>
    simp only [Operation.callee, childCount, BlsFp2MulNr.X86_64.Trace.events, List.length_append,
      List.length_singleton, r.prologue.event_count, r.subtract.event_count, r.args.event_count,
      r.addition.event_count, r.setup.event_count, r.copied.event_count, r.epilogue.event_count]
    decide +kernel
private theorem stages_length {s t : Cpu} {auth : Authority} {sites : List (Site × Nat)} {e : List Event}
    (h : StagesTrace s auth t sites e) : e.length = (sites.map (siteCount ∘ Prod.fst)).sum := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ d _ invocation _ ih =>
    obtain ⟨_, args, rfl⟩ := d.trace
    simp only [List.length_append, List.length_singleton, args.event_count, child_length invocation, ih,
      List.map_cons, Function.comp_apply, List.sum_cons, siteCount]
    omega

theorem call_length {s t : Cpu} {auth : Authority} {e : List Event}
    (h : Transcript s t auth e) : e.length = traceCount := by
  obtain ⟨_, _, _, _, entry, body, leave, _, _, _, _, rfl⟩ := h.route
  simp only [traceCount, List.length_append, entry.event_count, stages_length body, leave.event_count]

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : ∀ i, (readFp2 (byteView out.mem) ((Destination.output i).address (layout c.cpu))).values =
    Crypto.BlsFp6Mul.fromFp2 (coefficients (reference (entryValue (layout c.cpu) (byteView c.cpu.mem))) i)
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  sp : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (parameters c.cpu).protected p → ¬(stack c.cpu).Contains p →
    ¬(layout c.cpu).resultRegion.Contains p → out.mem.read p = c.cpu.mem.read p

private theorem transport {base : Val} (c : Invocation base) {out : Cpu} {m : Mem}
    (bare : NativeResult c out) (agree : KeepsBorrowed (parameters c.cpu) out.mem.read m.read) :
    Result c {out with mem := m} := by
  have words (i : Fin 6) :
      readFp2 (byteView m) ((Destination.output i).address (layout c.cpu)) =
      readFp2 (byteView out.mem) ((Destination.output i).address (layout c.cpu)) := by
    apply fp2_bytes_agree _ _
    · rw [Destination.fp2Region_address]
      exact (Destination.output i).valid (valid_layout c)
    · intro addr hit
      rw [Destination.fp2Region_address] at hit
      exact congrArg (fun v => some (none, v)) (agree addr (.inr (.inl
        ((Destination.output i).inside (valid_layout c) addr hit))))
  exact ⟨fun i => (congrArg BlsFp2Add.Coefficients.values (words i)).trans (bare.value i),
    bare.returns, bare.sp, bare.live, bare.saved, bare.platform,
    fun p held stackAway resultAway => (agree p held).trans (bare.frame p stackAway resultAway)⟩

private theorem complete_call {base : Val} (c : Call base) (env : c.Environment) :
    ∃ events out, ScheduledPath c.1.cpu c.1.authority env 0 c.1.cpu events out ∧
      Result c.1 out ∧ (∃ native, Transcript c.1.cpu native c.1.authority events) ∧
      ∀ e ∈ events, CallAccess (parameters c.1.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, events, path, result, trace⟩  := serial c.1 c.2
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.1.permissions (code_held c.1) 0 c.1.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.1.cpu with mem := c.1.cpu.mem} : Cpu) = c.1.cpu := by cases c.1.cpu; rfl
  rw [start] at scheduled
  exact ⟨events, _, scheduled, transport c.1 result agree, ⟨out, trace⟩, path.rights c.1.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters c.1.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c.1
  stepBound := fun _ => traceCount
  scheduled := fun {_base} c env events out => ScheduledPath c.1.cpu c.1.authority env 0 c.1.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.1.cpu c.1.authority env 0 c.1.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.1.cpu b.1.cpu

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨events, out, scheduled, result, ⟨_, observed⟩, rights⟩ := complete_call c env
  refine ⟨out, events, scheduled, (call_length observed).le, result, ?_⟩
  intro e he access member
  rw [List.mem_singleton.mp member]
  exact rights e he

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨e, outA, sa, _, ⟨_, ea⟩, _⟩ := complete_call a envA
  obtain ⟨f, outB, sb, _, ⟨_, eb⟩, _⟩ := complete_call b envB
  rw [← public_trace a.1 b.1 same ea eb] at sb
  exact ⟨outA, outB, e, e.length, ⟨sa, rfl⟩, ⟨sb, rfl⟩⟩

namespace bls_fp12_cyclotomic_square

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp12_cyclotomic_square
end Crypto.BlsFp12CyclotomicSquare.X86_64
