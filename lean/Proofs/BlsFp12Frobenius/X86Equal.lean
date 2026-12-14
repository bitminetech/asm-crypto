import Proofs.BlsFp12Frobenius.X86PublicTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul (whole values element)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

def Invocation.Environment {base : Val} (c : Invocation base) :=
  Crypto.X86_64.Environment (parameters base c.cpu)

structure ScheduledResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : values (byteView out.mem) (output c.cpu) = reference (element (byteView c.cpu.mem) (input c.cpu))
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  sp : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (parameters base c.cpu).protected p → ¬ (parameters base c.cpu).exclusive p →
    (byteView out.mem).cells p = (byteView c.cpu.mem).cells p

set_option maxRecDepth 14000 in
private theorem transport {base : Val} (c : Invocation base) {out : Cpu} {m : Mem}
    (bare : Return c.cpu out) (agree : KeepsBorrowed (parameters base c.cpu) out.mem.read m.read) :
    ScheduledResult c {out with mem := m} := by
  have sameValues : values (byteView m) (output c.cpu) = values (byteView out.mem) (output c.cpu) := by
    apply valueLane_injective
    intro i
    rw [lane_value, lane_value]
    apply congrArg BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (lane_valid c.outputValid i)
    intro p inside
    simp only [byteView, Arm64.Memory.ofFn]
    exact congrArg (fun value => some (none, value))
      (agree p (.inr (.inl (lane_inside c.outputValid i p inside))))
  refine ⟨sameValues.trans bare.value, bare.pc, bare.stack, bare.live, bare.status, bare.saved, bare.platform, ?_⟩
  intro p held away
  have same : (byteView m).cells p = (byteView out.mem).cells p := congrArg (fun value => some (none, value)) (agree p held)
  exact same.trans (bare.frame p (fun h => away (.inr h)) (fun h => away (.inl h)))

set_option maxRecDepth 14000 in
theorem scheduled_equal {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, ScheduledPath base c.authority env 0 c.cpu events out ∧ ScheduledResult c out ∧
      events.length = traceCount ∧ Transcript c events ∧
      ∀ e ∈ events, CallAccess (parameters base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨serial, events, path, result, trace⟩ := linked_return c
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.permissions (code_held c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  exact ⟨_, events, scheduled, transport c result agree, transcript_length trace, trace, path.rights c.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => parameters base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := ScheduledResult
  stepBound := fun _ => traceCount
  scheduled := fun {base} c env events out => ScheduledPath base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledPath base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp12_frobenius

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, schedule, result, bound, _, access⟩ := scheduled_equal c env
    exact ⟨out, events, schedule, bound.le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, scheduleA, _, _, traceA, _⟩ := scheduled_equal a envA
    obtain ⟨outB, f, scheduleB, _, _, traceB, _⟩ := scheduled_equal b envB
    rw [← transcript_public a b same traceA traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨scheduleA, rfl⟩, ⟨scheduleB, rfl⟩⟩

#print axioms equal

end bls_fp12_frobenius
end Crypto.BlsFp12Frobenius.X86_64
