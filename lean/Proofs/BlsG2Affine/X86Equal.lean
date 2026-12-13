import Proofs.BlsG2Affine.X86Paired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope c.cpu)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : outputValue c.cpu out = reference (inputPoint c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

private theorem output_agreement {base : Val} (c : Invocation base) {s : Cpu} {m : Mem}
    (held : KeepsBorrowed (scope c.cpu) s.mem.read m.read) :
    outputValue c.cpu {s with mem := m} = outputValue c.cpu s := by
  have part (i : Fin 2) :
      read (layout c.cpu) m (.output i) = read (layout c.cpu) s.mem (.output i) := by
    apply read_agree (s := s) (t := {s with mem := m}) (valid_layout c)
    intro p permitted
    have writable : (Operand.output i).buffer ≠ .input := by intro impossible; cases impossible
    exact congrArg (fun value => some (none, value))
      (held p (.inr (output_exclusive c (.output i) writable p permitted)))
  unfold outputValue
  exact congrArg₂ Prod.mk (part 0) (part 1)

theorem realize {base : Val} (c : Invocation base) (env : c.Environment)
    {out : Cpu} {events : List Event}
    (path : Path c.cpu c.authority c.cpu events out) (serial : SerialResult c out) :
    ∃ actual, ScheduledPath c.cpu c.authority env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, run, held⟩ := path.scheduled env c.permissions (imageBorrow c) 0 c.cpu.mem (fun _ _ => rfl)
  have init : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [init] at run
  exact ⟨_, run, ⟨(output_agreement c held).trans serial.value, serial.status, serial.returns, serial.stack,
    serial.saved, serial.platform, fun p h os oo => (held p h).trans (serial.frame p os oo), serial.live⟩,
    path.rights c.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_} c => scope c.cpu
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => ScheduledPath c.cpu c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_g2_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, native, _, value, _⟩ := paired c c ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, schedule, result, accesses⟩ := realize c env native value
    exact ⟨out, events, schedule, limit, result,
      fun event present access member => (List.mem_singleton.mp member).symm ▸ accesses event present⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, nativeC, nativeD, valueC, valueD⟩ := paired c d same
    obtain ⟨outC, scheduleC, _, _⟩ := realize c envC nativeC valueC
    obtain ⟨outD, scheduleD, _, _⟩ := realize d envD nativeD valueD
    exact ⟨outC, outD, events, events.length, ⟨scheduleC, rfl⟩, ⟨scheduleD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_g2_affine
end Crypto.BlsG2Affine.X86_64
