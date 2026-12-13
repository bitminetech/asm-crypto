import Proofs.BlsFp2Inverse.X86Clipped
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def Resources.Environment {fast : Bool} {base : Val} (c : Resources fast base) := Crypto.X86_64.Environment (scope fast base c.cpu)

structure Result {base : Val} (c : Resources fast base) (out : Cpu) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope fast base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea (layout c.cpu)).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

private theorem output_agreement {base : Val} (c : Resources fast base) {s : Cpu} {m : Mem}
    (held : KeepsBorrowed (scope fast base c.cpu) s.mem.read m.read) :
    outputValue c.cpu {s with mem := m} = outputValue c.cpu s := by
  have same (n : Nat) (tracked : (Slot.output n).tracked) :=
    limbs_kept s.mem m ((Slot.output n).area (layout c.cpu))
      (slot_valid (valid_layout (clipped c)) _ tracked) (by rw [slot_bytes])
      (fun p within => held p (.inr (.inl (slot_inside (valid_layout (clipped c)) _ tracked p within))))
  have lo := same 0 (by decide)
  have hi := same 48 (by decide)
  change Crypto.BlsFpMul.X86_64.readLimbs m ((layout c.cpu).output + 0#64) =
    Crypto.BlsFpMul.X86_64.readLimbs s.mem ((layout c.cpu).output + 0#64) at lo
  rw [BitVec.add_zero] at lo
  rw [limbs_view, limbs_view] at lo hi
  unfold outputValue Crypto.BlsFp2Square.X86_64.readCoefficients Crypto.BlsFp2Add.Coefficients.values
  change ((Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView m) (layout c.cpu).output).value, _) = _
  rw [lo]
  exact congrArg (fun words : Crypto.BlsFpNeg.Words => (_, words.value)) hi

def Executed {base : Val} (c : Resources fast base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family fast base) c.authority env 0 c.cpu events out ∧
    ∃ serial, LinkedReplay (family fast base) c.authority c.cpu events serial ∧
      ∀ p, ¬(scope fast base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

theorem realize {base : Val} (c : Resources fast base) (env : c.Environment)
    {out : Cpu} {events : List Event}
    (path : LinkedReplay (family fast base) (clipped c).authority c.cpu events out)
    (serial : SerialResult (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope fast base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have code (i : Image) (j : Nat) (fits : j < Crypto.Keccak256.byteLength (codeBytes fast i)) :
      (scope fast base c.cpu).protected (codeBase fast base i + BitVec.ofNat 64 j) :=
    .inl (.inl (resources_code_held c i j fits))
  obtain ⟨m, run, held⟩ := path.scheduled env (clipped c).permissions code 0 c.cpu.mem (fun _ _ => rfl)
  have init : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [init] at run
  have full := widen_serial (clipped_subset c) path
  have dynamic := widen_schedule (clipped_subset c) run
  have unchanged p (away : ¬(scope fast base c.cpu).exclusive p) :=
    path.keeps_unwritable p (fun h => away ((clipped c).permissions.write p h))
  exact ⟨_, ⟨dynamic, out, full, unchanged⟩,
    ⟨(output_agreement c held).trans serial.value, serial.code, serial.returns, serial.stack,
      serial.saved, serial.platform, fun p h os oo => (held p h).trans (serial.frame p os oo), serial.live⟩,
    path.borrowed_accesses (clipped c).permissions⟩

def specification (fast : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Resources fast
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope fast base c.cpu
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound fast
  scheduled := Executed
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic := fun c d => Public c.cpu d.cpu

private theorem equal_for (fast : Bool) : Stateless.Equal (specification fast).requirements := by
  refine (specification fast).equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, _, events, limit, native, _, value, _⟩ := paired (clipped c) (clipped c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, schedule, result, accesses⟩ := realize c env native value
    exact ⟨out, events, schedule, limit, result,
      fun event present access member => (List.mem_singleton.mp member).symm ▸ accesses event present⟩
  · intro base c d envC envD same _
    obtain ⟨_, _, events, _, nativeC, nativeD, valueC, valueD⟩ := paired (clipped c) (clipped d) same
    obtain ⟨outC, scheduleC, _, _⟩ := realize c envC nativeC valueC
    obtain ⟨outD, scheduleD, _, _⟩ := realize d envD nativeD valueD
    exact ⟨outC, outD, events, events.length, ⟨scheduleC, rfl⟩, ⟨scheduleD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

namespace Baseline.bls_fp2_inverse

def requirements : Stateless.Requirements := (specification false).requirements
theorem equal : Stateless.Equal requirements := equal_for false
#print axioms equal

end Baseline.bls_fp2_inverse

namespace Accelerated.bls_fp2_inverse

def requirements : Stateless.Requirements := (specification true).requirements
theorem equal : Stateless.Equal requirements := equal_for true
#print axioms equal

end Accelerated.bls_fp2_inverse
end Crypto.BlsFp2Inverse.X86_64
