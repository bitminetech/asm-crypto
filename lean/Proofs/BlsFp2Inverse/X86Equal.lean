import Proofs.BlsFp2Inverse.X86Paired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFpInverse.X86_64 (limbs_kept)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea (layout c.cpu)).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

private theorem output_agreement {base : Val} (c : Invocation base) {s : Cpu} {m : Mem}
    (held : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    outputValue c.cpu {s with mem := m} = outputValue c.cpu s := by
  have same (n : Nat) (tracked : (Slot.output n).tracked) :=
    limbs_kept s.mem m ((Slot.output n).area (layout c.cpu))
      (slot_valid (valid_layout c) _ tracked) (by rw [slot_bytes])
      (fun p within => held p (.inr (.inl (slot_inside (valid_layout c) _ tracked p within))))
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

theorem realize {base : Val} (c : Invocation base) (env : c.Environment)
    {out : Cpu} {events : List Event}
    (path : LinkedReplay (family base) c.authority c.cpu events out) (serial : SerialResult c out) :
    ∃ actual, LinkedSchedule (family base) c.authority env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have code (i : Image) (j : Nat) (fits : j < Crypto.Keccak256.byteLength (codeBytes i)) :
      (scope base c.cpu).protected (codeBase base i + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) j fits⟩)
  obtain ⟨m, run, held⟩ := path.scheduled env c.permissions code 0 c.cpu.mem (fun _ _ => rfl)
  have init : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [init] at run
  exact ⟨_, run, ⟨(output_agreement c held).trans serial.value, serial.code, serial.returns, serial.stack,
    serial.saved, serial.platform, fun p h os oo => (held p h).trans (serial.frame p os oo), serial.live⟩,
    path.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun c d => Public c.cpu d.cpu

namespace bls_fp2_inverse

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

end bls_fp2_inverse
end Crypto.BlsFp2Inverse.X86_64
