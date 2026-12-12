import Proofs.KzgBlobToPoly.X86LoopTrace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = BlobToPoly.status (inputs c)
  written : ∀ i < (outputs c).length, some (toLE 32 (readLimbs out.mem (outputAt c i).base).value) = (outputs c)[i]?
  untouched : ∀ i, (outputs c).length ≤ i → i < c.n → ∀ p, (outputAt c i).Contains p →
    out.mem.read p = c.cpu.mem.read p
  frame : ∀ p, (scope base c.cpu c.n).protected p → ¬(scope base c.cpu c.n).exclusive p →
    out.mem.read p = c.cpu.mem.read p
  returned : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu

theorem transport_result {base : Val} {c : Invocation base} {s : Cpu} {events : List Event}
    (ran : SerialResult c s events) (m : Mem) (same : KeepsBorrowed (scope base c.cpu c.n) s.mem.read m.read) :
    Result c {s with mem := m} := by
  refine ⟨ran.status, ?_, ?_, ?_, ran.returned, ran.stack, ran.live, ran.saved, ran.platform⟩
  · intro i within
    have hi := Nat.lt_of_lt_of_le within (outputs_bounded c)
    have unchanged : readLimbs m (outputAt c i).base = readLimbs s.mem (outputAt c i).base :=
      read_limbs_same (value_valid c.outputValid hi) (by change 32 ≤ 32; decide)
        (fun p held => same p (.inr (.inr (value_inside c.outputValid hi p held))))
    change some (toLE 32 (readLimbs m (outputAt c i).base).value) = _
    rw [unchanged]
    exact ran.output.filled i within
  · intro i hi count p held
    exact (same p (.inr (.inr (value_inside c.outputValid count p held)))).trans
      (ran.output.untouchedOutput i hi count p held)
  · intro p held away
    exact (same p held).trans (ran.output.frame p (fun hit => away (.inl hit)) (fun hit => away (.inr hit)))

theorem scheduled {base : Val} (c : PhysicalInvocation base) (env : c.Environment) :
    ∃ out events, LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
      events.length ≤ 512 * c.n + 22 ∧ Result c.borrowed out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu c.n) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨s, events, ran⟩ := serial c.borrowed
  obtain ⟨m, run, same⟩ := schedule_path c env ran.path
  exact ⟨_, events, run, ran.bounded, transport_result ran m same, ran.path.borrowed_accesses c.borrowed.permissions⟩

def PinnedNativeResult {base : Val} (c : PhysicalInvocation base) (out : Cpu) : Prop :=
  Result c.borrowed out ∧ PinnedResult (inputVector (n := c.n) c.cpu.mem (c.cpu.regs.get .rdi)) (fun i => (readLimbs out.mem (outputAt c.borrowed i).base).value)

theorem result_refines_pinned {base : Val} {c : PhysicalInvocation base} {out : Cpu}
    (result : Result c.borrowed out) : PinnedNativeResult c out :=
  ⟨result, pinned_result _ _ (fun i => (show Crypto.P256.ModAdd.Words from readLimbs out.mem (outputAt c.borrowed i).base).value_lt)
    result.written⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := PhysicalInvocation
  Environment := PhysicalInvocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu c.n
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := PinnedNativeResult
  stepBound := fun c => 512 * c.n + 22
  scheduled := fun {base} c env seen out => LinkedSchedule (family base) c.authority env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := fun c d => SamePublic c.borrowed d.borrowed

namespace kzg_blob_to_poly

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, ran, budget, result, allowed⟩ := scheduled c env
    exact ⟨out, events, ran, budget, result_refines_pinned result,
      fun item hit access member => (List.mem_singleton.mp member).symm ▸ allowed item hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, outB, events, runA, runB⟩ := paired same envA envB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end kzg_blob_to_poly

end Crypto.Kzg.BlobToPoly.X86_64
