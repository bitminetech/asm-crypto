import Proofs.P256PointLoad.X86Ambient

namespace Crypto.P256.PointLoad.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg byteView)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.HMACSHA256 (BorrowedNative)

def Resources.Environment {base : Val} (c : Resources base) :=
  Crypto.X86_64.Environment (borrowScope base c.cpu)

theorem widen_serial {base : Val} {a b : Authority} {s t : Cpu}
    {events : List Crypto.X86_64.Event}
    (subset : Subset a b) (actual : LinkedReplay (family base) a s events t) :
    LinkedReplay (family base) b s events t := by
  induction actual with
  | nil => exact .nil _
  | step live fetched shaped observed grants _ ih =>
    exact .step live fetched shaped observed (permits_weaken subset grants) ih

structure Outcome {base : Val} (c : Resources base) (out : Cpu) : Prop where
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  live : out.ms = none
  frame : ∀ p, (borrowScope base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p
  functional : match ethlibReference (bytesAt (byteView c.cpu.mem) (inputAt c.cpu).base) with
    | none => out.regs.get .rax = 5#64
    | some expected => out.regs.get .rax = 0#64 ∧ output_bytes (byteView out.mem) (outputAt c.cpu).base = expected


def Executed {base : Val} (c : Resources base) (env : c.Environment) (ev : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family base) c.authority env 0 c.cpu ev out ∧
    ∃ serial, LinkedReplay (family base) c.authority c.cpu ev serial ∧
      ∀ p, ¬(borrowScope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

theorem realize_full {base : Val} (c : Resources base) (env : c.Environment)
    {out : Cpu} {events : List Event} (run : LinkedReplay (family base) (clipped c).authority c.cpu events out)
    (result : OrdinaryReturn (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Outcome c actual ∧
      ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨actual, scheduled, h, borrowed⟩ := realize (clipped c) env run result
  refine ⟨actual, ⟨widen_schedule (clipped_subset c) scheduled, out, widen_serial (clipped_subset c) run,
    fun p hp => run.keeps_unwritable p (fun w => hp ((clipped c).permissions.write _ w))⟩,
    ⟨h.returns, h.stack, h.saved, h.platform, h.live, h.frame, ?_⟩, borrowed⟩
  rw [← reference_is_ethlib]
  exact h.functional

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.permitted tick cpu
  result := Outcome
  stepBound _ := 2000
  scheduled := fun c env events out => Executed c env events out
  costed := fun c env _ events out cost =>
    Executed c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic (clipped a) (clipped b)

namespace p256_point_load

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨events, _, _, run, _, result, _, limit⟩ := paired (a := clipped c) (b := clipped c) ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨actual, ret, proved, borrowed⟩ := realize_full c env run result
    exact ⟨actual, events, ret, limit, proved, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ borrowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨events, _, _, left, right, valueA, valueB, _⟩ := paired same
    obtain ⟨outA, runA, _, _⟩ := realize_full a envA left valueA
    obtain ⟨outB, runB, _, _⟩ := realize_full b envB right valueB
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost execution
    exact execution.1

#print axioms equal

end p256_point_load

end Crypto.P256.PointLoad.X86_64
