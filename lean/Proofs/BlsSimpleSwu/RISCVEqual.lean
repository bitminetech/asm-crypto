import Proofs.BlsSimpleSwu.RISCVResult
import Proofs.BlsClearCofactor.RISCVRetirement

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsG2Uncompress.RISCV64 (Scheduled OwnedEvents)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.HMACSHA256 (BorrowedNative)

variable {base : Addr} {s t : CPU} {sc : BorrowScope} {events : List (List Access)}

open Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops retire_power retire_inverse)

/-- Preserve the segment witness and also expose each individual Sail retirement. -/
theorem retirement {env : MemorySchedule sc.protected} {tick : Nat} {m n : Machine}
    (path : Scheduled env tick m s events n t) : Retirement env tick m s events n t := by
  induction path with
  | nil => exact .nil ..
  | scalar run => exact retire_ops run
  | poly run => exact retire_ops run
  | power run => exact retire_power run
  | inverse run => exact retire_inverse run
  | append _ _ ih₁ ih₂ => exact ih₁.append ih₂


def SailExecution {base : Addr} (c : Resources base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, Retirement env.schedule 0 env.machine c.cpu events final out ∧
    Scheduled env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

theorem realize (c : Resources base) (env : c.Environment)
    (path : Path (clipped c).cpu (clipped c).cpu events s) (result : SerialResult (clipped c) s) :
    ∃ out, SailExecution c env events out ∧ Result c out ∧ OwnedEvents (scope c.cpu) events := by
  have walk := path.walked (clipped c)
  have owned := walk.borrowed (restricted_scope (scope c.cpu) c.cpu.mem)
  obtain ⟨raw, n, out, seen, frame, run, final, sys, agree⟩ :=
    walk.retire (env := env.schedule) env.ram 0 (full := c.cpu) rfl (.refl _ _) env.board env.initial
  exact ⟨out,⟨n,retirement run,run,final,sys⟩,transport c result path.fixed seen agree frame,owned⟩

theorem ambient_pair (c d : Resources base) (env : c.Environment) (other : d.Environment)
    (same : SamePublic c.cpu d.cpu) :
    ∃ ev u v, ev.length ≤ pairedBound ∧ SailExecution c env ev u ∧ SailExecution d other ev v ∧
      Result c u ∧ Result d v ∧ OwnedEvents (scope c.cpu) ev ∧ OwnedEvents (scope d.cpu) ev := by
  obtain ⟨_,_,_,len,p,q,x,y⟩ := paired_serial (clipped c) (clipped d) same.project
  obtain ⟨u,first,l,a⟩ := realize c env p x
  obtain ⟨v,last,r,b⟩ := realize d other q y
  exact ⟨_,u,v,len,first,last,l,r,a,b⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {_base} c => scope c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => pairedBound
  scheduled := SailExecution
  costed := fun c env profile events out cost =>
    SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu


namespace bls_simple_swu

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun execution => execution.1)
  · intro base c env
    obtain ⟨events, out, _, count, run, _, result, _, owned, _⟩ := ambient_pair c c env env (.refl _)
    refine ⟨out, events, run, count, result, ?_⟩
    intro e he a ha
    obtain ⟨access, hit, rfl⟩ := List.mem_map.mp ha
    exact owned e he access hit
  · intro base a b envA envB same profile
    obtain ⟨events, outA, outB, _, left, right, _⟩ := ambient_pair a b envA envB same
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩

end bls_simple_swu

#print axioms retirement
#print axioms realize
#print axioms ambient_pair
#print axioms bls_simple_swu.equal

end Crypto.BlsSimpleSwu.RISCV64
