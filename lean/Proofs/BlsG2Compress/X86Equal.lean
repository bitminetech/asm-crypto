import Proofs.BlsG2Compress.X86ADXEqual
import Proofs.BlsG2Compress.X86Complete
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.BlsG2Affine.X86_64 (Path ScheduledPath)

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩
open Crypto.HMACSHA256 (BorrowedNative)

private theorem linked_replay {I : Type} {family : Family I} {small full : Authority} {s t : Cpu} {events}
    (fit : Subset small full) (walk : LinkedReplay family small s events t) :
    LinkedReplay family full s events t := by
  induction walk with
  | nil => exact .nil _
  | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest

private theorem linked_schedule {I : Type} {family : Family I} {small full : Authority} {s t : Cpu} {events}
    {scope : BorrowScope} {env : Crypto.X86_64.Environment scope} {tick : Nat}
    (fit : Subset small full) (walk : LinkedSchedule family small env tick s events t) :
    LinkedSchedule family full env tick s events t := by
  induction walk with
  | nil => exact .nil _ _
  | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest

private theorem affine_path {anchor : Cpu} {small full : Authority} {s t : Cpu} {events}
    (fit : Subset small full) (run : Path anchor small s events t) : Path anchor full s events t := by
  have localRun {s t : Cpu} {ops trace} (walk : Replay Crypto.BlsG2Affine.X86_64.decoder
      Crypto.BlsG2Affine.x86Instructions anchor.rip small s ops trace t) :
      Replay Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions anchor.rip full s ops trace t := by
    induction walk with
    | nil => exact .nil _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest
  induction run with
  | nil => exact .nil _
  | localSegment first _ rest => exact .localSegment (localRun first) rest
  | call site off live fetch pc target grants _ rest => exact .call site off live fetch pc target (permits_weaken fit grants) rest
  | multiply atPC first _ rest => exact .multiply atPC (linked_replay fit first) rest
  | square atPC first _ rest => exact .square atPC (linked_replay fit first) rest
  | inverse first _ rest => exact .inverse (linked_replay fit first) rest

private theorem affine_schedule {anchor : Cpu} {small full : Authority} {s t : Cpu} {events}
    {scope : BorrowScope} {env : Crypto.X86_64.Environment scope} {tick : Nat}
    (fit : Subset small full) (run : ScheduledPath anchor small env tick s events t) :
    ScheduledPath anchor full env tick s events t := by
  have localRun {tick : Nat} {s t : Cpu} {trace} (walk : ScheduledExecution
      Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions anchor.rip small env tick s trace t) :
      ScheduledExecution Crypto.BlsG2Affine.X86_64.decoder Crypto.BlsG2Affine.x86Instructions
        anchor.rip full env tick s trace t := by
    induction walk with
    | nil => exact .nil _ _
    | step live fetch form seen grants _ rest => exact .step live fetch form seen (permits_weaken fit grants) rest
  induction run with
  | nil => exact .nil _ _
  | localSegment first _ rest => exact .localSegment (localRun first) rest
  | call site off live fetch pc target grants _ rest =>
    exact .call site off live fetch pc target (permits_weaken fit grants) rest
  | multiply atPC first _ rest => exact .multiply atPC (linked_schedule fit first) rest
  | square atPC first _ rest => exact .square atPC (linked_schedule fit first) rest
  | inverse first _ rest => exact .inverse (linked_schedule fit first) rest

def Caller.Environment {base : Val} (c : Caller base) := Crypto.X86_64.Environment (scope base c.cpu)

def AmbientScheduled {base : Val} (c : Caller base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  ∃ (middle affineOut : Cpu) (core rest : List Event),
    LinkedSchedule (family base) c.authority env 0 c.cpu (affineTrace base c.cpu) middle ∧
    ScheduledPath (affineCall (clip c)).cpu c.authority env (affineTrace base c.cpu).length middle core affineOut ∧
    LinkedSchedule (leaves base) c.authority env ((affineTrace base c.cpu).length + core.length) affineOut rest out ∧
    events = (affineTrace base c.cpu ++ core) ++ rest ∧
    ∃ (affineSerial serial : Cpu) (rawCore rawRest : List Event),
      events = (affineTrace base c.cpu ++ rawCore) ++ rawRest ∧
      LinkedReplay (family base) c.authority c.cpu (affineTrace base c.cpu) (affineEntry c.cpu) ∧
      Path (affineCall (clip c)).cpu c.authority (affineEntry c.cpu) rawCore affineSerial ∧
      LinkedReplay (leaves base) c.authority affineSerial rawRest serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

private theorem realize_ambient {base : Val} (c : Caller base) (env : c.Environment) {mid out : Cpu} {core rest}
    (serial : Serial (clip c) mid out core rest) :
    ∃ actual, AmbientScheduled c env ((affineTrace base c.cpu ++ core) ++ rest) actual ∧ Result (clip c) actual ∧
      ∀ e ∈ (affineTrace base c.cpu ++ core) ++ rest, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have grants : Subset (clip c).authority c.authority := ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have childGrants : Subset (affineCall (clip c)).authority c.authority :=
    ⟨fun _ h => h.1.1, fun _ h => h.1.1, fun _ h => h.1.1⟩
  obtain ⟨actual, ⟨before, after, e, f, front, affine, tail, order⟩, result, owns⟩ := realize (clip c) env serial
  have start : (affineCall (clip c)).cpu = affineEntry c.cpu := affine_invocation_cpu (affine_entry (clip c))
  refine ⟨actual, ⟨before, after, e, f, linked_schedule grants front, affine_schedule childGrants affine,
    linked_schedule grants tail, order, ?_⟩, result, owns⟩
  exact ⟨mid, out, core, rest, rfl, linked_replay grants (affine_prefix (clip c)), start ▸ affine_path childGrants serial.affine, linked_replay grants serial.leaf, serial.unchanged⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := fun c => Result (clip c)
  stepBound := fun _ => instructionBound
  scheduled := fun c env events out => AmbientScheduled c env events out
  costed := fun c env profile events out cost => AmbientScheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g2_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨_,_,_,_,core,rest,bound,run,_⟩ := complete_pair (clip c) (clip c) ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨out,native,checked,accesses⟩ := realize_ambient c env run
    exact ⟨out,_,native,bound,checked,fun e hit ac member => (List.mem_singleton.mp member).symm ▸ accesses e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_,_,_,_,core,rest,_,left,right⟩ := complete_pair (clip a) (clip b) same
    obtain ⟨outA,nativeA,_,_⟩ := realize_ambient a envA left
    obtain ⟨outB,nativeB,_,_⟩ := realize_ambient b envB right
    have publicTrace : affineTrace base a.cpu = affineTrace base b.cpu := affine_trace_same (clip a) (clip b) same
    rw [← publicTrace] at nativeB
    exact ⟨outA,outB,_,_,⟨nativeA,rfl⟩,⟨nativeB,rfl⟩⟩

#print axioms equal

end bls_g2_compress
end Crypto.BlsG2Compress.X86_64
