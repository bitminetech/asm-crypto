import Proofs.P256PointAdd.RISCVBounds
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.PointAdd.RISCV64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.PointLoad.RISCV64 (SailPath)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

set_option maxRecDepth 20000
set_option maxHeartbeats 11000000

structure Call (base : Address) where
  cpu : CPU
  invocation : Invocation base cpu
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem
  placement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) cpu.mem
  input : Point Montgomery
  second : Point Montgomery
  raw : pointAt cpu (cpu.reg 10#5) = residues input
  rawSecond : pointAt cpu (cpu.reg 11#5) = residues second
  link : cpu.reg 1#5 &&& ~~~(1#64) = cpu.reg 1#5

structure SailEnvironment {base : Address} (c : Call base) where
  schedule : MemorySchedule (borrowScope base c.cpu).protected
  ram : ∀ p, (borrowScope base c.cpu).protected p → RAMWindow p 1
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (borrowScope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

private theorem append_schedule {P : Address → Prop} {env : MemorySchedule P}
    {tick : Nat} {ma mb mc : Machine} {a b c : CPU} {xs ys : List (List Access)}
    (first : SailRun env tick ma a xs mb b)
    (last : SailRun env (tick + xs.length) mb b ys mc c) :
    SailRun env tick ma a (xs ++ ys) mc c := by
  induction first with
  | nil => exact last
  | cons decoded projection step tail ih =>
    apply OpSchedule.cons decoded projection step
    apply ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using last

private theorem full_schedule {P : Address → Prop} {env : MemorySchedule P}
    {tick : Nat} {ma mb : Machine} {a b : CPU} {xs : List (List Access)}
    (path : SailPath env tick ma a xs mb b) : SailRun env tick ma a xs mb b := by
  induction path with
  | nil => exact .nil _ _ _
  | segment run => exact run
  | append _ _ first last => exact append_schedule first last

def SailExecution {base : Address} {c : Call base} (env : SailEnvironment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

structure ScheduledResult {base : Address} (c : Call base) (out : CPU) : Prop where
  invocation : Result c.cpu out c.input c.second
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem realize {base : Address} (c : Call base) (env : SailEnvironment c) {ideal : CPU} {events : List (List Access)}
    (path : Native base c.cpu events ideal) (result : Result c.cpu ideal c.input c.second) :
    ∃ actual, SailExecution env events actual ∧ ScheduledResult c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (borrowScope base c.cpu) a := by
  obtain ⟨final, actual, executed, view, system, agrees⟩ :=
    path.scheduled (build_image_sites c.invocation c.placement) c.permissions env.schedule env.ram 0
      env.board env.initial (BorrowAgreement.refl _ _)
  obtain ⟨_, stable, owned⟩ := path.locality c.permissions
  refine ⟨actual, ⟨final, full_schedule executed, view, system⟩, ⟨final_result c.invocation result agrees, ?_⟩, ?_⟩
  · intro p owned readonly
    exact (agrees.memory p owned).symm.trans (stable p readonly)
  · intro step present a member
    obtain ⟨access, observed, rfl⟩ := List.mem_map.mp member
    exact owned step present access observed

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := SailEnvironment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.permitted tick cpu
  result := ScheduledResult
  stepBound _ := instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace p256_point_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨last, _, _, path, result⟩ := execute_invocation c.cpu c.input c.second c.invocation c.raw c.rawSecond c.link
    obtain ⟨actual, scheduled, correct, accesses⟩ := realize c env path result
    exact ⟨actual, invocationTrace c.cpu last, scheduled, invocation_bound _ _, correct, accesses⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, pathA, pathB, resultA, resultB⟩ :=
      execute_pair a.cpu b.cpu a.input a.second b.input b.second a.invocation b.invocation same a.raw a.rawSecond b.raw b.rawSecond a.link
    obtain ⟨outA, ranA, _, _⟩ := realize a envA pathA resultA
    obtain ⟨outB, ranB, _, _⟩ := realize b envB pathB resultB
    exact ⟨outA, outB, events, events.length, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end p256_point_add
end Crypto.P256.PointAdd.RISCV64
