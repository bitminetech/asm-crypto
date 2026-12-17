import Proofs.KzgComputeCellsAndKzgProofs.RISCVMove
import Proofs.KzgComputeCells.RISCVPermissions
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
open Crypto.Kzg.ComputeCells.RISCV64 (Holds sail_keeps sail_permissions)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.RISCV64 (MemorySchedule Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)

theorem restrict_event {parent child : BorrowScope} (d : Delegated parent child)
    {event : AccessEvent} (ok : EnvironmentAccess parent event) : EnvironmentAccess child event :=
  ⟨fun p h => ok.1 p (d.exclusive p h),fun p h => ok.2.1 p (d.protects p h),
    fun p h => ok.2.2.1 p (d.protects p h),fun p h => ok.2.2.2 p (d.protects p h)⟩

def nested {parent child : BorrowScope} (env : MemorySchedule parent.protected) (tick : Nat)
    (d : Delegated parent child) : MemorySchedule child.protected where
  advance i := env.advance (tick + i)
  preserves i u p hit := env.preserves (tick + i) u p (d.protects p hit)

theorem nested_holds {parent child : BorrowScope} (env : MemorySchedule parent.protected) (tick : Nat)
    (d : Delegated parent child) {p : Address} (hit : parent.protected p) :
    Holds (nested env tick d) p :=
  fun i v => (env.preserves (tick + i) v p hit).symm

variable {base : Addr} {s u : CPU} {size : Nat}
  {c : Invocation rom base s size} (h : AtCall c u) (args : ParseArgs base s u size)
  (env : Environment rom base s size) (tick : Nat)

variable {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u)

def parseEnv : (parser h args).Environment where
  schedule := nested env.schedule tick (args.delegate (rom := rom) h.parent)
  event i := env.event (tick + i)
  permitted i t := restrict_event (args.delegate (rom := rom) h.parent) (env.permitted (tick + i) t)
  machine := m
  board := board
  initial := initial
  placement := (c.image.parseImage u h.fixed).placement
  executable tag i t initialExec := by
    apply (canExec_cells_eq _ _ _ _ (fun j fits => ?_)).trans initialExec
    exact (env.schedule.preserves (tick + i) t _ (.inl (.inr (.inr
      ⟨Crypto.Kzg.BlobToPoly.RISCV64.imageArea (parseBase base) tag,.inr (.inr (.inl ⟨tag,rfl⟩)),
      caller_region_contains_offset _ ((parser h args).imageValid tag) j fits⟩)))).symm
  ram p hit := env.ram p ((args.delegate (rom := rom) h.parent).protects p hit)

structure ParseRun (events : Trace) (last : Machine) (out : CPU) : Prop where
  path : Crypto.Kzg.BlobToPoly.RISCV64.SailExecution (parser h args) (parseEnv h args env tick board initial) events (out,last)
  result : Crypto.Kzg.BlobToPoly.RISCV64.Result (parser h args) out
  bound : events.length ≤ 2048 * 4096 + 36
  allowed : Allowed rom base s size events
  keeps : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.BlobToPoly.RISCV64.scope (parseBase base) u 4096).exclusive p →
    out.mem.cells p = u.mem.cells p
  permissions : ∀ p, (scope rom base s size).protected p → out.mem.perm p = u.mem.perm p

theorem parse_run : ∃ out events last, ParseRun h args env tick board initial events last out := by
  obtain ⟨out,events,path,bound,result,access⟩ :=
    Crypto.Kzg.BlobToPoly.RISCV64.scheduled (parser h args) (parseEnv h args env tick board initial)
  have route := (args.delegate (rom := rom) h.parent)
  refine ⟨out.1,events,out.2,path,result,bound,?_,?_,?_⟩
  · exact fun e hit a seen => route.widen (access e hit a seen)
  · intro p hit away
    apply sail_keeps path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
      (nested_holds env.schedule tick route hit)
    exact fun e he a ha w => away ((access e he a ha).2.1 p w)
  · intro p hit
    exact sail_permissions path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
      (nested_holds env.schedule tick route hit)

#print axioms parse_run

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
