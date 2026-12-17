import Proofs.KzgComputeCellsAndKzgProofs.ARMMove
import Proofs.KzgComputeCells.ARMPermissions
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
open Crypto.Kzg.ComputeCells.ARM64 (Holds linked_keeps linked_permissions)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)

theorem restrict_event {parent child : BorrowScope} (d : Delegated parent child)
    {event : AccessEvent} (ok : EnvironmentAccess parent event) : EnvironmentAccess child event :=
  ⟨fun p h => ok.1 p (d.exclusive p h),fun p h => ok.2.1 p (d.protects p h),
    fun p h => ok.2.2.1 p (d.protects p h),fun p h => ok.2.2.2 p (d.protects p h)⟩

def nested {parent child : BorrowScope} (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat)
    (d : Delegated parent child) : BorrowEnvironment child (fun _ => True) where
  advance i := env.advance (tick + i)
  event i := env.event (tick + i)
  cpu i := env.cpu (tick + i)
  cells i u _ p hit := env.cells (tick + i) u trivial p (d.protects p hit)
  accesses i u _ := restrict_event d (env.accesses (tick + i) u trivial)

theorem nested_holds {parent child : BorrowScope} (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat)
    (d : Delegated parent child) {p : Address} (hit : parent.protected p) :
    Holds (nested env tick d) p :=
  fun i v => (env.cells (tick + i) v trivial p hit).symm

variable {base : Word} {s u : State} {size : Nat}
  {c : Invocation rom base s size} (h : AtCall c u) (args : ParseArgs base s u size)
  (env : Environment rom base s size) (tick : Nat)

def parseEnv : (parser h args).Environment :=
  nested env tick (args.delegate (rom := rom) h.parent)

structure ParseRun (events : Trace) (out : State) : Prop where
  path : LinkedSchedule (Crypto.Kzg.BlobToPoly.ARM64.imageAt (parseBase base)) (parseEnv h args env tick) 0 u events out
  result : Crypto.Kzg.BlobToPoly.ARM64.Result (parser h args) out
  bound : events.length ≤ 276 * 4096 + 21
  allowed : Allowed rom base s size events
  keeps : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.BlobToPoly.ARM64.scope (parseBase base) u 4096).exclusive p →
    out.mem.cells p = u.mem.cells p
  permissions : ∀ p, (scope rom base s size).protected p → out.mem.perm p = u.mem.perm p

theorem parse_run : ∃ out events, ParseRun h args env tick events out := by
  obtain ⟨out,events,path,bound,result,access⟩ :=
    Crypto.Kzg.BlobToPoly.ARM64.scheduled (parser h args) (parseEnv h args env tick)
  have route := (args.delegate (rom := rom) h.parent)
  refine ⟨out,events,path,result,bound,?_,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply linked_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)
  · exact fun _ hit => linked_permissions path (nested_holds env tick route hit)

#print axioms parse_run

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
