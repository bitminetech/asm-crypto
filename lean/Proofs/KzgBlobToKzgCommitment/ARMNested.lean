import Proofs.KzgComputeCells.ARMNested
import Proofs.KzgBlobToKzgCommitment.ARMMove
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.Kzg.ComputeCells.ARM64 (restrict_event nested_holds linked_keeps linked_permissions)

variable {base : Word} {s u : State} {size : Nat}
  {c : Invocation rom base s size} (h : AtCall c u) (args : ParseArgs base s u size)
  (env : Environment rom base s size) (tick : Nat)

def parseEnv : (parser h args).Environment :=
  Crypto.Kzg.ComputeCells.ARM64.nested env tick (args.delegate (rom := rom) h.parent)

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

end Crypto.Kzg.BlobToKzgCommitment.ARM64
