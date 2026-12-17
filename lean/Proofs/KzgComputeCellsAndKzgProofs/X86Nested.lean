import Proofs.KzgComputeCells.X86Frame
import Proofs.KzgComputeCellsAndKzgProofs.X86Move
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
open Crypto.Kzg.ComputeCells.X86_64 (Holds linked_keeps)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.X86_64 (ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)

theorem restrict_event {parent child : BorrowScope} (d : Delegated parent child)
    {event : AccessEvent} (ok : EnvironmentAccess parent event) : EnvironmentAccess child event :=
  ⟨fun p h => ok.1 p (d.exclusive p h),fun p h => ok.2.1 p (d.protects p h),
    fun p h => ok.2.2.1 p (d.protects p h),fun p h => ok.2.2.2 p (d.protects p h)⟩

def nested {parent child : BorrowScope} (env : Crypto.X86_64.Environment parent) (tick : Nat)
    (d : Delegated parent child) : Crypto.X86_64.Environment child where
  memory i := env.memory (tick + i)
  event i := env.event (tick + i)
  keeps i u p hit := env.keeps (tick + i) u p (d.protects p hit)
  permitted i u := restrict_event d (env.permitted (tick + i) u)

theorem nested_holds {parent child : BorrowScope} (env : Crypto.X86_64.Environment parent) (tick : Nat)
    (d : Delegated parent child) {p : Address} (hit : parent.protected p) :
    Holds (nested env tick d) p :=
  fun i v => env.keeps (tick + i) v p hit

variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat}
  {c : Invocation rom profile base s size} (h : AtCall c u) (args : ParseArgs base s u size)
  (env : Environment c) (tick : Nat)

def parseEnv : (physicalParser h args).Environment :=
  nested env tick (args.delegate (rom := rom) (profile := profile) h.parent)

structure ParseRun (events : Trace) (out : Cpu) : Prop where
  path : LinkedSchedule (Crypto.Kzg.BlobToPoly.X86_64.family (parseBase base)) c.authority (parseEnv h args env tick) 0 u events out
  result : Crypto.Kzg.BlobToPoly.X86_64.Result (parser h args) out
  bound : events.length ≤ 512 * 4096 + 22
  allowed : Allowed rom profile base s size events
  keeps : ∀ p, (scope rom profile base s size).protected p → ¬(Crypto.Kzg.BlobToPoly.X86_64.scope (parseBase base) u 4096).exclusive p →
    out.mem.read p = u.mem.read p

theorem parse_run : ∃ out events, ParseRun h args env tick events out := by
  obtain ⟨out,events,path,bound,result,access⟩ :=
    Crypto.Kzg.BlobToPoly.X86_64.scheduled (physicalParser h args) (parseEnv h args env tick)
  have route := (args.delegate (rom := rom) (profile := profile) h.parent)
  refine ⟨out,events,path,result,bound,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply linked_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)

#print axioms parse_run

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
