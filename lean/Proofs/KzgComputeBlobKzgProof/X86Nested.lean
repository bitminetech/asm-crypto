import Proofs.KzgComputeCells.X86Nested
import Proofs.KzgComputeBlobKzgProof.X86Move
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.X86_64 (ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.Kzg.ComputeCells.X86_64 (restrict_event nested_holds linked_keeps)

variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat}
  {c : Invocation rom profile base s size} (h : AtCall c u) (args : ParseArgs base s u size)
  (env : Environment c) (tick : Nat)

def parseEnv : (physicalParser h args).Environment :=
  Crypto.Kzg.ComputeCells.X86_64.nested env tick (args.delegate (rom := rom) (profile := profile) h.parent)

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

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
