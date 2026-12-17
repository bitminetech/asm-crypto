import Proofs.KzgComputeCells.RISCVNested
import Proofs.KzgComputeBlobKzgProof.RISCVMove
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (AccessEvent EnvironmentAccess CallAccess)
open Crypto.RISCV64 (MemorySchedule Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)

open Crypto.Kzg.ComputeCells.RISCV64 (restrict_event nested_holds sail_keeps sail_permissions)

variable {base : Addr} {s u : CPU} {size : Nat}
  {c : Invocation rom base s size} (h : AtCall c u) (args : ParseArgs base s u size)
  (env : Environment rom base s size) (tick : Nat)

variable {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u)

def parseEnv : (parser h args).Environment where
  schedule := Crypto.Kzg.ComputeCells.RISCV64.nested env.schedule tick (args.delegate (rom := rom) h.parent)
  event i := env.event (tick + i)
  permitted i t := restrict_event (args.delegate (rom := rom) h.parent) (env.permitted (tick + i) t)
  machine := m
  board := board
  initial := initial
  placement := (c.image.parseImage u h.fixed).placement
  executable tag i t initialExec := by
    apply (canExec_cells_eq _ _ _ _ (fun j fits => ?_)).trans initialExec
    exact (env.schedule.preserves (tick + i) t _ (.inl (.inr (.inr (.inr
      ⟨Crypto.Kzg.BlobToPoly.RISCV64.imageArea (parseBase base) tag,.inr (.inr (.inl ⟨tag,rfl⟩)),
      caller_region_contains_offset _ ((parser h args).imageValid tag) j fits⟩))))).symm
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

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
