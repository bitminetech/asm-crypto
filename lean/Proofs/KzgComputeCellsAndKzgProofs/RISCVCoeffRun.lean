import Proofs.KzgComputeCells.RISCVCoeffRun
import Proofs.KzgComputeCellsAndKzgProofs.RISCVNested
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
open Crypto.Kzg.ComputeCells.RISCV64 (transform_keeps transform_permissions)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.SailPort

variable {base : Addr} {s u : CPU} {size : Nat}
    {c : Invocation rom base s size} (h : AtCall c u) (args : CoeffArgs base s u size)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.RISCV64.poly u) u.mem 4096)
    (env : Environment rom base s size) (tick : Nat)

variable {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u)

def coeffEnv : Crypto.Kzg.EvalToCoeff.RISCV64.Environment (coeffBase base) u where
  schedule := nested env.schedule tick (args.delegate (rom := rom) h.parent)
  event i := env.event (tick + i)
  permitted i t := restrict_event (args.delegate (rom := rom) h.parent) (env.permitted (tick + i) t)
  machine := m
  board := board
  initial := initial
  parentPlacement := (c.image.coeffImage u h.fixed).parentPlacement
  reversalPlacement := (c.image.coeffImage u h.fixed).reversalPlacement
  rootsPlacement := (c.image.coeffImage u h.fixed).rootsPlacement
  ram p hit := env.ram p ((args.delegate (rom := rom) h.parent).protects p hit)

structure CoeffRun (limit : Nat) (events : Trace) (last : Machine) (out : CPU) : Prop where
  path : Crypto.Kzg.EvalToCoeff.RISCV64.Indexed (coeffCallAt h args canonical) (coeffEnv h args env tick board initial) events last out
  result : Crypto.Kzg.EvalToCoeff.RISCV64.Result (coeffBase base) u out
  bound : events.length ≤ limit
  allowed : Allowed rom base s size events
  keeps : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.EvalToCoeff.RISCV64.scope (coeffBase base) u).exclusive p →
    out.mem.cells p = u.mem.cells p
  permissions : ∀ p, (scope rom base s size).protected p → out.mem.perm p = u.mem.perm p
  state : StateAgrees last out
  system : SystemRegistersAgree m last

theorem coeff_run : ∃ out events last,
    CoeffRun h args canonical env tick board initial (Crypto.Kzg.EvalToCoeff.RISCV64.stepBound) events last out := by
  let call := (coeffCallAt h args canonical)
  let nestedEnv := (coeffEnv h args env tick board initial)
  have route := (args.delegate (rom := rom) h.parent)
  obtain ⟨events,out,path,bound⟩ := Crypto.Kzg.EvalToCoeff.RISCV64.executable call nestedEnv
  obtain ⟨result,access⟩ := path.safe
  obtain ⟨last,indexed,state,system⟩ := Crypto.Kzg.EvalToCoeff.RISCV64.indexed path
  refine ⟨out,events,last,indexed,result,bound,?_,?_,?_,state,system⟩
  · exact fun e hit a seen => route.widen (access e hit a seen)
  · intro p hit away
    apply transform_keeps path (nested_holds env.schedule tick route hit)
    exact fun e he a ha w => away ((access e he a ha).2.1 p w)
  · exact fun _ hit => transform_permissions path (nested_holds env.schedule tick route hit)

#print axioms coeff_run

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
