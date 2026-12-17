import Proofs.KzgComputeCellsAndKzgProofs.ARMNested
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
open Crypto.Kzg.ComputeCells.ARM64 (transform_keeps transform_permissions)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (CallAccess)

variable {base : Word} {s u : State} {size : Nat}
    {c : Invocation rom base s size} (h : AtCall c u) (args : CoeffArgs base s u size)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.ARM64.poly u) u.mem 4096)
    (env : Environment rom base s size) (tick : Nat)

variable (fpcr : BitVec 32)

def coeffEnv : Crypto.Kzg.EvalToCoeff.ARM64.Ambient (coeffCallAt h args canonical) :=
  ⟨nested env tick (args.delegate (rom := rom) h.parent),fpcr⟩

structure CoeffRun (limit : Nat) (events inner : Trace) (out : State) : Prop where
  path : Crypto.Kzg.EvalToCoeff.ARM64.Scheduled (coeffCallAt h args canonical) (coeffEnv h args canonical env tick fpcr) inner events out
  result : Crypto.Kzg.EvalToCoeff.ARM64.Result (coeffBase base) u out
  bound : events.length ≤ limit
  allowed : Allowed rom base s size events
  keeps : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.EvalToCoeff.ARM64.scope (coeffBase base) u).exclusive p →
    out.mem.cells p = u.mem.cells p
  permissions : ∀ p, (scope rom base s size).protected p → out.mem.perm p = u.mem.perm p

theorem coeff_run : ∃ out events inner,
    CoeffRun h args canonical env tick fpcr (Crypto.Kzg.EvalToCoeff.ARM64.stepBound) events inner out := by
  let call := (coeffCallAt h args canonical)
  let nestedEnv := (coeffEnv h args canonical env tick fpcr)
  have route := (args.delegate (rom := rom) h.parent)
  obtain ⟨events,out,_,inner,path,_⟩ := Crypto.Kzg.EvalToCoeff.ARM64.paired_scheduled (a := call) (b := call)
    nestedEnv nestedEnv ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨bound,result,access⟩ := path.safe
  refine ⟨out,events,inner,path,result,bound,?_,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply transform_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)
  · exact fun _ hit => transform_permissions path (nested_holds env tick route hit)

#print axioms coeff_run

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
