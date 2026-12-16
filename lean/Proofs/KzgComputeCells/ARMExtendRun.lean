import Proofs.KzgComputeCells.ARMNested
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (CallAccess)

variable {base : Word} {s u : State} {size : Nat}
    {c : Invocation base s size} (h : AtCall c u) (args : ExtendArgs base s u size)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.ARM64.coeff u) u.mem 4096)
    (env : Environment base s size) (tick : Nat)

variable (fpcr : BitVec 32)

def extendEnv : Crypto.Kzg.ExtendedCells.ARM64.Ambient (extendCallAt h args canonical) :=
  ⟨nested env tick (args.delegate h.parent),fpcr⟩

structure ExtendRun (limit : Nat) (events : Trace) (out : State) : Prop where
  path : Crypto.Kzg.ExtendedCells.ARM64.Checked (extendCallAt h args canonical) (extendEnv h args canonical env tick fpcr) limit events out
  result : Crypto.Kzg.ExtendedCells.ARM64.Result (extendBase base) u out
  bound : events.length ≤ limit
  allowed : Allowed base s size events
  keeps : ∀ p, (scope base s size).protected p → ¬(Crypto.Kzg.ExtendedCells.ARM64.scope (extendBase base) u).exclusive p →
    out.mem.cells p = u.mem.cells p
  permissions : ∀ p, (scope base s size).protected p → out.mem.perm p = u.mem.perm p

theorem extend_run : ∃ out events,
    ExtendRun h args canonical env tick fpcr (Crypto.Kzg.ExtendedCells.ARM64.stepBound) events out := by
  let call := (extendCallAt h args canonical)
  let nestedEnv := (extendEnv h args canonical env tick fpcr)
  have route := (args.delegate h.parent)
  obtain ⟨_,_,checked,ready⟩ := Crypto.Kzg.ExtendedCells.ARM64.entry call nestedEnv
  obtain ⟨events,out,_,done,_,result,_,_,_⟩ :=
    Crypto.Kzg.ExtendedCells.ARM64.complete_pair (a := call) (b := call) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ checked checked ready ready
  have access := done.allowed
  have path := done.path
  have bound := done.bound
  refine ⟨out,events,done,result,bound,?_,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply history_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)
  · exact fun _ hit => history_permissions path (nested_holds env tick route hit)

#print axioms extend_run

end Crypto.Kzg.ComputeCells.ARM64
