import Proofs.KzgComputeCells.X86Nested
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (CallAccess)

variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat}
    {c : Invocation profile base s size} (h : AtCall c u) (args : ExtendArgs base s u size)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.X86_64.coeff u) (Crypto.X86_64.byteView u.mem) 4096)
    (env : Environment c) (tick : Nat)

def extendEnv : Crypto.Kzg.ExtendedCells.X86_64.Environment (extendCallAt h args canonical).ready :=
  nested env tick (args.delegate (profile := profile) h.parent)

structure ExtendRun (limit : Nat) (events : Trace) (out : Cpu) : Prop where
  path : Crypto.Kzg.ExtendedCells.X86_64.Checked (extendCallAt h args canonical) (extendEnv h args canonical env tick) limit events out
  result : Crypto.Kzg.ExtendedCells.X86_64.Result profile.extend (extendBase base) u out
  bound : events.length ≤ limit
  allowed : Allowed profile base s size events
  keeps : ∀ p, (scope profile base s size).protected p → ¬(Crypto.Kzg.ExtendedCells.X86_64.scope profile.extend (extendBase base) u).exclusive p →
    out.mem.read p = u.mem.read p

theorem extend_run : ∃ out events,
    ExtendRun h args canonical env tick (Crypto.Kzg.ExtendedCells.X86_64.stepBound) events out := by
  let call := (extendCallAt h args canonical)
  let nestedEnv := (extendEnv h args canonical env tick)
  have route := (args.delegate (profile := profile) h.parent)
  obtain ⟨_,_,checked,ready⟩ := Crypto.Kzg.ExtendedCells.X86_64.entry call nestedEnv
  obtain ⟨events,out,_,done,_,result,_,_,_⟩ :=
    Crypto.Kzg.ExtendedCells.X86_64.complete_pair (a := call) (b := call) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ checked checked ready ready
  have access := done.allowed
  have path := done.path
  have bound := done.bound
  refine ⟨out,events,done,result,bound,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply history_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)

#print axioms extend_run

end Crypto.Kzg.ComputeCells.X86_64
