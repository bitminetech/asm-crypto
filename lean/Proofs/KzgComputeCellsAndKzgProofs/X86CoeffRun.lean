import Proofs.KzgComputeCellsAndKzgProofs.X86Nested
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
open Crypto.Kzg.ComputeCells.X86_64 (transform_keeps)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (CallAccess)

variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat}
    {c : Invocation rom profile base s size} (h : AtCall c u) (args : CoeffArgs base s u size)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView u.mem) 4096)
    (env : Environment c) (tick : Nat)

def coeffEnv : Crypto.Kzg.EvalToCoeff.X86_64.Environment (coeffCallAt h args canonical).ready :=
  nested env tick (args.delegate (rom := rom) (profile := profile) h.parent)

structure CoeffRun (limit : Nat) (events : Trace) (out : Cpu) : Prop where
  path : Crypto.Kzg.EvalToCoeff.X86_64.Scheduled (coeffCallAt h args canonical) (coeffEnv h args canonical env tick) events out
  result : Crypto.Kzg.EvalToCoeff.X86_64.Result profile.coeff (coeffBase base) u out
  bound : events.length ≤ limit
  allowed : Allowed rom profile base s size events
  keeps : ∀ p, (scope rom profile base s size).protected p → ¬(Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u).exclusive p →
    out.mem.read p = u.mem.read p

theorem coeff_run : ∃ out events,
    CoeffRun h args canonical env tick (Crypto.Kzg.EvalToCoeff.X86_64.stepBound profile.coeff) events out := by
  let call := (coeffCallAt h args canonical)
  let nestedEnv := (coeffEnv h args canonical env tick)
  have route := (args.delegate (rom := rom) (profile := profile) h.parent)
  obtain ⟨events,out,path,bound⟩ := Crypto.Kzg.EvalToCoeff.X86_64.Invocation.executable call nestedEnv
  obtain ⟨result,access⟩ := path.safe
  refine ⟨out,events,path,result,bound,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply transform_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)

#print axioms coeff_run

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
