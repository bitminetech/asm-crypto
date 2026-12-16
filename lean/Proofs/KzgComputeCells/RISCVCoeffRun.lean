import Proofs.KzgComputeCells.RISCVNested
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.EvalToCoeff.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
inductive Indexed {base : Addr} (c : Call base) (env : Environment base c.cpu) :
    List (List Access) → Machine → CPU → Prop where
  | phases {before roots prep reverse setup inner finish : List (List Access)} {start mid entry swapped u after out : CPU}
      {mStart mRoot mCall mBit mFft mAfter mFinish : Machine}
      (first : FirstCall c.ready env before mStart start)
      (root : RootsRun c.ready env before mStart start roots mRoot mid)
      (second : SecondCall (mid := mid) c.ready env (before.length + roots.length) mRoot prep mCall entry)
      (bit : ReversalRun first root second reverse mBit swapped)
      (third : ThirdCall (mid := swapped) c.ready env
        (before.length + roots.length + prep.length + reverse.length) mBit setup mFft u)
      (a : Launch c.ready env u
        (before.length + roots.length + prep.length + reverse.length + setup.length) mFft)
      (transform : a.Run inner after)
      (steps : Fft.RISCV64.SailRun u.pc env.schedule
        (before.length + roots.length + prep.length + reverse.length + setup.length) mFft u inner mAfter after)
      (stable : SystemRegistersAgree mFft mAfter)
      (last : FinishRun (env := env)
        (start := before.length + roots.length + prep.length + reverse.length + setup.length + inner.length)
        (mBit := mAfter) (reversed := after) finish mFinish out) :
      Indexed c env ((((((before ++ roots) ++ prep) ++ reverse) ++ setup) ++ inner) ++ finish) mFinish out

theorem indexed {base : Addr} {c : Call base} {env : Environment base c.cpu}
    {trace : List (List Access)} {out : CPU} (run : Scheduled c env trace out) :
    ∃ last, Indexed c env trace last out ∧ StateAgrees last out ∧ SystemRegistersAgree env.machine last := by
  cases run with
  | phases first root second bit third a transform steps stable last =>
    exact ⟨_,.phases first root second bit third a transform steps stable last,last.alive,
      (((((first.stable.trans root.stable).trans second.system).trans bit.system).trans third.system).trans stable).trans last.system⟩

end Crypto.Kzg.EvalToCoeff.RISCV64

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.SailPort

variable {base : Addr} {s u : CPU} {size : Nat}
    {c : Invocation base s size} (h : AtCall c u) (args : CoeffArgs base s u size)
    (canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.RISCV64.poly u) u.mem 4096)
    (env : Environment base s size) (tick : Nat)

variable {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m u)

def coeffEnv : Crypto.Kzg.EvalToCoeff.RISCV64.Environment (coeffBase base) u where
  schedule := nested env.schedule tick (args.delegate h.parent)
  event i := env.event (tick + i)
  permitted i t := restrict_event (args.delegate h.parent) (env.permitted (tick + i) t)
  machine := m
  board := board
  initial := initial
  parentPlacement := (c.image.coeffImage u h.fixed).parentPlacement
  reversalPlacement := (c.image.coeffImage u h.fixed).reversalPlacement
  rootsPlacement := (c.image.coeffImage u h.fixed).rootsPlacement
  ram p hit := env.ram p ((args.delegate h.parent).protects p hit)

structure CoeffRun (limit : Nat) (events : Trace) (last : Machine) (out : CPU) : Prop where
  path : Crypto.Kzg.EvalToCoeff.RISCV64.Indexed (coeffCallAt h args canonical) (coeffEnv h args env tick board initial) events last out
  result : Crypto.Kzg.EvalToCoeff.RISCV64.Result (coeffBase base) u out
  bound : events.length ≤ limit
  allowed : Allowed base s size events
  keeps : ∀ p, (scope base s size).protected p → ¬(Crypto.Kzg.EvalToCoeff.RISCV64.scope (coeffBase base) u).exclusive p →
    out.mem.cells p = u.mem.cells p
  permissions : ∀ p, (scope base s size).protected p → out.mem.perm p = u.mem.perm p
  state : StateAgrees last out
  system : SystemRegistersAgree m last

theorem coeff_run : ∃ out events last,
    CoeffRun h args canonical env tick board initial (Crypto.Kzg.EvalToCoeff.RISCV64.stepBound) events last out := by
  let call := (coeffCallAt h args canonical)
  let nestedEnv := (coeffEnv h args env tick board initial)
  have route := (args.delegate h.parent)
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

end Crypto.Kzg.ComputeCells.RISCV64
