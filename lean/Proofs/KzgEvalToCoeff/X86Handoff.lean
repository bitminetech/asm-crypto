import Proofs.KzgEvalToCoeff.X86Third
import Proofs.KzgEvalToCoeff.Buffers
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Crypto.Kzg.EvalToCoeff.X86_64
open Crypto.Baseline (Region)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

structure Handoff (profile : Profile) (base : Val) (s u : Cpu) : Prop extends FftReady profile base s u where
  fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p
  buffers : Buffers (poly s) (table s) (byteView s.mem) (byteView u.mem)

variable {profile : Profile} {base : Val} {s mid entry reversed : Cpu} {c : Invocation profile base s} {env : Environment c}
variable {firstObs rootObs secondObs revObs : List Event} {m : Mem}

variable (first : FirstCall c env firstObs m)
    (root : RootsRun c env firstObs.length m rootObs mid)
    (second : SecondCall (mid := mid) c env (firstObs.length + rootObs.length) secondObs entry)
    (bit : ReversalRun c second.ready env (firstObs.length + rootObs.length + secondObs.length) revObs reversed)

    {out : Cpu} {obs : List Event}
    (third : ThirdCall (mid := reversed) c env
      (firstObs.length + rootObs.length + secondObs.length + revObs.length) obs out)

include first root second bit third in
theorem ThirdCall.handoff : Handoff profile base s out := by
  refine ⟨third.ready,?_,?_⟩
  · intro r listed p hit
    exact (third.stable p (.inl ⟨_,listed,hit⟩)
      (fun q => c.frameFixed _ listed p ⟨c.link_in_frame p q,hit⟩)).trans
      (first.keep_fixed root second bit listed p hit)
  · apply carry c.polyValid c.tableValid (data_ready first root second bit)
    intro p hit
    apply same_cell_of_read
    apply third.stable p (.inr (.inr hit.symm))
    intro q
    exact hit.elim (fun h => c.stackPoly p ⟨c.link_in_frame p q,h⟩)
      (fun h => c.frameTable p ⟨c.link_in_frame p q,h⟩)

end Crypto.Kzg.EvalToCoeff.X86_64
