import Proofs.BlsHashToG2Point.RISCVXmdWorker
import Proofs.BlsHashToG2Point.RISCVSuffix

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsXmd.RISCV64 (Context)

variable {l : Layout} {base top : BitVec 64} {s t : CPU} {c : Context}
  {g : Grant l c top} {e : List (List Access)}

theorem after_expansion (r : Expanded g s t e)
    (stack : s.reg 2 = top)
    (work : s.reg 19 = l.work.base) (point : s.reg 20 = l.point)
    (link : s.reg 1 = base + 78#64) :
    Cursor l base top t .field0 t := by
  have h := r.result

  exact ⟨h.returned.trans link,h.abi.stack.trans stack,(h.abi.saved 4).trans work,
    (h.abi.saved 5).trans point,rfl,rfl,.start _,r.data,by intro;contradiction⟩

theorem expansion_frame (r : Expanded g s t e)
    (bound : ∀ p, c.sc.exclusive p → l.work.Contains p ∨ (stackRegion top 2976).Contains p) :
    Footprint l top 2976 s.mem t.mem .field0 := by
  refine ⟨?_,?_⟩
  · exact ⟨funext r.path.retained.perm,r.path.retained.read⟩
  · intro p work stack _
    have cell := r.path.frame p (fun hit => (bound p hit).elim work stack)
    exact cell

#print axioms after_expansion
#print axioms expansion_frame

end Crypto.BlsHashToG2Point.RISCV64.Stages
