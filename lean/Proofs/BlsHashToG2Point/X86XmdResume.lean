import Proofs.BlsHashToG2Point.X86XmdWorker
import Proofs.BlsHashToG2Point.X86Suffix

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsXmd.X86_64 (Context)

variable {l : Layout} {base top : BitVec 64} {s t : Cpu} {c : Context}
  {g : Grant l c top} {e : List Event}

theorem after_expansion (r : Expanded g s t e)
    (stack : s.regs.get .rsp = (top - 8#64))
    (work : s.regs.get .rbx = l.work.base) (point : s.regs.get .rbp = l.point)
    (link : s.mem.readSize .q (s.regs.get .rsp) = base + 68#64) :
    Cursor l base top t .field0 t := by
  have h := r.result

  have top_eq : t.regs.get .rsp = top := by
    rw [h.abi.stack,stack,BitVec.sub_add_cancel]
  exact ⟨h.abi.pc.trans link,top_eq,(h.abi.preserved 0).trans work,(h.abi.preserved 1).trans point,
    h.abi.live,rfl,.start _,r.data,by intro;contradiction⟩

theorem expansion_frame (r : Expanded g s t e)
    (bound : ∀ p, c.sc.exclusive p → l.work.Contains p ∨ (stackRegion top 2752).Contains p) :
    Footprint l top 2752 (byteView s.mem) (byteView t.mem) .field0 := by
  refine ⟨?_,?_⟩
  · exact byte_retained _ _
  · intro p work stack _
    have cell := r.path.frame p (fun hit => (bound p hit).elim work stack)
    change some (none,t.mem.read p) = some (none,s.mem.read p)
    rw [cell]

#print axioms after_expansion
#print axioms expansion_frame

end Crypto.BlsHashToG2Point.X86_64.Stages
