import Proofs.BlsHashToG2Point.X86AddSetup
import Proofs.BlsG2Add.X86Equal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.AddCall

open Crypto.BlsG2Add.X86_64
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.Baseline

open X86
open Crypto.X86_64 (Event byteView platformState)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s t : Cpu}

structure Run (h : Setup l base auth s) (log : List Event) (t : Cpu) : Prop where
  path : Path s auth s log t
  route : CallRoute (clip (invoke h)) t log
  val : CallResult (clip (invoke h)) t
  result : l.added (byteView s.mem) (byteView t.mem)

theorem run (h : Setup l base auth s) : ∃ t e, Run h e t := by
  obtain ⟨t,e,path,route,val⟩ := native_call (clip (invoke h))
  refine ⟨t,e,Path.weaken (clip_subset (invoke h)) path,route,val,?_⟩
  have eq : pointValue (byteView t.mem) (s.regs.get .rdx) =
    BlsG2Add.reference (readPoint (byteView s.mem) (s.regs.get .rdi))
      (readPoint (byteView s.mem) (s.regs.get .rsi)) := val.value
  rw [h.dst,h.first,h.second] at eq
  exact eq

theorem pair (a : Setup l base auth s) (b : Setup l base auth t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ u v e, e.length = traceBound ∧ Run a e u ∧ Run b e v := by
  obtain ⟨u,e,p⟩ := run a
  obtain ⟨v,f,q⟩ := run b
  have r := p.route
  have w := q.route
  have eq := call_public (clip (invoke a)) (clip (invoke b))
    ⟨a.pc.trans b.pc.symm,sp,a.first.trans b.first.symm,a.second.trans b.second.symm,a.dst.trans b.dst.symm,link⟩ r w
  subst f
  exact ⟨u,v,e,route_count r,p,q⟩

#print axioms run
#print axioms pair

end Crypto.BlsHashToG2Point.X86_64.AddCall
