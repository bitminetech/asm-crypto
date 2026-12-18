import Proofs.BlsHashToG2Point.RISCVAddSetup
import Proofs.BlsG2Add.RISCVEqual
import Proofs.BlsG2Mul.RISCVStandardChildren

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.AddCall

open Crypto.BlsG2Add.RISCV64
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.Baseline

open Crypto.RISCV64 (CPU Access)
open Crypto.BlsG2Mul.Standard.RISCV64 (point_view read_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)

variable {l : Layout} {base : BitVec 64} {s t : CPU}

structure Run (h : Setup l base s) (log : List (List Access)) (t : CPU) : Prop where
  path : Path (clip (invoke h)).cpu s log t
  route : ∃ small, CallRoute (clip (invoke h)) small log
  caller : ReturnFacts s t
  frame : ∀ p, ¬(scopeAt s).exclusive p → t.mem.cells p = s.mem.cells p
  result : l.added s.mem t.mem

theorem run (h : Setup l base s) : ∃ t e, Run h e t := by
  let sc := scopeAt s
  let child := clip (invoke h)
  obtain ⟨a,e,path,route,val⟩ := native_call child
  obtain ⟨t,full,seen,frame⟩ := Path.restore (scope := sc) (actual := s) path rfl
  have call := val.caller
  have eq := val.value
  rw [seen] at call eq
  refine ⟨t,e,full,⟨a,route⟩,⟨call.pc,call.sp,call.saved⟩,frame,?_⟩
  change pointValue (restrictMem sc t.mem) (s.reg 12) =
    BlsG2Add.reference (readPoint (restrictMem sc s.mem) (s.reg 10))
      (readPoint (restrictMem sc s.mem) (s.reg 11)) at eq
  simp only [point_view,read_view,h.dst,h.first,h.second] at eq
  exact eq

theorem pair (a : Setup l base s) (b : Setup l base t)
    (sp : s.reg 2 = t.reg 2)
    (link : s.reg 1 = t.reg 1) :
    ∃ u v e, e.length = traceBound ∧ Run a e u ∧ Run b e v := by
  obtain ⟨u,e,p⟩ := run a
  obtain ⟨v,f,q⟩ := run b
  obtain ⟨_,r⟩ := p.route
  obtain ⟨_,w⟩ := q.route
  have eq := call_public (clip (invoke a)) (clip (invoke b))
    ⟨a.pc.trans b.pc.symm,sp,a.first.trans b.first.symm,a.second.trans b.second.symm,a.dst.trans b.dst.symm,link⟩ r w
  subst f
  exact ⟨u,v,e,route_count r,p,q⟩

#print axioms run
#print axioms pair

end Crypto.BlsHashToG2Point.RISCV64.AddCall
