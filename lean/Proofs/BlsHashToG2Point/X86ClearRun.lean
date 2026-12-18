import Proofs.BlsHashToG2Point.X86ClearSetup
import Proofs.BlsClearCofactor.X86Complete

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.ClearCall

open Crypto.BlsClearCofactor.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s t : Cpu}

structure Run (h : Setup l base auth s) (log : Trace) (t : Cpu) : Prop where
  complete : Complete (invoke h) t log
  result : l.cleared (byteView s.mem) (byteView t.mem)

theorem run (h : Setup l base auth s) {log : Trace}
    (res : Complete (invoke h) t log) : Run h log t := by
  have out : BlsG2Mul.Holds (byteView t.mem) (s.regs.get .rdx)
      (BlsClearCofactor.reference (BlsG2Double.decode (BlsG2Double.readPoint (byteView s.mem) (s.regs.get .rdi)))) := res.value
  rw [h.dst,h.src] at out
  exact ⟨res,out⟩

theorem pair (a : Setup l base auth s) (b : Setup l base auth t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (lr : link s = link t) :
    ∃ u v e, e.length ≤ stepsBound ∧ Run a e u ∧ Run b e v := by
  obtain ⟨u,v,e,size,p,q⟩ := native_pair (c := invoke a) (d := invoke b)
    ⟨sp,a.src.trans b.src.symm,a.temp.trans b.temp.symm,a.dst.trans b.dst.symm,lr⟩
  exact ⟨u,v,e,size,run a p,run b q⟩

#print axioms run
#print axioms pair

end Crypto.BlsHashToG2Point.X86_64.ClearCall
