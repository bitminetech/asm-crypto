import Proofs.BlsHashToG2Point.RISCVClearSetup
import Proofs.BlsClearCofactor.RISCVRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.ClearCall

open Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU)

variable {l : Layout} {base : BitVec 64} {s t : CPU}

structure Run (h : Setup l base s) (env : (invoke h).Environment) (log : Trace) (t : CPU) : Prop where
  complete : Complete env t log
  result : l.cleared s.mem t.mem

theorem run (h : Setup l base s) (env : (invoke h).Environment) {log : Trace}
    (res : Complete env t log) : Run h env log t := by
  have out : BlsG2Mul.Holds t.mem (s.reg 12)
      (BlsClearCofactor.reference (BlsG2Double.decode (BlsG2Double.readPoint s.mem (s.reg 10)))) := res.value
  rw [h.dst,h.src] at out
  exact ⟨res,out⟩

theorem pair (a : Setup l base s) (b : Setup l base t)
    (ea : (invoke a).Environment) (eb : (invoke b).Environment)
    (sp : s.reg 2 = t.reg 2)
    (lr : s.reg 1 = t.reg 1) :
    ∃ u v e, e.length ≤ stepsBound ∧ Run a ea e u ∧ Run b eb e v := by
  obtain ⟨u,v,e,size,p,q⟩ := native_pair ea eb
    ⟨a.pc.trans b.pc.symm,sp,a.src.trans b.src.symm,a.temp.trans b.temp.symm,a.dst.trans b.dst.symm,lr⟩
  exact ⟨u,v,e,size,run a ea p,run b eb q⟩

#print axioms run
#print axioms pair

end Crypto.BlsHashToG2Point.RISCV64.ClearCall
