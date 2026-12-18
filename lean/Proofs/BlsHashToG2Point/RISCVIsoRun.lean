import Proofs.BlsHashToG2Point.RISCVIsoSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.IsoCall

open Crypto.BlsIsoMapG2.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline

variable {l : Layout} {k : Fin 2} {base : Address} {sc : BorrowScope} {s t : CPU}

structure Run (h : Setup l k base sc s) (log : List (List Access)) (t : CPU) : Prop where
  path : Native (invoke h) s log t
  serial : SerialResult (invoke h) t
  result : l.iso k s.mem t.mem

theorem run (h : Setup l k base sc s) {log : List (List Access)}
    (path : Native (invoke h) s log t)
    (val : SerialResult (invoke h) t) : Run h log t := by
  refine ⟨path,val,?_⟩
  have eq : outputValue s t = BlsIsoMapG2.reference (inputValue s) := val.value
  refine iso_result h.input_base h.output_base eq (h.room.frame _ ?_)
  intro p stk dst
  rw [← h.output_eq] at dst
  exact val.frame p stk dst

theorem pair (a : Setup l k base sc s) (b : Setup l k base sc t)
    (sp : s.reg 2 = t.reg 2) (link : s.reg 1 = t.reg 1) :
    ∃ u v log, log.length ≤ instructionBound ∧ Run a log u ∧ Run b log v := by
  obtain ⟨u,v,e,size,p,q,r,w⟩ := paired (invoke a) (invoke b)
    ⟨a.src.trans b.src.symm,a.dst.trans b.dst.symm,sp,link⟩
  exact ⟨u,v,e,size,run a p r,run b q w⟩

#print axioms run
#print axioms pair

end Crypto.BlsHashToG2Point.RISCV64.IsoCall
