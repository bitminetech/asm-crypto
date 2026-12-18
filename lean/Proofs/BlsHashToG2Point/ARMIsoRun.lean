import Proofs.BlsHashToG2Point.ARMIsoSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.IsoCall

open Crypto.BlsIsoMapG2.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline

variable {l : Layout} {k : Fin 2} {base : Address} {s t : State}

structure Run (h : Setup l k base s) (log : List InstructionObservation) (t : State) : Prop where
  path : LinkedExecution (imageAt base) s log t
  serial : SerialResult (invoke h) t
  result : l.iso k s.mem t.mem

theorem run (h : Setup l k base s) {log : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s log t)
    (val : SerialResult (invoke h) t) : Run h log t := by
  refine ⟨path,val,?_⟩
  have eq : outputValue s t = BlsIsoMapG2.reference (inputValue s) := val.value
  refine iso_result h.input_base h.output_base eq (h.room.frame _ ?_)
  intro p stk dst
  rw [← h.output_eq] at dst
  exact val.outside p dst stk

theorem pair (a : Setup l k base s) (b : Setup l k base t)
    (sp : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v log, log.length ≤ instructionBound ∧ Run a log u ∧ Run b log v := by
  obtain ⟨u,v,e,size,p,q,r,w⟩ := paired (invoke a) (invoke b)
    ⟨sp,a.src.trans b.src.symm,a.dst.trans b.dst.symm,link⟩
  exact ⟨u,v,e,size,run a p r,run b q w⟩

#print axioms run
#print axioms pair

end Crypto.BlsHashToG2Point.ARM64.IsoCall
