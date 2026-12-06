import Proofs.BlsG2Add.RISCVCall
import Proofs.BlsG2Double.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 17000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsG2Double (Callee)
open Crypto.BlsG2Double.RISCV64 (testCycle loop_count)
open Crypto.AES128CTR.RISCV64 (observations_length)

def childCount : Callee → Nat
  | .add => 298
  | .sub => 232
  | .mul => BlsFp2Mul.RISCV64.traceCount
  | .square => BlsFp2Square.RISCV64.traceCount

theorem leaf_count (start s : CPU) (stage : Stage) :
    (leafEvents start s stage).length = childCount stage.callee := by
  cases tag : stage.callee with
  | add =>
    simp only [leafEvents, tag, childCount, BlsFp2Add.RISCV64.observation, List.length_append, observations_length]
    decide +kernel
  | sub =>
    simp only [leafEvents, tag, childCount, BlsFp2Sub.RISCV64.observation, List.length_append, observations_length]
    decide +kernel
  | mul =>
    simpa only [leafEvents, tag, childCount] using
      (BlsFp2Mul.RISCV64.trace_count (BlsFp6Mul.RISCV64.view (BlsFp2Mul.RISCV64.parameters s) s))
  | square =>
    simpa only [leafEvents, tag, childCount] using
      (BlsFp2Square.RISCV64.trace_count (BlsFp6Mul.RISCV64.view (BlsFp2Square.RISCV64.parameters s) s))

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,off) :: rest => (transfer stage off).length + childCount stage.callee + stageCount rest

theorem stage_count {base : Addr} {c : Invocation base} {plan : List (Stage × Nat)} {s t : CPU}
    {trace : List (List Access)} (walk : StagesWalk c plan s trace t) :
    trace.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ step _ ih =>
    simp only [List.length_append, step.trace, observations_length, leaf_count, stageCount, ih]

def compareCount : Nat := (compareSetup 192 288).length + 12*compareCycle.length + (masked 20).length
def identityCount : Nat := (testSetup 9).length + 12*testCycle.length + (masked 22).length
def fillCount : Nat := zeroSetup.length + 36*zeroCycle.length + oneSetup.length + 6*oneCycle.length + selectionSetup.length

def traceBound : Nat := capture.length+stageCount projectionSites+compareCount+compareCount+stageCount genericSites+
  doubleCallCode.length+BlsG2Double.RISCV64.traceBound + identityCount + identityCount+fillCount+36*selectCycle.length+release.length

theorem route_count {base : Addr} {c : Invocation base} {out : CPU} {events : List (List Access)}
    (r : CallRoute c out events) : events.length = traceBound := by
  obtain ⟨core,doubled,steps,child,route,_,linked,_,_,_,rfl⟩ := r.phases
  obtain ⟨mid,first,last,a,_,b,rfl⟩ := route.path
  obtain ⟨childEvents,sealed,trace,rfl⟩ := linked.used
  have childCount := BlsG2Double.RISCV64.transcript_count trace
  simp only [traceBound,compareCount,identityCount,fillCount,fillEvents,identityEvents,compareEvents,observations_length,aesOps,
    List.length_map,List.length_append,stage_count a,stage_count b,loop_count,childCount]
  rw [show (compareSetup 384 480).length = (compareSetup 192 288).length by rfl,
    show (masked 21).length = (masked 20).length by rfl,
    show (testSetup 18).length = (testSetup 9).length by rfl,
    show (masked 23).length = (masked 22).length by rfl]
  omega

end Crypto.BlsG2Add.RISCV64
