import Proofs.BlsG2Add.X86Call
import Proofs.BlsG2Double.X86Serial

set_option autoImplicit false
set_option maxRecDepth 19000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsG2Double (Callee)
open Crypto.X86_64 (Event)

private theorem wrapper_count (code : List Instr) (s : Cpu) : (wrapperEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [wrapperEvents,List.length_cons,ih]

def leafCount : Callee → Nat
  | .add => BlsFp2AddStandard.X86_64.stepCount
  | .sub => BlsFp2SubStandard.X86_64.stepCount
  | .mul => BlsFp2MulStandard.X86_64.traceCount hasADX
  | .square => BlsFp2SquareStandard.X86_64.traceCount hasADX

private theorem leaf_count {a : Authority} {op : Callee} {s : Cpu} {events : List Event}
    (known : LeafTrace s a op events) : events.length = leafCount op := by
  cases known with
  | add _ _ r => exact r.event_count
  | sub _ _ r => exact r.event_count
  | mul _ _ observed => exact BlsFp2MulStandard.X86_64.call_length observed
  | square _ _ observed => exact BlsFp2SquareStandard.X86_64.call_length observed

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: rest => (arguments stage).length+1+leafCount (stage.callee)+stageCount rest

private theorem stage_count {base : Val} {c : Invocation base} {plan : List (Stage × Nat)} {s out : Cpu}
    {events : List Event} (walk : StagesWalk c plan s events out) : events.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ head _ ih =>
    obtain ⟨x,y,len,_,_,_,_,leaf,rfl⟩ := head.fragments
    simp only [stageCount,List.length_append,len,leaf_count leaf,ih]

private theorem selector_count (code : List Instr) (s : Cpu) : (selectorEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [selectorEvents,List.length_cons,ih]

private theorem loop_count (s : Cpu) (n : Nat) : (selectEvents s n).length = n*selectCycle.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectEvents,List.length_append,selector_count,ih,Nat.succ_mul]

def traceBound : Nat := capture.length + stageCount projectionSites + (compareCode 192 288 .r14).length +
    (compareCode 384 480 .r15).length + stageCount genericSites + doubleArguments.length + 1 +
    BlsG2Double.X86_64.traceBound + (scanCode .rbx .r10).length + (scanCode .rbp .r11).length +
    fillCode.length + 36 * selectCycle.length + release.length

theorem route_count {base : Val} {c : Invocation base} {out : Cpu} {events : List Event}
    (route : CallRoute c out events) : events.length = traceBound := by
  obtain ⟨core,doubled,arithmetic,doubling,plan,_,double,_,_,_,rfl⟩ := route.phases
  obtain ⟨mid,projection,generic,a,_,b,rfl⟩ := plan.path
  obtain ⟨child,trace,_,walk,rfl⟩ := double.child
  have length := BlsG2Double.X86_64.transcript_count walk
  simp only [traceBound,identityEvents,List.length_append,List.length_singleton,wrapper_count,selector_count,
    stage_count a,stage_count b,loop_count,length]
  omega

end Crypto.BlsG2Add.X86_64
