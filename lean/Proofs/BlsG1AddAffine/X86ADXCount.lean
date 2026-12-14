import Proofs.BlsG1AddAffine.X86ADXTranscript

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.X86_64 (Event)
open Crypto.BlsG1Double (Operation)

private theorem wrapper_count (code : List Instr) (s : Cpu) : (wrapperEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [wrapperEvents,List.length_cons,ih]

private theorem leaf_count {base : Val} {c : Invocation base} {op : Operation} {s : Cpu} {events : List Event}
    (known : LeafReplay c op s events) : events.length = (leafCode op).length := by
  cases op with
  | add => exact known.native.event_count
  | sub => exact known.native.event_count
  | mul =>
    rw [known.native.2]
    have len (ops : List Instr) (q : Cpu) :
        (Crypto.BlsFpMul.X86_64.ADX.observe ops q).length = ops.length := by
      induction ops generalizing q with
      | nil => rfl
      | cons i tail ih => simp only [Crypto.BlsFpMul.X86_64.ADX.observe,List.length_cons,ih]
    exact len _ _

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: rest => (arguments stage).length+1+(leafCode stage.operation).length+stageCount rest

private theorem stage_count {base : Val} {c : Invocation base} {plan : List (Stage × Nat)} {s out : Cpu}
    {events : List Event} (walk : StagesWalk c plan s events out) : events.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ head _ ih =>
    obtain ⟨x,y,_,len,_,_,_,leaf,rfl⟩ := head.fragments
    simp only [stageCount,List.length_append,len,leaf_count leaf,ih]

def maxTail : Nat := stageCount genericSites + BlsG1Double.Standard.X86_64.ADX.traceBound + 400

def traceBound : Nat := capture.length + Test.infinity.body.length + stageCount projectionSites +
  Test.x.body.length + maxTail + release.length

private theorem double_count {base : Val} {c : Invocation base} {s : Cpu} {events : List Event}
    (trace : DoubleTrace c s events) :
    events.length = doubleArgs.length + 1 + BlsG1Double.Standard.X86_64.ADX.traceBound + 1 := by
  obtain ⟨_,_,_,_,_,seen,_,_,_,ran,rfl⟩ := trace.fragments
  rw [seen]
  simp only [List.length_append,List.length_singleton,wrapper_count,BlsG1Double.Standard.X86_64.ADX.transcript_count ran]

private theorem after_x_count {base : Val} {c : Invocation base} {s : Cpu} {events : List Event}
    (trace : AfterX c s events) : events.length ≤ maxTail := by
  cases trace with
  | generic _ work _ _ =>
    rw [List.length_append,stage_count work,wrapper_count]
    have bound : resultCopy.length ≤ 400 := by decide +kernel
    unfold maxTail
    omega
  | doubles _ _ _ _ worked =>
    rw [List.length_append,wrapper_count,double_count worked]
    have bound : Test.y.body.length + doubleArgs.length + 1 + 1 ≤ 400 := by decide +kernel
    unfold maxTail
    omega
  | inverse _ _ _ _ worked =>
    obtain ⟨_,_,_,rfl⟩ := worked.fragments
    simp only [List.length_append,wrapper_count,List.length_singleton]
    have bound : Test.y.body.length + (emitOneCode 0x28f 0).length + (emitOneCode 0x2c7 48).length +
      emitZeroCode.length + 1 ≤ 400 := by decide +kernel
    unfold maxTail
    omega

private theorem body_count {base : Val} {c : Invocation base} {events : List Event}
    (trace : BodyTrace c events) : events.length ≤ capture.length + Test.infinity.body.length +
      stageCount projectionSites + Test.x.body.length + maxTail := by
  obtain ⟨_,_,tail,rfl⟩ := trace.fragments
  rw [List.length_append,List.length_append,wrapper_count,wrapper_count]
  cases tail with
  | affine _ _ emits =>
    obtain ⟨_,_,rfl⟩ := emits.fragments
    simp only [List.length_append,wrapper_count,List.length_singleton]
    have bound : affineCopy.length + (emitOneCode 0x102 96).length + 1 ≤ 400 := by decide +kernel
    unfold maxTail
    omega
  | finite _ work _ emits =>
    simp only [List.length_append,stage_count work,wrapper_count]
    have bound := after_x_count emits
    omega

theorem transcript_count {base : Val} {c : Invocation base} {events : List Event}
    (trace : Transcript c events) : events.length ≤ traceBound := by
  obtain ⟨_,_,body,_,rfl⟩ := trace.fragments
  rw [List.length_append,wrapper_count]
  have bound := body_count body
  unfold traceBound
  omega

end Crypto.BlsG1AddAffine.X86_64.ADX
