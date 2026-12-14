import Proofs.BlsG1AddAffine.ARMTranscript

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: rest => (arguments stage).length + 1 + (childCode stage.operation).length + stageCount rest

theorem stage_count {base : Word} {i s t : State} {plan : List (Stage × Nat)}
    {trace : List InstructionObservation} (r : StagesReplay base i plan s trace t) :
    trace.length = stageCount plan := by
  induction r with
  | nil => rfl
  | cons _ _ piece _ ih =>
    obtain ⟨_,_,first,last,rfl⟩ := piece.fragments
    simp only [List.length_append,List.length_singleton,first.event_count,last.event_count,ih,stageCount]

def maxTail : Nat := stageCount genericSites + BlsG1Double.Standard.ARM64.stepsBound + 100

def stepsBound : Nat := capture.length + (scanZero ++ [Arm64.Instr.bCond .NE 100]).length +
  stageCount projectionSites + (coordinateCode false).length + maxTail + release.length

private theorem double_count {base : Word} {i s t : State} {events : List InstructionObservation}
    (trace : DoubleTrace base i s t events) : events.length = doubleArgs.length + 1 + BlsG1Double.Standard.ARM64.stepsBound + 1 := by
  obtain ⟨args,child,tail,returned,restricted,call,seen,_,_,done,last,_,_,rfl⟩ := trace.fragments
  rw [seen]
  simp only [List.length_append,List.length_singleton,Crypto.HMACSHA256.ARM64.decodedEvents_length,
    BlsG1Double.Standard.ARM64.transcript_count done,last.event_count]

private theorem after_x_count {base : Word} {i s t : State} {events : List InstructionObservation}
    (trace : AfterX base i s t events) : events.length ≤ maxTail := by
  cases trace with
  | generic _ _ planned _ emits =>
    rw [List.length_append,stage_count planned,emits.event_count]
    unfold maxTail
    have count : (copyResult .sp 480 9).length ≤ 100 := by decide +kernel
    omega
  | doubles _ _ _ test _ emits =>
    rw [List.length_append,test.event_count,double_count emits]
    unfold maxTail
    have count : (coordinateCode true).length + doubleArgs.length + 1 + 1 ≤ 100 := by decide +kernel
    omega
  | inverse _ _ _ test _ emits =>
    rw [List.length_append,test.event_count,emits.event_count]
    unfold maxTail
    have count : (coordinateCode true).length + inverseCode.length ≤ 100 := by decide +kernel
    omega

private theorem body_count {base : Word} {i t : State} {events : List InstructionObservation}
    (trace : BodyTrace base i t events) :
    events.length ≤ capture.length + (scanZero ++ [Arm64.Instr.bCond .NE 100]).length +
      stageCount projectionSites + (coordinateCode false).length + maxTail := by
  obtain ⟨_,_,_,_,_,entered,_,tested,tail,rfl⟩ := trace.fragments
  rw [List.length_append,List.length_append,entered.event_count,tested.event_count]
  cases tail with
  | affine _ _ emits =>
    rw [emits.event_count]
    unfold maxTail
    have count : (copyResult .x21 0 6 ++ writeOne 152 96 ++ [Arm64.Instr.b 776]).length ≤ 100 := by decide +kernel
    omega
  | finite _ _ work _ checked finish =>
    simp only [List.length_append,stage_count work,checked.event_count]
    have count := after_x_count finish
    omega

theorem transcript_count {base : Word} {c : Invocation base} {s : State} {events : List InstructionObservation}
    (trace : Transcript c s events) : events.length ≤ stepsBound := by
  obtain ⟨_,_,_,front,_,last,rfl⟩ := trace.fragments
  rw [List.length_append,last.event_count]
  unfold stepsBound
  have count := body_count front
  omega

end Crypto.BlsG1AddAffine.ARM64
