import Proofs.BlsG1Add.X86StandardSerialTrace
import Proofs.BlsG1Add.X86ADXSerialTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (Operation pointRegion pointValue onCurve decode)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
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
        (Crypto.BlsFpMul.X86_64.StandardCall.observe ops q).length = ops.length := by
      induction ops generalizing q with
      | nil => rfl
      | cons i tail ih => simp only [Crypto.BlsFpMul.X86_64.StandardCall.observe,List.length_cons,ih]
    exact len _ _

def scalarMulStageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: rest => (arguments stage).length+1+(leafCode stage.operation).length+scalarMulStageCount rest

private theorem stage_count {base : Val} {c : Invocation base} {plan : List (Stage × Nat)} {s out : Cpu}
    {events : List Event} (walk : StagesWalk c plan s events out) : events.length = scalarMulStageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ head _ ih =>
    obtain ⟨x,y,_,len,_,_,_,leaf,rfl⟩ := head.fragments
    simp only [scalarMulStageCount,List.length_append,len,leaf_count leaf,ih]

private theorem select_count (s : Cpu) (n : Nat) : (loopTrace s n).length = n * checkedLoop.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ k ih => simp only [loopTrace,List.length_append,wrapper_count,ih,Nat.succ_mul]

def scalarMulTraceBound := capture.length+scalarMulStageCount sites+doubleArgs.length+1+BlsG1Double.Standard.X86_64.traceBound+
  selectArgs.length+1+selectorEnter.length+(Probe.body .sameS).length+(Probe.body .sameU).length+
  (Probe.body .secondZero).length+(Probe.body .firstZero).length+materialize.length+
  18 * checkedLoop.length+selectorRelease.length+resultCopy.length+release.length

theorem scalar_mul_transcript_count {base : Val} {c : Invocation base} {out : Cpu} {events : List Event}
    (trace : Transcript c out events) : events.length = scalarMulTraceBound := by
  obtain ⟨_,_,_,_,early,_,_,_,_,_,_,rfl⟩ := trace.parts
  obtain ⟨_,_,_,_,_,_,_,_,stages,_,_,_,_,child,_,_,rfl,rfl,rfl⟩ := early.stages
  simp only [scalarMulTraceBound,selectorTrace,probesTrace,select_count,List.length_append,List.length_singleton,wrapper_count,
    stage_count stages,BlsG1Double.Standard.X86_64.transcript_count child]
  omega

#print axioms scalar_mul_transcript_count
end Crypto.BlsG1Add.Standard.X86_64

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (Operation pointRegion pointValue onCurve decode)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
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

def scalarMulStageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: rest => (arguments stage).length+1+(leafCode stage.operation).length+scalarMulStageCount rest

private theorem stage_count {base : Val} {c : Invocation base} {plan : List (Stage × Nat)} {s out : Cpu}
    {events : List Event} (walk : StagesWalk c plan s events out) : events.length = scalarMulStageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ head _ ih =>
    obtain ⟨x,y,_,len,_,_,_,leaf,rfl⟩ := head.fragments
    simp only [scalarMulStageCount,List.length_append,len,leaf_count leaf,ih]

private theorem select_count (s : Cpu) (n : Nat) : (loopTrace s n).length = n * checkedLoop.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ k ih => simp only [loopTrace,List.length_append,wrapper_count,ih,Nat.succ_mul]

def scalarMulTraceBound := capture.length+scalarMulStageCount sites+doubleArgs.length+1+BlsG1Double.Standard.X86_64.ADX.traceBound+
  selectArgs.length+1+selectorEnter.length+(Probe.body .sameS).length+(Probe.body .sameU).length+
  (Probe.body .secondZero).length+(Probe.body .firstZero).length+materialize.length+
  18 * checkedLoop.length+selectorRelease.length+resultCopy.length+release.length

theorem scalar_mul_transcript_count {base : Val} {c : Invocation base} {out : Cpu} {events : List Event}
    (trace : Transcript c out events) : events.length = scalarMulTraceBound := by
  obtain ⟨_,_,_,_,early,_,_,_,_,_,_,rfl⟩ := trace.parts
  obtain ⟨_,_,_,_,_,_,_,_,stages,_,_,_,_,child,_,_,rfl,rfl,rfl⟩ := early.stages
  simp only [scalarMulTraceBound,selectorTrace,probesTrace,select_count,List.length_append,List.length_singleton,wrapper_count,
    stage_count stages,BlsG1Double.Standard.X86_64.ADX.transcript_count child]
  omega

#print axioms scalar_mul_transcript_count
end Crypto.BlsG1Add.Standard.X86_64.ADX

