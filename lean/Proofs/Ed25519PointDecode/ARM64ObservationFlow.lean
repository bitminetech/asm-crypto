import Proofs.Ed25519PointDecode.ARM64ControlTrace
import Proofs.Ed25519PointDecode.ARM64Sequence

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

inductive Segment where
  | control (step : Control) (argument target : BitVec 64)
  | field (i : Fin fieldStages.size) (output choice : BitVec 64)
  | prefixChain

def Segment.Trace (base frame : BitVec 64) (step : Segment)
    (events : List InstructionObservation) : Prop :=
  match step with
  | .control c arg target => ControlTrace base frame c arg target events
  | .field i output choice => ∃ s, StageTrace base i s events ∧ s.cpu.sp = frame ∧
    (i.val = 22 → s.cpu.readReg64 .x19 = output) ∧
    (i.val = 19 → s.cpu.readReg64 .x21 = choice) ∧ (stageAt i).operation ≠ .pow
  | .prefixChain => ∃ s, PrefixTrace base s 18 events ∧ s.cpu.sp = frame

theorem Segment.Trace.paired {base frame : BitVec 64} {step : Segment} {a b : List InstructionObservation}
    (first : step.Trace base frame a) (second : step.Trace base frame b) : a = b := by
  cases step with
  | control c arg dest => exact ControlTrace.paired first second
  | prefixChain =>
    obtain ⟨s, aRun, aSP⟩ := first
    obtain ⟨t, bRun, bSP⟩ := second
    exact aRun.paired bRun (aSP.trans bSP.symm)
  | field i output choice =>
    obtain ⟨s, aRun, aSP, aOut, aChoice, notPow⟩ := first
    obtain ⟨t, bRun, bSP, bOut, bChoice, _⟩ := second
    exact aRun.paired bRun (aSP.trans bSP.symm)
      (fun h => (aOut h).trans (bOut h).symm) (fun h => (aChoice h).trans (bChoice h).symm)
      (fun h => False.elim (notPow h))

inductive ObservationFlow (base frame : BitVec 64) :
    List Segment → List InstructionObservation → Prop where
  | nil : ObservationFlow base frame [] []
  | cons {step : Segment} {rest : List Segment} {head tail : List InstructionObservation}
      (front : step.Trace base frame head) (back : ObservationFlow base frame rest tail) :
      ObservationFlow base frame (step :: rest) (head ++ tail)

theorem ObservationFlow.single {base frame : BitVec 64} {step : Segment} {events : List InstructionObservation}
    (path : step.Trace base frame events) : ObservationFlow base frame [step] events := by
  simpa only [List.append_nil] using ObservationFlow.cons path .nil

theorem ObservationFlow.append {base frame : BitVec 64} {x y : List Segment}
    {a b : List InstructionObservation} (first : ObservationFlow base frame x a)
    (second : ObservationFlow base frame y b) : ObservationFlow base frame (x ++ y) (a ++ b) := by
  induction first with
  | nil => exact second
  | cons front back ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons front ih

theorem ObservationFlow.paired {base frame : BitVec 64} {steps : List Segment}
    {a b : List InstructionObservation} (first : ObservationFlow base frame steps a)
    (second : ObservationFlow base frame steps b) : a = b := by
  induction first generalizing b with
  | nil => cases second; rfl
  | cons head tail ih =>
    cases second with
    | cons head' tail' => rw [head.paired head', ih tail']

private theorem onlyOutput (r : BitVec 5) (h : r ∈ Control.write.inputs) : r = 19#5 := by
  simpa [Control.inputs] using h

def control (step : Control) : Segment := .control step 0 0
def edge (step : Control) (target : BitVec 64) : Segment := .control step 0 target

theorem controlTrace {base frame : BitVec 64} (c : Control) (noBranch : c.branch = none)
    (noInputs : c.inputs = []) {s out : FramedCPU} {seen : List InstructionObservation}
    (run : FramedReplay (program base) s c.code seen out) (pc : s.cpu.pc = base + c.entry)
    (sp : s.cpu.sp = frame) : (control c).Trace base frame seen :=
  ControlTrace.fixed c noBranch run pc sp (by rw [noInputs]; exact fun _ h => nomatch h)

theorem writeTrace {base frame dst : BitVec 64} {s out : FramedCPU} {seen : List InstructionObservation}
    (run : FramedReplay (program base) s outputCoordinates seen out) (pc : s.cpu.pc = base + 620#64)
    (sp : s.cpu.sp = frame) (output : s.cpu.readReg64 .x19 = dst) :
    (Segment.control .write dst 0).Trace base frame seen :=
  ControlTrace.fixed .write rfl (by simpa only [Control.code, Control.branch, Control.front,
    Option.toList_none, List.append_nil] using run) pc sp (fun r h => onlyOutput r h ▸ output)

def ordinaryField (i : Fin fieldStages.size) : Segment := .field i 0 0

theorem ordinaryTrace {base frame : BitVec 64} {i : Fin fieldStages.size} {s : FramedCPU}
    {seen : List InstructionObservation} (path : StageTrace base i s seen) (sp : s.cpu.sp = frame)
    (out : i.val ≠ 22) (choice : i.val ≠ 19) (power : (stageAt i).operation ≠ .pow) :
    (ordinaryField i).Trace base frame seen :=
  ⟨s, path, sp, fun h => False.elim (out h), fun h => False.elim (choice h), power⟩

theorem rootTrace {base frame : BitVec 64} {s : FramedCPU} {seen : List InstructionObservation}
    {offset : Nat} (path : StageTrace base rootStage s seen) (sp : s.cpu.sp = frame)
    (choice : s.cpu.readReg64 .x21 = s.cpu.sp + BitVec.ofNat 64 offset) :
    (Segment.field rootStage 0 (frame + BitVec.ofNat 64 offset)).Trace base frame seen :=
  ⟨s, path, sp, fun impossible => False.elim ((by decide : rootStage.val ≠ 22) impossible),
    fun _ => choice.trans (congrArg (· + BitVec.ofNat 64 offset) sp), by decide⟩

theorem productTrace {base frame dst : BitVec 64} {s : FramedCPU} {seen : List InstructionObservation}
    (path : StageTrace base outputStage s seen) (sp : s.cpu.sp = frame)
    (output : s.cpu.readReg64 .x19 = dst) :
    (Segment.field outputStage dst 0).Trace base frame seen :=
  ⟨s, path, sp, fun _ => output, fun impossible => False.elim ((by decide : outputStage.val ≠ 19) impossible), by decide⟩

end Crypto.Ed25519.PointDecode.ARM64
