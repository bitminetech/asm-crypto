import Proofs.KzgRecoverCellsAndKzgProofs.X86SuccessPlan

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Transform (Log)
open Crypto.Kzg.VerifyCellKzgProofBatch (ValidationLog)

def Rows.flatten (j : Rows.Log) : Transform.Log :=
  j.rows.flatMap (fun r => r.test ++ r.args ++ r.body ++ r.tail) ++ j.exitTest

theorem Rows.flatten_length (j : Rows.Log) : (Rows.flatten j).length = j.length := by
  simp only [Rows.flatten,ValidationLog.length,List.length_append,List.length_flatMap]
  rfl

def Rows.History.events : Rows.History → Transform.Log
  | .stopped xs => xs
  | .rows xs init j last => xs ++ init ++ Rows.flatten j ++ last

theorem Rows.History.count (h : Rows.History) : h.events.length = h.length := by
  cases h <;> simp only [Rows.History.events,Rows.History.length,List.length_append,Rows.flatten_length]

def Scatter.Trace.events (h : Scatter.Trace) : Transform.Log :=
  h.init ++ h.zero ++ h.copy ++ h.setup ++ h.reverse ++ h.reduced ++ h.small

theorem Scatter.Trace.count (h : Scatter.Trace) : h.events.length = h.length := by
  simp only [Scatter.Trace.events,Scatter.Trace.length,List.length_append]

def Scatter.Record.events (h : Scatter.Record) : Transform.Log :=
  h.rows.events ++ h.setup ++ h.roots ++ (h.cells.map Scatter.Trace.events).getD []

theorem Scatter.Record.count (h : Scatter.Record) : h.events.length = h.length := by
  simp only [Scatter.Record.events,Scatter.Record.length,List.length_append,Rows.History.count]
  cases h.cells <;> simp only [Option.map,Option.getD,Scatter.Trace.count,List.length_nil]

def Factors.Record.events (h : Factors.Record) : Transform.Log :=
  h.prior.events ++ h.scan ++ h.initial ++ h.factors

theorem Factors.Record.count (h : Factors.Record) : h.events.length = h.length := by
  simp only [Factors.Record.events,Factors.Record.length,List.length_append,Scatter.Record.count]

def Stride.Record.events (h : Stride.Record) : Transform.Log :=
  h.prior.events ++ (h.init ++ h.wipe) ++ h.stride

theorem Stride.Record.count (h : Stride.Record) : h.events.length = h.length := by
  simp only [Stride.Record.events,Stride.Record.length,List.length_append,Factors.Record.count]

def PointLoop.Trace.events (h : PointLoop.Trace) : Transform.Log :=
  h.enter ++ h.body ++ h.prepare ++ h.copy ++ h.back

theorem PointLoop.Trace.count (h : PointLoop.Trace) : h.events.length = h.length := by
  simp only [PointLoop.Trace.events,PointLoop.Trace.length,List.length_append]

def PointLoop.logs (body : List PointLoop.Trace) : Transform.Log := body.flatMap PointLoop.Trace.events

theorem PointLoop.logs_length (body : List PointLoop.Trace) :
    (PointLoop.logs body).length = PointLoop.steps body := by
  simp only [PointLoop.logs,PointLoop.steps,List.length_flatMap,PointLoop.Trace.count]

def Duplicate.History.events (h : Duplicate.History) : Transform.Log :=
  h.prior.events ++ (h.setup ++ h.body)

theorem Duplicate.History.count (h : Duplicate.History) : h.events.length = h.length := by
  simp only [Duplicate.History.events,Duplicate.History.length,List.length_append,Stride.Record.count]

def Spectral.History.events (h : Spectral.History) : Transform.Log :=
  h.prior.events ++ (h.setup ++ h.body)

theorem Spectral.History.count (h : Spectral.History) : h.events.length = h.length := by
  simp only [Spectral.History.events,Spectral.History.length,List.length_append,Duplicate.History.count]

def PointLoop.History.events (h : PointLoop.History) : Transform.Log :=
  h.prior.events ++ (h.setup ++ PointLoop.logs h.body)

theorem PointLoop.History.count (h : PointLoop.History) : h.events.length = h.length := by
  simp only [PointLoop.History.events,PointLoop.History.length,List.length_append,Spectral.History.count,PointLoop.logs_length]

def Numerator.History.events (h : Numerator.History) : Transform.Log :=
  h.prior.events ++ (h.setup ++ h.body)

theorem Numerator.History.count (h : Numerator.History) : h.events.length = h.length := by
  simp only [Numerator.History.events,Numerator.History.length,List.length_append,PointLoop.History.count]

def FirstCoset.History.events (h : FirstCoset.History) : Transform.Log :=
  h.prior.events ++ (h.xs ++ h.log)

theorem FirstCoset.History.count (h : FirstCoset.History) : h.events.length = h.length := by
  simp only [FirstCoset.History.events,FirstCoset.History.length,List.length_append,Numerator.History.count]

def SecondCopy.History.events (h : SecondCopy.History) : Transform.Log :=
  h.prior.events ++ (h.xs ++ h.log)

theorem SecondCopy.History.count (h : SecondCopy.History) : h.events.length = h.length := by
  simp only [SecondCopy.History.events,SecondCopy.History.length,List.length_append,FirstCoset.History.count]

def CosetPhase.History.events (h : CosetPhase.History) : Transform.Log :=
  h.prior.events ++ (h.xs ++ h.log)

theorem CosetPhase.History.count (h : CosetPhase.History) : h.events.length = h.length := by
  simp only [CosetPhase.History.events,CosetPhase.History.length,List.length_append,SecondCopy.History.count]

def Inverting.History.events (h : Inverting.History) : Transform.Log :=
  h.prior.events ++ (h.xs ++ h.log)

theorem Inverting.History.count (h : Inverting.History) : h.events.length = h.length := by
  simp only [Inverting.History.events,Inverting.History.length,List.length_append,CosetPhase.History.count]

def Division.History.events (h : Division.History) : Transform.Log :=
  h.prior.events ++ (h.setup ++ PointLoop.logs h.body)

theorem Division.History.count (h : Division.History) : h.events.length = h.length := by
  simp only [Division.History.events,Division.History.length,List.length_append,Inverting.History.count,PointLoop.logs_length]

def Reconstruction.History.events (h : Reconstruction.History) : Transform.Log :=
  h.prior.events ++ (h.xs ++ h.log)

theorem Reconstruction.History.count (h : Reconstruction.History) : h.events.length = h.length := by
  simp only [Reconstruction.History.events,Reconstruction.History.length,List.length_append,Division.History.count]

def Success.History.events (h : Success.History) : Transform.Log :=
  h.prior.events ++ (h.setup ++ h.computation ++ h.exit)

theorem Success.History.count (h : Success.History) : h.events.length = h.length := by
  simp only [Success.History.events,Success.History.length,List.length_append,Reconstruction.History.count]

#print axioms Rows.flatten_length
#print axioms Rows.History.count
#print axioms Scatter.Trace.count
#print axioms Scatter.Record.count
#print axioms Factors.Record.count
#print axioms Stride.Record.count
#print axioms PointLoop.Trace.count
#print axioms PointLoop.logs_length
#print axioms Duplicate.History.count
#print axioms Spectral.History.count
#print axioms PointLoop.History.count
#print axioms Numerator.History.count
#print axioms FirstCoset.History.count
#print axioms SecondCopy.History.count
#print axioms CosetPhase.History.count
#print axioms Inverting.History.count
#print axioms Division.History.count
#print axioms Reconstruction.History.count
#print axioms Success.History.count
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
