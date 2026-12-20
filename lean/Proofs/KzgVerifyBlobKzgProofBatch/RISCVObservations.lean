import Proofs.KzgVerifyBlobKzgProofBatch.RISCVJourneyLimit

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64

/- Enumerate observations in execution order, including the final failed guard
   and any shortened row ending in a validation error. -/

open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)

def Calculate.RowTrace.observations (l : Calculate.RowTrace) : Log :=
  nativeEvents l.first ++ l.commitment.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row ++ nativeEvents l.gate ++
    nativeEvents l.parseArgs ++ nativeEvents l.parse ++ nativeEvents l.parsed ++
    nativeEvents l.challengeArgs ++ nativeEvents l.challenge ++ nativeEvents l.evalArgs ++
    nativeEvents l.evaluation ++ nativeEvents l.last ++ l.proof.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row

theorem Calculate.RowTrace.observationCount (l : Calculate.RowTrace) :
    l.observations.length = Validation.rowSteps l := by
  simp only [Calculate.RowTrace.observations,
      nativeEvents, List.length_map,
      Validation.rowSteps, List.length_append,
      Nat.add_assoc]

#print axioms Calculate.RowTrace.observationCount

def Validation.Trace.observations : Validation.Trace → Log
  | .stop guard => nativeEvents guard
  | .fail guard row exit => nativeEvents guard ++ row.observations ++ nativeEvents exit
  | .more guard row gate jump rest => nativeEvents guard ++ row.observations ++ nativeEvents gate ++ nativeEvents jump ++ rest.observations

theorem Validation.Trace.observationCount (l : Validation.Trace) :
    l.observations.length = Validation.Trace.steps l := by
  induction l <;>
    simp_all only [Validation.Trace.observations,
      nativeEvents, List.length_map,
      Validation.Trace.steps,
      List.length_append,
      Calculate.RowTrace.observationCount,
      Nat.add_assoc]

#print axioms Validation.Trace.observationCount

def Records.RowLog.observations (l : Records.RowLog) : Records.Events :=
  l.key ++ l.pointArgs ++ l.point ++ l.valueArgs ++ l.value ++ l.proof

theorem Records.RowLog.observationCount (l : Records.RowLog) :
    l.observations.length = Records.RowLog.duration l := by
  simp only [Records.RowLog.observations,
      Records.RowLog.duration,
      List.length_append,
      Nat.add_assoc]

#print axioms Records.RowLog.observationCount

def Records.Trace.observations : Records.Trace → Records.Events
  | .stop guard => guard
  | .more guard row exit rest => guard ++ row.observations ++ exit ++ rest.observations

theorem Records.Trace.observationCount (l : Records.Trace) :
    l.observations.length = Records.Trace.steps l := by
  induction l <;>
    simp_all only [Records.Trace.observations,
      Records.Trace.steps,
      List.length_append,
      Records.RowLog.observationCount,
      Nat.add_assoc]

#print axioms Records.Trace.observationCount

def RandomStage.Trace.observations (l : RandomStage.Trace) : Records.Events :=
  l.header ++ l.records.observations ++ l.hashArgs ++ l.sha ++ l.reduceArgs ++ l.field

theorem RandomStage.Trace.observationCount (l : RandomStage.Trace) :
    l.observations.length = RandomStage.Trace.steps l := by
  simp only [RandomStage.Trace.observations,
      RandomStage.Trace.steps,
      List.length_append,
      Records.Trace.observationCount,
      Nat.add_assoc]

#print axioms RandomStage.Trace.observationCount

def Initial.Trace.observations : Initial.Trace → Log
  | .rejected l => l.observations
  | .accepted l k => l.observations ++ nativeEvents k.observations

theorem Initial.Trace.observationCount (l : Initial.Trace) :
    l.observations.length = Initial.Trace.steps l := by
  cases l <;>
    simp only [Initial.Trace.observations,
      nativeEvents, List.length_map,
      Initial.Trace.steps,
      List.length_append,
      Validation.Trace.observationCount,
      RandomStage.Trace.observationCount]

#print axioms Initial.Trace.observationCount

def WeightStage.Trace.observations : WeightStage.Trace → Records.Events
  | .stop guard => guard
  | .more guard head body jump tail => guard ++ head ++ body ++ jump ++ tail.observations

theorem WeightStage.Trace.observationCount (l : WeightStage.Trace) :
    l.observations.length = WeightStage.Trace.steps l := by
  induction l <;>
    simp_all only [WeightStage.Trace.observations,
      WeightStage.Trace.steps,
      List.length_append,
      Nat.add_assoc]

#print axioms WeightStage.Trace.observationCount

def Seed.Trace.observations : Seed.Trace → Records.Events
  | .empty t => t
  | .filled t l body => t ++ l ++ body.observations

theorem Seed.Trace.observationCount (l : Seed.Trace) :
    l.observations.length = Seed.Trace.steps l := by
  cases l <;>
    simp only [Seed.Trace.observations,
      Seed.Trace.steps,
      List.length_append,
      WeightStage.Trace.observationCount,
      Nat.add_assoc]

#print axioms Seed.Trace.observationCount

def LinearStage.Trace.observations (l : LinearStage.Trace) : Records.Events :=
  l.args ++ l.body

theorem LinearStage.Trace.observationCount (l : LinearStage.Trace) :
    l.observations.length = LinearStage.Trace.steps l := by
  simp only [LinearStage.Trace.observations,
      LinearStage.Trace.steps,
      List.length_append]

#print axioms LinearStage.Trace.observationCount

def LinearStage.Segment.observations (l : LinearStage.Segment) : Records.Events :=
  l.call.observations ++ l.tail

theorem LinearStage.Segment.observationCount (l : LinearStage.Segment) :
    l.observations.length = LinearStage.Segment.steps l := by
  simp only [LinearStage.Segment.observations,
      LinearStage.Segment.steps,
      List.length_append,
      LinearStage.Trace.observationCount]

#print axioms LinearStage.Segment.observationCount

def Weighting.Trace.observations (l : Weighting.Trace) : Records.Events :=
  l.powers.observations ++ l.first.observations ++ l.products.observations ++ l.second.observations

theorem Weighting.Trace.observationCount (l : Weighting.Trace) :
    l.observations.length = Weighting.Trace.steps l := by
  simp only [Weighting.Trace.observations,
      Weighting.Trace.steps,
      List.length_append,
      Seed.Trace.observationCount,
      LinearStage.Segment.observationCount,
      WeightStage.Trace.observationCount,
      Nat.add_assoc]

#print axioms Weighting.Trace.observationCount

def Delta.PrepTrace.observations (l : Delta.PrepTrace) : Records.Events :=
  l.negArgs ++ l.negBody ++ l.canonArgs ++ l.canonBody

theorem Delta.PrepTrace.observationCount (l : Delta.PrepTrace) :
    l.observations.length = Delta.PrepTrace.steps l := by
  simp only [Delta.PrepTrace.observations,
      Delta.PrepTrace.steps,
      List.length_append,
      Nat.add_assoc]

#print axioms Delta.PrepTrace.observationCount

def PointFront.Trace.observations (l : PointFront.Trace) : Records.Events :=
  l.args ++ l.body

theorem PointFront.Trace.observationCount (l : PointFront.Trace) :
    l.observations.length = PointFront.Trace.steps l := by
  simp only [PointFront.Trace.observations,
      PointFront.Trace.steps,
      List.length_append]

#print axioms PointFront.Trace.observationCount

def DifferenceStage.BodyTrace.observations (l : DifferenceStage.BodyTrace) : Records.Events :=
  l.prep.observations ++ l.copy ++ l.mul.observations ++ l.add.observations

theorem DifferenceStage.BodyTrace.observationCount (l : DifferenceStage.BodyTrace) :
    l.observations.length = DifferenceStage.BodyTrace.steps l := by
  simp only [DifferenceStage.BodyTrace.observations,
      DifferenceStage.BodyTrace.steps,
      List.length_append,
      Delta.PrepTrace.observationCount,
      PointFront.Trace.observationCount,
      Nat.add_assoc]

#print axioms DifferenceStage.BodyTrace.observationCount

def DifferenceStage.Trace.observations : DifferenceStage.Trace → Records.Events
  | .stop guard => guard
  | .more guard body jump tail => guard ++ body.observations ++ jump ++ tail.observations

theorem DifferenceStage.Trace.observationCount (l : DifferenceStage.Trace) :
    l.observations.length = DifferenceStage.Trace.steps l := by
  induction l <;>
    simp_all only [DifferenceStage.Trace.observations,
      DifferenceStage.Trace.steps,
      List.length_append,
      DifferenceStage.BodyTrace.observationCount,
      Nat.add_assoc]

#print axioms DifferenceStage.Trace.observationCount

def Accumulation.Trace.observations (l : Accumulation.Trace) : Records.Events :=
  l.weights.observations ++ l.points.observations ++ l.sum.observations

theorem Accumulation.Trace.observationCount (l : Accumulation.Trace) :
    l.observations.length = Accumulation.Trace.steps l := by
  simp only [Accumulation.Trace.observations,
      Accumulation.Trace.steps,
      List.length_append,
      Weighting.Trace.observationCount,
      DifferenceStage.Trace.observationCount,
      LinearStage.Trace.observationCount,
      Nat.add_assoc]

#print axioms Accumulation.Trace.observationCount

def Flip.Trace.observations (l : Flip.Trace) : Records.Events :=
  l.front ++ l.body

theorem Flip.Trace.observationCount (l : Flip.Trace) :
    l.observations.length = Flip.Trace.steps l := by
  simp only [Flip.Trace.observations,
      Flip.Trace.steps,
      List.length_append]

#print axioms Flip.Trace.observationCount

def PacketPoints.Trace.observations (l : PacketPoints.Trace) : Records.Events :=
  l.flip.observations ++ l.add.observations

theorem PacketPoints.Trace.observationCount (l : PacketPoints.Trace) :
    l.observations.length = PacketPoints.Trace.steps l := by
  simp only [PacketPoints.Trace.observations,
      PacketPoints.Trace.steps,
      List.length_append,
      Flip.Trace.observationCount,
      PointFront.Trace.observationCount]

#print axioms PacketPoints.Trace.observationCount

def PacketBuild.Trace.observations (l : PacketBuild.Trace) : Records.Events :=
  l.copy ++ l.points.observations ++ l.twist

theorem PacketBuild.Trace.observationCount (l : PacketBuild.Trace) :
    l.observations.length = PacketBuild.Trace.steps l := by
  simp only [PacketBuild.Trace.observations,
      PacketBuild.Trace.steps,
      List.length_append,
      PacketPoints.Trace.observationCount,
      Nat.add_assoc]

#print axioms PacketBuild.Trace.observationCount

def Pairing.Trace.observations (l : Pairing.Trace) : Log :=
  nativeEvents l.args ++ l.body

theorem Pairing.Trace.observationCount (l : Pairing.Trace) :
    l.observations.length = Pairing.Trace.steps l := by
  simp only [Pairing.Trace.observations,
      Pairing.Trace.steps, List.length_append, nativeEvents, List.length_map]

#print axioms Pairing.Trace.observationCount

def Decision.Trace.observations (l : Decision.Trace) : Log :=
  nativeEvents l.sums.observations ++ nativeEvents l.build.observations ++ l.check.observations

theorem Decision.Trace.observationCount (l : Decision.Trace) :
    l.observations.length = Decision.Trace.steps l := by
  simp only [Decision.Trace.observations,
      Decision.Trace.steps, nativeEvents, List.length_map,
      List.length_append,
      Accumulation.Trace.observationCount,
      PacketBuild.Trace.observationCount,
      Pairing.Trace.observationCount,
      Nat.add_assoc]

#print axioms Decision.Trace.observationCount

def Pipeline.Trace.observations : Pipeline.Trace → Log
  | .rejected tr => tr.observations
  | .checked tr d => tr.observations ++ d.observations

theorem Pipeline.Trace.observationCount (l : Pipeline.Trace) :
    l.observations.length = Pipeline.Trace.steps l := by
  cases l <;>
    simp only [Pipeline.Trace.observations,
      Pipeline.Trace.steps,
      List.length_append,
      Initial.Trace.observationCount,
      Decision.Trace.observationCount]

#print axioms Pipeline.Trace.observationCount

def Interior.Trace.observations : Interior.Trace → Log
  | .rejected tr => tr.observations
  | .checked tr e => tr.observations ++ nativeEvents e

theorem Interior.Trace.observationCount (l : Interior.Trace) :
    l.observations.length = Interior.Trace.steps l := by
  cases l <;>
    simp only [Interior.Trace.observations,
      nativeEvents, List.length_map,
      Interior.Trace.steps,
      List.length_append,
      Pipeline.Trace.observationCount]

#print axioms Interior.Trace.observationCount

def Journey.Trace.observations : Journey.Trace → Log
  | .early e => nativeEvents e
  | .full e l => nativeEvents e ++ l.observations

theorem Journey.Trace.observationCount (l : Journey.Trace) :
    l.observations.length = Journey.Trace.steps l := by
  cases l <;>
    simp only [Journey.Trace.observations,
      nativeEvents, List.length_map,
      Journey.Trace.steps,
      List.length_append,
      Interior.Trace.observationCount]

#print axioms Journey.Trace.observationCount

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
