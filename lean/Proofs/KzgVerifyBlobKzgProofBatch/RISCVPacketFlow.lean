import Proofs.KzgVerifyBlobKzgProofBatch.RISCVFlipFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Crypto.Baseline (Region)
variable {child : Extension ctx} {r : Region} {v : Input} {cfg out : Address}

theorem packetCopy (g : Rights ctx s)
    (h : PacketCount.Setup ctx r s) : Flow ctx child s (nativeEvents h.trace) h.copy.out := by
  have start : Flow ctx child s (nativeEvents (PacketCount.log s)) h.mid := by
    rw [h.actual]
    exact .wrapper g h.first.run
  simpa only [PacketCount.Setup.trace,nativeEvents,List.map_append] using
    start.append (copyBlock start.next h.copy)

theorem packetTwist (g : Rights ctx s)
    (h : PacketTwist.Setup ctx r s) : Flow ctx child s (nativeEvents h.trace) h.out := by
  have xy : Flow ctx child s (nativeEvents h.xy.trace) h.middle := by
    rw [h.moved]
    exact copyBlock g h.xy
  have one : Flow ctx child h.middle (nativeEvents h.one.trace) h.last := by
    rw [h.copied]
    exact copyBlock xy.next h.one
  have pad := Flow.wrapper (child := child) one.next h.zero.run
  simpa only [PacketTwist.Setup.trace,nativeEvents,List.map_append] using
    (xy.append one).append pad

theorem packetPoints {tr : PacketPoints.Trace}
    (flip : Contains child (Flipping ctx)) (point : Contains child (PointWork ctx))
    (g : Rights ctx s) (h : PacketPoints.Run ctx v r cfg out s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | mk first add =>
    have neg := flipEntry flip g first
    simpa only [PacketPoints.Trace.observations,nativeEvents,List.map_append] using
      neg.append (addPoint point neg.next add)

theorem packet {tr : PacketBuild.Trace}
    (flip : Contains child (Flipping ctx)) (point : Contains child (PointWork ctx))
    (g : Rights ctx s) (h : PacketBuild.Run ctx v r cfg out s tr t) :
    Flow ctx child s (nativeEvents tr.observations) t := by
  cases h with
  | mk copy moved points twist finish =>
    cases moved
    cases finish
    have first := packetCopy (child := child) g copy
    have mid := packetPoints flip point first.next points
    simpa only [PacketBuild.Trace.observations,nativeEvents,List.map_append] using
      (first.append mid).append (packetTwist mid.next twist)

#print axioms packetCopy
#print axioms packetTwist
#print axioms packetPoints
#print axioms packet
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
