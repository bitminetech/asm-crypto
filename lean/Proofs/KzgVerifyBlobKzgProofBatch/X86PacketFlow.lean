import Proofs.KzgVerifyBlobKzgProofBatch.X86FlipFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)



variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

open Crypto.Baseline (Region)
variable {child : Extension ctx} {r : Region} {v : Input} {cfg out : Address}

theorem packetCopy (point : Contains child (PointWork ctx)) (g : Rights ctx s)
    (h : PacketCount.Setup ctx r s) : Flow ctx child s h.trace h.copy.out := by
  have start : Flow ctx child s (PacketCount.log s) h.mid := by
    rw [h.actual]
    exact .wrapper g h.first.run
  exact start.append (copyBlock point start.next h.copy)

theorem packetTwist (point : Contains child (PointWork ctx)) (g : Rights ctx s)
    (h : PacketTwist.Setup ctx r s) : Flow ctx child s h.trace h.out := by
  have xy : Flow ctx child s h.xy.trace h.middle := by
    rw [h.moved]
    exact copyBlock point g h.xy
  have one : Flow ctx child h.middle h.one.trace h.last := by
    rw [h.copied]
    exact copyBlock point xy.next h.one
  have pad := Flow.wrapper (child := child) one.next h.zero.run
  exact (xy.append one).append pad

theorem packetPoints {tr : PacketPoints.Trace}
    (flip : Contains child (Flipping ctx)) (point : Contains child (PointWork ctx))
    (code : PointCode ctx) (g : Rights ctx s) (h : PacketPoints.Run ctx v r cfg out s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk first add =>
    have neg := flipEntry flip g first
    exact neg.append (addPoint point code neg.next add)

theorem packet {tr : PacketBuild.Trace}
    (flip : Contains child (Flipping ctx)) (point : Contains child (PointWork ctx))
    (code : PointCode ctx) (g : Rights ctx s) (h : PacketBuild.Run ctx v r cfg out s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk copy moved points twist finish =>
    cases moved
    cases finish
    have first := packetCopy (child := child) point g copy
    have mid := packetPoints flip point code first.next points
    exact (first.append mid).append (packetTwist point mid.next twist)

#print axioms packetCopy
#print axioms packetTwist
#print axioms packetPoints
#print axioms packet
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
