import Proofs.KzgVerifyBlobKzgProofBatch.X86PointFlow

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
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
variable {child : Extension ctx} {r : Region} {n i : Nat} {v : Input}

theorem copyBlock {c : Transport.Piece} (accept : Contains child (PointWork ctx))
    (g : Rights ctx s) (h : Transport.Site ctx c s) :
    Flow ctx child s h.trace h.out := by
  have front : Flow ctx child s (Transport.front c s) h.mid := by
    rw [h.cpu]
    exact .wrapper g h.first.run
  have body := Flow.linked (child := child) front.next h.copy.run.1 front.next.perm
    (fun _ j hj => g.perm.exec _ (g.text.code j hj).2) (fun env {_ _ _} way => accept env (.copy way))
  exact front.append body

theorem copyGenerator (accept : Contains child (PointWork ctx)) (g : Rights ctx s) (h : Transport.GenSetup ctx r s) :
    Flow ctx child s h.trace h.one.out := by
  have xy : Flow ctx child s h.xy.trace h.middle := by
    rw [h.moved]
    exact copyBlock accept g h.xy
  exact xy.append (copyBlock accept xy.next h.one)

theorem differenceBody {tr : DifferenceStage.BodyTrace}
    (prep : Contains child (Preparing ctx)) (point : Contains child (PointWork ctx))
    (code : PointCode ctx) (g : Rights ctx s) (h : DifferenceStage.Body ctx v r i s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk first setup moved mul add =>
    cases moved
    have beginFlow := prepareDifference prep g first
    have copied := copyGenerator point beginFlow.next setup
    have product := mulPoint point code copied.next mul
    have sum := addPoint point code product.next add
    exact ((beginFlow.append copied).append product).append sum

theorem differenceJump (g : Rights ctx s) (h : DifferenceStage.Exit ctx r n i s) :
    Flow ctx child s (DifferenceStage.jumpLog s) (DifferenceStage.next s) :=
  .wrapper g h.jump.run

theorem differences {tr : DifferenceStage.Trace}
    (prep : Contains child (Preparing ctx)) (point : Contains child (PointWork ctx))
    (code : PointCode ctx) (g : Rights ctx s) (h : DifferenceStage.Run ctx v r i s tr t) :
    Flow ctx child s tr.observations t := by
  induction h with
  | stop _ guard => exact .wrapper g guard.run
  | more turn _ ih =>
    have front := Flow.wrapper (child := child) g turn.guard.run
    have body := differenceBody prep point code front.next turn.run
    have back := differenceJump (child := child) body.next turn.exit
    exact ((front.append body).append back).append (ih back.next)

theorem accumulate {tr : Accumulation.Trace} {a : Batch} {rom : Rom}
    (mul : Contains child (Multiplying ctx)) (combine : Contains child (Combining ctx))
    (prep : Contains child (Preparing ctx)) (point : Contains child (PointWork ctx))
    (code : PointCode ctx) (ready : Crypto.Kzg.BatchImages.Workspace.Ready r v.capacity v.blobs.size)
    (g : Rights ctx s) (h : Accumulation.Run ctx rom v r a s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | mk weights points finalSum =>
    have first := weighting mul combine ready g weights
    have middle := differences prep point code first.next points
    exact (first.append middle).append (combination combine middle.next finalSum)

#print axioms copyBlock
#print axioms copyGenerator
#print axioms differenceBody
#print axioms differenceJump
#print axioms differences
#print axioms accumulate
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
