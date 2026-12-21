import Proofs.BlsG1Add.RISCVStandardPlatform
import Proofs.KzgVerifyCellKzgProofBatch.RISCVTwistWalk
import Proofs.KzgVerifyCellKzgProofBatch.RISCVNegWalk

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Entrance.Packing
open Crypto.Kzg.G1Fft.RISCV64.Session
open Crypto.BlsG2Uncompress.RISCV64 (PolyImage neg_path_walk)
variable {addr : Address} {xs ys' : Events}
variable {q : Address} {last : Bool}

inductive PointWork (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | part {i m x e n y s t} (pos : Child) (entry : s.pc = target ctx.place pos)
      (path : Walk s e t) (run : StagesRun env i m x (nativeEvents e) n y) :
      PointWork ctx env i m x (nativeEvents e) n y

theorem addPoint (accept : Contains child (PointWork ctx)) (g : Rights ctx s)
    (r : Addition ctx.place last l v q s ops t) :
    Flow ctx child s (nativeEvents (enterLog ctx.place (addition last) s ++ ops)) t := by
  cases r with
  | normal site r =>
    have front := Flow.wrapper (child := child) g site.here.path
    rw [← site.cpu] at front
    have code := site.child.placed
    have walk := Crypto.Kzg.VerifyImpl.RISCV64.Stages.addP_walk r.path
      (fun j => ⟨code.image j,code.exec j⟩)
    have inner : Flow ctx child site.child.cpu (nativeEvents _) t :=
      .walk front.next ⟨r.path.platform code _ (.inl rfl),r.path.platform code _ (.inr rfl)⟩ walk
        (fun env {_ _ _ _ _} way => accept env (.part (addition last) site.child.pc walk way))
    simpa only [nativeEvents,List.map_append] using front.append inner

theorem negatePoint (accept : Contains child (PointWork ctx)) (g : Rights ctx s)
    (d : Negate ctx.place l v q s) (r : Neg.Serial d.child ops t) :
    Flow ctx child s (nativeEvents (enterLog ctx.place .flip s ++ ops)) t := by
  have front := Flow.wrapper (child := child) g d.here.path
  rw [← d.cpu] at front
  obtain ⟨fixed,walk⟩ := negWalk r
  simpa only [nativeEvents,List.map_append] using front.append
    (.walk front.next fixed walk (fun env {_ _ _ _ _} way => accept env (.part .flip d.child.pc walk way)))

theorem twistPoint (accept : Contains child (PointWork ctx)) (g : Rights ctx s)
    (d : Twist ctx.place l v q s) (r : Twisted d ops t) :
    Flow ctx child s (nativeEvents (enterLog ctx.place .twist s ++ ops)) t := by
  have front := Flow.wrapper (child := child) g d.here.path
  rw [← d.cpu] at front
  have walk := flipWalk d.child r.path
  have fixed : Plain d.child.cpu t := ⟨r.frame.result.fixed 3 (by decide),r.frame.result.fixed 4 (by decide)⟩
  simpa only [nativeEvents,List.map_append] using front.append
    (.walk front.next fixed walk (fun env {_ _ _ _ _} way => accept env (.part .twist d.child.pc walk way)))

#print axioms addPoint
#print axioms negatePoint
#print axioms twistPoint
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
