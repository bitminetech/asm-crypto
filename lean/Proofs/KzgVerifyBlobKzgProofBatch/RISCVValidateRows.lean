import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRowFlow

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

open EthLib.Cryptography.Kzg (Bytes48)
open Crypto.KzgValidateG1.RISCV64 (Event)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (row)

variable {child : Extension ctx} {env other : Ambient ctx.parent} {tick : Nat}
    {m n : Machine} {x y : CPU} {r : PointRow} {k : Addr} {b : Bytes48}

def PlacementAt (ctx : Context) (r : PointRow) (k : Addr) : Prop :=
  ∀ {s x m}, Validate.Start r ctx.profile ctx.base s → s.reg 2 = k →
    Live ctx.parent m (entry ctx r s) x → Site ctx x

structure Decoded (ctx : Context) (child : Extension ctx) (env : Ambient ctx.parent)
    (tick : Nat) (m : Machine) (s x : CPU) (r : PointRow) (b : Bytes48)
    (args : Events) (es : List Event) (n : Machine) (t y : CPU) : Prop where
  stage : Validate.Stage r ctx.profile ctx.base s args es t
  visit : Visit ctx child env tick m s x (nativeEvents args ++ es.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row) n t y
  value : t.reg 10 = Crypto.KzgValidateG1.status b

theorem decode (accept : Contains child (Decoder ctx)) (placement : PlacementAt ctx r k)
    (l : Validate.Decoder r ctx.profile ctx.base k b s)
    (p : Validate.Decoder r ctx.profile ctx.base k b t)
    (g : Rights ctx s) (j : Rights ctx t)
    (env other : Ambient ctx.parent) (tick : Nat)
    (first : Live ctx.parent m s x) (second : Live ctx.parent n t y) :
    ∃ args es d u z f q o,
      Decoded ctx child env tick m s x r b args es d u z ∧
      Decoded ctx child other tick n t y r b args es f q o := by
  obtain ⟨_,_,one⟩ := land (child := child) g l.start env tick first
  obtain ⟨_,_,two⟩ := land (child := child) j p.start other tick second
  obtain ⟨es,d,u,z,f,q,o,_,left,right⟩ := one.pair two accept l.start p.start l.valid
    (placement l.start l.stack one.moved) (placement p.start p.stack two.moved)
    (l.stack.trans p.stack.symm) (l.data.trans p.data.symm)
  refine ⟨_,es,d,u,z,f,q,o,⟨left.run,left.visit,?_⟩,?_⟩
  · exact left.run.post.2.1.1.trans (congrArg Crypto.KzgValidateG1.status l.data)
  · rw [l.start.trace p.start]
    exact ⟨right.run,right.visit,right.run.post.2.1.1.trans (congrArg Crypto.KzgValidateG1.status p.data)⟩

#print axioms decode
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
