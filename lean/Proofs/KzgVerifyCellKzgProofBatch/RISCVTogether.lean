import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointCouple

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

open Crypto.BlsClearCofactor.RISCV64 (Included)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (Event scopeAt)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (row)
open Crypto.RISCV64 (MemorySchedule)
variable {env : Ambient ctx.parent} {tick : Nat} {m n q : Machine} {x y z : CPU}
    {r : PointRow} {es : List Event}
open Validate (target launch after)
open Entrance.Rows (tested)
open Entrance (stack)
variable {other : Ambient ctx.parent} {o : Machine} {a b : CPU}
open Entrance.Blocks (Path)
open Commitments (keyRow)
open EthLib.Cryptography.Kzg (KZGCommitment)
variable {first second : CPU}


theorem Together.finish (run : Together ctx child env other tick m s x n t y e u w)
    (left : Path ctx.place u ops a) (right : Path ctx.place w ops b) :
    Together ctx child env other tick m s x n t y (e ++ nativeEvents ops) a b := by
  obtain ⟨_,_,_,_,l,r⟩ := run
  obtain ⟨_,_,one⟩ := l.follow (.wrapper l.rights left)
  obtain ⟨_,_,two⟩ := r.follow (.wrapper r.rights right)
  exact ⟨_,_,_,_,one,two⟩

theorem Together.append {i j : Machine}
    (l : Visit ctx child env tick m s x e i u a) (r : Visit ctx child other tick n t y e j w b)
    (tail : Together ctx child env other (tick + e.length) i u a j w b f first second) :
    Together ctx child env other tick m s x n t y (e ++ f) first second := by
  obtain ⟨_,_,_,_,one,two⟩ := tail
  exact ⟨_,_,_,_,l.append one,r.append two⟩

theorem Together.start (env other : Ambient ctx.parent) (tick : Nat)
    (l : Rights ctx s) (r : Rights ctx t) (lx : Live ctx.parent m s x) (ly : Live ctx.parent n t y) :
    Together ctx child env other tick m s x n t y [] s t := by
  obtain ⟨_,_,one⟩ := (Flow.nil (child := child) l).visit env tick lx
  obtain ⟨_,_,two⟩ := (Flow.nil (child := child) r).visit other tick ly
  exact ⟨_,_,_,_,one,two⟩

def keyLog (r : Commitments.Round) : Log :=
  nativeEvents r.test ++ nativeEvents r.args ++ r.body.map row ++ nativeEvents r.tail

def proofLog (r : Proofs.Trace) : Log :=
  nativeEvents r.test ++ nativeEvents r.args ++ r.body.map row ++ nativeEvents r.tail

#print axioms Together.finish
#print axioms Together.append
#print axioms Together.start
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
