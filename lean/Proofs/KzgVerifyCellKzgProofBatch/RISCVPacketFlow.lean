import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointWork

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

theorem packet (accept : Contains child (PointWork ctx)) (g : Rights ctx s)
    (r : Run ctx.place l v q s ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  cases r with
  | mk begin build =>
    cases build with
    | mk series =>
      have front := Flow.wrapper (child := child) g begin.run
      have one := negatePoint accept front.next series.neg series.flipped
      have two := addPoint accept one.next series.difference
      have three := addPoint accept two.next series.sum
      have four := twistPoint accept three.next series.last series.written
      simpa only [frontLog,seriesLog,nativeEvents,List.map_append,List.append_assoc] using
        (((front.append one).append two).append three).append four

#print axioms packet
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
