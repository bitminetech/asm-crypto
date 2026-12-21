import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerDrive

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

open Crypto.Kzg.FrMul.RISCV64 (Invocation)
open Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
open EthLib.Cryptography.Bls (Fr)
variable {x : Fr} {i : Nat}

inductive Multiplying (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | mul {i m x e n y} (c : Invocation (Entrance.Powers.target ctx.place))
      (serial : Multiply.Run c e) (run : StagesRun env i m x (nativeEvents e) n y) :
      Multiplying ctx env i m x (nativeEvents e) n y

theorem multiply {c : Invocation (Entrance.Powers.target ctx.place)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (run : Multiply.Run c ops) :
    Flow ctx child c.cpu (nativeEvents ops) (Multiply.out c.cpu) := by
  have image : TextImage Crypto.Kzg.FrMul.riscvInstructions (Entrance.Powers.target ctx.place) c.cpu :=
    ⟨c.code,c.executable⟩
  have path := Walk.poly image (Crypto.Kzg.Challenge.RISCV64.Code.verified .linuxProbe .multiply) run.path
  have h := Crypto.Kzg.FrMul.RISCV64.result_from_agreement c run.path
    (Crypto.RISCV64.BorrowAgreement.refl _ _)
  exact .walk g ⟨h.saved 3 (by decide),h.saved 4 (by decide)⟩ path (fun env {_ _ _ _ _} way => accept env (.mul c run way))

theorem powerPrefix (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (h : Entrance.Powers.Reach ctx.place l v u p x s i t ops) : Flow ctx child s (nativeEvents ops) t := by
  induction h with
  | start => exact .nil g
  | step _ turn ih =>
    have enter := ih.append (.wrapper ih.next turn.head)
    have run := enter.append (multiply (c := turn.site.child) accept enter.next turn.mul)
    simpa only [nativeEvents,List.map_append] using run.append (.wrapper run.next turn.tail)

theorem powers (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (h : Entrance.Powers.Execution ctx.place l v u p x s ops t) : Flow ctx child s (nativeEvents ops) t := by
  cases h with
  | empty _ _ run _ => exact .wrapper g run
  | full _ _ _ run _ loop =>
    have start := Flow.wrapper (child := child) g run
    cases loop with
    | finish reach _ last _ =>
      have middle := powerPrefix accept start.next reach
      simpa only [nativeEvents,List.map_append] using start.append (middle.append (.wrapper middle.next last))


#print axioms multiply
#print axioms powerPrefix
#print axioms powers
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
