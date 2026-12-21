import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomFlow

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

variable {child : Extension ctx} {v : Input} {w : Buffers} {a : Batch}

theorem randomRound {time : Nat} {tr : RandomStage.Trace}
    (encode : Contains child (Encoding ctx)) (accept : Contains child (Randomizing ctx))
    (g : Rights ctx s) (h : RandomStage.Run ctx w v a time s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @done head rows i args sha j setup body u site reduce written hashed finished =>
    have start := Flow.wrapper (child := child) g written.header
    have records := transcript encode start.next written.records.run
    have headArgs := Flow.wrapper (child := child) records.next hashed.path
    have digest := randomHash accept headArgs.next site.rights hashed.hash
    have tailArgs := Flow.wrapper (child := child) digest.next finished.path
    have field := randomReduce accept tailArgs.next reduce.authority finished.run
    exact ((((start.append records).append headArgs).append digest).append tailArgs).append field

#print axioms randomRound
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
