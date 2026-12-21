import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidateRows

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

open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Crypto.KzgValidateG1.RISCV64 (Event)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (row)
open Calculate (prepareLog launch)
open Reject (next passLog)
variable {child : Extension ctx} {env : Ambient ctx.parent} {tick : Nat}
    {m n : Machine} {x y : CPU} {l : Layout} {k : Addr} {b : Blob} {c : Bytes48}

theorem Visit.follow (h : Visit ctx child env tick m s x e n t y) (run : Flow ctx child t f u) :
    ∃ d z, Visit ctx child env tick m s x (e ++ f) d u z := by
  obtain ⟨d,z,path⟩ := run.visit env (tick + e.length) h.live
  exact ⟨d,z,h.append path⟩

theorem parseVisit {args body : Events} {r : BlobRow}
    (accept : Contains child (Decoder ctx))
    (h : Visit ctx child env tick m s x e n t y)
    (gate : Reject.Gate .commitment ctx.profile ctx.base t) (ok : t.reg 10 = 0)
    (run : Parse.Stage r ctx.profile ctx.base (next .commitment ctx.base t) args body u) :
    ∃ d z, Visit ctx child env tick m s x
      (e ++ nativeEvents (passLog .commitment ctx.base t) ++ nativeEvents args ++ nativeEvents body) d u z := by
  have front := Flow.wrapper (child := child) h.rights (gate.run ok).1
  rw [List.append_assoc _ (nativeEvents args),List.append_assoc]
  exact h.follow (front.append (parse accept front.next run))

theorem digestVisit {img : Crypto.Kzg.Challenge.RISCV64.Image}
    (compute : Contains child (Computing ctx))
    (h : Visit ctx child env tick m s x e n t y)
    (gate : Reject.Gate .parse ctx.profile ctx.base t) (ok : t.reg 10 = 0)
    (start : Calculate.HashStart img l ctx.profile ctx.base k b c (next .parse ctx.base t))
    (run : Hash.Run start.invoke u ops)
    (eval : Calculate.Start true l ctx.profile ctx.base u) :
    ∃ d z, Visit ctx child env tick m s x
      (e ++ nativeEvents (passLog .parse ctx.base t) ++
        nativeEvents (prepareLog false ctx.profile ctx.base (next .parse ctx.base t)) ++
        nativeEvents ops ++ nativeEvents (prepareLog true ctx.profile ctx.base u))
      d (launch true ctx.profile ctx.base u) z := by
  have front := Flow.wrapper (child := child) h.rights (gate.run ok).1
  have setup := prepare (child := child) front.next start.start
  have digest := hash compute setup.next run
  have args := prepare (child := child) digest.next eval
  simpa only [List.append_assoc] using h.follow (((front.append setup).append digest).append args)

#print axioms Visit.follow
#print axioms parseVisit
#print axioms digestVisit
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
