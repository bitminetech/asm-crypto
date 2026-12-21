import Proofs.KzgVerifyBlobKzgProofBatch.RISCVChallengeFlow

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

variable {child : Extension ctx}

open Crypto.Kzg.Evaluate.RISCV64 (sc RealizedEval blobContext restrictedCPU)
open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_write)
open EthLib.Cryptography.Kzg (Blob Bytes48)

theorem ofEval {env : Ambient ctx.parent} {tick : Nat} {m d : Machine} {x : CPU}
    {r : BlobRow} {b : Blob} {c : Bytes48}
    (accept : Contains child (Computing ctx)) (g : Rights ctx s)
    (h : Evaluation.Site (evalBase ctx) r b c d s)
    (run : RealizedEval h.invoke env tick m x ops t) :
    ∃ n y, Visit ctx child env tick m s x (nativeEvents ops) n t y := by
  obtain ⟨n,y,path,now,sys,allowed⟩ := run.run
  have kept := run.serial.access
  refine ⟨n,y,.call (accept env (.evaluate h.invoke path)),now,sys,allowed,
    ⟨g.perm.keep kept.perms,g.placed,g.text.advance ⟨kept.perms,kept.reads,?_⟩⟩,
    ⟨run.serial.platform _ (.inl rfl),run.serial.platform _ (.inr rfl)⟩⟩
  intro p ro
  apply run.serial.outside
  intro hit
  have own := h.site.install.write p hit
  have bytes : ∀ i < 1, (sc s).exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simpa using hit
  simp only [blobContext,restrictedCPU,view_mem,restricted_write bytes] at own
  simp [Arm64.Memory.canWrite,Arm64.Memory.allPerm,ro] at own

#print axioms ofEval
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
