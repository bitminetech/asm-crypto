import Proofs.KzgVerifyBlobKzgProof.RISCVHashSchedule
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeCompute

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

open Crypto.Kzg.Challenge.RISCV64 (ScheduledHash scope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_write)
open Calculate (call)
open Dispatch (target)
local notation "Variant" => Crypto.Kzg.Challenge.RISCV64.Image

def hashBase (ctx : Context) := target ctx.profile (call false) ctx.base
def evalBase (ctx : Context) := target ctx.profile (call true) ctx.base

inductive Computing (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | challenge {i m x e n y} (run : ScheduledHash env i m x e n y) :
      Computing ctx env i m x (nativeEvents e) n y
  | evaluate {i m x e n y} (c : Crypto.Kzg.Evaluate.RISCV64.Caller (evalBase ctx))
      (run : Crypto.Kzg.Evaluate.RISCV64.ScheduledEval c env i m x e n y) :
      Computing ctx env i m x (nativeEvents e) n y

variable {img : Variant} {l : Layout} {k : Addr} {b : Blob} {c : Bytes48}

theorem hash {h : Hash.Site img (hashBase ctx) l k b c s}
    (accept : Contains child (Computing ctx)) (g : Rights ctx s) (run : Hash.Run h t ops) :
    Flow ctx child s (nativeEvents ops) t := by
  have kept := run.path.access
  refine ⟨⟨run.checked.result.fixed _ (.inl rfl),run.checked.result.fixed _ (.inr rfl)⟩,
    ⟨g.perm.keep kept.perms,g.placed,g.text.advance ⟨kept.perms,kept.reads,?_⟩⟩,?_⟩
  · intro p ro
    apply run.frame
    intro owned
    have ok := h.grants.site.writable p owned
    have bytes : ∀ i < 1, (scope img (hashBase ctx) s).exclusive (p + BitVec.ofNat 64 i) := by
      intro i hi
      have := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      simpa using owned
    rw [Hash.localCPU,view_mem,restricted_write bytes] at ok
    simp [Arm64.Memory.canWrite,Arm64.Memory.allPerm,ro] at ok
  · intro env tick m x live
    obtain ⟨n,y,path,now,sys,rights⟩ := run.path.schedule g.perm env tick live
    exact ⟨n,y,.call (accept env (.challenge path)),now,sys,rights⟩

theorem prepare {b : Bool} (g : Rights ctx s) (h : Calculate.Start b l ctx.profile ctx.base s) :
    Flow ctx child s (nativeEvents (Calculate.prepareLog b ctx.profile ctx.base s))
      (Calculate.launch b ctx.profile ctx.base s) := by
  cases b
  · exact .wrapper g h.challenge.1
  · exact .wrapper g h.evaluate.1

#print axioms hash
#print axioms prepare
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
