import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomRights
import Proofs.KzgVerifyBlobKzgProof.RISCVHashSchedule
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptFlow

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

open Crypto.RISCV64.SailPort (CallerPlacement)
open Crypto.Kzg.Challenge.RISCV64 (ScheduledHash)

inductive Randomizing (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | sha {i m x e n y} (run : ScheduledHash env i m x e n y) :
      Randomizing ctx env i m x (nativeEvents e) n y
  | reduce {i m x e n y s t} (site : Reduction.Grant (Reduction.target ctx) s)
      (serial : Reduction.Run site e t) (run : StagesRun env i m x (nativeEvents e) n y) :
      Randomizing ctx env i m x (nativeEvents e) n y

theorem randomHash {msg : Crypto.Reference.ByteList}
    (accept : Contains child (Randomizing ctx)) (g : Rights ctx s)
    (place : CallerPlacement (HashStage.target ctx) s msg.size)
    (h : NativeHash.Run (HashStage.target ctx) msg s t ops) :
    Flow ctx child s (nativeEvents ops) t := by
  have kept := h.stable place
  refine ⟨⟨h.result.untouched 3 (by decide),h.result.untouched 4 (by decide)⟩,
    ⟨g.perm.keep kept.permissions,g.placed,g.text.advance kept⟩,?_⟩
  intro env tick m x live
  obtain ⟨n,y,path,now,sys,rights⟩ := (h.serial place).schedule g.perm env tick live
  exact ⟨n,y,.call (accept env (.sha path)),now,sys,rights⟩

theorem randomReduce {site : Reduction.Grant (Reduction.target ctx) s}
    (accept : Contains child (Randomizing ctx)) (g : Rights ctx s) (run : Reduction.Run site ops t) :
    Flow ctx child s (nativeEvents ops) t := by
  have copy := run
  obtain ⟨_,_,_,_,_,actual,_⟩ := copy
  have fixed := (Crypto.Kzg.Challenge.RISCV64.Digest.real_control actual site.original).2.2.2
  exact .walk g ⟨fixed 3 (by decide),fixed 4 (by decide)⟩ (NativeHash.reduced run) (fun env {_ _ _ _ _} r => accept env (.reduce site run r))

#print axioms randomHash
#print axioms randomReduce
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
