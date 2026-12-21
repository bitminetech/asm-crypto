import Proofs.KzgVerifyBlobKzgProof.RISCVWalk
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidationFlow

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

variable {child : Extension ctx} {body : Events}

def Contains {ctx : Context} (child piece : Extension ctx) :=
  ∀ (env : Ambient ctx.parent) {i m x e n y}, piece env i m x e n y → child env i m x e n y

theorem Flow.walk (g : Rights ctx s) (fixed : Crypto.BlsXmd.RISCV64.Plain s t) (path : Walk s ops t)
    (accept : ∀ env {i m x n y}, StagesRun env i m x (nativeEvents ops) n y →
      child env i m x (nativeEvents ops) n y) :
    Flow ctx child s (nativeEvents ops) t := by
  refine ⟨fixed,⟨g.perm.keep path.stable.permissions,g.placed,g.text.advance path.stable⟩,?_⟩
  intro env tick m x live
  have h : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Realized env s (nativeEvents ops) t :=
    .regular path g.perm
  obtain ⟨n,y,way,now,sys,held⟩ := h.run tick live
  exact ⟨n,y,.call (accept env way),now,sys,held⟩

inductive Decoder (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | point {i m x es n y} (pc : x.pc = Validate.target ctx.base)
      (run : Crypto.KzgValidateG1.RISCV64.Execution env.schedule i m x es n y) :
      Decoder ctx env i m x (es.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row) n y
  | parser {i m x es n y s t} (path : Crypto.Kzg.BlobToPoly.RISCV64.Path (Parse.target ctx.base) s es t)
      (run : StagesRun env i m x (nativeEvents es) n y) :
      Decoder ctx env i m x (nativeEvents es) n y

theorem parse {r : BlobRow} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Parse.Stage r ctx.profile ctx.base s ops body t) :
    Flow ctx child s (nativeEvents ops ++ nativeEvents body) t := by
  have front := Flow.wrapper (child := child) g h.prepare
  have walk := Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages.parse_walk h.parser.path
    (fun j => ⟨h.site.images j,h.site.executable j⟩)
  exact front.append (.walk front.next
    ⟨h.parser.fixed 3 (by decide),h.parser.fixed 4 (by decide)⟩ walk (fun env {i m x n y} run => accept env (.parser h.parser.path run)))


#print axioms Flow.walk
#print axioms parse
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
