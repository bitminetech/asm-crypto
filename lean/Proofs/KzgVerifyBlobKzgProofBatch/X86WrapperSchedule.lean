import Proofs.KzgVerifyBlobKzgProofBatch.X86ReturnPair
import Proofs.KzgVerifyBlobKzgProof.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 96000
set_option maxHeartbeats 40000000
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

def code (ctx : Context) := Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base

theorem wrapper {ctx : Context} {s t : Cpu} {e : Events}
    (run : LinkedReplay (code ctx) ctx.auth s e t) (rights : ScopedAuthority ctx.parent ctx.auth)
    (text : CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth) :
    Permits ctx.parent e ∧
    ∀ (env : Environment ctx.parent) (tick : Nat) (m : Mem),
    KeepsBorrowed ctx.parent s.mem.read m.read →
    ∃ out, LinkedSchedule (code ctx) ctx.auth env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed ctx.parent t.mem.read out.read := by
  refine ⟨run.borrowed_accesses rights,?_⟩
  intro env tick m same
  exact run.scheduled env rights (fun _ j hj => rights.exec _ (text.code j hj).2) tick m same

#print axioms wrapper
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
