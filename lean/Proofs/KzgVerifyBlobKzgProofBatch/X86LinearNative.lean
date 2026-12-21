import Proofs.KzgVerifyImpl.X86Schedule
import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.CombinationSchedule
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom request instructionBound)

open Combination (Call)

variable {ctx : Context} {rom : Rom} {l : Linear} {r : Region} {n : Nat}
    {s t : Cpu} {e : Events} {a : Batch}

open Crypto.Kzg.G1Lincomb.X86_64 (Schedule)
open Crypto.X86_64 (Environment)
open Crypto.Baseline (KeepsBorrowed)
open Crypto.BlsClearCofactor.X86_64 (Permits)

theorem execute (site : LinearStage.Site ctx rom l r n s) (run : Combination.Run site.child a e t) :
    Permits ctx.parent e ∧
    ∀ (env : Environment ctx.parent) (tick : Nat) (m : Mem),
      KeepsBorrowed ctx.parent site.cpu.mem.read m.read →
      ∃ out, Schedule ctx.adx (LinearStage.target ctx l) site.resources.auth env tick
        {site.cpu with mem := m} e {t with mem := out} ∧ KeepsBorrowed ctx.parent t.mem.read out.read := by
  refine ⟨run.path.borrowed_accesses site.resources.authority,?_⟩
  intro env tick m same
  rw [← site.state.1]
  exact run.path.scheduled env site.resources.authority site.resources.held tick m same

#print axioms execute
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.CombinationSchedule
