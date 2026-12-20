import Proofs.KzgVerifyBlobKzgProofBatch.X86FailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.X86ParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcTrace

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)

def nextPC : Check → Nat
  | .commitment => 252
  | .parse => Calculate.offset false
  | .proof => (x86Site .validate).backOffset

theorem passed {p : Placement} (adx : Bool) (profile : p ∈ Calls.profiles adx)
    (k : Check) (s : Cpu) (base : Val) (rights : Authority)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Failure k).pc)
    (image : loaded (Calls.bytes adx p) base s)
    (entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (ok : s.regs.get .rax = 0)
    (target : canonical (s.rip + (x86Failure k).delta) = true) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) rights s (record s.rip (test k) [[],[]])
      (tested k s) ∧ (tested k s).rip = base + BitVec.ofNat 64 (nextPC k) ∧
    (tested k s).regs = s.regs ∧ (tested k s).mem = s.mem ∧ (tested k s).ms = none := by
  obtain ⟨_,path,_,log⟩ := Block.replay_sequence (placed adx k profile).1 pc entry image
    (ready_test adx profile k entry pc live)
  have obs : eventsFor (test k) s = observations (test k) s := by cases k <;> rfl
  have step : X86.run (test k) s = tested k s := gate k s live target (.inl ok)
  rw [log,obs,gate_log _ _ live,step] at path
  refine ⟨path,?_,?_⟩
  · simp only [tested,pc,ok,BitVec.add_assoc]
    cases k <;> rfl
  · cases k <;> exact ⟨rfl,rfl,live⟩

#print axioms passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
