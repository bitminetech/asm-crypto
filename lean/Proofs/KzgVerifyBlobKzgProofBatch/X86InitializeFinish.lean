import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeSlots

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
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


open Dispatch (Placement)


open Records (Context Events)


open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Calculate (move shift add_step)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

theorem finish_effect (s : Cpu) (live : s.ms = none) :
    let t := execute finish s
    Keep s t ∧ t.rip = s.rip + 26#64 ∧
    t.mem = (s.mem.writeSize .q (s.regs.get .rsp + 64#64)
      (s.regs.get .rax + s.regs.get .r13 * 160#64 + 88#64)).writeSize .q (s.regs.get .rsp + 80#64) 0 := by
  simp only [execute,finish,times,store,List.foldl_cons,List.foldl_nil]
  rw [times_step _ _ _ _ live,step_lea _ _ _ (by exact live) rfl,store_effect _ _ _ _ _ (by exact live)]
  simp (disch := exact live) only [fromReg,store_imm_q]
  simp (config := {decide := true}) [Keep,Value.writeView_q,Ea.offset,Scale.toVal,Regs.get_set_ne,BitVec.add_assoc,live]

#print axioms finish_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
