import Proofs.KzgVerifyBlobKzgProofBatch.X86SumJourney

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

theorem saved (s : Cpu) (live : s.ms = none) :
    (cpu s).regs.get .rbx = s.regs.get .rbx ∧ (cpu s).regs.get .r15 = s.regs.get .r15 ∧ (cpu s).ms = none := by
  unfold cpu
  simp only [ops,execute,List.foldl_cons,List.foldl_nil,lea_word_effect _ _ _ _ _ live]
  rw [store_imm_q _ .r12 0 2 8 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne,
    live]

#print axioms saved
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
