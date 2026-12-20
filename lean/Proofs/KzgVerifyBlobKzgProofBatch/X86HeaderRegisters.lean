import Proofs.KzgVerifyBlobKzgProofBatch.X86TransferFrame
import Proofs.KzgVerifyBlobKzgProofBatch.CallerProgress

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (store_effect bswap_step)
open Crypto.Kzg.Challenge.X86_64 (load_rip_q move_imm_q move_q store_imm_q)
open Crypto.Poly1305.X86_64 (lea_word_effect)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Kzg.CellChallenge.X86_64 (load_effect)
open private length_step from Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderFirst

theorem initial_fixed (s : Cpu) (live : s.ms = none) : Fixed s (initial s) := by
  simp only [initial,first,execute,List.foldl_cons,List.foldl_nil]
  rw [load_effect _ _ _ _ _ live,length_step _ (by exact live)]
  simp (disch := exact live) only [lea_word_effect,store_effect,fromReg,store_imm_q]
  constructor <;> rfl

theorem domain_fixed (s : Cpu) (live : s.ms = none) : Fixed s (execute domain s) := by
  simp only [domain,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [load_rip_q,store_effect,move_imm_q,move_q,bswap_step]
  constructor <;> rfl

theorem reset_fixed (s : Cpu) (live : s.ms = none) : Fixed s (execute reset s) := by
  simp only [reset,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [lea_word_effect,store_effect,fromReg,store_imm_q]
  constructor <;> rfl

theorem Entry.fixed {s : Cpu} {r : Crypto.Baseline.Region} {n : Nat}
    (h : Entry s r n) :
    Fixed s (out s) := by
  have live := (metadata s h.live).2.2.2.2.1
  have still : (middle s).ms = none := by
    simp only [middle,domain,execute,List.foldl_cons,List.foldl_nil]
    simp (disch := exact live) only [load_rip_q,store_effect,move_imm_q,move_q,bswap_step]
    exact live
  exact ((initial_fixed s h.live).trans (domain_fixed _ live)).trans (reset_fixed _ still)

#print axioms initial_fixed
#print axioms domain_fixed
#print axioms reset_fixed
#print axioms Entry.fixed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
