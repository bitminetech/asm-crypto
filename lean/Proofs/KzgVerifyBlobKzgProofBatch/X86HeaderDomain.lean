import Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderFirst
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptDomain
import Proofs.KzgCellChallenge.X86Domain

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
open Transcript (domain0 domain1 elements fill preamble)

theorem domain_effect (s : Cpu) (live : s.ms = none)
    (lo : s.mem.readSize .q (s.rip+11455#64) = domain0)
    (hi : (s.mem.writeSize .q (s.regs.get .rdi+24#64) domain0).readSize .q (s.rip+11463#64) = domain1) :
    let u := execute domain s
    u.regs.get .rdi = s.regs.get .rdi ∧ u.regs.get .r13 = count s ∧
    u.rip = s.rip+46#64 ∧ u.regs.get .rsp = s.regs.get .rsp ∧ u.ms = none ∧
    byteView u.mem = fill (byteView s.mem) (s.regs.get .rdi) (count s) := by
  simp only [domain,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [load_rip_q,store_effect,move_imm_q,move_q,bswap_step]
  simp (config := {decide := true}) [fill,preamble,count,Regs.get_set_ne,BitVec.add_assoc,
    byteView_write64,live,lo,hi]

theorem reset_effect (s : Cpu) (live : s.ms = none) :
    let u := execute reset s
    u.regs.get .r13 = count s ∧ u.rip = s.rip+18#64 ∧ u.regs.get .rsp = s.regs.get .rsp ∧ u.ms = none ∧
    u.mem = (s.mem.writeSize .q (s.regs.get .rsp+88#64) (s.regs.get .rdi+56#64)).writeSize .q
      (s.regs.get .rsp+80#64) 0#64 := by
  simp only [reset,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [lea_word_effect,store_effect,fromReg,store_imm_q]
  simp (config := {decide := true}) [count,Regs.get_set_ne,BitVec.add_assoc,live]

#print axioms domain_effect
#print axioms reset_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
