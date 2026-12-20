import Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderOps
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader
import Proofs.KzgCellChallenge.X86Domain

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (load_effect store_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)
open Crypto.Poly1305.X86_64 (lea_word_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Transcript (words)

def buffer (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 56#64)
def count (s : Cpu) := s.regs.get .r13
def initial (s : Cpu) := execute first s

private theorem length_step (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rax (.reg .r13) (some 160),7⟩ s =
      let t := step ⟨.imulr .q .rax (.reg .r13) (some 160),7⟩ s
      {s with regs := s.regs.set .rax (s.regs.get .r13 * 160), rip := s.rip + 7#64,
              flags := t.flags, oracle := t.oracle} := by
  rw [step_imulr _ _ _ _ live rfl rfl]
  simp only [Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,imul_low,Bool.false_eq_true,if_false]

theorem metadata (s : Cpu) (live : s.ms = none) :
    let u := initial s
    u.regs.get .rdi = buffer s ∧ u.regs.get .r13 = count s ∧ u.rip = s.rip+35#64 ∧
    u.regs.get .rsp = s.regs.get .rsp ∧ u.ms = none ∧
    byteView u.mem = writeWords (byteView s.mem) (buffer s) (words (count s)) 3 := by
  simp only [initial,first,execute,List.foldl_cons,List.foldl_nil]
  rw [load_effect _ _ _ _ _ live,length_step _ (by exact live)]
  simp (disch := exact live) only [lea_word_effect,store_effect,fromReg,store_imm_q]
  simp (config := {decide := true}) [buffer,count,words,writeWords,Regs.get_set_ne,
    BitVec.add_assoc,byteView_write64,BitVec.mul_comm,live]

#print axioms metadata
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
