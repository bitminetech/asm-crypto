import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeStages

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Arrays (Keep)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (store_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Start.extent_eq (h : Start c l v t p ys ps s) :
    extent (before s) = Transcript.capacity v p := by
  obtain ⟨_,mem,_,addr,_⟩ := h.arguments
  obtain ⟨first,third⟩ := Transcript.counts l v p (byteView s.mem)
  rw [extent,addr,byteView_read64,byteView_read64,mem,first]
  exact congrArg (CellChallenge.scratchWord _) third

theorem Start.effect (h : Start c l v t p ys ps s) :
    Keep s (cpu s) ∧ (byteView (cpu s).mem) = Transcript.prepare l v p (byteView s.mem) ∧
    (cpu s).rip = c.base + 800#64 ∧
    (cpu s).regs.get .rdi = (Transcript.record l v).base ∧
    (cpu s).regs.get .rsi = (Columns.area l v 9).base ∧
    (cpu s).regs.get .rdx = (Transcript.field l v).base := by
  obtain ⟨ka,ma,na,r,w,f⟩ := h.arguments
  obtain ⟨kb,mb,nb,r',w',f'⟩ := size_effect (before s) (ka.2.2.2.2.2.2.2.trans h.done.live)
  rw [cpu_eq]
  refine ⟨ka.trans kb,?_,?_,r'.trans r,w'.trans w,f'.trans f⟩
  · rw [mb,w,h.extent_eq,byteView_write64,ma]
    rfl
  · rw [nb,na,h.done.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

#print axioms Start.extent_eq
#print axioms Start.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
