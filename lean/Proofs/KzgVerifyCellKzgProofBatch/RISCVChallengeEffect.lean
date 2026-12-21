import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeStages

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Arrays (Keep)
open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (li ins lift mov add)
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)

variable {c : Context} {l : Layout} {v : Input} {s t : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Start.extent_eq (h : Start c l v t p ys ps s) :
    extent (before s) = Transcript.capacity v p := by
  obtain ⟨_,mem,_,addr,_⟩ := h.arguments
  obtain ⟨first,third⟩ := Transcript.counts l v p s.mem
  rw [extent,addr,mem,first]
  exact congrArg (CellChallenge.scratchWord _) third

theorem Start.effect (h : Start c l v t p ys ps s) :
    Keep s (cpu s) ∧ (cpu s).mem = Transcript.prepare l v p s.mem ∧
    (cpu s).pc = c.base + 524#64 ∧
    (cpu s).reg 10 = (Transcript.record l v).base ∧
    (cpu s).reg 11 = (Columns.area l v 9).base ∧
    (cpu s).reg 12 = (Transcript.field l v).base := by
  obtain ⟨ka,ma,na,r,w,f⟩ := h.arguments
  obtain ⟨kb,mb,nb,r',w',f'⟩ := size_effect (before s)
  rw [cpu_eq]
  refine ⟨ka.trans kb,?_,?_,r'.trans r,w'.trans w,f'.trans f⟩
  · rw [mb,w,h.extent_eq,ma]
    rfl
  · rw [nb,na,h.done.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

#print axioms Start.extent_eq
#print axioms Start.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
