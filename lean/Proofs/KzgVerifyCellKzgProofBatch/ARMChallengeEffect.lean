import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeStages

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Arrays (Keep)
open Arm64 Crypto.ARM64.Imported
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)

variable {c : Context} {l : Layout} {v : Input} {s t : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Start.extent_eq (h : Start c l v t p ys ps s) :
    extent (before s) = Transcript.capacity v p := by
  obtain ⟨_,mem,_,addr,_⟩ := h.arguments
  obtain ⟨first,third⟩ := Transcript.counts l v p s.mem
  rw [extent,addr,mem,first]
  exact congrArg (CellChallenge.scratchWord _) third

theorem Start.effect (h : Start c l v t p ys ps s) :
    Keep s (cpu s) ∧ (cpu s).mem = Transcript.prepare l v p s.mem ∧
    (cpu s).pc = c.base + 684#64 ∧
    (cpu s).readReg64 .x0 = (Transcript.record l v).base ∧
    (cpu s).readReg64 .x1 = (Columns.area l v 9).base ∧
    (cpu s).readReg64 .x2 = (Transcript.field l v).base := by
  obtain ⟨ka,ma,na,r,w,f⟩ := h.arguments
  obtain ⟨kb,mb,nb,r',w',f'⟩ := size_effect (before s)
    (by rw [ma,r]; exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 7 _ _ h.first)
    (by rw [ma,r]; exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 7 _ _ h.third)
    (by rw [ma,w]; simpa only [Transcript.install,Crypto.HMACSHA256.ARM64.writeWords_canWrite] using h.grant)
  rw [cpu_eq]
  refine ⟨ka.trans kb,?_,?_,r'.trans r,w'.trans w,f'.trans f⟩
  · rw [mb,w,h.extent_eq,ma]
    rfl
  · rw [nb,na,h.done.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

#print axioms Start.extent_eq
#print axioms Start.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
