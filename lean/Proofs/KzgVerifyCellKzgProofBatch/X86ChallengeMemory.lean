import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeHeader
import Proofs.KzgVerifyCellKzgProofBatch.TranscriptStack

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
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem installed (h : Proofs.Completed c l v t p ys ps s) (input : Validation.Inputs l v s) :
    (byteView (memory s)) = Transcript.install l v p (byteView s.mem) := by
  have table := h.state.table
  have ptr := Transcript.pointers table
  have pos := Transcript.places table 3 (by decide)
  have kept := table.slots.count
  have n := (Transcript.read_stack table.room p (byteView s.mem) 2 112 (by decide) (by decide))
  have count : (byteView s.mem).read64 ((stack t).body + 112#64) = BitVec.ofNat 64 v.commitments.size := by
    rw [← byteView_read64,← h.state.bind.sp]
    exact input.count
  rw [count] at n
  simp [writeWords,Transcript.record_base,Transcript.words,BitVec.add_assoc]
    at ptr pos n
  simp [memory,byteView_read64,byteView_write64,input.work,input.indices,input.cells,input.proofs,
    h.state.bind.sp,kept,ptr,n,pos,Transcript.install,writeWords,Transcript.record_base,
    Transcript.words,BitVec.add_assoc]

#print axioms installed
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
