import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeHeader
import Proofs.KzgVerifyCellKzgProofBatch.TranscriptStack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Arrays (Keep)
open Arm64 Crypto.ARM64.Imported
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.HMACSHA256.ARM64 (writeWords)

variable {c : Context} {l : Layout} {v : Input} {s t : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem installed (h : Proofs.Completed c l v t p ys ps s) (input : Validation.Inputs l v s) :
    (memory s) = Transcript.install l v p s.mem := by
  have table := h.state.table
  have ptr := table.pointers
  have pos := Transcript.places table 2 (by decide)
  have kept := table.slots.count
  simp [writeWords,Transcript.record_base,Transcript.words,BitVec.add_assoc]
    at ptr pos
  simp [memory,input.work,input.indices,input.cells,input.proofs,
    input.count,h.state.bind.sp,kept,ptr,pos,Transcript.install,writeWords,Transcript.record_base,
    Transcript.words,BitVec.add_assoc]

#print axioms installed
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
