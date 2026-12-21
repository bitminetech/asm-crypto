import Proofs.KzgVerifyCellKzgProofBatch.LinearCommitments
import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegratePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

variable {c : Context} {k : Linear} {s t : State} {v : Input} {l : Layout} {a : Values}

open Table (Prefix)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {u : State} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem third (d : Integrate.Done c l v p a es u s)
    (key : s.readReg64 .x19 = l.settings)
    (acc : s.readReg64 .x28 = (Accumulator.area l v).base)
    (data : Linear.Data .interpolant l v a s.mem)
    (read : Read .interpolant s) (write : Store (runDecoded (fetch .interpolant) s)) :
    Setup c .interpolant l v a u s := by
  have b := d.bank
  have buf : word s 80 = (Linear.pool l v).base := by
    rw [word,b.sp]
    exact b.buffer
  refine ⟨⟨d.pc,d.image,d.live,read,write⟩,b.room.space,b.sp,?_,?_,?_,buf,rfl,data⟩
  · rw [points,key];rfl
  · exact acc
  · rw [dest,b.work,BitVec.add_assoc];rfl


#print axioms third
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
