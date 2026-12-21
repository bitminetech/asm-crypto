import Proofs.KzgVerifyCellKzgProofBatch.LinearCommitments
import Proofs.KzgVerifyCellKzgProofBatch.X86IntegratePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {k : Linear} {s t : Cpu} {v : Input} {l : Layout} {a : Values}

open Table (Prefix)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {u : Cpu} {p : Prefix}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem third (d : Integrate.Done c l v p a es u s)
    (key : s.regs.get .rbx = l.settings)
    (data : Linear.Data .interpolant l v a (byteView s.mem))
    (rights : Grants c .interpolant s)
    (target : canonical (CellRoutine.target (call .interpolant) c.base) = true)
    (push : PermittedAccesses c.auth (args .interpolant s) (Calls.call (call .interpolant))
      (Calls.callPush (args .interpolant s))) :
    Setup c .interpolant l v a u s := by
  have b := d.bank
  have buf : word s 80 = (Linear.pool l v).base := by
    rw [word,b.sp,byteView_read64]
    exact b.buffer
  refine ⟨⟨d.pc,d.image,d.live,rights,target,push⟩,b.room.space,b.sp,?_,?_,?_,buf,rfl,data⟩
  · rw [points,key];rfl
  · rw [scalars,b.work,BitVec.add_assoc];rfl
  · rw [dest,b.work,BitVec.add_assoc];rfl


#print axioms third
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
