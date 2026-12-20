import Proofs.KzgFrInverse.Literals
import Proofs.BlsG1Neg.CopyMemory
import Proofs.KzgBatchInverse.Memory
import Proofs.KzgVerifyBlobKzgProofBatch.WeightInvariant

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Weights

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open Crypto.Kzg.FrInverse (oneWords one_words_value encode_one)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG1Neg (copyRegion)

structure Literal (m : Arm64.Memory) (src : Address) (r : Region) : Prop where
  valid : (copyRegion src 4).Valid
  apart : (copyRegion src 4).Disjoint r
  limbs : readLimbs m src = oneWords

variable {v : Input} {a : Batch} {r : Region} {m t u : Arm64.Memory} {src : Address} {n cap : Nat}

theorem Literal.value (h : Literal m src r) : residue m src = encodeValue Fr.one := by
  rw [residue,h.limbs,one_words_value,encode_one]

theorem Literal.free (h : Literal m src r) (ready : Ready r cap n) (pos : 0 < n) :
    (copyRegion src 4).Disjoint (cell r n 0 false) :=
  fun q hit => h.apart q ⟨hit.1,(usable ready pos false).inside q hit.2⟩

theorem Literal.seed (h : Literal m src r) (ready : Ready r cap n) (pos : 0 < n)
    (store : BatchInverse.Stored (cell r n 0 false) m t (residue m src))
    (keep : ∀ q, r.Contains q → u.cells q = t.cells q) :
    Write r n 0 false m u Fr.one := by
  have ok := usable ready pos false
  refine ⟨fun q hit free => (keep q hit).trans (store.frame q free),?_⟩
  exact (scalar_same ok.valid rfl (fun q hit => keep q (ok.inside q hit))).trans
    (store.result.trans h.value)

theorem Literal.copy (h : Literal m src r) (ready : Ready r cap n) (pos : 0 < n)
    (copy : t = writeWords m (cell r n 0 false).base
      (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 4)
    (keep : ∀ q, r.Contains q → u.cells q = t.cells q) :
    Write r n 0 false m u Fr.one := by
  subst t
  exact h.seed ready pos (BatchInverse.stored_copy _ _ (usable ready pos false).valid rfl _) keep

#print axioms Literal.value
#print axioms Literal.free
#print axioms Literal.seed
#print axioms Literal.copy

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
