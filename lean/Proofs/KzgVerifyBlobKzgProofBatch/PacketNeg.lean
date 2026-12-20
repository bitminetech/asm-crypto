import Proofs.BlsG2Neg.Layout
import Proofs.KzgVerifyKzgProof.Material
import Proofs.KzgVerifyBlobKzgProofBatch.PacketTail

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Differences

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open EthLib.Cryptography.Bls (G1)
open Crypto.Kzg.G1Fft (HasPoint pointSlot same_point)
open Crypto.Kzg.BatchImages.Workspace (blobMsm blobData)
open Weights (Weighted Output Inputs Powers Header)

open Crypto.BlsG2Neg (pointAt EthLibResult)
open Crypto.Kzg.VerifyKzgProof (setupAddress setupPoint setup_loaded)

variable {v : Input} {r : Region} {a : Batch} {m t : Arm64.Memory} {cfg : Address}

theorem read_setup (m : Arm64.Memory) (p : Address) :
    pointAt m p = BlsG2Double.readPoint m p := by
  unfold pointAt BlsG2Double.readPoint BlsG2Neg.coordinate
  simp only [show BitVec.ofNat 64 (96*(0 : Fin 3).val) = 0#64 from rfl,BitVec.add_zero]
  rfl

theorem setup_valid (h : TrustedSetupOfBytes.Settings cfg m v.setup) :
    BlsG2Neg.Valid (pointAt m (setupAddress cfg)) := by
  rw [read_setup]
  exact BlsHashToG2.canonical_point (setup_loaded h).canonical

theorem neg_coordinates {p q : BlsG2Neg.Point} (out : EthLibResult p q) :
    (BlsG2Double.representative q.x,BlsG2Double.representative q.y,BlsG2Double.representative q.z) =
      BlsG2Double.coordinates (G1.neg (BlsG2Double.decode p)) := by
  exact out

theorem setup_neg (h : TrustedSetupOfBytes.Settings cfg m v.setup)
    (out : EthLibResult (pointAt m (setupAddress cfg)) (pointAt t (pairs r+152#64))) :
    BlsG2Mul.Holds t (pairs r+152#64) (G1.neg v.setup.g2Monomial[1]) := by
  rw [read_setup,read_setup] at out
  unfold BlsG2Mul.Holds
  rw [BlsG2Double.point_value]
  change _ = BlsG2Double.coordinates (G1.neg (setupPoint v.setup))
  rw [← (setup_loaded h).decode_eq]
  exact neg_coordinates out

#print axioms neg_coordinates
#print axioms read_setup
#print axioms setup_valid
#print axioms setup_neg

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
