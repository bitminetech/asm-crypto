import Proofs.KzgVerifyBlobKzgProofBatch.ProjectiveSum
import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceProgress

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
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

open Weights (nativeSum)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsPairingCheck (Pair readPair)

variable {v : Input} {r : Region} {a : Batch} {out : Address} {m t : Arm64.Memory} {setup : TrustedSetup}

theorem commitments (h : Rows v r m v.blobs.size a) : Projective.Valid a := by
  intro i hi
  obtain ⟨x,eq,stored⟩ := h.memory i (hi.trans_eq h.toPrefix.aligned.2.1)
  rw [(Array.getElem?_eq_some_iff.mp eq.2.1).choose_spec]
  exact stored.commitment.curve

structure Sums (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) : Prop where
  checked : Prefix v v.blobs.size a
  valid : Projective.Valid a
  proofs : Output .proofs r m a
  products : Output .products r m a
  last : Output .differences r m a

theorem Progress.finish (h : Progress v r m a v.blobs.size)
    (ready : Ready r v.capacity v.blobs.size)
    (out : Output .differences r t a) (frame : Weights.Frame .differences r v.blobs.size m t) :
    Sums v r t a :=
  ⟨h.rows.toPrefix,commitments h.rows,h.proofs.preserve ready frame (by decide),
    h.products.preserve ready frame (by decide),out⟩

theorem Sums.agree (h : Sums v r m a) :
    reference v = (0,some (Projective.nativeVerdict v.setup a)) := by
  rw [Projective.agree v.setup h.checked.aligned h.valid h.products.curve]
  exact (h.checked.finished le_rfl).2

structure NativePacket (p : Address) (m : Arm64.Memory) (setup : TrustedSetup) (a : Batch) : Prop where
  count : m.read64 p = 2#64
  first : VerifyImpl.Holds m (p+8#64) (nativeSum .proofs a)
  neg : BlsG2Mul.Holds m (p+152#64) (G1.neg setup.g2Monomial[1])
  second : VerifyImpl.Holds m (p+440#64) (G1.add (nativeSum .differences a) (nativeSum .products a))
  generator : BlsG2Mul.Holds m (p+584#64) G2.generator

theorem NativePacket.inputs (h : NativePacket (layout r out).pairs m setup a) :
    BlsPairingCheck.Input (layout r out) m (packet (layout r out).pairs m) := by
  refine ⟨rfl,h.count,?_⟩
  intro i hi
  change i < 2 at hi
  have idx : i = 0 ∨ i = 1 := by omega
  rcases idx with rfl|rfl
  · change _ = readPair m ((layout r out).pairs+8#64) ∧
      (readPair m ((layout r out).pairs+8#64)).Valid
    refine ⟨rfl,h.first.canonical,?_⟩
    rw [readPair,BitVec.add_assoc]
    exact BlsHashToG2.canonical_point h.neg.canonical
  · change _ = readPair m ((layout r out).pairs+440#64) ∧
      (readPair m ((layout r out).pairs+440#64)).Valid
    refine ⟨rfl,h.second.canonical,?_⟩
    rw [readPair,BitVec.add_assoc]
    exact BlsHashToG2.canonical_point h.generator.canonical

theorem NativePacket.verdict_eq {p : Address} (h : NativePacket p m setup a) :
    BlsPairingCheck.reference (packet p m) = Projective.nativeVerdict setup a := by
  have fst : (readPair m (p+8#64)).decode = (nativeSum .proofs a,G1.neg setup.g2Monomial[1]) := by
    rw [Pair.decode,readPair,BitVec.add_assoc]
    exact Prod.ext h.first.decode h.neg.decode_eq
  have snd : (readPair m (p+440#64)).decode =
      (G1.add (nativeSum .differences a) (nativeSum .products a),G2.generator) := by
    rw [Pair.decode,readPair,BitVec.add_assoc]
    exact Prod.ext h.second.decode h.generator.decode_eq
  rw [BlsPairingCheck.reference,packet,List.map_cons,List.map_cons,fst,snd]
  rfl

theorem NativePacket.answer {s : Arm64.Memory} (sums : Sums v r s a)
    (h : NativePacket (layout r out).pairs m v.setup a)
    (written : t.read64 out =
      if BlsPairingCheck.reference (packet (layout r out).pairs m) then 1 else 0) :
    ∃ b, reference v = (0,some b) ∧ t.read64 out = if b then 1 else 0 := by
  rw [h.verdict_eq] at written
  exact ⟨_,sums.agree,written⟩

#print axioms commitments
#print axioms Progress.finish
#print axioms Sums.agree
#print axioms NativePacket.inputs
#print axioms NativePacket.verdict_eq
#print axioms NativePacket.answer

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
