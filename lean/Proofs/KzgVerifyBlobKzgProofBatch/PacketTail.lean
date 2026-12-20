import Proofs.KzgVerifyBlobKzgProofBatch.PacketPrefix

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
open Crypto.BlsG1Double (readPoint pointValue)
open Crypto.Kzg.VerifyImpl (Holds Twist twist_installed twist_outside install)
open EthLib.Cryptography.Bls (G2)

variable {v : Input} {r : Region} {a : Batch} {m t : Arm64.Memory} {n cap x : Nat}

structure Flipped (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) : Prop extends Copied v r m a where
  neg : BlsG2Mul.Holds m (slot r 525080 288).base (G1.neg v.setup.g2Monomial[1])

structure Added (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) : Prop extends Flipped v r m a where
  second : Holds m (slot r 525368 144).base (G1.add (nativeSum .differences a) (nativeSum .products a))

theorem Copied.leading (h : Copied v r m a) (ready : Ready r v.capacity v.blobs.size)
    (frame : Leading r x m t) (le : 525080 ≤ x) (fits : 8+x ≤ r.bytes) : Copied v r t a :=
  ⟨⟨h.toSums.leading ready frame (by omega) fits,frame.count ready (by omega) h.count⟩,
    frame.holds ready (y := 524936) (by decide) (by omega) fits h.first⟩

theorem Copied.flip (h : Copied v r m a) (ready : Ready r v.capacity v.blobs.size)
    (neg : BlsG2Mul.Holds t (pairs r + 152#64) (G1.neg v.setup.g2Monomial[1]))
    (frame : ∀ q, r.Contains q → ¬(slot r 525080 288).Contains q → t.cells q = m.cells q) :
    Flipped v r t a := by
  have room := ready.space
  rw [addr r 152 288] at neg
  exact ⟨h.leading ready (Leading.write ready (by omega) frame) le_rfl (by omega),neg⟩

theorem Flipped.leading (h : Flipped v r m a) (ready : Ready r v.capacity v.blobs.size)
    (frame : Leading r x m t) (le : 525368 ≤ x) (fits : 8+x ≤ r.bytes) : Flipped v r t a :=
  ⟨h.toCopied.leading ready frame (by omega) fits,
    h.neg.preserve (ready.usable 525080 288 (by decide) (by omega)).valid
      (frame 525080 288 (by decide) le)⟩

theorem Flipped.inputs (h : Flipped v r m a) :
    Addition.Inputs r v.blobs.size 0 true m (nativeSum .differences a) (nativeSum .products a) :=
  ⟨by simp,h.last,h.products⟩

theorem Flipped.add (h : Flipped v r m a) (ready : Ready r v.capacity v.blobs.size)
    (value : pointValue t (Addition.result r v.blobs.size 0 true).base =
      BlsG1Add.reference (readPoint m (Addition.left r v.blobs.size 0 true).base)
        (readPoint m (Addition.right r true).base))
    (frame : ∀ q, r.Contains q → ¬(Addition.result r v.blobs.size 0 true).Contains q →
      t.cells q = m.cells q) : Added v r t a := by
  have room := ready.space
  rw [BlsG1Add.reference,h.inputs.one.value,h.inputs.two.value] at value
  exact ⟨h.leading ready (Leading.write (x := 525368) (len := 144) ready (by omega) frame)
    le_rfl (by omega),value⟩

theorem Added.finish (h : Added v r m a) (ready : Ready r v.capacity v.blobs.size)
    {xy one : Address} (lit : Twist m xy one) (valid : (⟨one,48⟩ : Region).Valid)
    (apart : (slot r 525512 288).Disjoint ⟨one,48⟩)
    (eq : t = install m (pairs r+584#64) xy one) : NativePacket (pairs r) t v.setup a := by
  have room := ready.space
  rw [addr r 584 288] at eq
  subst t
  have ok := ready.usable 525512 288 (by decide) (by omega)
  have keep := Leading.write (x := 525512) (len := 288) (m := m) ready (by omega)
    (fun q _ => twist_outside (p := (slot r 525512 288).base) m xy one ok.valid q)
  have before := h.toFlipped.leading ready keep (by decide) (by omega)
  refine ⟨before.count,?_,?_,?_,?_⟩
  · rw [addr r 8 144];exact before.first
  · rw [addr r 152 288];exact before.neg
  · rw [addr r 440 144];exact keep.holds ready (y := 525368) (by decide) le_rfl (by omega) h.second
  · rw [addr r 584 288];exact twist_installed ok.valid valid apart lit

#print axioms Copied.leading
#print axioms Copied.flip
#print axioms Flipped.leading
#print axioms Flipped.inputs
#print axioms Flipped.add
#print axioms Added.finish

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
