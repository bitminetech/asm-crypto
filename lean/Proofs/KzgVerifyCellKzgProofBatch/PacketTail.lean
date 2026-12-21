import Proofs.KzgVerifyCellKzgProofBatch.PacketPrefix
import Proofs.KzgG1Fft.Apply

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Assembly

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.G1Fft (HasPoint same_point)
open Crypto.Kzg.TrustedSetupOfBytes (Points Settings success_decoded)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1)
open Crypto.BlsFp12Conjugate (copyWords copied_outside)
open Crypto.BlsPairingCheck (read_stored outside_store)
open Crypto.Kzg.VerifyImpl (Holds)
open Crypto.BlsG1Double (readPoint pointValue point_value)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (held read_setup neg_coordinates)
variable {l : Layout} {v : Input} {a : Values} {m t : Arm64.Memory} {i : Nat}
  {r : Region} {n cap x len : Nat}

open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (Leading)
variable {cfg : Address}

structure Flipped (v : Input) (r : Region) (m : Arm64.Memory) (a : Values) : Prop extends Powered v r m a where
  flipped : HasPoint m (slot r 269576 144) (G1.neg (a.term v .interpolant))

structure Subtracted (v : Input) (r : Region) (m : Arm64.Memory) (a : Values) : Prop extends Powered v r m a where
  difference : HasPoint m (slot r 269720 144)
    (G1.add (a.term v .commitments) (G1.neg (a.term v .interpolant)))

structure Added (v : Input) (r : Region) (m : Arm64.Memory) (a : Values) : Prop extends Powered v r m a where
  second : Holds m (slot r 269432 144).base (a.right v)

theorem Powered.flip (h : Powered v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (result : BlsG1Neg.Result (readPoint m (slot r 268704 144).base)
      (readPoint t (pairs r + 584#64)))
    (frame : ∀ q, r.Contains q → ¬(slot r 269576 144).Contains q → t.cells q = m.cells q) :
    Flipped v r t a := by
  have room := ready.space
  have input := h.terms .interpolant
  rw [addr r 584 144] at result
  have value := G1Fft.neg_result input.canonical result
  rw [input.value] at value
  exact ⟨h.leading ready (Leading.write ready (by omega) frame) (by decide) (by omega),
    HasPoint.from_value value (G1Fft.Matches.neg (a := a.term v .interpolant)
      (b := a.term v .interpolant) ⟨input.curve,input.curve,rfl⟩).actual⟩

theorem Flipped.subtract (h : Flipped v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (value : pointValue t (pairs r + 728#64) =
      BlsG1Add.reference (readPoint m (slot r 268560 144).base) (readPoint m (pairs r + 584#64)))
    (frame : ∀ q, r.Contains q → ¬(slot r 269720 144).Contains q → t.cells q = m.cells q) :
    Subtracted v r t a := by
  have room := ready.space
  have input : HasPoint m (slot r 268560 144) (a.term v .commitments) := h.terms .commitments
  rw [addr r 728 144,addr r 584 144,BlsG1Add.reference] at value
  rw [input.value,h.flipped.value] at value
  exact ⟨h.toPowered.leading ready (Leading.write ready (by omega) frame) (by decide) (by omega),
    HasPoint.from_value value (BlsG1Add.add_on_curve _ _ input.curve h.flipped.curve)⟩

theorem Subtracted.add (h : Subtracted v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (value : pointValue t (pairs r + 440#64) =
      BlsG1Add.reference (readPoint m (pairs r + 728#64)) (readPoint m (slot r 268848 144).base))
    (frame : ∀ q, r.Contains q → ¬(slot r 269432 144).Contains q → t.cells q = m.cells q) :
    Added v r t a := by
  have room := ready.space
  have input : HasPoint m (slot r 268848 144) (a.term v .scaled) := h.terms .scaled
  rw [addr r 440 144,addr r 728 144,BlsG1Add.reference,h.difference.value,input.value] at value
  exact ⟨h.toPowered.leading ready (Leading.write ready (by omega) frame) le_rfl (by omega),value⟩

theorem Added.finish (h : Added v r m a) (ready : BatchImages.Workspace.Ready r cap n)
    (neg : BlsG2Mul.Holds t (pairs r + 584#64) (G1.neg v.setup.g2Monomial[0]))
    (frame : ∀ q, r.Contains q → ¬(slot r 269576 288).Contains q → t.cells q = m.cells q) :
    Packet (pairs r) t v a := by
  have room := ready.space
  have keep := Leading.write ready (by omega) frame
  have before := h.toPowered.leading ready keep (by decide) (by omega)
  refine ⟨before.count,?_,?_,?_,neg⟩
  · rw [addr r 8 144];exact before.first
  · rw [addr r 152 288];exact before.power
  · rw [addr r 440 144];exact keep.holds ready (y := 269432) (by decide) le_rfl (by omega) h.second

#print axioms Powered.flip
#print axioms Flipped.subtract
#print axioms Subtracted.add
#print axioms Added.finish
end Crypto.Kzg.VerifyCellKzgProofBatch.Assembly
