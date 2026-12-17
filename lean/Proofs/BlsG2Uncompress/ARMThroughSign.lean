import Proofs.BlsG2Uncompress.ARMSign

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFp2Add (Element)

def signedBound := rootBound + 1 + (3 + BlsFp2SignBit.ARM64.StandardCall.stepBound)

theorem paired_through_sign {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {hi lo : FieldElement} (high : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some hi)
    (low : BlsFpFromBytes.reference (lowEncoding a.cpu) = some lo)
    {y : Nat × Nat} (ok : BlsFp2Sqrt.reference (rhs ⟨lo, hi⟩) = some y) :
    ∃ sa sb ev, ev.length ≤ signedBound ∧
      LinkedExecution (imageAt base) a.cpu ev sa ∧ LinkedExecution (imageAt base) b.cpu ev sb ∧
      SignedPoint base a.cpu sa ⟨lo, hi⟩ y ∧ SignedPoint base b.cpu sb ⟨lo, hi⟩ y := by
  obtain ⟨_, _, e, n, ea, eb, pa, pb⟩ := paired_through_root a b same compressed finite high low
  obtain ⟨_, ta, sa⟩ := accept_root pa ok
  obtain ⟨_, tb, sb⟩ := accept_root pb ok
  obtain ⟨_, _, _, m, fa, fb, ra, rb⟩ := paired_sign a b same sa sb
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  rw [← work] at tb
  refine ⟨_, _, _, ?_, (ea.append ta).append fa, (eb.append tb).append fb, ra, rb⟩
  simp only [List.length_append, List.length_singleton]
  exact Nat.add_le_add (Nat.add_le_add_right n 1) m

#print axioms paired_through_sign

end Crypto.BlsG2Uncompress.ARM64
