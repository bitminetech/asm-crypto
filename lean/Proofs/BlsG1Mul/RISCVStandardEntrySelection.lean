import Proofs.BlsG1Mul.RISCVStandardEntryWorkspace

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (pointRegion)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsFp12Conjugate (slice_inside)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure EntryInputs (s : CPU) : Prop where
  pointRead : Readable s.mem (pointRegion (s.reg 10#5))
  scalarRead : Readable s.mem (⟨s.reg 11#5, 32⟩ : Region)
  pointAligned : (s.reg 10#5).toNat % 8 = 0
  scalarAligned : (s.reg 11#5).toNat % 8 = 0
  pointAway : (entryStack s).Disjoint (pointRegion (s.reg 10#5))
  scalarAway : (entryStack s).Disjoint (⟨s.reg 11#5, 32⟩ : Region)

theorem captured_selection (s : CPU) {events}
    (path : Replay (imagesAt s) s events (captured s))
    (stack : (captured s).reg 2#5 = s.reg 2#5 - 544#64)
    (point : (captured s).reg 20#5 = s.reg 10#5)
    (scalar : (captured s).reg 18#5 = s.reg 11#5)
    (valid : (entryStack s).Valid) (res : EntryInputs s) :
    SelectionResources (captured s) := by
  have pt : inputRegion (captured s) = pointRegion (s.reg 10#5) := by
    unfold inputRegion pointRegion
    rw [point]
  have sc : scalarRegion (captured s) = (⟨s.reg 11#5, 32⟩ : Region) := by
    unfold scalarRegion
    rw [scalar]
  have inside (p) (hit : (activeStack (captured s)).Contains p) : (entryStack s).Contains p := by
    rw [core_slice s (captured s) stack] at hit
    exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide) p hit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sc]; exact readable_preserved s s (captured s) _ path res.scalarRead
  · rw [scalar]; exact res.scalarAligned
  · rw [pt]; exact readable_preserved s s (captured s) _ path res.pointRead
  · rw [point]; exact res.pointAligned
  · rw [pt]; intro p both; exact res.pointAway p ⟨inside p both.1, both.2⟩
  · rw [sc]; intro p both; exact res.scalarAway p ⟨inside p both.1, both.2⟩

#print axioms captured_selection
end Crypto.BlsG1Mul.Standard.RISCV64
