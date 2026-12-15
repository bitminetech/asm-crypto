import Proofs.Secp256k1ECDH.X86AffineInput

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside disjoint_subsets)
open Crypto.Secp256k1.ModPow.X86_64 (Readable)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

/-- Affine table permissions and separation follow from the outer call's table geometry. -/
theorem affine_table_authorities {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t q) :
    Readable (PointAffine.X86_64.modulusTable (affineBase base)) a ∧
    Readable (PointAffine.X86_64.exponentTable (affineBase base)) a ∧
    (PointAffine.X86_64.stackBuffer (affineEntered t)).Disjoint (PointAffine.X86_64.modulusTable (affineBase base)) ∧
    (PointAffine.X86_64.stackBuffer (affineEntered t)).Disjoint (PointAffine.X86_64.exponentTable (affineBase base)) ∧
    (PointAffine.X86_64.outputBuffer (affineEntered t)).Disjoint (PointAffine.X86_64.modulusTable (affineBase base)) ∧
    (PointAffine.X86_64.outputBuffer (affineEntered t)).Disjoint (PointAffine.X86_64.exponentTable (affineBase base)) := by
  obtain ⟨stack, _, _, output⟩ := affine_regions c place yes r
  obtain ⟨table, exp⟩ := affine_tables base
  rw [stack, output, table, exp]
  have tr := read_slice c.tableRead 0 104 (by change 104 ≤ 400; decide)
  have er := read_slice c.tableRead 336 32 (by change 368 ≤ 400; decide)
  have frameInside (off n : Nat) (fit : off + n ≤ 1264) :=
    regionSlice_inside (frame s) off n c.stackRead.valid fit
  have tableInside (off n : Nat) (fit : off + n ≤ 400) :=
    regionSlice_inside (constants base) off n c.tableRead.valid fit
  exact ⟨⟨tr.valid, tr.grant⟩, ⟨er.valid, er.grant⟩,
    disjoint_subsets c.frameTable (frameInside 576 336 (by decide)) (tableInside 0 104 (by decide)),
    disjoint_subsets c.frameTable (frameInside 576 336 (by decide)) (tableInside 336 32 (by decide)),
    disjoint_subsets c.frameTable (frameInside 1144 64 (by decide)) (tableInside 0 104 (by decide)),
    disjoint_subsets c.frameTable (frameInside 1144 64 (by decide)) (tableInside 336 32 (by decide))⟩

end Crypto.Secp256k1.ECDH.X86_64
