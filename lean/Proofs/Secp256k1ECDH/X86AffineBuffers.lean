import Proofs.Secp256k1ECDH.X86AffineRegions

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

/-- The affine callee's memory grants and stack geometry follow from the caller frame. -/
theorem affine_buffers {base : Val} {a : Authority} {s t : Cpu} {p : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t p) :
    Readable (PointAffine.X86_64.stackBuffer (affineEntered t)) a ∧
    Writable (PointAffine.X86_64.stackBuffer (affineEntered t)) a ∧
    Readable (PointAffine.X86_64.returnBuffer (affineEntered t)) a ∧
    Readable (PointAffine.X86_64.inputBuffer (affineEntered t)) a ∧
    Readable (PointAffine.X86_64.outputBuffer (affineEntered t)) a ∧
    Writable (PointAffine.X86_64.outputBuffer (affineEntered t)) a ∧
    (PointAffine.X86_64.stackBuffer (affineEntered t)).Disjoint
      (PointAffine.X86_64.returnBuffer (affineEntered t)) ∧
    (PointAffine.X86_64.stackBuffer (affineEntered t)).Disjoint
      (PointAffine.X86_64.inputBuffer (affineEntered t)) ∧
    (PointAffine.X86_64.stackBuffer (affineEntered t)).Disjoint
      (PointAffine.X86_64.outputBuffer (affineEntered t)) ∧
    (PointAffine.X86_64.outputBuffer (affineEntered t)).Disjoint
      (PointAffine.X86_64.returnBuffer (affineEntered t)) := by
  obtain ⟨stack, ret, input, output⟩ := affine_regions c place yes r
  rw [stack, ret, input, output]
  have within {n m : Nat} (h : n + m ≤ 1264) : n + m ≤ (frame s).bytes := h
  have sr := read_slice c.stackRead 576 336 (within (by decide))
  have sw := write_slice c.stackWrite 576 336 (within (by decide))
  have rr := read_slice c.stackRead 912 8 (within (by decide))
  have ir := read_slice c.stackRead 1048 96 (within (by decide))
  have outRead := read_slice c.stackRead 1144 64 (within (by decide))
  have ow := write_slice c.stackWrite 1144 64 (within (by decide))
  have reversed := regionSlices_disjoint (frame s) 912 8 1144 64 c.stackRead.valid
    (by decide) (within (by decide))
  exact ⟨⟨sr.valid, sr.grant⟩, ⟨sw.valid, sw.grant⟩, ⟨rr.valid, rr.grant⟩,
    ⟨ir.valid, ir.grant⟩, ⟨outRead.valid, outRead.grant⟩, ⟨ow.valid, ow.grant⟩,
    regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) (within (by decide)),
    regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) (within (by decide)),
    regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide) (within (by decide)),
    fun p hit => reversed p ⟨hit.2, hit.1⟩⟩

end Crypto.Secp256k1.ECDH.X86_64
