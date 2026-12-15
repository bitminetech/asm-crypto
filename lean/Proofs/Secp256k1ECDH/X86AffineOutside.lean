import Proofs.Secp256k1ECDH.X86AffineReady

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (regionSlice_inside)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- The affine return preserves every byte outside the outer public-key frame. -/
theorem affine_return_outside {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (result : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint)
    (p : Val) (away : ¬(frame s).Contains p) : out.mem.read p = s.mem.read p := by
  obtain ⟨stack, _, _, output⟩ := affine_regions c place yes mul
  have noStack : ¬(PointAffine.X86_64.stackBuffer (affineEntered t)).Contains p := by
    rw [stack]
    exact fun hit => away (regionSlice_inside _ 576 336 c.stackRead.valid (by change 912 ≤ 1264; decide) p hit)
  have noOut : ¬(PointAffine.X86_64.outputBuffer (affineEntered t)).Contains p := by
    rw [output]
    exact fun hit => away (regionSlice_inside _ 1144 64 c.stackRead.valid (by change 1208 ≤ 1264; decide) p hit)
  have same := affine_entry_outside c place yes mul p away
  simp only [byteView, Arm64.Memory.ofFn] at same
  have reads : (affineEntered t).mem.read p = s.mem.read p := by simpa using same
  exact (result.outside p noStack noOut).trans reads

end Crypto.Secp256k1.ECDH.X86_64
