import Proofs.Secp256k1ECDH.X86AffineBuffers

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.P256.PointLoad.X86_64 (view_cells)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

/-- All memory outside the outer frame survives multiplication and affine call entry. -/
theorem affine_entry_outside {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t q) (p : Val) (outside : ¬(frame s).Contains p) :
    (byteView (affineEntered t).mem).cells p = (byteView s.mem).cells p := by
  have e := enter_affine c place yes r
  have sp := mul_return_stack c place yes r
  obtain ⟨fr, _, _, _, dst⟩ := child_regions c place yes
  have frameAway : ¬(PointMul.X86_64.frame (mulEntered s)).Contains p := by
    rw [fr]
    exact fun hit => outside (regionSlice_inside _ 0 912 c.stackRead.valid (by change 912 ≤ 1264; decide) p hit)
  have outAway : ¬(PointMul.X86_64.output (mulEntered s)).Contains p := by
    rw [dst]
    exact fun hit => outside (regionSlice_inside _ 1048 96 c.stackRead.valid (by change 1144 ≤ 1264; decide) p hit)
  have slotValid := regionSlice_valid _ 912 8 c.stackRead.valid (by change 920 ≤ 1264; decide)
  have slotAway : ¬(regionSlice (frame s) 912 8).Contains p :=
    fun hit => outside (regionSlice_inside _ 912 8 c.stackRead.valid (by change 920 ≤ 1264; decide) p hit)
  have away := caller_outside_delta _ slotValid p slotAway
  rw [e.memory, call_stack sp, byteView_write64]
  exact (write64_cells_outside _ _ _ _ away).trans
    ((view_cells _ _ p (r.outside p frameAway outAway)).trans (mul_entry_outside c place yes p outside))

end Crypto.Secp256k1.ECDH.X86_64
