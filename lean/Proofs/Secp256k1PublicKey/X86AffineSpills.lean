import Proofs.Secp256k1PublicKey.X86AffineOutside

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.P256.PointLoad.X86_64 (view_cells)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

theorem slice_spills {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s)
    (off n : Nat) (fits : off + n ≤ 1216) :
    (regionSlice (frame s) off n).Disjoint (spills s) :=
  regionSlices_disjoint _ _ _ _ _ c.stackRead.valid fits (by change 1264 ≤ 1264; decide)

/-- Both child calls and the scalar setup preserve the caller's saved registers. -/
theorem affine_return_spills {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (result : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint)
    (p : Val) (spill : (spills s).Contains p) :
    (byteView out.mem).cells p = (byteView (framed s).mem).cells p := by
  have no (off n : Nat) (fits : off + n ≤ 1216) : ¬(regionSlice (frame s) off n).Contains p :=
    fun hit => slice_spills c off n fits p ⟨hit, spill⟩
  obtain ⟨af, _, _, ao⟩ := affine_regions c place yes mul
  obtain ⟨mf, _, _, _, mo⟩ := child_regions c place yes
  have affineStep := result.outside p (by rw [af]; exact no 576 336 (by decide))
    (by rw [ao]; exact no 1144 64 (by decide))
  have mulStep := mul.outside p (by rw [mf]; exact no 0 912 (by decide))
    (by rw [mo]; exact no 1048 96 (by decide))
  have slotValid := regionSlice_valid _ 912 8 c.stackRead.valid (by change 920 ≤ 1264; decide)
  have delta := caller_outside_delta _ slotValid p (no 912 8 (by decide))
  have affineCall : (byteView (affineEntered t).mem).cells p = (byteView t.mem).cells p := by
    rw [(enter_affine c place yes mul).memory, call_stack (mul_return_stack c place yes mul), byteView_write64]
    exact write64_cells_outside _ _ _ _ delta
  have mulCall : (byteView (mulEntered s).mem).cells p = (byteView (mulPrepared s).mem).cells p := by
    rw [(enter_mul c place yes).memory, call_stack (prepare_mul c yes).stack, byteView_write64]
    exact write64_cells_outside _ _ _ _ delta
  obtain ⟨scalar, gen, unit⟩ := setup_memory_frames c yes
  have setup : (byteView (mulPrepared s).mem).cells p = (byteView (tested s).mem).cells p :=
    (unit p (no 1016 32 (by decide))).trans ((gen p (no 952 64 (by decide))).trans
      (scalar p (no 920 32 (by decide))))
  have gate : (tested s).mem = (framed s).mem := (native_gate c).memory.trans (enter_native c).memory
  rw [← gate]
  exact (view_cells _ _ p affineStep).trans (affineCall.trans ((view_cells _ _ p mulStep).trans (mulCall.trans setup)))

end Crypto.Secp256k1.PublicKey.X86_64
