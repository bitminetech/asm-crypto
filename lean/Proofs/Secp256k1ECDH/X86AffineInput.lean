import Proofs.Secp256k1ECDH.X86AffineTables
import Proofs.Secp256k1PointAffine.X86Result

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

/-- The affine call receives the exact point produced by multiplication. -/
theorem affine_input {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t q) :
    PointAdd.X86_64.pointAt (affineEntered t) (PointAffine.X86_64.inputBuffer (affineEntered t)).base =
      PointMul.X86_64.residues q := by
  obtain ⟨_, _, input, _⟩ := affine_regions c place yes r
  obtain ⟨_, _, _, _, dst⟩ := child_regions c place yes
  have e := enter_affine c place yes r
  have sp := mul_return_stack c place yes r
  have validInput := regionSlice_valid _ 1048 96 c.stackRead.valid (by change 1144 ≤ 1264; decide)
  have validSlot := regionSlice_valid _ 912 8 c.stackRead.valid (by change 920 ≤ 1264; decide)
  have apart := regionSlices_disjoint (frame s) 912 8 1048 96 c.stackRead.valid
    (by decide) (by change 1144 ≤ 1264; decide)
  have same (p : Val) (inside : (regionSlice (frame s) 1048 96).Contains p) :
      (byteView (affineEntered t).mem).cells p = (byteView t.mem).cells p := by
    have out : ¬(regionSlice (frame s) 912 8).Contains p := fun hit => apart p ⟨hit, inside⟩
    have away := caller_outside_delta _ validSlot p out
    rw [e.memory, call_stack sp, byteView_write64]
    exact write64_cells_outside _ _ _ _ away
  have x := read_limbs_on validInput same 0 (by change 32 ≤ 96; decide)
  have y := read_limbs_on validInput same 32 (by change 64 ≤ 96; decide)
  have z := read_limbs_on validInput same 64 (by change 96 ≤ 96; decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
  have data := r.value
  rw [dst] at data
  rw [input]
  unfold PointAdd.X86_64.pointAt at data ⊢
  rw [x, y, z]
  exact data

private theorem read_view (m : Mem) (p : Val) : Crypto.P256.ModMul.X86_64.readLimbs m p =
    Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [Crypto.P256.ModMul.X86_64.readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs,
    Crypto.X86_64.byteView_read64]

/-- The multiplied point's three affine-input residues are canonical. -/
theorem affine_canonical {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t q) :
    ∀ i : Fin 3, PointAffine.X86_64.inputValue (affineEntered t) i < PointAffine.prime := by
  intro i
  let area := (PointAffine.X86_64.inputBuffer (affineEntered t)).base
  have h := affine_input c place yes r
  have x : (Crypto.P256.ModAdd.ARM64.readLimbs (byteView (affineEntered t).mem) area).value = q.x.raw.val :=
    congrArg PointAdd.Point.x h
  have y : (Crypto.P256.ModAdd.ARM64.readLimbs (byteView (affineEntered t).mem) (area + 32#64)).value = q.y.raw.val :=
    congrArg PointAdd.Point.y h
  have z : (Crypto.P256.ModAdd.ARM64.readLimbs (byteView (affineEntered t).mem) (area + 64#64)).value = q.z.raw.val :=
    congrArg PointAdd.Point.z h
  have inds : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  unfold PointAffine.X86_64.inputValue
  rw [read_view]
  rcases inds with i0 | i1 | i2
  · rw [i0]
    change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView (affineEntered t).mem) (area + 0#64)).value < _
    rw [BitVec.add_zero, x]
    exact q.x.lt
  · rw [i1]
    change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView (affineEntered t).mem) (area + 32#64)).value < _
    rw [y]
    exact q.y.lt
  · rw [i2]
    change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView (affineEntered t).mem) (area + 64#64)).value < _
    rw [z]
    exact q.z.lt

end Crypto.Secp256k1.ECDH.X86_64
