import Proofs.P256ECDH.X86AffineAuthorities

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint frame_base_end)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

/-- The nested affine call has its ABI stack capacity and alignment. -/
theorem affine_stack_geometry {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t q) :
    304 ≤ ((affineEntered t).regs.get .rsp).toNat ∧
    ((affineEntered t).regs.get .rsp).toNat % 16 = 8 := by
  have e := enter_affine c place yes r
  have sp := mul_return_stack c place yes r
  have addr : (affineEntered t).regs.get .rsp = s.regs.get .rsp - 352#64 := by
    rw [e.stack, sp]
    bv_omega
  constructor
  · rw [addr]
    have endEq := frame_base_end (s.regs.get .rsp) 352 (by have := place.stackAvailable; omega)
    change (s.regs.get .rsp - 352#64).toNat + 352 = _ at endEq
    have := place.stackAvailable
    omega
  · rw [addr, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, place.aligned]
    decide

/-- The affine callee writes its first output only after reading the disjoint second input. -/
theorem affine_ordered_reads {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t q) :
    (Crypto.HMACSHA256.regionSlice (PointAffine.X86_64.outputBuffer (affineEntered t)) 0 32).Disjoint
      (Crypto.HMACSHA256.regionSlice (PointAffine.X86_64.inputBuffer (affineEntered t)) 32 32) := by
  obtain ⟨_, _, input, output⟩ := affine_regions c place yes r
  obtain ⟨_, _, _, inputRead, outputRead, _, _⟩ := affine_buffers c place yes r
  have apart := regionSlices_disjoint (frame s) 1048 96 1144 64 c.stackRead.valid
    (by decide) (by change 1208 ≤ 1264; decide)
  intro p hit
  have o := regionSlice_inside _ 0 32 outputRead.extent (by change 32 ≤ 64; decide) p hit.1
  have i := regionSlice_inside _ 32 32 inputRead.extent (by change 64 ≤ 96; decide) p hit.2
  rw [input] at i
  rw [output] at o
  exact apart p ⟨i, o⟩

end Crypto.P256.ECDH.X86_64
