import Proofs.Secp256k1PointMul.RISCVEntryResources

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination copied_limbs copied_word Copied)
open Crypto.P256.PointLoad (read_limbs_on read_written_limbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Baseline (Region)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private theorem native_limbs (m : Arm64.Memory) (p : Addr) :
    readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs m p := rfl

theorem entered_point {base : Addr} {s : CPU} (c : Invocation base s) :
    copiedBase (entered s) = PointAdd.RISCV64.pointAt s (input s).base := by
  obtain ⟨start, _, p, _⟩ := point_pointers c
  obtain ⟨after, _, _, copied⟩ := copy_initial c
  obtain ⟨_, _, _, _, _, x⟩ := zero_initial_x c
  obtain ⟨zFrame, _, _, middle⟩ := copy_initial_y c
  obtain ⟨_, _, _, _, _, z⟩ := zero_initial_z c
  obtain ⟨final, _, _, _, seed⟩ := entered_boundary c
  let keep := regionSlice (frame s) 784 96
  have valid : keep.Valid := regionSlice_valid _ _ _ c.stackRead.valid (by change 880 ≤ 992; decide)
  have unaffected {off width : Nat} (separated : off + width ≤ 784) p
      (shared : keep.Contains p) : ¬(regionSlice (frame s) off width).Contains p :=
    fun overlap => regionSlices_disjoint _ _ _ _ _ c.stackRead.valid separated
      (by change 880 ≤ 992; decide) p ⟨overlap, shared⟩
  have dstY : destination copyOneLayout (zeroX s) = regionSlice (frame s) 624 96 := by
    have stack : (zeroX s).reg 2#5 = s.reg 2#5 - 400#64 :=
      (zero_initial_x c).1.stack
    exact congrArg (fun p => (⟨p, 96⟩ : Region)) (local_base stack 32).symm
  have validY : (destination copyOneLayout (zeroX s)).Valid := by
    rw [dstY]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change 720 ≤ 992; decide)
  have stable p (hit : keep.Contains p) : (entered s).mem.cells p = (copiedCPU s).mem.cells p := by
    have remains := middle.outside_destination (by decide) validY p (by
      rw [dstY]
      exact unaffected (by decide) p hit)
    rw [seed, z p (unaffected (by decide) p hit), remains, x p (unaffected (by decide) p hit)]
  have external p (hit : (input s).Contains p) : (pointedCPU s).mem.cells p = s.mem.cells p :=
    start.outside p (fun localHit => c.frameInput p ⟨localHit, hit⟩)
  have sourceAddr : (source copyInputLayout (pointedCPU s)).base = (input s).base := by
    change (pointedCPU s).reg 10#5 + 0#64 = s.reg 10#5
    rw [p.point, BitVec.add_zero]
  have pointStart : (destination copyInputLayout (copiedCPU s)).base = keep.base :=
    (local_base after.stack 192).symm
  have pointFinal : (entered s).reg 2#5 + 192#64 = keep.base := (local_base final.stack 192).symm
  have limbs (i : Fin 3) :
      readLimbs (entered s).mem (keep.base + BitVec.ofNat 64 (32 * i.val)) =
        readLimbs s.mem ((input s).base + BitVec.ofNat 64 (32 * i.val)) := by
    have fits : 32 * i.val + 32 ≤ 96 := by have := i.isLt; omega
    have move := copied_limbs copyInputLayout _ _ copied.wrote i
    rw [pointStart, sourceAddr] at move
    exact (read_limbs_on valid stable _ fits).trans
      (move.trans (read_limbs_on c.inputRead.valid external _ fits))
  have a := limbs 0
  have b := limbs 1
  have d := limbs 2
  unfold copiedBase PointAdd.RISCV64.pointAt
  rw [pointFinal]
  change readLimbs (entered s).mem (keep.base + 0#64) = _ at a
  rw [BitVec.add_zero] at a
  change readLimbs (entered s).mem (keep.base + 32#64) = _ at b
  change readLimbs (entered s).mem (keep.base + 64#64) = _ at d
  simp only [show BitVec.ofNat 64 (32 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero] at a
  rw [a, b, d]
  rfl

end Crypto.Secp256k1.PointMul.RISCV64
