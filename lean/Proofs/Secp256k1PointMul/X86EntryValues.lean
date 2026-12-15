import Proofs.Secp256k1PointMul.X86EntryResources

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointAdd.X86_64 (source destination copied_limbs copied_word Copied)
open Crypto.P256.PointLoad (read_limbs_on read_written_limbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Baseline (Region)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private theorem native_limbs (m : Arm64.Memory) (p : Val) :
    readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs m p := rfl

theorem entered_point {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    copiedBase (entered s) = PointAdd.X86_64.pointAt s (input s).base := by
  obtain ⟨start, _, p, _⟩ := point_pointers c
  obtain ⟨after, _, _, copied⟩ := copy_initial c
  obtain ⟨_, _, _, _, _, x⟩ := zero_initial_x c
  obtain ⟨zFrame, _, _, middle⟩ := copy_initial_y c
  obtain ⟨_, _, _, _, _, z⟩ := zero_initial_z c
  obtain ⟨final, _, _, _, seed⟩ := entered_boundary c
  let keep := regionSlice (frame s) 760 96
  have valid : keep.Valid := regionSlice_valid _ _ _ c.stackRead.valid (by change 856 ≤ 912; decide)
  have unaffected {off width : Nat} (separated : off + width ≤ 760) p
      (shared : keep.Contains p) : ¬(regionSlice (frame s) off width).Contains p :=
    fun overlap => regionSlices_disjoint _ _ _ _ _ c.stackRead.valid separated
      (by change 856 ≤ 912; decide) p ⟨overlap, shared⟩
  have dstY : destination copyOneLayout (zeroX s) = regionSlice (frame s) 600 96 := by
    have stack : (zeroX s).regs.get .rsp = s.regs.get .rsp - 344#64 :=
      (zero_initial_x c).1.stack
    exact congrArg (fun p => (⟨p, 96⟩ : Region)) (local_base stack 32).symm
  have validY : (destination copyOneLayout (zeroX s)).Valid := by
    rw [dstY]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change 696 ≤ 912; decide)
  have stable p (hit : keep.Contains p) : (entered s).mem.read p = (copiedCPU s).mem.read p := by
    have remains := middle.outside_destination (by decide) validY p (by
      rw [dstY]
      exact unaffected (by decide) p hit)
    rw [seed, z p (unaffected (by decide) p hit), remains, x p (unaffected (by decide) p hit)]
  have external p (hit : (input s).Contains p) : (pointedCPU s).mem.read p = s.mem.read p :=
    start.outside p (fun localHit => c.frameInput p ⟨localHit, hit⟩)
  have sourceVal : (source copyInputLayout (pointedCPU s)).base = (input s).base := by
    change (pointedCPU s).regs.get .rdi + 0#64 = s.regs.get .rdi
    rw [p.point, BitVec.add_zero]
  have pointStart : (destination copyInputLayout (copiedCPU s)).base = keep.base :=
    (local_base after.stack 192).symm
  have pointFinal : (entered s).regs.get .rsp + 192#64 = keep.base := (local_base final.stack 192).symm
  have stableCells p (h : keep.Contains p) :
      (byteView (entered s).mem).cells p = (byteView (copiedCPU s).mem).cells p := by
    simp [byteView, Arm64.Memory.ofFn, stable p h]
  have outsideCells p (h : (input s).Contains p) :
      (byteView (pointedCPU s).mem).cells p = (byteView s.mem).cells p := by
    simp [byteView, Arm64.Memory.ofFn, external p h]
  have limbs (i : Fin 3) :
      readLimbs (byteView (entered s).mem) (keep.base + BitVec.ofNat 64 (32 * i.val)) =
        readLimbs (byteView s.mem) ((input s).base + BitVec.ofNat 64 (32 * i.val)) := by
    have fits : 32 * i.val + 32 ≤ 96 := by have := i.isLt; omega
    have move := copied_limbs copyInputLayout _ _ copied.effects i
    rw [pointStart, sourceVal] at move
    exact (read_limbs_on valid stableCells _ fits).trans
      (move.trans (read_limbs_on c.inputRead.valid outsideCells _ fits))
  have a := limbs 0
  have b := limbs 1
  have d := limbs 2
  unfold copiedBase PointAdd.X86_64.pointAt
  rw [pointFinal]
  change readLimbs (byteView (entered s).mem) (keep.base + 0#64) = _ at a
  rw [BitVec.add_zero] at a
  change readLimbs (byteView (entered s).mem) (keep.base + 32#64) = _ at b
  change readLimbs (byteView (entered s).mem) (keep.base + 64#64) = _ at d
  simp only [show BitVec.ofNat 64 (32 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero] at a
  rw [a, b, d]
  rfl

end Crypto.Secp256k1.PointMul.X86_64
