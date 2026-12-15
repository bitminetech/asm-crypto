import Proofs.Secp256k1PointMul.RISCVEntryValues

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination copied_word Copied)
open Crypto.P256.PointLoad (read_limbs_on read_written_limbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.Baseline (Region)

attribute [local irreducible] execute

set_option maxRecDepth 18000
set_option maxHeartbeats 800000

private theorem zero_words (m : Arm64.Memory) (p : Addr) :
    (readLimbs (writeWords m p (fun _ => 0#64) 4) p).value = 0 := by
  let words : Crypto.P256.ModAdd.Words := ⟨0,0,0,0⟩
  have same : (fun _ : Nat => (0#64 : Addr)) = Crypto.P256.ModAdd.ARM64.wordAt words := by
    funext i
    unfold words Crypto.P256.ModAdd.ARM64.wordAt
    split <;> rfl
  rw [same]
  change (Crypto.P256.ModAdd.ARM64.readLimbs (Crypto.P256.ModAdd.ARM64.writeLimbs m p words) p).value = words.value
  exact congrArg (·.value) (read_written_limbs m p words)

private theorem copied_one {s t : CPU} (c : Copied copyOneLayout s t 4) :
    readLimbs t.mem (destination copyOneLayout t).base = readLimbs s.mem (source copyOneLayout s).base := by
  have w0 := copied_word copyOneLayout s t c 0 (by decide) (by decide)
  have w1 := copied_word copyOneLayout s t c 1 (by decide) (by decide)
  have w2 := copied_word copyOneLayout s t c 2 (by decide) (by decide)
  have w3 := copied_word copyOneLayout s t c 3 (by decide) (by decide)
  simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at w0
  unfold readLimbs
  rw [w0, w1, w2, w3]

theorem entered_infinity {base : Addr} {s : CPU} (c : Invocation base s) :
    accumulator (entered s) = residues infinity := by
  obtain ⟨prior, _, _, _⟩ := copy_initial c
  obtain ⟨xFrame, _, refs, _, left, _⟩ := zero_initial_x c
  obtain ⟨yFrame, _, _, middle⟩ := copy_initial_y c
  obtain ⟨zFrame, _, _, _, right, zOutside⟩ := zero_initial_z c
  obtain ⟨final, _, _, _, seed⟩ := entered_boundary c
  let xr := regionSlice (frame s) 592 32
  let yr := regionSlice (frame s) 624 32
  have validX : xr.Valid := regionSlice_valid _ _ _ c.stackRead.valid (by change 624 ≤ 992; decide)
  have validY : yr.Valid := regionSlice_valid _ _ _ c.stackRead.valid (by change 656 ≤ 992; decide)
  have targetY : destination copyOneLayout (zeroX s) = regionSlice (frame s) 624 96 :=
    congrArg (fun p => (⟨p, 96⟩ : Region)) (local_base xFrame.stack 32).symm
  have wideY : (destination copyOneLayout (zeroX s)).Valid := by
    rw [targetY]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change 720 ≤ 992; decide)
  have xStable p (inside : xr.Contains p) : (entered s).mem.cells p = (zeroX s).mem.cells p := by
    have separY : xr.Disjoint (regionSlice (frame s) 624 96) :=
      regionSlices_disjoint _ 592 32 624 96 c.stackRead.valid (by decide) (by change 720 ≤ 992; decide)
    have separZ : xr.Disjoint (regionSlice (frame s) 656 32) :=
      regionSlices_disjoint _ 592 32 656 32 c.stackRead.valid (by decide) (by change 688 ≤ 992; decide)
    have kept := middle.outside_destination (by decide) wideY p (by rw [targetY]; exact fun hit => separY p ⟨inside,hit⟩)
    rw [seed, zOutside p (fun hit => separZ p ⟨inside,hit⟩), kept]
  have yStable p (inside : yr.Contains p) : (entered s).mem.cells p = (oneY s).mem.cells p := by
    have separZ : yr.Disjoint (regionSlice (frame s) 656 32) :=
      regionSlices_disjoint _ 624 32 656 32 c.stackRead.valid (by decide) (by change 688 ≤ 992; decide)
    rw [seed, zOutside p (fun hit => separZ p ⟨inside,hit⟩)]
  have xBase : xr.base = (entered s).reg 2#5 := by
    simpa only [BitVec.add_zero] using local_base final.stack 0
  have yBase : yr.base = (entered s).reg 2#5 + 32#64 := local_base final.stack 32
  have initX : xr.base = (copiedCPU s).reg 2#5 := by
    simpa only [BitVec.add_zero] using local_base prior.stack 0
  have initY : (destination copyOneLayout (oneY s)).base = yr.base := (local_base yFrame.stack 32).symm
  have initSrcY : (source copyOneLayout (zeroX s)).base = (tableAt base).base + 40#64 := by
    change (zeroX s).reg 27#5 + 40#64 = _
    rw [refs.pool]
  have originZ : (entered s).reg 2#5 = (oneY s).reg 2#5 := final.stack.trans yFrame.stack.symm
  have xValue : (readLimbs (entered s).mem ((entered s).reg 2#5)).value = infinity.x.raw.val := by
    have held := read_limbs_on validX xStable 0 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at held
    have xActual : readLimbs (entered s).mem xr.base = readLimbs (zeroX s).mem xr.base := held
    rw [← xBase, xActual, initX, left]
    exact zero_words _ _
  have yValue : (readLimbs (entered s).mem ((entered s).reg 2#5 + 32#64)).value = infinity.y.raw.val := by
    have held := read_limbs_on validY yStable 0 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at held
    have cp := copied_one middle.wrote
    rw [initY, initSrcY] at cp
    have tbl := read_limbs_on c.table.valid
      (fun p inside => xFrame.outside p (fun hits => c.frameTable p ⟨hits, inside⟩))
      40 (by change 72 ≤ 304; decide)
    have yActual : readLimbs (entered s).mem yr.base = readLimbs (oneY s).mem yr.base := held
    have tb : readLimbs (zeroX s).mem ((tableAt base).base + 40#64) =
        readLimbs s.mem ((tableAt base).base + 40#64) := tbl
    rw [← yBase, yActual, cp, tb]
    exact c.tableOne
  have zValue : (readLimbs (entered s).mem ((entered s).reg 2#5 + 64#64)).value = infinity.z.raw.val := by
    rw [seed, originZ, right]
    exact zero_words _ _
  unfold accumulator PointAdd.RISCV64.pointAt residues PointAdd.RISCV64.residues
  rw [xValue, yValue, zValue]

end Crypto.Secp256k1.PointMul.RISCV64
