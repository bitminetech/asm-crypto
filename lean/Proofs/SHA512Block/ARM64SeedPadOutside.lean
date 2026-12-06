import Proofs.SHA512Block.ARM64SeedPadHashFrame

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (cells_write8_outside write64_cells_outside)
open Crypto.Reference.SHA512Block (Word)

private theorem afterPadSlot (p buffer : Word) (n : Nat) (slot : n ≤ 120)
    (far : 128 ≤ (p - buffer).toNat) : 8 ≤ (p - (buffer + BitVec.ofNat 64 n)).toNat := by
  have eq : p - (buffer + BitVec.ofNat 64 n) = (p - buffer) - BitVec.ofNat 64 n := by
    simp [BitVec.sub_sub]
  rw [eq, BitVec.toNat_sub]
  have valid : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [valid]
  have fit := (p - buffer).isLt
  have modEq : (2 ^ 64 - n + (p - buffer).toNat) % 2 ^ 64 = (p - buffer).toNat - n := by
    rw [show 2 ^ 64 - n + (p - buffer).toNat = ((p - buffer).toNat - n) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [modEq]
  omega

set_option maxRecDepth 8192 in
theorem seedPad_keepsOutside (s : Arm64.State) (inv : SeedPadPlacement s)
    (p : Word) (far : 128 ≤ (p - s.readReg64 .x21).toNat) :
    (finalPadLength s).mem.cells p = s.mem.cells p := by
  let marked := markerRun s
  let zeroed := seedZeroPrefix marked 95
  let skipped := finalPadSkipped s
  have first := seedMarker_effect s inv.marker
  have loop := seedZeroPrefix_effect marked first.cursor inv.zero 95 (by decide)
  have finish := zeroTest_effect zeroed ⟨128, by decide⟩ loop.cursor
  have markedOutside : 128 ≤ (p - marked.readReg64 .x21).toNat := by rw [show marked.readReg64 .x21 = _ from first.buffer]; exact far
  have markerKept : marked.mem.cells p = s.mem.cells p := by
    rw [show marked.mem = _ from first.memory]
    apply cells_write8_outside
    intro same
    have away := afterPadSlot p (s.readReg64 .x21) 32 (by decide) far
    rw [show BitVec.ofNat 64 32 = 32#64 from rfl, same, BitVec.sub_self] at away
    exact (by decide : ¬8 ≤ (0#64).toNat) away
  have result : (finalPadRun s).mem = zeroed.mem := finish.mem
  have zeroKept : (finalPadRun s).mem.cells p = marked.mem.cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) result).trans (loop.outside p (.inr markedOutside))
  have control := padControl s inv
  have skip := seedSkip_effect (finalPadRun s) control.count
  have ptr : skipped.readReg64 .x21 = s.readReg64 .x21 := skip.buffer.trans control.buffer
  have off (n : Nat) (bound : n ≤ 120) :
      8 ≤ (p - (skipped.readReg64 .x21 + BitVec.ofNat 64 n)).toNat := by
    rw [ptr]
    exact afterPadSlot p (s.readReg64 .x21) n bound far
  have len := seedLength_effect skipped inv.length
  have last : (finalPadLength s).mem.cells p = skipped.mem.cells p := by
    rw [show (finalPadLength s).mem = _ from len.memory,
      write64_cells_outside _ _ _ _ (off 120 (by decide)),
      write64_cells_outside _ _ _ _ (off 112 (by decide))]
  exact last.trans ((congrArg (fun m : Arm64.Memory => m.cells p) skip.memory).trans
    (zeroKept.trans markerKept))

end Crypto.SHA512Block.ARM64
