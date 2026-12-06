import Proofs.SHA512Block.ARM64SeedFinalBody

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded cells_write8_outside write64_cells_outside)
open Crypto.Reference.SHA512Block (Word)

private theorem translatedDistance (a b c : Word) : a + b - (a + c) = b - c := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    _ = (a + -a) + (b + -c) := by ac_rfl
    _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]

private theorem belowPadBuffer (root : Word) (slot : Fin 64) (offset : Nat) (limit : offset ≤ 128) :
    128 ≤ (root + BitVec.ofNat 64 slot.val - (root + 72#64 + BitVec.ofNat 64 offset)).toNat := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add,
    translatedDistance, BitVec.toNat_sub]
  have a : (BitVec.ofNat 64 slot.val).toNat = slot.val := Nat.mod_eq_of_lt (by have := slot.isLt; omega)
  have b : (BitVec.ofNat 64 (72 + offset)).toNat = 72 + offset := Nat.mod_eq_of_lt (by omega)
  rw [a, b, Nat.mod_eq_of_lt (by have := slot.isLt; omega)]
  have := slot.isLt
  omega

private theorem padMarker_keepsHash (s : Arm64.State) (inv : SeedMarkerGrants s)
    (buffer : s.readReg64 .x21 = s.readReg64 .x19 + 72#64) (j : Fin 64) :
    let p := s.readReg64 .x19 + BitVec.ofNat 64 j.val
    (markerRun s).mem.cells p = s.mem.cells p := by
  let p := s.readReg64 .x19 + BitVec.ofNat 64 j.val
  have effect := seedMarker_effect s inv
  rw [show (markerRun s).mem = _ from effect.memory]
  apply cells_write8_outside
  intro sameAt
  have gap := belowPadBuffer (s.readReg64 .x19) j 32 (by decide)
  rw [← buffer, show BitVec.ofNat 64 32 = 32#64 from rfl, sameAt, BitVec.sub_self] at gap
  exact (by decide : ¬128 ≤ (0#64).toNat) gap

set_option maxRecDepth 8192 in
private theorem padZeros_keepsHash (s : Arm64.State) (inv : SeedPadPlacement s)
    (buffer : s.readReg64 .x21 = s.readReg64 .x19 + 72#64) (j : Fin 64) :
    let p := s.readReg64 .x19 + BitVec.ofNat 64 j.val
    (finalPadRun s).mem.cells p = (markerRun s).mem.cells p := by
  let p := s.readReg64 .x19 + BitVec.ofNat 64 j.val
  let marked := markerRun s
  let zeroed := seedZeroPrefix marked 95
  have first := seedMarker_effect s inv.marker
  have loop := seedZeroPrefix_effect marked first.cursor inv.zero 95 (by decide)
  have finish := zeroTest_effect zeroed ⟨128, by decide⟩ loop.cursor
  have result : (finalPadRun s).mem = zeroed.mem := finish.mem
  have gap : 128 ≤ (p - marked.readReg64 .x21).toNat := by
    rw [show marked.readReg64 .x21 = _ from first.buffer, buffer]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using belowPadBuffer (s.readReg64 .x19) j 0 (by decide)
  exact (congrArg (fun mem : Arm64.Memory => mem.cells p) result).trans (loop.outside p (.inr gap))

set_option maxRecDepth 8192 in
theorem finalPad_keepsHash (s : Arm64.State) (inv : SeedPadPlacement s)
    (buffer : s.readReg64 .x21 = s.readReg64 .x19 + 72#64) (j : Fin 64) :
    let p := s.readReg64 .x19 + BitVec.ofNat 64 j.val
    (finalPadLength s).mem.cells p = s.mem.cells p := by
  let p := s.readReg64 .x19 + BitVec.ofNat 64 j.val
  let skipped := finalPadSkipped s
  have control := padControl s inv
  have skip := seedSkip_effect (finalPadRun s) control.count
  have begin := (padZeros_keepsHash s inv buffer j).trans (padMarker_keepsHash s inv.marker buffer j)
  have ptr : skipped.readReg64 .x21 = s.readReg64 .x19 + 72#64 :=
    skip.buffer.trans (control.buffer.trans buffer)
  have len := seedLength_effect skipped inv.length
  have outside (n : Nat) (fits : n ≤ 128) : 8 ≤ (p - (skipped.readReg64 .x21 + BitVec.ofNat 64 n)).toNat := by
    rw [ptr]
    exact (by decide : 8 ≤ 128).trans (belowPadBuffer (s.readReg64 .x19) j n fits)
  have pieces : (finalPadLength s).mem.cells p = skipped.mem.cells p := by
    rw [show (finalPadLength s).mem = _ from len.memory,
      write64_cells_outside _ _ _ _ (outside 120 (by decide)),
      write64_cells_outside _ _ _ _ (outside 112 (by decide))]
  exact pieces.trans ((congrArg (fun m : Arm64.Memory => m.cells p) skip.memory).trans begin)

private theorem compressionInputs (t : Arm64.State) :
    let out := runDecoded [compressionBL] (runDecoded compressionArgs t)
    out.readReg64 .x0 = t.readReg64 .x19 ∧ out.mem = t.mem := by
  simp (config := {decide := true}) [compressionArgs, seedCallCode, compressionBL, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execMoveWide,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
theorem finalBlockEntry_hashCells (s : Arm64.State) (inv : SeedPadPlacement s)
    (buffer : s.readReg64 .x21 = s.readReg64 .x19 + 72#64) :
    (finalBlockEntry s).readReg64 .x0 = s.readReg64 .x19 ∧
    ∀ j : Fin 64, (finalBlockEntry s).mem.cells (s.readReg64 .x19 + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.readReg64 .x19 + BitVec.ofNat 64 j.val) := by
  have args := compressionInputs (finalPadLength s)
  refine ⟨args.1.trans (finalPadLength_pointers s inv).1, ?_⟩
  intro j
  exact (congrArg (fun mem : Arm64.Memory => mem.cells (s.readReg64 .x19 + BitVec.ofNat 64 j.val)) args.2).trans
    (finalPad_keepsHash s inv buffer j)

end Crypto.SHA512Block.ARM64
