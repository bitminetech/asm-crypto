import Proofs.P256PublicKey.ARMSerializeFrame

namespace Crypto.P256.PublicKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset read8_of_cell read8_write8)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

theorem status_done (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x0 0 0] s = (s.writeReg64 .x0 0).advancePC := by
  rfl

theorem serialized_memory (t : State) : (serialized t).mem = (yState t).mem := by
  unfold serialized
  rw [status_done]
  rfl

theorem encoded_output {base : BitVec 64} {s t : State} {xy : Nat × Nat}
    (c : Entry base s) (ready : AffineReady base s t xy) (g : SerializeRights t) (i : Fin 65) :
    (serialized t).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = ((encode xy).get i).toBitVec := by
  rw [serialized_memory]
  have xFit : 1 + 32 ≤ (output s).bytes := by change 33 ≤ 65; decide
  have yFit : 33 + 32 ≤ (output s).bytes := by change 65 ≤ 65; decide
  have tagFit : 0 + 1 ≤ (output s).bytes := by change 1 ≤ 65; decide
  have vx := regionSlice_valid _ _ _ c.outputWrite.valid xFit
  have length := i.isLt
  by_cases first : i.val = 0
  · have onset : (regionSlice (output s) 0 1).Contains (s.readReg64 .x1) := by
      have inside := caller_region_contains_offset (regionSlice (output s) 0 1)
        (regionSlice_valid _ _ _ c.outputWrite.valid tagFit) 0 (by change 0 < 1; decide)
      change (regionSlice (output s) 0 1).Contains (s.readReg64 .x1 + 0#64 + 0#64) at inside
      simpa only [BitVec.add_zero] using inside
    have offX := regionSlices_disjoint (output s) 0 1 1 32 c.outputWrite.valid (by decide) xFit
    have offY := regionSlices_disjoint (output s) 0 1 33 32 c.outputWrite.valid (by decide) yFit
    have stable : (yState t).mem.cells (s.readReg64 .x1) = (tagState t).mem.cells (s.readReg64 .x1) :=
      (y_frame c ready g _ (fun hit => offY _ ⟨onset, hit⟩)).trans
        (x_frame c ready g _ (fun hit => offX _ ⟨onset, hit⟩))
    have beginByte : (tagState t).mem.read8 (s.readReg64 .x1) = 4#8 := by
      rw [show (tagState t).mem = _ from (output_tagged t g.tagWrite).memory, ready.pointer, read8_write8, if_pos rfl]
    change (yState t).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = (encode xy)[i.val].toBitVec
    unfold encode
    rw [Vector.getElem_append_left (by omega : i.val < 33), Vector.getElem_append_left (by omega : i.val < 1)]
    simp only [first]
    change (yState t).mem.read8 (s.readReg64 .x1 + 0#64) = 4#8
    rw [BitVec.add_zero]
    exact (read8_of_cell _ stable).trans beginByte
  · by_cases isX : i.val < 33
    · let j : Fin 32 := ⟨i.val - 1, by omega⟩
      have jEq : 1 + j.val = i.val := by dsimp [j]; omega
      have xByte := (emitted_values c ready g j).1
      have addr : s.readReg64 .x1 + 1#64 + BitVec.ofNat 64 j.val =
          s.readReg64 .x1 + BitVec.ofNat 64 i.val := by rw [BitVec.add_assoc, ← jEq, BitVec.ofNat_add]
      rw [addr] at xByte
      have xInside := caller_region_contains_offset (regionSlice (output s) 1 32) vx j.val j.isLt
      change (regionSlice (output s) 1 32).Contains (s.readReg64 .x1 + 1#64 + BitVec.ofNat 64 j.val) at xInside
      rw [addr] at xInside
      have away : ¬(regionSlice (output s) 33 32).Contains (s.readReg64 .x1 + BitVec.ofNat 64 i.val) :=
        fun hit => regionSlices_disjoint (output s) 1 32 33 32 c.outputWrite.valid (by decide) yFit _ ⟨xInside, hit⟩
      have preserved := read8_of_cell _ (y_frame c ready g _ away)
      change (yState t).mem.read8 _ = (encode xy)[i.val].toBitVec
      unfold encode
      rw [Vector.getElem_append_left isX, Vector.getElem_append_right isX (by omega : 1 ≤ i.val)]
      exact preserved.trans xByte
    · let j : Fin 32 := ⟨i.val - 33, by omega⟩
      have jEq : 33 + j.val = i.val := by dsimp [j]; omega
      have yByte := (emitted_values c ready g j).2
      have addr : s.readReg64 .x1 + 33#64 + BitVec.ofNat 64 j.val =
          s.readReg64 .x1 + BitVec.ofNat 64 i.val := by rw [BitVec.add_assoc, ← jEq, BitVec.ofNat_add]
      rw [addr] at yByte
      change (yState t).mem.read8 _ = (encode xy)[i.val].toBitVec
      unfold encode
      rw [Vector.getElem_append_right length (by omega : 33 ≤ i.val)]
      exact yByte

end Crypto.P256.PublicKey.ARM64
