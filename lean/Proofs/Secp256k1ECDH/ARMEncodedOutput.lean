import Proofs.Secp256k1PublicKey.Parity
import Proofs.Secp256k1ECDH.ARMSerializeFrame

namespace Crypto.Secp256k1.ECDH.ARM64
open Crypto.Secp256k1.PublicKey (valid generator encode sec1_tag)

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset read8_of_cell read8_write8)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

theorem status_done (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x0 0 0] s = (s.writeReg64 .x0 0).advancePC := by
  rfl

theorem serialized_memory (t : State) : (serialized t).mem = (xState t).mem := by
  unfold serialized
  rw [status_done]
  rfl

theorem encoded_output {base : BitVec 64} {s t : State} {xy : Nat × Nat}
    [Prefix s] (c : Entry base s) (ready : AffineReady base s t xy) (g : SerializeRights t) (i : Fin 33) :
    (serialized t).mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = ((encode xy).get i).toBitVec := by
  rw [serialized_memory]
  have xFit : 1 + 32 ≤ (output s).bytes := by change 33 ≤ 33; decide
  have tagFit : 0 + 1 ≤ (output s).bytes := by change 1 ≤ 33; decide
  have vx := regionSlice_valid _ _ _ c.outputWrite.valid xFit
  have length := i.isLt
  by_cases first : i.val = 0
  · have onset : (regionSlice (output s) 0 1).Contains (s.readReg64 .x2) := by
      have inside := caller_region_contains_offset (regionSlice (output s) 0 1)
        (regionSlice_valid _ _ _ c.outputWrite.valid tagFit) 0 (by change 0 < 1; decide)
      change (regionSlice (output s) 0 1).Contains (s.readReg64 .x2 + 0#64 + 0#64) at inside
      simpa only [BitVec.add_zero] using inside
    have offX := regionSlices_disjoint (output s) 0 1 1 32 c.outputWrite.valid (by decide) xFit
    have stable : (xState t).mem.cells (s.readReg64 .x2) = (tagState t).mem.cells (s.readReg64 .x2) :=
        (x_frame c ready g _ (fun hit => offX _ ⟨onset, hit⟩))
    have beginByte : (tagState t).mem.read8 (s.readReg64 .x2) = (UInt8.ofNat (2 + xy.2 % 2)).toBitVec := by
      rw [show (tagState t).mem = _ from (output_tagged t g.align g.parity g.tagWrite).memory, ready.pointer, read8_write8, if_pos rfl]
      have parity (v : BitVec 64) : parityByte v = ((v &&& 1#64) + 2#64).setWidth 8 := by
        unfold parityByte
        rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
        cases v.getLsbD 0 <;> decide +kernel
      rw [parity]
      exact sec1_tag (Crypto.P256.ModAdd.ARM64.readLimbs t.mem (t.sp + 256#64)) xy.2 ready.y
    change (xState t).mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (encode xy)[i.val].toBitVec
    unfold encode
    rw [Vector.getElem_append_left (by omega : i.val < 1)]
    simp only [first]
    change (xState t).mem.read8 (s.readReg64 .x2 + 0#64) = (UInt8.ofNat (2 + xy.2 % 2)).toBitVec
    rw [BitVec.add_zero]
    exact (read8_of_cell _ stable).trans beginByte
  · have isX : i.val < 33 := i.isLt
    let j : Fin 32 := ⟨i.val - 1, by omega⟩
    have jEq : 1 + j.val = i.val := by dsimp [j]; omega
    have xByte := emitted_values c ready g j
    have addr : s.readReg64 .x2 + 1#64 + BitVec.ofNat 64 j.val =
        s.readReg64 .x2 + BitVec.ofNat 64 i.val := by rw [BitVec.add_assoc, ← jEq, BitVec.ofNat_add]
    rw [addr] at xByte
    change (xState t).mem.read8 _ = (encode xy)[i.val].toBitVec
    unfold encode
    rw [Vector.getElem_append_right isX (by omega : 1 ≤ i.val)]
    exact xByte

end Crypto.Secp256k1.ECDH.ARM64
