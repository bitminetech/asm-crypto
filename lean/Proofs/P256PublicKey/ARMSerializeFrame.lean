import Proofs.P256PublicKey.ARMSerializeResult

namespace Crypto.P256.PublicKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta
  cells_write8_outside read8_of_cell read8_write8)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs ReadBlock WriteBlock)
open Crypto.P256.PointLoad (read_limbs_on)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000

theorem serializer_pointers {base : BitVec 64} {s t : State} {xy : Nat × Nat}
    (ready : AffineReady base s t xy) (g : SerializeRights t) :
    targetAddress (tagState t) 1 = s.readReg64 .x1 + 1#64 ∧
    targetAddress (xState t) 33 = s.readReg64 .x1 + 33#64 := by
  have tag := output_tagged t g.tagWrite
  have x := coordinate_emitted _ _ _ g.xRead g.xWrite
  have ptr : (tagState t).readReg64 .x20 = s.readReg64 .x1 := tag.output.trans ready.pointer
  have ptrX : (xState t).readReg64 .x20 = s.readReg64 .x1 := x.output.trans ptr
  exact ⟨congrArg (· + 1#64) ptr, congrArg (· + 33#64) ptrX⟩

theorem tag_frame {base : BitVec 64} {s t : State} {xy : Nat × Nat} (c : Entry base s)
    (ready : AffineReady base s t xy) (g : SerializeRights t) (p : BitVec 64)
    (away : ¬(output s).Contains p) : (tagState t).mem.cells p = t.mem.cells p := by
  have tag := output_tagged t g.tagWrite
  have inside := caller_region_contains_offset (output s) c.outputWrite.valid 0 (by simp [output])
  change (output s).Contains (s.readReg64 .x1 + 0#64) at inside
  rw [BitVec.add_zero] at inside
  rw [show (tagState t).mem = _ from tag.memory, ready.pointer]
  exact cells_write8_outside _ _ _ _ (fun eq => away (eq.symm ▸ inside))

theorem x_frame {base : BitVec 64} {s t : State} {xy : Nat × Nat} (c : Entry base s)
    (ready : AffineReady base s t xy) (g : SerializeRights t) (p : BitVec 64)
    (away : ¬(regionSlice (output s) 1 32).Contains p) :
    (xState t).mem.cells p = (tagState t).mem.cells p := by
  have x := coordinate_emitted _ _ _ g.xRead g.xWrite
  have valid := regionSlice_valid (output s) 1 32 c.outputWrite.valid (by simp [output])
  have dist := caller_outside_delta _ valid p away
  rw [show (xState t).mem = _ from x.memory, (serializer_pointers ready g).1]
  exact writeWords_outside _ _ _ _ _ dist

theorem y_frame {base : BitVec 64} {s t : State} {xy : Nat × Nat} (c : Entry base s)
    (ready : AffineReady base s t xy) (g : SerializeRights t) (p : BitVec 64)
    (away : ¬(regionSlice (output s) 33 32).Contains p) :
    (yState t).mem.cells p = (xState t).mem.cells p := by
  have y := coordinate_emitted _ _ _ g.yRead g.yWrite
  have valid := regionSlice_valid (output s) 33 32 c.outputWrite.valid (by simp [output])
  have dist := caller_outside_delta _ valid p away
  rw [show (yState t).mem = _ from y.memory, (serializer_pointers ready g).2]
  exact writeWords_outside _ _ _ _ _ dist

theorem no_serial_write_outside {base : BitVec 64} {s t : State} {xy : Nat × Nat} (c : Entry base s)
    (ready : AffineReady base s t xy) (g : SerializeRights t) (p : BitVec 64)
    (away : ¬(output s).Contains p) : (yState t).mem.cells p = t.mem.cells p := by
  exact (y_frame c ready g p (fun hit => away (regionSlice_inside _ _ _ c.outputWrite.valid (by simp [output])  p hit))).trans
    ((x_frame c ready g p (fun hit => away (regionSlice_inside _ _ _ c.outputWrite.valid (by simp [output])  p hit))).trans
     (tag_frame c ready g p away))

theorem emitted_values {base : BitVec 64} {s t : State} {xy : Nat × Nat} (c : Entry base s)
    (ready : AffineReady base s t xy) (g : SerializeRights t) (i : Fin 32) :
    (xState t).mem.read8 (s.readReg64 .x1 + 1#64 + BitVec.ofNat 64 i.val) = ((toBE 32 xy.1).get i).toBitVec ∧
    (yState t).mem.read8 (s.readReg64 .x1 + 33#64 + BitVec.ofNat 64 i.val) = ((toBE 32 xy.2).get i).toBitVec := by
  have tag := output_tagged t g.tagWrite
  have x := coordinate_emitted _ _ _ g.xRead g.xWrite
  have keepTag (p : BitVec 64) (on : (frame s).Contains p) : (tagState t).mem.cells p = t.mem.cells p :=
    tag_frame c ready g p (fun hit => c.frameOutput p ⟨on, hit⟩)
  have keepX (p : BitVec 64) (on : (frame s).Contains p) : (xState t).mem.cells p = t.mem.cells p :=
    (x_frame c ready g p (fun hit => c.frameOutput p
      ⟨on, regionSlice_inside _ _ _ c.outputWrite.valid (by simp [output])  p hit⟩)).trans (keepTag p on)
  have xAddr : t.sp + 224#64 = (frame s).base + 1152#64 := by
    rw [ready.sp]
    change s.sp - 384#64 + 224#64 = s.sp - 1312#64 + 1152#64
    bv_omega
  have yAddr : t.sp + 256#64 = (frame s).base + 1184#64 := by
    rw [ready.sp]
    change s.sp - 384#64 + 256#64 = s.sp - 1312#64 + 1184#64
    bv_omega
  have xValue : (readLimbs (tagState t).mem (sourceAddress (tagState t) 224)).value = xy.1 := by
    rw [sourceAddress, show (tagState t).sp = t.sp from tag.stack]
    change (readLimbs (tagState t).mem (t.sp + 224#64)).value = _
    rw [xAddr, read_limbs_on c.frameRead.valid keepTag 1152 (by change 1184 ≤ 1312; decide) , ← xAddr]
    exact ready.x
  have yValue : (readLimbs (xState t).mem (sourceAddress (xState t) 256)).value = xy.2 := by
    rw [sourceAddress, show (xState t).sp = (tagState t).sp from x.stack,
      show (tagState t).sp = t.sp from tag.stack]
    change (readLimbs (xState t).mem (t.sp + 256#64)).value = _
    rw [yAddr, read_limbs_on c.frameRead.valid keepX 1184 (by change 1216 ≤ 1312; decide) , ← yAddr]
    exact ready.y
  have xByte := emitted_coordinate_byte _ _ _ g.xRead g.xWrite i
  have yByte := emitted_coordinate_byte _ _ _ g.yRead g.yWrite i
  rw [(serializer_pointers ready g).1, xValue] at xByte
  rw [(serializer_pointers ready g).2, yValue] at yByte
  exact ⟨xByte, yByte⟩

end Crypto.P256.PublicKey.ARM64
