import Proofs.P256PublicKey.ARMAffineRun
import Proofs.P256PublicKey.ARMSerialize

namespace Crypto.P256.PublicKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write canRead_write8 canWrite_write8)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000

def tagState (t : State) : State := runDecoded outputTag t
def xState (t : State) : State := runDecoded (emitCoordinate 224 1) (tagState t)
def yState (t : State) : State := runDecoded (emitCoordinate 256 33) (xState t)
def serialized (t : State) : State := runDecoded [.moveWide .W64 .MOVZ .x0 0 0] (yState t)

theorem serialize_shape (t : State) : runDecoded successCode t = serialized t := by
  simp only [successCode, serialized, yState, xState, tagState, run_append]

structure SerializeRights (t : State) : Prop where
  tagWrite : t.mem.canWrite (t.readReg64 .x20) 1 = true
  xRead : ReadBlock (tagState t).mem (sourceAddress (tagState t) 224)
  xWrite : WriteBlock (tagState t).mem (targetAddress (tagState t) 1)
  yRead : ReadBlock (xState t).mem (sourceAddress (xState t) 256)
  yWrite : WriteBlock (xState t).mem (targetAddress (xState t) 33)

theorem serializer_grants {base : BitVec 64} {s t : State} {trace : List Crypto.ARM64.Imported.InstructionObservation}
    {xy : Nat × Nat} (c : Entry base s) (path : LinkedExecution (imagesAt base) s trace t)
    (ready : AffineReady base s t xy) : SerializeRights t := by
  have rights := run_keeps_rights path
  have canRead (off : Nat) (fits : off + 8 ≤ 1312) :
      t.mem.canRead ((frame s).base + BitVec.ofNat 64 off) 8 = true :=
    rights.read _ _ (caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits)
  have canWrite (off n : Nat) (fits : off + n ≤ 65) :
      t.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 off) n = true :=
    rights.write _ _ (caller_region_write _ _ c.outputWrite.valid c.outputWrite.write _ _ fits)
  have tagGrant : t.mem.canWrite (t.readReg64 .x20) 1 = true := by
    rw [ready.pointer]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using canWrite 0 1 (by decide)
  have tag := output_tagged t tagGrant
  have xAddr : sourceAddress (tagState t) 224 = (frame s).base + 1152#64 := by
    rw [sourceAddress, show (tagState t).sp = t.sp from tag.stack, ready.sp]
    change s.sp - 384#64 + 224#64 = s.sp - 1312#64 + 1152#64
    bv_omega
  have xb : targetAddress (tagState t) 1 = s.readReg64 .x1 + 1#64 := by
    rw [targetAddress, show (tagState t).readReg64 .x20 = t.readReg64 .x20 from tag.output, ready.pointer]
    rfl
  have tagR (p : BitVec 64) (h : t.mem.canRead p 8 = true) :
      (tagState t).mem.canRead p 8 = true := by
    rw [show (tagState t).mem = _ from tag.memory]
    exact canRead_write8 _ _ _ _ _ h
  have tagW (p : BitVec 64) (h : t.mem.canWrite p 8 = true) :
      (tagState t).mem.canWrite p 8 = true := by
    rw [show (tagState t).mem = _ from tag.memory, canWrite_write8]
    exact h
  have xr : ReadBlock (tagState t).mem (sourceAddress (tagState t) 224) := by
    rw [xAddr]
    constructor
    · exact tagR _ (canRead 1152 (by decide))
    · exact tagR _ (by simpa only [BitVec.add_assoc] using canRead 1160 (by decide))
    · exact tagR _ (by simpa only [BitVec.add_assoc] using canRead 1168 (by decide))
    · exact tagR _ (by simpa only [BitVec.add_assoc] using canRead 1176 (by decide))
  have xw : WriteBlock (tagState t).mem (targetAddress (tagState t) 1) := by
    rw [xb]
    constructor
    · exact tagW _ (canWrite 1 8 (by decide))
    · exact tagW _ (by simpa only [BitVec.add_assoc] using canWrite 9 8 (by decide))
    · exact tagW _ (by simpa only [BitVec.add_assoc] using canWrite 17 8 (by decide))
    · exact tagW _ (by simpa only [BitVec.add_assoc] using canWrite 25 8 (by decide))
  have x := coordinate_emitted _ _ _ xr xw
  have yAddr : sourceAddress (xState t) 256 = (frame s).base + 1184#64 := by
    rw [sourceAddress, show (xState t).sp = (tagState t).sp from x.stack,
      show (tagState t).sp = t.sp from tag.stack, ready.sp]
    change s.sp - 384#64 + 256#64 = s.sp - 1312#64 + 1184#64
    bv_omega
  have yb : targetAddress (xState t) 33 = s.readReg64 .x1 + 33#64 := by
    rw [targetAddress, show (xState t).readReg64 .x20 = (tagState t).readReg64 .x20 from x.output,
      show (tagState t).readReg64 .x20 = t.readReg64 .x20 from tag.output, ready.pointer]
    rfl
  have xR (p : BitVec 64) (h : t.mem.canRead p 8 = true) :
      (xState t).mem.canRead p 8 = true := by
    rw [show (xState t).mem = _ from x.memory]
    exact writeWords_canRead _ _ _ _ _ _ (tagR _ h)
  have xW (p : BitVec 64) (h : t.mem.canWrite p 8 = true) :
      (xState t).mem.canWrite p 8 = true := by
    rw [show (xState t).mem = _ from x.memory, writeWords_canWrite]
    exact tagW _ h
  refine ⟨tagGrant, xr, xw, ?_, ?_⟩
  · rw [yAddr]
    constructor
    · exact xR _ (canRead 1184 (by decide))
    · exact xR _ (by simpa only [BitVec.add_assoc] using canRead 1192 (by decide))
    · exact xR _ (by simpa only [BitVec.add_assoc] using canRead 1200 (by decide))
    · exact xR _ (by simpa only [BitVec.add_assoc] using canRead 1208 (by decide))
  · rw [yb]
    constructor
    · exact xW _ (canWrite 33 8 (by decide))
    · exact xW _ (by simpa only [BitVec.add_assoc] using canWrite 41 8 (by decide))
    · exact xW _ (by simpa only [BitVec.add_assoc] using canWrite 49 8 (by decide))
    · exact xW _ (by simpa only [BitVec.add_assoc] using canWrite 57 8 (by decide))

end Crypto.P256.PublicKey.ARM64
