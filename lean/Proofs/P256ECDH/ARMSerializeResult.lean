import Proofs.P256ECDH.ARMAffineRun
import Proofs.P256ECDH.ARMSerialize

namespace Crypto.P256.ECDH.ARM64

open Crypto.P256.PublicKey (valid)

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write canRead_write8 canWrite_write8)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000

def xState (t : State) := runDecoded (emitCoordinate 224) t

def serialized (t : State) : State := runDecoded [.moveWide .W64 .MOVZ .x0 0 0] (xState t)

theorem serialize_shape (t : State) : runDecoded successCode t = serialized t := by
  simp only [successCode, serialized, xState, run_append]

structure SerializeRights (t : State) : Prop where
  xRead : ReadBlock t.mem (sourceAddress t 224)
  xWrite : WriteBlock t.mem (targetAddress t)

theorem serializer_grants {base : BitVec 64} {s t : State} {trace : List Crypto.ARM64.Imported.InstructionObservation}
    {xy : Nat × Nat} [Prefix s] (c : Entry base s) (path : LinkedExecution (imagesAt base) s trace t)
    (ready : AffineReady base s t xy) : SerializeRights t := by
  have rights := run_keeps_rights path
  have canRead (off : Nat) (fits : off + 8 ≤ 1312) :
      t.mem.canRead ((frame s).base + BitVec.ofNat 64 off) 8 = true :=
    rights.read _ _ (caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits)
  have canWrite (off n : Nat) (fits : off + n ≤ 32) :
      t.mem.canWrite (s.readReg64 .x2 + BitVec.ofNat 64 off) n = true :=
    rights.write _ _ (caller_region_write _ _ c.outputWrite.valid c.outputWrite.write _ _ fits)
  have xAddr : sourceAddress t 224 = (frame s).base + 1152#64 := by
    rw [sourceAddress, ready.sp]
    change s.sp - 384#64 + 224#64 = s.sp - 1312#64 + 1152#64
    bv_omega
  constructor
  · rw [xAddr]
    exact ⟨canRead 1152 (by decide), by rw [BitVec.add_assoc]; exact canRead 1160 (by decide),
      by rw [BitVec.add_assoc]; exact canRead 1168 (by decide),
      by rw [BitVec.add_assoc]; exact canRead 1176 (by decide)⟩
  · rw [targetAddress, ready.pointer]
    exact ⟨by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using canWrite 0 8 (by decide),
      canWrite 8 8 (by decide), canWrite 16 8 (by decide), canWrite 24 8 (by decide)⟩

theorem status_done (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x0 0 0] s = (s.writeReg64 .x0 0).advancePC := rfl

private theorem status_memory (t : State) :
    (runDecoded [.moveWide .W64 .MOVZ .x0 0 0] t).mem = t.mem := rfl

theorem serialized_memory (t : State) : (serialized t).mem = (xState t).mem :=
  status_memory (xState t)

theorem no_serial_write_outside {base : BitVec 64} {s t : State} {xy : Nat × Nat}
    [Prefix s] (c : Entry base s) (ready : AffineReady base s t xy) (g : SerializeRights t)
    (p : BitVec 64) (away : ¬(output s).Contains p) : (xState t).mem.cells p = t.mem.cells p := by
  have eff := coordinate_emitted t 224 g.xRead g.xWrite
  rw [xState,eff.memory,targetAddress,ready.pointer]
  have delta := Crypto.ARM64.Imported.caller_outside_delta _ c.outputWrite.valid p away
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 4 p delta

theorem encoded_output {base : BitVec 64} {s t : State} {xy : Nat × Nat}
    (ready : AffineReady base s t xy) (g : SerializeRights t) (i : Fin 32) :
    (serialized t).mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) =
      ((EthLib.Base.ByteOrder.toBE 32 xy.1).get i).toBitVec := by
  have h := emitted_coordinate_byte t 224 g.xRead g.xWrite i
  rw [targetAddress,ready.pointer,show sourceAddress t 224 = t.sp + 224#64 from rfl,ready.x] at h
  rw [serialized_memory,xState]
  exact h

end Crypto.P256.ECDH.ARM64
