import Proofs.Secp256k1Decompress.ARMAffineRun
import Proofs.Secp256k1PublicKey.ARMSerialize

namespace Crypto.Secp256k1.Decompress.ARM64

open Crypto.Secp256k1.PublicKey.ARM64 (outputWord sourceAddress targetAddress emitCoordinate coordinate_emitted emitted_coordinate_byte)
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.Kzg.CellChallenge (word_big_endian)
open EthLib.Base.ByteOrder (toBE ofBE toBE_ofBE ofBE_toBE_of_lt ofBE_eq_foldl foldl_ofBE)

set_option maxRecDepth 23000
set_option maxHeartbeats 3700000

def emitFirst : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 96 false,
   .ldp .W64 false .x9 .x10 (.Offset .x15 0), .ldp .W64 false .x11 .x12 (.Offset .x15 16),
   .dataProc1 .W64 .REV .x13 .x12, .dataProc1 .W64 .REV .x14 .x11,
   .stp .W64 .x13 .x14 (.Offset .x20 0),
   .dataProc1 .W64 .REV .x13 .x10, .dataProc1 .W64 .REV .x14 .x9,
   .stp .W64 .x13 .x14 (.Offset .x20 16)]

def endCode : List Instr := [.moveWide .W64 .MOVZ .x0 0 0]
def serializeCode := (emitFirst ++ emitCoordinate 128 32) ++ endCode

theorem serialize_checked :
    Crypto.Poly1305.ARM64.checkStraightLine wrapperImage 68 serializeCode = true := by decide +kernel

structure Emitted (s t : State) : Prop where
  pc : t.pc = s.pc + 36#64
  memory : t.mem = writeWords s.mem (targetAddress s 0) (outputWord (readLimbs s.mem (sourceAddress s 96))) 4
  stack : t.sp = s.sp
  output : t.readReg64 .x20 = s.readReg64 .x20
  live : t.status = s.status

set_option linter.unusedSimpArgs false in
theorem first_emitted (s : State)
    (reads : ReadBlock s.mem (sourceAddress s 96)) (writes : WriteBlock s.mem (targetAddress s 0)) :
    Emitted s (runDecoded (emitFirst) s) := by
  obtain ⟨a, b, c, d⟩ := reads
  obtain ⟨e, f, g, h⟩ := writes
  simp (config := {decide := true}) [sourceAddress, targetAddress, State.readReg64, RegFile.read, Reg.x20, BitVec.add_assoc]
    at a b c d e f g h
  constructor <;> simp (config := {decide := true}) [emitFirst, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, execLdp, execStp, execDataProc1, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x20,
    writeWords, outputWord, readLimbs, sourceAddress, targetAddress, canWrite_write64, a, b, c, d, e, f, g, h, BitVec.add_assoc]

theorem first_byte (s : State) (r : ReadBlock s.mem (sourceAddress s 96))
    (w : WriteBlock s.mem (targetAddress s 0)) (n : Fin 32) :
    (runDecoded emitFirst s).mem.read8 (targetAddress s 0 + BitVec.ofNat 64 n.val) =
      ((toBE 32 (readLimbs s.mem (sourceAddress s 96)).value).get n).toBitVec := by
  rw [(first_emitted s r w).memory, ← (coordinate_emitted s 96 0 r w).memory]
  exact emitted_coordinate_byte s 96 0 r w n

end Crypto.Secp256k1.Decompress.ARM64
