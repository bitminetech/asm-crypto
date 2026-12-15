import Proofs.P256ECDH.ARMAffineResources
import Proofs.KzgCellChallenge.Endian

namespace Crypto.P256.ECDH.ARM64

open Crypto.P256.PublicKey (valid)

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.Kzg.CellChallenge (word_big_endian)
open EthLib.Base.ByteOrder (toBE ofBE toBE_ofBE ofBE_toBE_of_lt ofBE_eq_foldl foldl_ofBE)

set_option maxRecDepth 23000
set_option maxHeartbeats 3700000

def emitCoordinate (inp : BitVec 12) : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp inp false,
   .ldp .W64 false .x9 .x10 (.Offset .x15 0), .ldp .W64 false .x11 .x12 (.Offset .x15 16),
   .dataProc1 .W64 .REV .x13 .x12, .dataProc1 .W64 .REV .x14 .x11,
   .stp .W64 .x13 .x14 (.Offset .x20 0),
   .dataProc1 .W64 .REV .x13 .x10, .dataProc1 .W64 .REV .x14 .x9,
   .stp .W64 .x13 .x14 (.Offset .x20 16)]

def successCode : List Instr :=
  emitCoordinate 224 ++ [.moveWide .W64 .MOVZ .x0 0 0]

theorem success_bytes : span 44 10 = successCode := by decide +kernel

def sourceAddress (s : State) (off : BitVec 12) := s.sp + off.zeroExtend 64

def targetAddress (s : State) := s.readReg64 .x20

def outputWord (w : Words) : Nat → BitVec 64
  | 0 => rev64 w.high
  | 1 => rev64 w.midHigh
  | 2 => rev64 w.midLow
  | _ => rev64 w.low

structure Emitted (inp : BitVec 12) (s t : State) : Prop where
  pc : t.pc = s.pc + 36#64
  memory : t.mem = writeWords s.mem (targetAddress s) (outputWord (readLimbs s.mem (sourceAddress s inp))) 4
  stack : t.sp = s.sp
  output : t.readReg64 .x20 = s.readReg64 .x20
  live : t.status = s.status

set_option linter.unusedSimpArgs false in
theorem coordinate_emitted (s : State) (inp : BitVec 12)
    (reads : ReadBlock s.mem (sourceAddress s inp)) (writes : WriteBlock s.mem (targetAddress s)) :
    Emitted inp s (runDecoded (emitCoordinate inp) s) := by
  obtain ⟨a, b, c, d⟩ := reads
  obtain ⟨e, f, g, h⟩ := writes
  simp (config := {decide := true}) [sourceAddress, targetAddress, State.readReg64, RegFile.read, Reg.x20, BitVec.add_assoc]
    at a b c d e f g h
  constructor <;> simp (config := {decide := true}) [emitCoordinate, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, execLdp, execStp, execDataProc1, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x20,
    writeWords, outputWord, readLimbs, sourceAddress, targetAddress, canWrite_write64, a, b, c, d, e, f, g, h, BitVec.add_assoc]

private def blocks (w : Words) : Vector UInt8 32 :=
  ((toBE 8 w.high.toNat ++ toBE 8 w.midHigh.toNat) ++ toBE 8 w.midLow.toNat) ++ toBE 8 w.low.toNat

private theorem append_value (a b : List UInt8) :
    ofBE (a ++ b) = 256 ^ b.length * ofBE a + ofBE b := by
  rw [ofBE_eq_foldl (a ++ b), List.foldl_append, ← ofBE_eq_foldl a, foldl_ofBE]

private theorem blocks_value (w : Words) : blocks w = toBE 32 w.value := by
  have digit (x : BitVec 64) : ofBE (toBE 8 x.toNat).toList = x.toNat :=
    ofBE_toBE_of_lt (show x.toNat < 256 ^ 8 from x.isLt)
  have numeric : ofBE (blocks w).toList = w.value := by
    simp only [blocks, Vector.toList_append, append_value, Vector.length_toList, digit, Words.value,
      Crypto.P256.ModAdd.B]
    ring
  rw [← numeric, toBE_ofBE]

theorem emitted_coordinate_byte (s : State) (inp : BitVec 12) (r : ReadBlock s.mem (sourceAddress s inp))
    (w : WriteBlock s.mem (targetAddress s)) (n : Fin 32) :
    (runDecoded (emitCoordinate inp) s).mem.read8
      (targetAddress s + BitVec.ofNat 64 n.val) =
      ((toBE 32 (readLimbs s.mem (sourceAddress s inp)).value).get n).toBitVec := by
  let q := readLimbs s.mem (sourceAddress s inp)
  let j : Fin 4 := ⟨n.val / 8, by have := n.isLt; omega⟩
  let i : Fin 8 := ⟨n.val % 8, Nat.mod_lt _ (by decide)⟩
  have addr : n.val = 8 * j.val + i.val := by dsimp [j,i]; omega
  have emitted := coordinate_emitted s inp r w
  rw [emitted.memory, ← blocks_value]
  have bytes := writeWords_byte s.mem (targetAddress s) (outputWord q) 4 j.val i j.isLt (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← addr] at bytes
  rw [bytes]
  change (outputWord q j.val).extractLsb' (8 * i.val) 8 = (blocks q)[n.val].toBitVec
  have fits := j.isLt
  have nFits := n.isLt
  have iFits := i.isLt
  have choices : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  unfold blocks
  rcases choices with first | second | third | fourth
  · rw [first] at addr ⊢
    rw [Vector.getElem_append_left (by omega : n.val < 24),
      Vector.getElem_append_left (by omega : n.val < 16), Vector.getElem_append_left (by omega : n.val < 8)]
    simp only [Nat.mul_zero, Nat.zero_add] at addr
    simp only [addr]
    exact word_big_endian _ i
  · rw [second] at addr ⊢
    rw [Vector.getElem_append_left (by omega : n.val < 24), Vector.getElem_append_left (by omega : n.val < 16),
      Vector.getElem_append_right (by omega : n.val < 16) (by omega : 8 ≤ n.val)]
    simp only [show n.val - 8 = i.val by omega]
    exact word_big_endian _ i
  · rw [third] at addr ⊢
    rw [Vector.getElem_append_left (by omega : n.val < 24),
      Vector.getElem_append_right (by omega : n.val < 24) (by omega : 16 ≤ n.val)]
    simp only [show n.val - 16 = i.val by omega]
    exact word_big_endian _ i
  · rw [fourth] at addr ⊢
    rw [Vector.getElem_append_right nFits (by omega : 24 ≤ n.val)]
    simp only [show n.val - 24 = i.val by omega]
    exact word_big_endian _ i

end Crypto.P256.ECDH.ARM64
