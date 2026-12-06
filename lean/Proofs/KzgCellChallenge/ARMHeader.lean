import Proofs.KzgCellChallenge.ARMCode
import Proofs.KzgCellChallenge.Workspace
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (writeWords)

def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def metadata : List Instr := [
  move .x19 .x0, move .x20 .x1, move .x21 .x2,
  .ldr .W64 .X64 false .x22 (.Offset .x20 0),
  .ldr .W64 .X64 false .x23 (.Offset .x20 16),
  .moveWide .W64 .MOVZ .x9 48 0,
  .dataProc3 .W64 .MADD .x10 .x22 .x9 .xzr,
  .moveWide .W64 .MOVZ .x9 2112 0,
  .dataProc3 .W64 .MADD .x10 .x23 .x9 .x10,
  .addSubImm .W64 .ADD .x10 .x10 48 false,
  .addSubImm .W64 .ADD .x9 .x10 24 false,
  .moveWide .W64 .MOVZ .x11 24 0,
  .stp .W64 .x9 .x11 (.Offset .x21 0),
  .str .X64 .x10 (.Offset .x21 16)]

def domain : List Instr := [
  .adr false .x9 9212,
  .ldp .W64 false .x10 .x11 (.Offset .x9 0),
  .stp .W64 .x10 .x11 (.Offset .x21 24),
  .moveWide .W64 .MOVZ .x10 16 48,
  .moveWide .W64 .MOVZ .x11 0x4000 48,
  .stp .W64 .x10 .x11 (.Offset .x21 40),
  .dataProc1 .W64 .REV .x10 .x22,
  .dataProc1 .W64 .REV .x11 .x23,
  .stp .W64 .x10 .x11 (.Offset .x21 56),
  .addSubImm .W64 .ADD .x24 .x21 72 false,
  .moveWide .W64 .MOVZ .x25 0 0]

theorem header_boundaries (image : Image) :
    decodeRange image 28 14 = some metadata ∧ decodeRange image 84 11 = some domain := by
  cases image <;> decide +kernel

def countWord (m n : BitVec 64) : BitVec 64 := (m * 48 + n * 2112) + 48

def metadataWord (m n : BitVec 64) : Nat → BitVec 64
  | 0 => countWord m n + 24
  | 1 => 24
  | _ => countWord m n

theorem metadata_words (m n : Nat) :
    metadataWord (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) 0 = BitVec.ofNat 64 (inputExtent m n) ∧
    metadataWord (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) 1 = 24#64 ∧
    metadataWord (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) 2 = BitVec.ofNat 64 (48 + 48 * m + 2112 * n) := by
  simp only [metadataWord, countWord, inputExtent, BitVec.ofNat_mul, BitVec.ofNat_add]
  constructor
  · simp only [BitVec.mul_comm]
    bv_omega
  · refine ⟨rfl, ?_⟩
    simp only [BitVec.mul_comm]
    bv_omega

structure MetadataGrants (s : State) : Prop where
  m : s.mem.canRead (s.readReg64 .x1) 8 = true
  n : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true
  size : s.mem.canWrite (s.readReg64 .x2) 8 = true
  offset : s.mem.canWrite (s.readReg64 .x2 + 8#64) 8 = true
  count : s.mem.canWrite (s.readReg64 .x2 + 16#64) 8 = true

structure MetadataResult (s t : State) : Prop where
  result : t.readReg64 .x19 = s.readReg64 .x0
  request : t.readReg64 .x20 = s.readReg64 .x1
  work : t.readReg64 .x21 = s.readReg64 .x2
  m : t.readReg64 .x22 = s.mem.read64 (s.readReg64 .x1)
  n : t.readReg64 .x23 = s.mem.read64 (s.readReg64 .x1 + 16#64)
  pc : t.pc = s.pc + 56#64
  status : t.status = s.status
  stack : t.sp = s.sp
  mem : t.mem = writeWords s.mem (s.readReg64 .x2)
    (metadataWord (s.mem.read64 (s.readReg64 .x1)) (s.mem.read64 (s.readReg64 .x1 + 16#64))) 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem writes_metadata (s : State) (grants : MetadataGrants s) :
    MetadataResult s (runDecoded metadata s) := by
  obtain ⟨m, n, size, offset, count⟩ := grants
  simp (config := {decide := true}) [Reg.x1, Reg.x2, State.readReg64, RegFile.read] at m n size offset count
  constructor <;>
    simp (config := {decide := true}) [metadata, move, metadataWord, countWord, writeWords, runDecoded,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, execMoveWide,
      execDataProc3, execAddSubImm, evalAddSub, execLdr, execStp, execStr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
      Memory.writeSized, State.writeReg, State.readReg, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
      Reg.x9, Reg.x10, Reg.x11, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23,
      m, n, size, offset, count, addWithCarry64_add, BitVec.add_assoc]

end Crypto.Kzg.CellChallenge.ARM64
