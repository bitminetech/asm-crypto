import Proofs.KzgCellChallenge.ARMHeader

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (writeWords)

def domainLow : BitVec 64 := 0x414243475a4b4352
def domainHigh : BitVec 64 := 0x5f31565f5f484354

def prefixWord (m n : BitVec 64) : Nat → BitVec 64
  | 0 => domainLow
  | 1 => domainHigh
  | 2 => 0x0010000000000000
  | 3 => 0x4000000000000000
  | 4 => rev64 m
  | _ => rev64 n

structure DomainGrants (s : State) : Prop where
  readLow : s.mem.canRead (s.pc + 9212#64) 8 = true
  readHigh : s.mem.canRead (s.pc + 9220#64) 8 = true
  low : s.mem.read64 (s.pc + 9212#64) = domainLow
  high : s.mem.read64 (s.pc + 9220#64) = domainHigh
  write24 : s.mem.canWrite (s.readReg64 .x21 + 24#64) 8 = true
  write32 : s.mem.canWrite (s.readReg64 .x21 + 32#64) 8 = true
  write40 : s.mem.canWrite (s.readReg64 .x21 + 40#64) 8 = true
  write48 : s.mem.canWrite (s.readReg64 .x21 + 48#64) 8 = true
  write56 : s.mem.canWrite (s.readReg64 .x21 + 56#64) 8 = true
  write64 : s.mem.canWrite (s.readReg64 .x21 + 64#64) 8 = true

structure DomainResult (s t : State) : Prop where
  result : t.readReg64 .x19 = s.readReg64 .x19
  request : t.readReg64 .x20 = s.readReg64 .x20
  work : t.readReg64 .x21 = s.readReg64 .x21
  m : t.readReg64 .x22 = s.readReg64 .x22
  n : t.readReg64 .x23 = s.readReg64 .x23
  cursor : t.readReg64 .x24 = s.readReg64 .x21 + 72#64
  index : t.readReg64 .x25 = 0#64
  pc : t.pc = s.pc + 44#64
  status : t.status = s.status
  stack : t.sp = s.sp
  mem : t.mem = writeWords s.mem (s.readReg64 .x21 + 24#64)
    (prefixWord (s.readReg64 .x22) (s.readReg64 .x23)) 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem writes_domain (s : State) (grants : DomainGrants s) :
    DomainResult s (runDecoded domain s) := by
  obtain ⟨readLo, readHi, low, high, w24, w32, w40, w48, w56, w64⟩ := grants
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at w24 w32 w40 w48 w56 w64
  constructor <;>
    simp (config := {decide := true}) [domain, prefixWord, writeWords, runDecoded, execInstWithSvc,
      execMoveWide, execDataProc1, execAddSubImm, evalAddSub, execLdp, execStp, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, Memory.writeSized,
      State.writeReg, State.readReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      RegFile.read, RegFile.write, readLo, readHi, low, high, w24, w32, w40, w48, w56, w64,
      addWithCarry64_add, BitVec.add_assoc]

end Crypto.Kzg.CellChallenge.ARM64
