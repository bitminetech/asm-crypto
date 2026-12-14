import Proofs.KzgChallenge.ARMCode
import Proofs.KzgChallenge.Workspace
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

def scratchData (s : State) : BitVec 64 := s.readReg64 .x2 + 8#64

def metadataWord : Nat → BitVec 64
  | 0 => 131200
  | 1 => 24
  | _ => 131152

def metadataMem (s : State) : Arm64.Memory :=
  writeWords s.mem ((scratchData s)) metadataWord 3

def saveArguments (s : State) : State :=
  let first := s.writeReg64 .x19 (s.readReg64 .x3)
  let second := first.writeReg64 .x20 (s.readReg64 .x0)
  let third := second.writeReg64 .x21 (s.readReg64 .x1)
  third.writeReg64 .x22 ((scratchData s))

def metadataState (s : State) : State :=
  let data := (saveArguments s).setMem (metadataMem s)
  let count := data.writeReg64 .x9 131152
  let offset := count.writeReg64 .x10 24
  offset.setPC (s.pc + 44#64)

structure MetadataGrants (s : State) : Prop where
  size : s.mem.canWrite ((scratchData s)) 8 = true
  offset : s.mem.canWrite ((scratchData s) + 8#64) 8 = true
  count : s.mem.canWrite ((scratchData s) + 16#64) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem metadata_effect (s : State) (permissions : MetadataGrants s) :
    runDecoded (header.take 11) s = metadataState s := by
  obtain ⟨size, offset, count⟩ := permissions
  simp (config := {decide := true}) [scratchData, Arm64.Reg.x2, Arm64.State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at size offset count
  simp (config := {decide := true}) [header, move, scratchData, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, metadataState, metadataMem, metadataWord,
    saveArguments, writeWords, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execMoveWide, Arm64.execStp, Arm64.execStr, Arm64.ConditionHolds, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
    size, offset, count, BitVec.add_assoc]
  funext i
  by_cases h9 : i = 9#5 <;> by_cases h10 : i = 10#5 <;> simp_all (config := {decide := true})

def domainMem (s : State) : Arm64.Memory :=
  let dst := s.readReg64 .x22
  let first := s.mem.write64 (dst + 24#64) 0x4556424f4c425346#64
  let second := first.write64 (dst + 32#64) 0x5f31565f59464952#64
  let third := second.write64 (dst + 40#64) 0#64
  third.write64 (dst + 48#64) 0x0010000000000000#64

def domainState (s : State) : State :=
  let data := s.setMem (domainMem s)
  let pool := data.writeReg64 .x9 (s.pc + 0x40f4#64)
  let degree := pool.writeReg64 .x10 0x0010000000000000#64
  let high := degree.writeReg64 .x11 0x5f31565f59464952#64
  high.setPC (s.pc + 20#64)

structure DomainGrants (s : State) : Prop where
  lowRead : s.mem.canRead (s.pc + 0x40f4#64) 8 = true
  highRead : s.mem.canRead (s.pc + 0x40fc#64) 8 = true
  low : s.mem.read64 (s.pc + 0x40f4#64) = 0x4556424f4c425346#64
  high : s.mem.read64 (s.pc + 0x40fc#64) = 0x5f31565f59464952#64
  write24 : s.mem.canWrite (s.readReg64 .x22 + 24#64) 8 = true
  write32 : s.mem.canWrite (s.readReg64 .x22 + 32#64) 8 = true
  write40 : s.mem.canWrite (s.readReg64 .x22 + 40#64) 8 = true
  write48 : s.mem.canWrite (s.readReg64 .x22 + 48#64) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem domain_effect (s : State) (permissions : DomainGrants s) :
    runDecoded ((header.drop 11).take 5) s = domainState s := by
  obtain ⟨readLo, readHi, lo, hi, w24, w32, w40, w48⟩ := permissions
  simp (config := {decide := true}) [Arm64.Reg.x22, Arm64.State.readReg64, Arm64.RegFile.read] at w24 w32 w40 w48
  simp (config := {decide := true}) [header, domainState, domainMem, runDecoded,
    Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x22,
    readLo, readHi, lo, hi, w24, w32, w40, w48, BitVec.add_assoc]
  funext i
  by_cases h10 : i = 10#5 <;> by_cases h11 : i = 11#5 <;> simp_all (config := {decide := true})

def blobArgs (s : State) : State :=
  let dest := s.writeReg64 .x10 (s.readReg64 .x22 + 56#64)
  let source := dest.writeReg64 .x11 (s.readReg64 .x20)
  let count := source.writeReg64 .x12 8192
  count.setPC (s.pc + 12#64)

set_option maxRecDepth 8192 in
theorem blob_args_effect (s : State) :
    runDecoded (header.drop 16) s = blobArgs s := by
  simp (config := {decide := true}) [header, blobArgs, move, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
    Arm64.shift64, Arm64.execMoveWide, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x20, Arm64.Reg.x22, BitVec.add_assoc, addWithCarry64_add]

end Crypto.Kzg.Challenge.ARM64
