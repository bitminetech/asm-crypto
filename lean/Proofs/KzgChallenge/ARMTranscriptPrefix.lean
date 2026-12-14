import Proofs.KzgChallenge.ARMArguments
import Proofs.HMACSHA256.ARM64Memory

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.Challenge.ARM64.Qualified

open Arm64 (Instr State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.HMACSHA256.ARM64 (writeWords)

def headerCode : List Instr :=
  [.moveWide .W64 .MOVZ .x9 128 0,
   .moveWide .W64 .MOVK .x9 2 16,
   .moveWide .W64 .MOVZ .x10 24 0,
   .stp .W64 .x9 .x10 (.Offset .x22 0),
   .moveWide .W64 .MOVZ .x9 80 0,
   .moveWide .W64 .MOVK .x9 2 16,
   .str .X64 .x9 (.Offset .x22 16)]

def domainCode : List Instr :=
  [.adr false .x9 0x40f4,
   .ldp .W64 false .x10 .x11 (.Offset .x9 0),
   .stp .W64 .x10 .x11 (.Offset .x22 24),
   .moveWide .W64 .MOVZ .x10 16 48,
   .stp .W64 .xzr .x10 (.Offset .x22 40)]

theorem probe_prefix (profile : Profile) :
    checkStraightLine (routineImage (chunks profile.probe)) 64 headerCode = true ∧
    checkStraightLine (routineImage (chunks profile.probe)) 92 domainCode = true := by
  cases profile <;> decide +kernel

theorem delivery_prefix (profile : Profile) :
    checkStraightLine (routineImage (chunks profile.delivery)) 64 headerCode = true ∧
    checkStraightLine (routineImage (chunks profile.delivery)) 92 domainCode = true := by
  cases profile <;> decide +kernel

def headerWord : Nat → BitVec 64
  | 0 => 131200
  | 1 => 24
  | _ => 131152

def headerMemory (s : State) : Arm64.Memory := writeWords s.mem (s.readReg64 .x22) headerWord 3

def headerState (s : State) : State :=
  let withHeader := s.setMem (headerMemory s)
  let count := withHeader.writeReg64 .x9 131152
  let offset := count.writeReg64 .x10 24
  offset.setPC (s.pc + 28#64)

structure HeaderGrants (s : State) : Prop where
  size : s.mem.canWrite (s.readReg64 .x22) 8 = true
  offset : s.mem.canWrite (s.readReg64 .x22 + 8#64) 8 = true
  count : s.mem.canWrite (s.readReg64 .x22 + 16#64) 8 = true

theorem header_effect (s : State) (grants : HeaderGrants s) :
    runDecoded headerCode s = headerState s := by
  obtain ⟨size, offset, count⟩ := grants
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at size offset count
  simp (config := {decide := true}) [headerCode, headerState, headerMemory, headerWord,
    writeWords, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execStp, Arm64.execStr,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.MemWidth.bytes, Arm64.Memory.writeSized, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x22, size, offset, count, BitVec.add_assoc]
  funext i
  by_cases h9 : i = 9#5 <;> by_cases h10 : i = 10#5 <;> simp_all (config := {decide := true})

def domainMemory (s : State) : Arm64.Memory :=
  let dst := s.readReg64 .x22
  let first := s.mem.write64 (dst + 24#64) 0x4556424f4c425346#64
  let second := first.write64 (dst + 32#64) 0x5f31565f59464952#64
  let third := second.write64 (dst + 40#64) 0#64
  third.write64 (dst + 48#64) 0x0010000000000000#64

def prefixedState (s : State) : State :=
  let withDomain := s.setMem (domainMemory s)
  let pool := withDomain.writeReg64 .x9 (s.pc + 0x40f4#64)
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

theorem domain_effect (s : State) (grants : DomainGrants s) :
    runDecoded domainCode s = prefixedState s := by
  obtain ⟨readLo, readHi, lo, hi, w24, w32, w40, w48⟩ := grants
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at w24 w32 w40 w48
  simp (config := {decide := true}) [domainCode, prefixedState, domainMemory, runDecoded,
    Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x22,
    readLo, readHi, lo, hi, w24, w32, w40, w48, BitVec.add_assoc]
  funext i
  by_cases h10 : i = 10#5 <;> by_cases h11 : i = 11#5 <;> simp_all (config := {decide := true})

#print axioms header_effect
#print axioms domain_effect

end Crypto.Kzg.Challenge.ARM64.Qualified
