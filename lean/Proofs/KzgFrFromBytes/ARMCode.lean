import Models.KzgFrFromBytesImage
import Proofs.KzgFrFromDigest.ARMEntry

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)

def loadAndSwap : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset .x0 0),
   .ldp .W64 false .x10 .x9 (.Offset .x0 16)] ++ Crypto.Kzg.FrFromDigest.ARM64.loadAndSwap.drop 2

def loadedWords (s : State) : State :=
  let w := Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x0)
  let first := ((s.writeReg64 .x9 w.low).writeReg64 .x10 w.midLow).writeReg64 .x11 w.midHigh
  (first.writeReg64 .x12 w.high).setPC (s.pc + 24#64)

structure DigestGrant (s : State) : Prop where
  first : s.mem.canRead (s.readReg64 .x0) 8 = true
  second : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  third : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true
  fourth : s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2800000 in
theorem load_digest (s : State) (grant : DigestGrant s) :
    runDecoded loadAndSwap s = loadedWords s := by
  have h0 : s.mem.canRead (s.regs.regs 0#5) 8 = true := grant.first
  have h1 : s.mem.canRead (s.regs.regs 0#5 + 8#64) 8 = true := grant.second
  have h2 : s.mem.canRead (s.regs.regs 0#5 + 16#64) 8 = true := grant.third
  have h3 : s.mem.canRead (s.regs.regs 0#5 + 24#64) 8 = true := grant.fourth
  simp (config := {decide := true}) [loadAndSwap, Crypto.Kzg.FrFromDigest.ARM64.loadAndSwap, loadedWords, runDecoded, execInstWithSvc, execLdp, execDataProc1,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    Crypto.Kzg.FrFromDigest.digestWords, ← Crypto.Kzg.FrFromDigest.reverse_load_word, h0, h1, h2, h3, BitVec.add_assoc]
  try funext i
  all_goals simp_all

def loadPrefix : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 32 false, .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0] ++
  loadAndSwap

def locate : List Instr :=
  [.adr false .x15 (BitVec.ofNat 64 (arm64R2Offset - 72 - 60)),
   .ldp .W64 false .x2 .x3 (.Offset .x15 0),
   .ldp .W64 false .x4 .x5 (.Offset .x15 16)]

def compareLimbs : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x2 .LSL 0,
   .addSubCarry .W64 .SUBS .xzr .x10 .x3,
   .addSubCarry .W64 .SUBS .xzr .x11 .x4,
   .addSubCarry .W64 .SUBS .xzr .x12 .x5]

def beforeTest : List Instr := loadPrefix ++ locate ++ compareLimbs

def test : Instr := .bCond .CS (BitVec.ofNat 64 (arm64RejectOffset - arm64CompareOffset))

def validSetup : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .x15 72 false,
   .logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0]

def call : Instr := .bl (BitVec.ofInt 64 (arm64FrMulDelta - arm64CallOffset))

def tail (status : BitVec 16) : List Instr := .moveWide .W64 .MOVZ .x0 status 0 ::
  .addSubImm .W64 .ADD .sp .sp 32 false :: restoreCode 96

def program : List Instr := beforeTest ++ [test] ++ validSetup ++ [call] ++ tail 0 ++ tail 10

theorem exact_program : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrFromBytes.ARM64
