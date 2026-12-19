import Proofs.Secp256k1Sign.SeedHeader
import Proofs.Secp256k1Sign.ARMMacCopy
import Proofs.Secp256k1Sign.ARMBlocks

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64 instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

def initHeader : List Instr :=
  [.moveWide .W64 .MOVZ .x9 56 0,.str .X64 .x9 (.Offset .sp 0),
   .moveWide .W64 .MOVZ .x9 24 0,.str .X64 .x9 (.Offset .sp 8),
   .moveWide .W64 .MOVZ .x9 32 0,.str .X64 .x9 (.Offset .sp 16),
   .stp .W64 .xzr .xzr (.Offset .sp 24),.stp .W64 .xzr .xzr (.Offset .sp 40),
   .moveWide .W64 .MOVZ .x9 128 0,.str .X64 .x9 (.Offset .sp 64),
   .moveWide .W64 .MOVZ .x9 24 0,.str .X64 .x9 (.Offset .sp 72),
   .logicalImm .W64 .ORR .x9 .xzr 0x0101010101010101,
   .stp .W64 .x9 .x9 (.Offset .sp 88),.stp .W64 .x9 .x9 (.Offset .sp 104),
   .str .B8 .xzr (.Offset .sp 120)]

theorem init_header_bytes (os) : span os 97 16 = initHeader := by cases os <;> decide +kernel

structure InitWrites (s : State) : Prop where
  align : s.spAligned = true
  w0 : s.mem.canWrite s.sp 8 = true
  w1 : s.mem.canWrite (s.sp + 8#64) 8 = true
  w2 : s.mem.canWrite (s.sp + 16#64) 8 = true
  w3 : s.mem.canWrite (s.sp + 24#64) 8 = true
  w4 : s.mem.canWrite (s.sp + 32#64) 8 = true
  w5 : s.mem.canWrite (s.sp + 40#64) 8 = true
  w6 : s.mem.canWrite (s.sp + 48#64) 8 = true
  w7 : s.mem.canWrite (s.sp + 64#64) 8 = true
  w8 : s.mem.canWrite (s.sp + 72#64) 8 = true
  w9 : s.mem.canWrite (s.sp + 88#64) 8 = true
  w10 : s.mem.canWrite (s.sp + 96#64) 8 = true
  w11 : s.mem.canWrite (s.sp + 104#64) 8 = true
  w12 : s.mem.canWrite (s.sp + 112#64) 8 = true
  sep : s.mem.canWrite (s.sp + 120#64) 1 = true

structure HeaderInitialized (s t : State) : Prop where
  memory : t.mem = seedHeader s.mem (s.sp) true
  pc : t.pc = s.pc + 64#64
  stack : t.sp = s.sp
  live : t.status = s.status
  saved : ∀ i : BitVec 5, 18#5 ≤ i → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem init_header_effect (s : State) (w : InitWrites s) :
    HeaderInitialized s (runDecoded initHeader s) := by
  obtain ⟨al,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,sep⟩ := w
  unfold State.spAligned at al
  constructor
  all_goals try
    intro i hi
    have n9 : i ≠ 9#5 := by bv_omega
  all_goals simp (config := {decide := true}) [initHeader,seedHeader,keyHeader,msgHeader,repeatWord,writeWords,runDecoded,
    execInstWithSvc,execMoveWide,execLogicalImm,evalLogical,execStp,execStr,
    State.spAligned,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

theorem init_header_public {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (ws : InitWrites s) (wt : InitWrites t) :
    decodedEvents initHeader s = decodedEvents initHeader t := by
  obtain ⟨al,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,sep⟩ := ws
  obtain ⟨al',w0',w1',w2',w3',w4',w5',w6',w7',w8',w9',w10',w11',w12',sep'⟩ := wt
  unfold State.spAligned at al al'
  simp only [sp] at al sep w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,
    initHeader,execInstWithSvc,execMoveWide,execLogicalImm,evalLogical,execStp,execStr,
    State.spAligned,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,
    State.readReg,State.readReg64,State.writeReg64,State.writeReg,State.advancePC,RegFile.read,RegFile.write,
    Memory.writeSized,State.setMem,BitVec.add_assoc,canWrite_write64, *]

end Crypto.Secp256k1.Sign.ARM64
