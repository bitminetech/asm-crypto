import Proofs.AES128CTR.ARM64ExpandPrefix
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave)

private def move (d r : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR d .xzr r .LSL 0

def expandEntryCode : List Arm64.Instr :=
  [move .x19 .x0, move .x20 .x1, .ldp .W64 false .x9 .x10 (.Offset .x19 0),
    .stp .W64 .x9 .x10 (.Offset .sp 0), .moveWide .W64 .MOVZ .x21 4#16 0, .adr false .x22 0xe4c#64]

set_option maxRecDepth 4096 in
theorem expand_entry_bound :
    (expandInstructions.take 8).mapM decodeChunk = some (callerEnter 240#12) ∧
      ((expandInstructions.drop 8).take 6).mapM decodeChunk = some expandEntryCode ∧
      (expandInstructions.drop (0xdc / 4)).mapM decodeChunk = some (callerLeave 240#12) ∧
      expandOffset + 0x34 + 0xe4c = literalsOffset + 72 := by
  decide +kernel

def initialKeyMemory (s : Arm64.State) : Arm64.Memory :=
  (s.mem.write64 s.sp (s.mem.read64 (s.readReg64 .x0))).write64
    (s.sp + 8#64) (s.mem.read64 (s.readReg64 .x0 + 8#64))

set_option maxRecDepth 4096 in
theorem expand_key_entry_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (low : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (high : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (storeLow : s.mem.canWrite s.sp 8 = true) (storeHigh : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    let out := runDecoded expandEntryCode s
    out.mem = initialKeyMemory s ∧ out.readReg64 .x19 = s.readReg64 .x0 ∧
      out.readReg64 .x20 = s.readReg64 .x1 ∧ out.readReg64 .x21 = 4#64 ∧
      out.readReg64 .x22 = s.pc + 0xe60#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 24#64 := by
  change s.mem.canRead (s.regs.regs 0#5) 8 = true at low
  change s.mem.canRead (s.regs.regs 0#5 + 8#64) 8 = true at high
  simp only [Arm64.State.spAligned] at aligned
  simp (config := {decide := true}) [expandEntryCode, move, runDecoded, initialKeyMemory, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.execMoveWide, Arm64.evalAddrMode, Arm64.evalLogical,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.spAligned,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.shiftVal, Arm64.shift64,
    low, high, storeLow, storeHigh, aligned, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
