import Models.AES128GCMAEImage
import Proofs.AES128CTR.ARM64Capacity
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave checkStraightLine routineImage)

def locals : BitVec 12 := 816#12
def returnOffset : Nat := 0x16c

private def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def entryArguments : List Instr :=
  [move .x19 .x0, move .x20 .x1, move .x21 .x2, move .x22 .x3, move .x23 .x4,
   .moveWide .W64 .MOVZ .x0 1#16 0,
   .ldr .W64 .X64 false .x24 (.Offset .x21 16), .ldr .W64 .X64 false .x9 (.Offset .x23 0)]

def capacityCheck : List Instr :=
  [.addSubImm .W64 .SUBS .x9 .x9 40#12 false, .bCond .CC 0x128#64]

def countCheck : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x24 .LSL 0, .bCond .CC 0x120#64]

def entryPrefix : List Instr := callerEnter locals ++ entryArguments ++ capacityCheck

set_option maxRecDepth 10000 in
theorem entry_layout :
    checkStraightLine (routineImage instructions) 0 entryPrefix = true ∧
    checkStraightLine (routineImage instructions) 0x48 countCheck = true ∧
    checkStraightLine (routineImage instructions) returnOffset (callerLeave locals) = true := by
  decide +kernel

def entryCount (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x2 + 16#64)
def entryCapacity (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x4)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem entry_arguments_effect (s : State)
    (input : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true)
    (output : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    let out := runDecoded entryArguments s
    out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x1 ∧
      out.readReg64 .x21 = s.readReg64 .x2 ∧ out.readReg64 .x22 = s.readReg64 .x3 ∧
      out.readReg64 .x23 = s.readReg64 .x4 ∧ out.readReg64 .x24 = entryCount s ∧
      out.readReg64 .x9 = entryCapacity s ∧ out.readReg64 .x0 = 1#64 ∧
      out.sp = s.sp ∧ out.mem = s.mem ∧ out.pc = s.pc + 32#64 ∧ out.status = s.status := by
  simp only [Reg.x2, Reg.x4] at input output
  simp (config := {decide := true}) [entryArguments, move, entryCount, entryCapacity, runDecoded,
    execInstWithSvc, execLdr, execMoveWide, evalLogical, State.readReg, State.writeReg, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x9, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.x24,
    input, output, BitVec.add_assoc]

end Crypto.AES128GCMAE.ARM64
