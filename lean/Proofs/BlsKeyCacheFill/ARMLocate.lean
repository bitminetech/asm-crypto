import Proofs.BlsKeyCacheFill.ARMLimit

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.ARM64.Imported
open Arm64 (State Instr)
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def addresses : List Instr := [
  .ldr .W64 .X64 false .x10 (.Offset .x22 8), .dataProc3 .W64 .MADD .x23 .x20 .x10 .x19,
  .ldr .W64 .X64 false .x10 (.Offset .x22 16), .addSubShift .W64 .ADD .x10 .x22 .x10 .LSL 0,
  .moveWide .W64 .MOVZ .x11 152 0, .dataProc3 .W64 .MADD .x24 .x20 .x11 .x10]

def statusGate : List Instr := [.ldr .W64 .X64 false .x9 (.Offset .x24 0),.cbz .W64 false .x9 96]

theorem locate_bytes : locate = addresses ++ statusGate := by decide +kernel

def inputAt (s : State) := s.readReg64 .x19 + s.readReg64 .x20 * s.mem.read64 (s.readReg64 .x22 + 8#64)
def slotAt (s : State) := s.readReg64 .x22 + s.mem.read64 (s.readReg64 .x22 + 16#64) +
    s.readReg64 .x20 * 152#64

structure Located (s t : State) : Prop where
  pc : t.pc = s.pc + 24#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  index : t.readReg64 .x20 = s.readReg64 .x20
  cache : t.readReg64 .x22 = s.readReg64 .x22
  stop : t.readReg64 .x21 = s.readReg64 .x21
  keys : t.readReg64 .x19 = s.readReg64 .x19
  input : t.readReg64 .x23 = inputAt s
  entry : t.readReg64 .x24 = slotAt s

theorem address_effect (s : State) (r : s.mem.canRead (s.readReg64 .x22 + 8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true) :
    Located s (runDecoded addresses s) := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r c
  constructor <;>
    simp (config := {decide := true}) [addresses,inputAt,slotAt,runDecoded,Arm64.execInstWithSvc,
      Arm64.execAddSubShift,Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,Arm64.execMoveWide,
      Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,Arm64.Memory.readSized,
      Arm64.execDataProc3,addWithCarry64_add,BitVec.add_assoc,r,c]

end Crypto.BlsKeyCacheFill.ARM64
