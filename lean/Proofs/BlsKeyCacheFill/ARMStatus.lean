import Proofs.BlsKeyCacheFill.ARMEnd
import Proofs.BlsKeyCacheFill.Comparison

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm)
open Arm64 (State Instr)
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def compareStart : List Instr := [addImm .x13 .x24 8,addImm .x14 .x23 0,.moveWide .W64 .MOVZ .x15 0 0]
def comparePair : List Instr := [.ldp .W64 false .x9 .x10 (.PostIndex .x13 16),
  .ldp .W64 false .x11 .x12 (.PostIndex .x14 16),
  .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,.logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
  .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0,.logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0]
def compareEnd : List Instr := [.addSubImm .W64 .SUBS .xzr .x15 0 false,.bCond .EQ 120]

theorem compare_bytes : compareKey = compareStart ++ comparePair ++ comparePair ++ comparePair ++ compareEnd :=
  by decide +kernel

def tag (s : State) := s.mem.read64 (s.readReg64 .x24)

theorem status_effect (s : State) (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    runDecoded statusGate s =
      (s.writeReg64 .x9 (tag s)).setPC (s.pc + if tag s = 0#64 then 100#64 else 8#64) := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at read
  simp (config := {decide := true}) [statusGate,runDecoded,tag,Arm64.execInstWithSvc,Arm64.execLdr,
    Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPC,Arm64.Memory.readSized,BitVec.add_assoc,read]
  split <;> rfl

end Crypto.BlsKeyCacheFill.ARM64
