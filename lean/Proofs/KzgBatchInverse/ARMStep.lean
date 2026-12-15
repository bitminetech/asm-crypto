import Proofs.KzgBatchInverse.ARMCopy

namespace Crypto.Kzg.BatchInverse.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.HMACSHA256.ARM64 (writeWords)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem step_bytes :
    forwardStep = [.addSubImm .W64 .ADD .x22 .x22 1 false,.b (-108)] ∧
    backJump = [.b (-136)] ∧
    skipZero = [.addSubImm .W64 .ADD .x12 .x24 0 false,
      .stp .W64 .xzr .xzr (.PostIndex .x12 16),
      .stp .W64 .xzr .xzr (.PostIndex .x12 16),.b (-68)] := by decide +kernel

theorem step_effect (s : State) :
    runDecoded forwardStep s =
      (s.writeReg64 .x22 (s.readReg64 .x22 + 1#64)).setPC (s.pc - 104#64) ∧
    runDecoded backJump s = s.setPC (s.pc - 136#64) := by
  rw [step_bytes.1,step_bytes.2.1]
  simp (config := {decide := true}) [runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,BitVec.sub_eq_add_neg]

def cleared (s : State) :=
  let dst := s.readReg64 .x24
  let t := ((s.writeReg64 .x12 dst).writeReg64 .x12 (dst+16#64)).writeReg64 .x12 (dst+32#64)
  (t.setMem (writeWords s.mem dst (fun _ => 0) 4)).setPC (s.pc - 56#64)

theorem clear_output (s : State) (w : WriteBlock s.mem (s.readReg64 .x24)) :
    runDecoded skipZero s = cleared s := by
  obtain ⟨a,b,c,d⟩ := w
  rw [step_bytes.2.2]
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d
  simp (config := {decide := true}) [cleared,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.setMem,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,
    BitVec.sub_eq_add_neg,writeWords,a,b,c,d]

end Crypto.Kzg.BatchInverse.ARM64
