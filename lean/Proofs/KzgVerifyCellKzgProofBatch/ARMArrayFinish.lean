import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayScalars

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays

open Arm64 Crypto.ARM64.Imported

def lastMemory (s : State) :=
  let m := s.mem.write64 (s.sp + 80#64)
    (s.readReg64 .x9 + s.readReg64 .x26 * 2160#64 + 112#64)
  m.write64 (s.sp + 88#64) 0

theorem finish_effect (s : State) (write : Writable s) :
    let t := runDecoded finish s
    Keep s t ∧ t.pc = s.pc + 24#64 ∧
    t.readReg64 .x27 = 0 ∧
    t.mem = lastMemory s := by
  obtain ⟨align,rights⟩ := write
  simp [State.spAligned] at align
  have w10 : s.mem.canWrite (s.sp + 80#64) 8 = true := rights 10
  have w11 : s.mem.canWrite (s.sp + 88#64) 8 = true := rights 11
  simp (config := {decide := true}) [Keep,finish,store,runDecoded,execInstWithSvc,execStr,execDataProc3,
    execMoveWide,execAddSubImm,evalAddSub,addWithCarry64_add,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.setMem,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,align,w10,w11,canWrite_write64,lastMemory,BitVec.add_assoc]

#print axioms finish_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays
