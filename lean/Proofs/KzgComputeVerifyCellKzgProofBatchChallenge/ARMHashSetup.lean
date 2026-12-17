import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCapacity

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

def hashWork (s : State) :=
  s.readReg64 .x24 + 2288#64 + (s.readReg64 .x26 <<< 3)

def hashSize (s : State) :=
  CellChallenge.scratchWord (s.mem.read64 (s.readReg64 .x24))
    (s.mem.read64 (s.readReg64 .x24 + 16#64))

def hashReady (s : State) : State :=
  let a := ((s.writeReg64 .x0 (s.readReg64 .x24)).writeReg64 .x1 (s.readReg64 .x24 + 2288#64))
  let b := (a.writeReg64 .x1 (hashWork s)).writeReg64 .x2 (s.readReg64 .x24 + 64#64)
  let m := s.mem.read64 (s.readReg64 .x24)
  let n := s.mem.read64 (s.readReg64 .x24 + 16#64)
  let c := ((b.writeReg64 .x9 m).writeReg64 .x10 n).writeReg64 .x11 48
  let d := (c.writeReg64 .x9 (m * 48#64)).writeReg64 .x11 2112
  let e := (d.writeReg64 .x9 (m * 48#64 + n * 2112#64)).writeReg64 .x9 (hashSize s)
  (e.setMem (s.mem.write64 (hashWork s) (hashSize s))).setPC (s.pc + 48#64)

theorem hashArgs_effect (s : State)
    (first : s.mem.canRead (s.readReg64 .x24) 8 = true)
    (third : s.mem.canRead (s.readReg64 .x24 + 16#64) 8 = true)
    (grant : s.mem.canWrite (hashWork s) 8 = true) :
    runDecoded hashArgs s = hashReady s := by
  rw [hashArgs_bytes]
  simp (config := {decide := true}) [hashWork,State.readReg64,RegFile.read,
    BitVec.add_assoc] at first third grant
  simp (config := {decide := true}) [hashArgsOps,hashReady,hashWork,hashSize,CellChallenge.scratchWord,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,
    execDataProc3,shiftVal,shift64,execLdr,execStr,execMoveWide,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,Memory.writeSized,State.setMem,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x9,Reg.x10,Reg.x11,Reg.x24,Reg.x26,
    BitVec.add_assoc,first,third,grant]

#print axioms hashArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
