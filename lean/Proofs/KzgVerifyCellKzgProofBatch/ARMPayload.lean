import Proofs.KzgVerifyCellKzgProofBatch.ARMGate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Payload

open Crypto.KzgVerifyCellKzgProofBatch.Image
open Crypto.Keccak256 (byteLength)
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Keccak256.ARM64 (decodeChunk)

def pointer (r : Reg) : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset r 8),.addSubShift .W64 .ADD r r .x9 .LSL 0]

def ops := pointer .x20 ++ [.addSubImm .W64 .ADD .x1 .x21 16 false] ++
  pointer .x21 ++ pointer .x22 ++ pointer .x23 ++ [move .x0 .x21]

theorem image :
    byteLength (arm64Instructions.take 31) = 124 ∧
    ((arm64Instructions.drop 31).take 10).mapM decodeChunk =
      some ops := by
  decide +kernel

theorem effect (s : State)
    (a : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x22 + 8#64) 8 = true)
    (d : s.mem.canRead (s.readReg64 .x23 + 8#64) 8 = true) :
    let t := runDecoded ops s
    t.pc = s.pc + 40#64 ∧ t.mem = s.mem ∧
    t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 + s.mem.read64 (s.readReg64 .x20 + 8#64) ∧
    t.readReg64 .x21 = s.readReg64 .x21 + s.mem.read64 (s.readReg64 .x21 + 8#64) ∧
    t.readReg64 .x22 = s.readReg64 .x22 + s.mem.read64 (s.readReg64 .x22 + 8#64) ∧
    t.readReg64 .x23 = s.readReg64 .x23 + s.mem.read64 (s.readReg64 .x23 + 8#64) ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x0 = t.readReg64 .x21 ∧
    t.readReg64 .x1 = s.readReg64 .x21 + 16 := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d
  simp (config := {decide := true}) [ops,pointer,move,runDecoded,execInstWithSvc,execLdr,execAddSubShift,
    execAddSubImm,execLogicalShift,evalLogical,evalAddSub,addWithCarry64_add,shiftVal,shift64,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.readSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,a,b,c,d,BitVec.add_assoc]

#print axioms image
#print axioms effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Payload
