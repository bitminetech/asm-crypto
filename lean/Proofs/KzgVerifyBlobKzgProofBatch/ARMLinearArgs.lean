import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


def points (l : Linear) (s : State) := s.mem.read64 (s.sp + point l)
def scalars (l : Linear) (s : State) := s.mem.read64 (s.sp + scalar l)
def buffer (s : State) := s.mem.read64 (s.sp + 64#64)
def dest (l : Linear) (s : State) := s.readReg64 .x23 + (524288#64 + gap l)

structure Read (l : Linear) (s : State) : Prop where
  align : s.spAligned = true
  points : s.mem.canRead (s.sp + point l) 8 = true
  scalars : s.mem.canRead (s.sp + scalar l) 8 = true
  buffer : s.mem.canRead (s.sp + 64#64) 8 = true
def Store (s : State) :=
  s.mem.canWrite (s.readReg64 .x4) 8 = true ∧ s.mem.canWrite (s.readReg64 .x4 + 8#64) 8 = true

theorem fetched (l : Linear) (s : State) (g : Read l s) :
    let t := runDecoded (fetch l) s
    t.readReg64 .x0 = dest l s ∧ t.readReg64 .x1 = points l s ∧
    t.readReg64 .x2 = scalars l s ∧ t.readReg64 .x3 = s.readReg64 .x25 ∧
    t.readReg64 .x4 = buffer s ∧ t.pc = s.pc+24#64 ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  obtain ⟨align,first,second,third⟩ := g
  simp [State.spAligned] at align
  simp (config := {decide := true}) [runDecoded,fetch,move,execInstWithSvc,execLdr,
    execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.readSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.spAligned,align,first,second,third,points,scalars,buffer,dest,BitVec.add_assoc]
  cases l <;> rfl

theorem prepared (s : State) (g : Store s) :
    let t := runDecoded (store ++ arrange) s
    t.readReg64 .x0 = s.readReg64 .x1 ∧ t.readReg64 .x1 = s.readReg64 .x2 ∧
    t.readReg64 .x2 = s.readReg64 .x4 ∧ t.readReg64 .x3 = s.readReg64 .x4 + 8#64 ∧
    t.readReg64 .x4 = s.readReg64 .x0 ∧ t.pc = s.pc+40#64 ∧
    t.sp = s.sp ∧ t.status = s.status ∧
    t.mem = (s.mem.write64 (s.readReg64 .x4) (s.readReg64 .x3)).write64
      (s.readReg64 .x4 + 8#64) (37160#64 + (s.readReg64 .x3 <<< 5)) := by
  obtain ⟨first,second⟩ := g
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at first second
  simp (config := {decide := true}) [runDecoded,store,arrange,move,execInstWithSvc,execStr,
    execAddSubImm,execMoveWide,execAddSubShift,evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,
    shiftVal,shift64,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.writeSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,first,second,BitVec.add_assoc]

#print axioms fetched
#print axioms prepared
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
