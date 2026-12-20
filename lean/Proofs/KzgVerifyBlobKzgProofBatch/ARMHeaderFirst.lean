import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderOps
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)
open Transcript (words)

def buffer (s : State) := s.mem.read64 (s.sp + 56#64)
def count (s : State) := s.readReg64 .x25
def initial (s : State) := runDecoded first s

structure Access (s : State) : Prop where
  aligned : s.spAligned = true
  read : s.mem.canRead (s.sp+56#64) 8 = true
  size : s.mem.canWrite (buffer s) 8 = true
  offset : s.mem.canWrite (buffer s+8#64) 8 = true
  length : s.mem.canWrite (buffer s+16#64) 8 = true

theorem metadata (s : State) (ok : Access s) :
    let u := initial s
    u.readReg64 .x27 = buffer s ∧ u.readReg64 .x25 = count s ∧ u.pc = s.pc+32#64 ∧
    u.sp = s.sp ∧ u.status = s.status ∧
    u.mem = writeWords s.mem (buffer s) (words (count s)) 3 := by
  obtain ⟨align,read,a,b,c⟩ := ok
  simp (config := {decide := true}) [initial,first,buffer,count,words,writeWords,runDecoded,
    execInstWithSvc,execMoveWide,execDataProc3,execAddSubImm,evalAddSub,execLdr,execStp,
    execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.writeReg,State.readReg,State.readReg64,State.writeReg64,
    State.advancePC,State.setMem,RegFile.read,RegFile.write,State.spAligned,
    addWithCarry64_add,BitVec.add_assoc] at align read a b c ⊢
  simp [align,read,a,b,c,BitVec.add_assoc]

#print axioms metadata
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
