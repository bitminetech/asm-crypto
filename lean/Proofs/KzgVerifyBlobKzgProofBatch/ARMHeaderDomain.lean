import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderFirst
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptDomain

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Transcript (domain0 domain1 elements fill preamble)

structure Literal (s : State) : Prop where
  readLo : s.mem.canRead (s.pc+11396#64) 8 = true
  readHi : s.mem.canRead (s.pc+11404#64) 8 = true
  lo : s.mem.read64 (s.pc+11396#64) = domain0
  hi : s.mem.read64 (s.pc+11404#64) = domain1
  a : s.mem.canWrite (s.readReg64 .x27+24#64) 8 = true
  b : s.mem.canWrite (s.readReg64 .x27+32#64) 8 = true
  c : s.mem.canWrite (s.readReg64 .x27+40#64) 8 = true
  d : s.mem.canWrite (s.readReg64 .x27+48#64) 8 = true

theorem domain_effect (s : State) (access : Literal s) :
    let u := runDecoded domain s
    u.readReg64 .x27 = s.readReg64 .x27 ∧ u.readReg64 .x25 = s.readReg64 .x25 ∧
    u.pc = s.pc+24#64 ∧ u.sp = s.sp ∧ u.status = s.status ∧
    u.mem = fill s.mem (s.readReg64 .x27) (s.readReg64 .x25) := by
  obtain ⟨rd,rd',lo,hi,a,b,c,d⟩ := access
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d
  simp (config := {decide := true}) [domain,fill,preamble,elements,runDecoded,execInstWithSvc,
    execMoveWide,execDataProc1,execLdp,execStp,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,Memory.writeSized,State.writeReg,State.readReg,
    State.readReg64,State.writeReg64,State.advancePC,State.setMem,RegFile.read,RegFile.write,
    rd,rd',lo,hi,a,b,c,d,BitVec.add_assoc]

theorem reset_effect (s : State) :
    let u := runDecoded reset s
    u.readReg64 .x28 = s.readReg64 .x27 + 56#64 ∧ u.readReg64 .x26 = 0#64 ∧
    u.readReg64 .x25 = s.readReg64 .x25 ∧ u.pc = s.pc+8#64 ∧ u.sp = s.sp ∧
    u.status = s.status ∧ u.mem = s.mem := by
  simp (config := {decide := true}) [reset,runDecoded,execInstWithSvc,execMoveWide,
    execAddSubImm,evalAddSub,addWithCarry64_add,State.writeReg,State.readReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms domain_effect
#print axioms reset_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
