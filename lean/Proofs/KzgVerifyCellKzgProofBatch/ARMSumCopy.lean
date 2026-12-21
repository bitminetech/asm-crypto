import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy
import Proofs.BlsG1Neg.CopyMemory
import Proofs.KzgVerifyCellKzgProofBatch.ARMSumFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

attribute [local irreducible] args located launch result

open Crypto.BlsG1Neg (copyRegion copiedMemory copied_words_memory)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
structure CopyAccess (s : State) : Prop where
  align : s.spAligned = true
  read : ReadBlock s.mem (s.sp + 112#64)
  write : WriteBlock s.mem (s.readReg64 .x28)

def copied (s : State) := runDecoded (code .copy) s

theorem copy_effect (s : State) (allowed : CopyAccess s) :
    let t := copied s
    Arrays.Keep s t ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.mem = Totals.copied s.mem (s.sp + 112#64) (s.readReg64 .x28) := by
  obtain ⟨align,⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩ := allowed
  simp [State.spAligned] at align
  simp [BitVec.add_assoc] at b c d
  simp [State.readReg64,RegFile.read] at e f g h
  simp (config := {decide := true}) [copied,Arrays.Keep,code,Totals.copied,Crypto.HMACSHA256.ARM64.writeWords,
    execStp,execLdp,State.setMem,Memory.writeSized,
    State.spAligned,align,a,b,c,d,e,f,g,h,canWrite_write64,runDecoded,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc]

theorem copy_trace (s t : State) (left : CopyAccess s) (right : CopyAccess t)
    (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x28 = t.readReg64 .x28) :
    decodedEvents (code .copy) s = decodedEvents (code .copy) t := by
  obtain ⟨align,⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩ := left
  simp [State.spAligned] at align
  simp [BitVec.add_assoc] at b c d
  simp [State.readReg64,RegFile.read] at e f g h
  obtain ⟨align2,⟨a2,b2,c2,d2⟩,⟨e2,f2,g2,h2⟩⟩ := right
  simp [State.spAligned] at align2
  simp [BitVec.add_assoc] at b2 c2 d2
  simp [State.readReg64,RegFile.read] at e2 f2 g2 h2
  simp [State.readReg64,RegFile.read] at dst
  rw [sp] at align a b c d
  rw [dst] at e f g h
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,align2,a2,b2,c2,d2,e2,f2,g2,h2,
    execStp,execLdp,State.setMem,Memory.writeSized,
    State.spAligned,a,b,c,d,e,f,g,h,canWrite_write64,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc,pc,sp,dst]

#print axioms copy_effect
#print axioms copy_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
