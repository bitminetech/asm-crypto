import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy
import Proofs.BlsG1Neg.CopyMemory
import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateAddSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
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

attribute [local irreducible] total addEntry added

open Crypto.BlsG1Neg (copyRegion copiedMemory copied_words_memory)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
def slotAddr (s : State) := s.readReg64 .x28 + (s.mem.read64 (s.sp + 96#64) <<< 5)
structure CopyAccess (s : State) : Prop where
  align : s.spAligned = true
  index : s.mem.canRead (s.sp + 96#64) 8 = true
  read : ReadBlock s.mem (s.sp + 112#64)
  write : WriteBlock s.mem (slotAddr s)

def copied (s : State) := runDecoded (code .copy) s

theorem copy_effect (s : State) (allowed : CopyAccess s) :
    let t := copied s
    Arrays.Keep s t ∧ t.pc = s.pc + 24#64 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 ∧
    t.readReg64 .x13 = s.mem.read64 (s.sp + 96#64) ∧
    t.mem = Totals.copied s.mem (s.sp + 112#64) (slotAddr s) := by
  obtain ⟨align,index,⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩ := allowed
  simp [State.spAligned] at align
  simp [BitVec.add_assoc] at b c d
  simp [slotAddr,State.readReg64,RegFile.read,BitVec.add_assoc] at e f g h
  simp (config := {decide := true}) [copied,Arrays.Keep,code,Totals.copied,Crypto.HMACSHA256.ARM64.writeWords,
    execLdr,execAddSubShift,shiftVal,shift64,evalAddSub,addWithCarry64_add,index,slotAddr,execStp,execLdp,State.setMem,Memory.writeSized,
    State.spAligned,align,a,b,c,d,e,f,g,h,canWrite_write64,runDecoded,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc]

theorem copy_trace (s t : State) (left : CopyAccess s) (right : CopyAccess t)
    (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) (dst : slotAddr s = slotAddr t) :
    decodedEvents (code .copy) s = decodedEvents (code .copy) t := by
  obtain ⟨align,index,⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩ := left
  simp [State.spAligned] at align
  simp [BitVec.add_assoc] at b c d
  simp [slotAddr,State.readReg64,RegFile.read,BitVec.add_assoc] at e f g h
  obtain ⟨align2,index2,⟨a2,b2,c2,d2⟩,⟨e2,f2,g2,h2⟩⟩ := right
  simp [State.spAligned] at align2
  simp [BitVec.add_assoc] at b2 c2 d2
  simp [slotAddr,State.readReg64,RegFile.read,BitVec.add_assoc] at e2 f2 g2 h2
  simp [slotAddr,State.readReg64,RegFile.read] at dst
  rw [sp] at dst
  rw [sp] at align a b c d index e f g h
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,index2,align2,a2,b2,c2,d2,e2,f2,g2,h2,
    execLdr,execAddSubShift,shiftVal,shift64,evalAddSub,addWithCarry64_add,index,execStp,execLdp,State.setMem,Memory.writeSized,
    State.spAligned,a,b,c,d,e,f,g,h,canWrite_write64,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc,pc,sp]
  simp only [← BitVec.add_assoc,dst,and_self]

#print axioms copy_effect
#print axioms copy_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
