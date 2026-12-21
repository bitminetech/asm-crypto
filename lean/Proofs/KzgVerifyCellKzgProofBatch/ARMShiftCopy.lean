import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy
import Proofs.BlsG1Neg.CopyMemory
import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftArgs

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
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


open Crypto.BlsG1Neg (copyRegion copiedMemory copied_words_memory)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
structure CopyAccess (s : State) : Prop where
  read : ReadBlock s.mem (s.readReg64 .x11)
  write : WriteBlock s.mem (s.readReg64 .x12)

def two (m : Memory) (p q : Address) :=
  (m.write64 q (m.read64 p)).write64 (q+8#64) (m.read64 (p+8#64))

def both (m : Memory) (p q : Address) := two (two m p q) (p+16#64) (q+16#64)

def copied (s : State) := runDecoded (code .copy) s

theorem copy_effect (s : State) (allowed : CopyAccess s) :
    let t := copied s
    Arrays.Keep s t ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧
    t.mem = both s.mem (s.readReg64 .x11) (s.readReg64 .x12) := by
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩ := allowed
  simp [State.readReg64,RegFile.read] at a b c d e f g h
  simp (config := {decide := true}) [copied,Arrays.Keep,code,both,two,
    execStp,execLdp,State.setMem,Memory.writeSized,
    a,b,c,d,e,f,g,h,canRead_write64,canWrite_write64,runDecoded,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc]

theorem copy_trace (s t : State) (left : CopyAccess s) (right : CopyAccess t)
    (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) (src : s.readReg64 .x11 = t.readReg64 .x11) (dst : s.readReg64 .x12 = t.readReg64 .x12) :
    decodedEvents (code .copy) s = decodedEvents (code .copy) t := by
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩ := left
  simp [State.readReg64,RegFile.read] at a b c d e f g h
  obtain ⟨⟨a2,b2,c2,d2⟩,⟨e2,f2,g2,h2⟩⟩ := right
  simp [State.readReg64,RegFile.read] at a2 b2 c2 d2 e2 f2 g2 h2
  simp [State.readReg64,RegFile.read] at src dst
  rw [src] at a b c d
  rw [dst] at e f g h
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,a,b,c,d,e,f,g,h,a2,b2,c2,d2,e2,f2,g2,h2,
    execStp,execLdp,State.setMem,Memory.writeSized,
    canRead_write64,canWrite_write64,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc,pc,sp,src,dst]

#print axioms copy_effect
#print axioms copy_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
