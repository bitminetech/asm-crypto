import Proofs.KzgRecoverCellsAndKzgProofs.ARMWordOps
import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftWords

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 20000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.WordLoop
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift (both two)

def src (b : Site) (s : State) :=
  match b with
  | .stride => s.readReg64 .x10
  | _ => s.readReg64 .x11

def dst (b : Site) (s : State) :=
  match b with
  | .stride => s.readReg64 .x11
  | _ => s.readReg64 .x12

open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
structure CopyAccess (b : Site) (s : State) : Prop where
  read : ReadBlock s.mem (src b s)
  write : WriteBlock s.mem (dst b s)

def copied (b : Site) (s : State) := runDecoded (code b) s

theorem copy_effect (b : Site) (s : State) (allowed : CopyAccess b s) :
    let t := copied b s
    FactorCall.Keep s t ∧ t.pc = s.pc + 16#64 ∧
    (b = .stride → t.readReg64 .x9 = s.readReg64 .x9) ∧
    t.mem = both s.mem (src b s) (dst b s) := by
  obtain ⟨⟨a,bb,c,d⟩,⟨e,f,g,h⟩⟩ := allowed
  cases b <;> simp [src,dst,State.readReg64,RegFile.read] at a bb c d e f g h
  all_goals simp (config := {decide := true}) [copied,FactorCall.Keep,code,both,two,src,dst,
    execStp,execLdp,State.setMem,Memory.writeSized,
    a,bb,c,d,e,f,g,h,canRead_write64,canWrite_write64,runDecoded,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc]

theorem copy_trace (b : Site) (s t : State) (left : CopyAccess b s) (right : CopyAccess b t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (p : src b s = src b t) (q : dst b s = dst b t) :
    decodedEvents (code b) s = decodedEvents (code b) t := by
  obtain ⟨⟨a,bb,c,d⟩,⟨e,f,g,h⟩⟩ := left
  obtain ⟨⟨a2,b2,c2,d2⟩,⟨e2,f2,g2,h2⟩⟩ := right
  cases b <;> simp [src,dst,State.readReg64,RegFile.read] at a bb c d e f g h a2 b2 c2 d2 e2 f2 g2 h2 p q
  all_goals rw [p] at a bb c d
  all_goals rw [q] at e f g h
  all_goals simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,a,bb,c,d,e,f,g,h,a2,b2,c2,d2,e2,f2,g2,h2,
    execStp,execLdp,State.setMem,Memory.writeSized,
    canRead_write64,canWrite_write64,execInstWithSvc,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc,pc,sp,p,q]

#print axioms copy_effect
#print axioms copy_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.WordLoop
