import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderStart

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 12000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead)
open Transcript (work words Constants init initialized)
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

def eventLog (pc sp dst : Address) := observations pc sp (pc+64#64)
  [load (sp+56#64),[],[],[],[],[],[⟨true,dst,8⟩,⟨true,dst+8#64,8⟩],
    [⟨true,dst+16#64,8⟩],[],[⟨false,pc+11428#64,8⟩,⟨false,pc+11436#64,8⟩],
    [⟨true,dst+24#64,8⟩,⟨true,dst+32#64,8⟩],[],[],
    [⟨true,dst+40#64,8⟩,⟨true,dst+48#64,8⟩],[]]

theorem Entry.events {s : State} {r : Region} {n : Nat} (h : Entry s r n) :
    log s = eventLog s.pc s.sp (work r n).base := by
  obtain ⟨align,rd,size,off,len⟩ := h.access
  have lo (p q u v w y : Address) :
      (((s.mem.write64 p v).write64 q w).write64 u y).canRead (s.pc+11428#64) 8 = true :=
    canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ h.readLo))
  have hi (p q u v w y : Address) :
      (((s.mem.write64 p v).write64 q w).write64 u y).canRead (s.pc+11436#64) 8 = true :=
    canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ h.readHi))
  have a := h.store 0
  have b := h.store 1
  have c := h.store 2
  have d := h.store 3
  rw [← h.ptr] at a b c d ⊢
  simp [buffer,State.spAligned] at align a b c d size off len
  simp (config := {decide := true}) [log,ops,first,domain,reset,eventLog,observations,load,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execMoveWide,execDataProc1,execDataProc3,
    execAddSubImm,evalAddSub,execLdr,execLdp,execStp,execStr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,Memory.writeSized,
    State.writeReg,State.readReg,State.readReg64,State.writeReg64,State.advancePC,State.setMem,
    RegFile.read,RegFile.write,State.spAligned,buffer,BitVec.add_assoc,align,rd,size,off,len,canWrite_write64,lo,hi,a,b,c,d]

theorem Start.trace {s t : State} {p : Placement} {base : Address} {r : Region} {n : Nat}
    (h : Start p base s r n) (k : Start p base t r n) (stack : s.sp = t.sp) : log s = log t := by
  rw [h.toEntry.events,k.toEntry.events,h.pc,k.pc,stack]

#print axioms Entry.events
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Header
