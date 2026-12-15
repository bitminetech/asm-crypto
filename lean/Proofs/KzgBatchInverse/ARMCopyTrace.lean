import Proofs.KzgBatchInverse.ARMRights

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)




open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Kzg.FrInverse.ARM64 (copyTwo copy_two_words)

def blockEvents (pc sp p q : Address) (first : Bool) : List InstructionObservation :=
  let read : Address → List Crypto.ARM64.Imported.DataAccess := fun (i : Address) => [⟨false,i,8⟩,⟨false,i+8#64,8⟩]
  let store : Address → List Crypto.ARM64.Imported.DataAccess := fun (i : Address) => [⟨true,i,8⟩,⟨true,i+8#64,8⟩]
  [⟨pc,pc+4#64,sp,sp,read p⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,if first then store q else read (p+16#64)⟩,
   ⟨pc+8#64,pc+12#64,sp,sp,if first then read (p+16#64) else store q⟩,
   ⟨pc+12#64,pc+16#64,sp,sp,store (q+16#64)⟩]

theorem block_events (k : Transfer) (s : State) (aligned : s.spAligned = true)
    (r : ReadBlock s.mem (k.source s.sp))
    (w : WriteBlock s.mem (k.dest s.sp (s.readReg64 .x24))) :
    decodedEvents (copyBlock k) s =
      blockEvents s.pc s.sp (k.source s.sp) (k.dest s.sp (s.readReg64 .x24)) false := by
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨e,f,g,h⟩ := w
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  cases k <;>
    simp (config := {decide := true}) [Transfer.source,Transfer.dest,State.readReg64,RegFile.read,
      BitVec.add_assoc] at a b c d e f g h <;>
    simp (config := {decide := true}) [copyBlock,decodedEvents,blockEvents,instructionObservation,dataAccesses,MemWidth.bytes,Transfer.source,Transfer.dest,runDecoded,
      execInstWithSvc,execLdp,execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,
      evalAddrMode,Memory.readSized,Memory.writeSized,State.readReg,State.writeReg,State.readReg64,
      State.writeReg64,State.setPC,State.advancePC,State.setMem,RegFile.read,RegFile.write,
      State.spAligned,aligned,readLimbs,writeLimbs,writeWords,wordAt,BitVec.add_assoc,a,b,c,d,e,f,g,h]

theorem prefix_events (s : State) (aligned : s.spAligned = true)
    (r : ReadBlock s.mem s.sp) (w : WriteBlock s.mem (s.readReg64 .x9)) :
    decodedEvents savePrefix s = blockEvents s.pc s.sp s.sp (s.readReg64 .x9) true := by
  have c' : (copyTwo s.mem s.sp (s.readReg64 .x9)).canRead (s.sp+16#64) 8 = true := by
    rw [copy_two_words,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r.third]
  have d' : (copyTwo s.mem s.sp (s.readReg64 .x9)).canRead (s.sp+24#64) 8 = true := by
    rw [copy_two_words,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r.fourth]
  obtain ⟨a,b,c,d⟩ := r
  obtain ⟨e,f,g,h⟩ := w
  rw [copy_bytes.1]
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  simp (config := {decide := true}) [State.readReg64,RegFile.read,copyTwo] at e f g h c' d'
  simp (config := {decide := true}) [prefixCode,decodedEvents,blockEvents,instructionObservation,dataAccesses,MemWidth.bytes,runDecoded,execInstWithSvc,execLdp,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,
    Memory.readSized,Memory.writeSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,State.setMem,RegFile.read,RegFile.write,
    State.spAligned,aligned,readLimbs,writeLimbs,writeWords,wordAt,BitVec.add_assoc,a,b,c',d',e,f,g,h]

end Crypto.Kzg.BatchInverse.ARM64
