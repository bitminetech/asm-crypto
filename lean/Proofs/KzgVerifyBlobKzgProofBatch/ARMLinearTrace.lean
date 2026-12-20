import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearCall

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)

theorem front (l : Linear) (s : State) (read : Read l s) :
    decodedEvents (fetch l) s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩,
       ⟨s.pc+8#64,s.pc+12#64,s.sp,s.sp,load (s.sp+point l)⟩,
       ⟨s.pc+12#64,s.pc+16#64,s.sp,s.sp,load (s.sp+scalar l)⟩,
       ⟨s.pc+16#64,s.pc+20#64,s.sp,s.sp,[]⟩,⟨s.pc+20#64,s.pc+24#64,s.sp,s.sp,load (s.sp+64#64)⟩] := by
  obtain ⟨align,first,second,third⟩ := read
  simp [State.spAligned] at align
  simp (config := {decide := true}) [fetch,load,move,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,execAddSubImm,evalAddSub,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,
    State.writeReg,State.readReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
    State.spAligned,BitVec.add_assoc,align,first,second,third]

theorem back (s : State) (write : Store s) :
    decodedEvents (store ++ arrange) s = observations s.pc s.sp (s.pc+40#64)
      [[⟨true,s.readReg64 .x4,8⟩],[],[],[⟨true,s.readReg64 .x4+8#64,8⟩],[],[],[],[],[]] := by
  obtain ⟨a,c⟩ := write
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a c
  simp (config := {decide := true}) [observations,store,arrange,move,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execMoveWide,execLogicalShift,evalLogical,shiftVal,shift64,
    execAddSubShift,execAddSubImm,evalAddSub,execStr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,
    State.writeReg,State.readReg,State.readReg64,State.writeReg64,State.advancePC,State.setMem,
    RegFile.read,RegFile.write,BitVec.add_assoc,a,c]

theorem same_trace (l : Linear) (p : Placement) (base : BitVec 64) (s t : State)
    (read : Read l s) (write : Store (runDecoded (fetch l) s))
    (read' : Read l t) (write' : Store (runDecoded (fetch l) t))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (ptr : buffer s = buffer t) :
    log l p base s = log l p base t := by
  obtain ⟨_,_,_,_,a,b,c,_⟩ := fetched l s read
  obtain ⟨_,_,_,_,d,e,f,_⟩ := fetched l t read'
  rw [log,log,ops,List.append_assoc,decodedEvents_append (fetch l),decodedEvents_append (fetch l),front l s read,
    front l t read',back _ write,back _ write',a,b,c,d,e,f,pc,sp,ptr]

#print axioms front
#print axioms back
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
