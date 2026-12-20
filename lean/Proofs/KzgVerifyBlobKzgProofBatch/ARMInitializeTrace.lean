import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeFinish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)



open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

theorem payload_trace (s : State) (read : Readable s) :
    decodedEvents payload s = observations s.pc s.sp (s.pc + 28#64)
      [load (s.readReg64 .x1+8#64),[],load (s.readReg64 .x2+8#64),[],load (s.readReg64 .x3+8#64),[]] := by
  obtain ⟨a,b,c⟩ := read
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c
  simp (config := {decide := true}) [payload,pointer,decodedEvents,instructionObservation,dataAccesses,observations,load,execInstWithSvc,execLdr,execAddSubShift,
    execAddSubImm,evalAddSub,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,a,b,c,BitVec.add_assoc]

#print axioms payload_trace

theorem strides_trace (s : State) :
    decodedEvents strides s = observations s.pc s.sp (s.pc + 16#64)
      [[],[],[]] := by
  simp (config := {decide := true}) [strides,decodedEvents,instructionObservation,dataAccesses,observations,execInstWithSvc,execAddSubImm,
    evalAddSub,execMoveWide,execDataProc3,execBitfield,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    BitVec.add_assoc]

#print axioms strides_trace

theorem slots_trace (s : State) (write : Writable s) :
    decodedEvents slots s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[⟨true,s.sp+0#64,8⟩]⟩,
      ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+8#64,s.pc+12#64,s.sp,s.sp,[⟨true,s.sp+8#64,8⟩]⟩,
      ⟨s.pc+12#64,s.pc+16#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+16#64,s.pc+20#64,s.sp,s.sp,[⟨true,s.sp+16#64,8⟩]⟩,
      ⟨s.pc+20#64,s.pc+24#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+24#64,s.pc+28#64,s.sp,s.sp,[⟨true,s.sp+24#64,8⟩]⟩,
      ⟨s.pc+28#64,s.pc+32#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+32#64,s.pc+36#64,s.sp,s.sp,[⟨true,s.sp+32#64,8⟩]⟩,
      ⟨s.pc+36#64,s.pc+40#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+40#64,s.pc+44#64,s.sp,s.sp,[⟨true,s.sp+40#64,8⟩]⟩,
      ⟨s.pc+44#64,s.pc+48#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+48#64,s.pc+52#64,s.sp,s.sp,[⟨true,s.sp+48#64,8⟩]⟩,
      ⟨s.pc+52#64,s.pc+56#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+56#64,s.pc+60#64,s.sp,s.sp,[⟨true,s.sp+56#64,8⟩]⟩] := by
  obtain ⟨align,a,b,c,d,e,f,g,h⟩ := write
  simp [State.spAligned] at align
  simp at a
  simp (config := {decide := true}) [slots,store,advance,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    execStr,execAddSubShift,evalAddSub,shiftVal,shift64,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,State.spAligned,align,canWrite_write64,
    a,b,c,d,e,f,g,h,BitVec.add_assoc]

#print axioms slots_trace

theorem finish_trace (s : State) (align : s.spAligned = true) (write : s.mem.canWrite (s.sp+64#64) 8 = true) :
    decodedEvents finish s = observations s.pc s.sp (s.pc + 20#64)
      [[],[],[],[⟨true,s.sp+64#64,8⟩]] := by
  simp [State.spAligned] at align
  simp (config := {decide := true}) [finish,store,decodedEvents,instructionObservation,dataAccesses,observations,execInstWithSvc,execStr,execDataProc3,
    execMoveWide,execAddSubImm,evalAddSub,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.setMem,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,align,write,BitVec.add_assoc]

#print axioms finish_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
