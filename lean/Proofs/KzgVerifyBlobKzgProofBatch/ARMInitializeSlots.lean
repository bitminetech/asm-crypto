import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializeStrides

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



def Writable (s : State) :=
  s.spAligned = true ∧
  s.mem.canWrite (s.sp + 0#64) 8 = true ∧
  s.mem.canWrite (s.sp + 8#64) 8 = true ∧
  s.mem.canWrite (s.sp + 16#64) 8 = true ∧
  s.mem.canWrite (s.sp + 24#64) 8 = true ∧
  s.mem.canWrite (s.sp + 32#64) 8 = true ∧
  s.mem.canWrite (s.sp + 40#64) 8 = true ∧
  s.mem.canWrite (s.sp + 48#64) 8 = true ∧
  s.mem.canWrite (s.sp + 56#64) 8 = true

def slotMem (s : State) :=
  let m1 := s.mem.write64 (s.sp + 0#64) (s.readReg64 .x9)
  let m2 := m1.write64 (s.sp + 8#64) (s.readReg64 .x9 + s.readReg64 .x10)
  let m3 := m2.write64 (s.sp + 16#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10)
  let m4 := m3.write64 (s.sp + 24#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x11)
  let m5 := m4.write64 (s.sp + 32#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x11 + s.readReg64 .x11)
  let m6 := m5.write64 (s.sp + 40#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11)
  let m7 := m6.write64 (s.sp + 48#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11)
  let m8 := m7.write64 (s.sp + 56#64) (s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x10)
  m8

theorem slots_effect (s : State) (write : Writable s) :
    let t := runDecoded slots s
    Keep s t ∧ t.mem = slotMem s ∧ t.pc = s.pc + 60#64 ∧
    t.readReg64 .x9 = s.readReg64 .x9 + s.readReg64 .x10 + s.readReg64 .x10 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x11 + s.readReg64 .x10 := by
  obtain ⟨align,a,b,c,d,e,f,g,h⟩ := write
  simp [State.spAligned] at align
  simp at a
  simp (config := {decide := true}) [Keep,slots,store,advance,slotMem,runDecoded,execInstWithSvc,
    execStr,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setMem,
    RegFile.read,RegFile.write,State.advancePC,State.spAligned,align,canWrite_write64,
    a,b,c,d,e,f,g,h,BitVec.add_assoc]

#print axioms slots_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
