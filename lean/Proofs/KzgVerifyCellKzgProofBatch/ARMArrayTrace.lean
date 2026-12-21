import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayStages

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays

open Blocks (Context Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)

private theorem strides_trace (s : State) :
    decodedEvents strides s = [
      ⟨s.pc + 0#64,s.pc + 4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 4#64,s.pc + 8#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 8#64,s.pc + 12#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 12#64,s.pc + 16#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 16#64,s.pc + 20#64,s.sp,s.sp,[]⟩] := by
  simp (config := {decide := true}) [strides,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,BitVec.add_assoc,
    execAddSubImm,execMoveWide,execDataProc3,execBitfield,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]

private theorem points_trace (s : State) (write : Writable s) :
    decodedEvents points s = [
      ⟨s.pc + 0#64,s.pc + 4#64,s.sp,s.sp,[⟨true,s.sp + 0#64,8⟩]⟩,
      ⟨s.pc + 4#64,s.pc + 8#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 8#64,s.pc + 12#64,s.sp,s.sp,[⟨true,s.sp + 8#64,8⟩]⟩,
      ⟨s.pc + 12#64,s.pc + 16#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 16#64,s.pc + 20#64,s.sp,s.sp,[⟨true,s.sp + 16#64,8⟩]⟩,
      ⟨s.pc + 20#64,s.pc + 24#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 24#64,s.pc + 28#64,s.sp,s.sp,[⟨true,s.sp + 24#64,8⟩]⟩,
      ⟨s.pc + 28#64,s.pc + 32#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 32#64,s.pc + 36#64,s.sp,s.sp,[⟨true,s.sp + 32#64,8⟩]⟩] := by
  obtain ⟨align,rights⟩ := write
  simp [State.spAligned] at align
  have w0 : s.mem.canWrite s.sp 8 = true := by simpa using rights 0
  have w8 : s.mem.canWrite (s.sp + 8#64) 8 = true := rights 1
  have w16 : s.mem.canWrite (s.sp + 16#64) 8 = true := rights 2
  have w24 : s.mem.canWrite (s.sp + 24#64) 8 = true := rights 3
  have w32 : s.mem.canWrite (s.sp + 32#64) 8 = true := rights 4
  simp (config := {decide := true}) [points,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,BitVec.add_assoc,store,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.writeSized,State.setMem,State.spAligned,align,canWrite_write64,
    w0,w8,w16,w24,w32,
    advance,execAddSubShift,shiftVal,shift64,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]

private theorem scalars_trace (s : State) (write : Writable s) :
    decodedEvents scalars s = [
      ⟨s.pc + 0#64,s.pc + 4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 4#64,s.pc + 8#64,s.sp,s.sp,[⟨true,s.sp + 40#64,8⟩]⟩,
      ⟨s.pc + 8#64,s.pc + 12#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 12#64,s.pc + 16#64,s.sp,s.sp,[⟨true,s.sp + 48#64,8⟩]⟩,
      ⟨s.pc + 16#64,s.pc + 20#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 20#64,s.pc + 24#64,s.sp,s.sp,[⟨true,s.sp + 56#64,8⟩]⟩,
      ⟨s.pc + 24#64,s.pc + 28#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 28#64,s.pc + 32#64,s.sp,s.sp,[⟨true,s.sp + 64#64,8⟩]⟩,
      ⟨s.pc + 32#64,s.pc + 36#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 36#64,s.pc + 40#64,s.sp,s.sp,[⟨true,s.sp + 72#64,8⟩]⟩] := by
  obtain ⟨align,rights⟩ := write
  simp [State.spAligned] at align
  have w40 : s.mem.canWrite (s.sp + 40#64) 8 = true := rights 5
  have w48 : s.mem.canWrite (s.sp + 48#64) 8 = true := rights 6
  have w56 : s.mem.canWrite (s.sp + 56#64) 8 = true := rights 7
  have w64 : s.mem.canWrite (s.sp + 64#64) 8 = true := rights 8
  have w72 : s.mem.canWrite (s.sp + 72#64) 8 = true := rights 9
  simp (config := {decide := true}) [scalars,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,BitVec.add_assoc,store,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.writeSized,State.setMem,State.spAligned,align,canWrite_write64,
    w40,w48,w56,w64,w72,
    advance,execAddSubShift,shiftVal,shift64,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]

private theorem finish_trace (s : State) (write : Writable s) :
    decodedEvents finish s = [
      ⟨s.pc + 0#64,s.pc + 4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 4#64,s.pc + 8#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 8#64,s.pc + 12#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 12#64,s.pc + 16#64,s.sp,s.sp,[⟨true,s.sp + 80#64,8⟩]⟩,
      ⟨s.pc + 16#64,s.pc + 20#64,s.sp,s.sp,[]⟩,
      ⟨s.pc + 20#64,s.pc + 24#64,s.sp,s.sp,[⟨true,s.sp + 88#64,8⟩]⟩] := by
  obtain ⟨align,rights⟩ := write
  simp [State.spAligned] at align
  have w80 : s.mem.canWrite (s.sp + 80#64) 8 = true := rights 10
  have w88 : s.mem.canWrite (s.sp + 88#64) 8 = true := rights 11
  simp (config := {decide := true}) [finish,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,BitVec.add_assoc,store,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.writeSized,State.setMem,State.spAligned,align,canWrite_write64,
    w80,w88,
    execAddSubImm,execMoveWide,execDataProc3,evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]

theorem splitEvents (s : State) :
    events s = decodedEvents strides s ++ decodedEvents points (withStrides s) ++
      decodedEvents scalars (withPoints s) ++ decodedEvents finish (withScalars s) := by
  simp only [events,ops,decodedEvents_append,run_append,withScalars,withPoints,withStrides]


attribute [local irreducible] withStrides withPoints withScalars

variable {c : Context} {l : Layout} {v : Input} {s t u w : State}

theorem Start.trace (h : Start c l v u s) (g : Start c l v w t)
    (sp : s.sp = t.sp) : events s = events t := by
  have pc := h.passed.pc.trans g.passed.pc.symm
  rw [splitEvents,splitEvents,
    strides_trace s,strides_trace t,
    points_trace _ h.firstWrite,points_trace _ g.firstWrite,
    scalars_trace _ h.secondWrite,scalars_trace _ g.secondWrite,
    finish_trace _ h.lastWrite,finish_trace _ g.lastWrite]
  rw [h.scalars.2.2.1,h.scalars.1.1,g.scalars.2.2.1,g.scalars.1.1,
    h.points.2.2.1,h.points.1.1,g.points.2.2.1,g.points.1.1,
    h.sizes.2.2.1,h.sizes.1.1,g.sizes.2.2.1,g.sizes.1.1,pc,sp]

theorem Start.paired (h : Start c l v u s) (g : Start c l v w t)
    (sp : s.sp = t.sp) :
    ∃ log, Path c s log (cpu s) ∧ Path c t log (cpu t) ∧ log.length = 30 :=
  ⟨_,h.path,(h.trace g sp).symm ▸ g.path,rfl⟩

#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Arrays
