import Proofs.AES128GCMAD.ARMDecipher

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_write caller_outside_delta instructionObservation dataAccesses)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlice_subset)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside decodedEvents)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent traceWrites)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase entryCapacity outputBuffer)

def openedWritten {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 (16 + payloadCount call)

def openedFields {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 16

def openedHeader (s : State) : Arm64.Memory :=
  (s.mem.write64 (s.readReg64 .x23 + 8#64) 24#64).write64 (s.readReg64 .x23 + 16#64) (s.readReg64 .x24)

theorem output_room {base : Addr} (call : Invocation base) (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) :
    24 + payloadCount call ≤ call.outputExtent := by simpa only [call.capacity] using room

theorem written_inside_output {base : Addr} (call : Invocation base) (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat)
    (p : Addr) (inside : (openedWritten call).Contains p) : (outputBuffer call.cpu call.outputExtent).Contains p :=
  regionSlice_inside _ _ _ call.outputAccess.valid (by have := output_room call room; change 8 + (16 + payloadCount call) ≤ call.outputExtent; omega) p inside

theorem payload_inside_written {base : Addr} (call : Invocation base) (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat)
    (p : Addr) (inside : (openedPayload call).Contains p) : (openedWritten call).Contains p :=
  regionSlice_subset _ _ _ _ _ call.outputAccess.valid (by decide) (by omega)
    (by have := output_room call room; change 8 + (16 + payloadCount call) ≤ call.outputExtent; omega) p inside

theorem fields_inside_written {base : Addr} (call : Invocation base) (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat)
    (p : Addr) (inside : (openedFields call).Contains p) : (openedWritten call).Contains p :=
  regionSlice_subset _ _ _ _ _ call.outputAccess.valid (by decide) (by omega)
    (by have := output_room call room; change 8 + (16 + payloadCount call) ≤ call.outputExtent; omega) p inside

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2800000 in
theorem opened_header_effect (s : State) (offset : s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true)
    (count : s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true) :
    let out := runDecoded outputHeaderWrite s
    out.mem = openedHeader s ∧ out.readReg64 .x0 = 0#64 ∧ out.pc = s.pc + 16#64 ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp only [Reg.x23] at offset count
  simp (config := {decide := true}) [outputHeaderWrite, openedHeader, runDecoded, execInstWithSvc, execMoveWide,
    execStr, State.writeReg, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, MemWidth.bytes, Reg.x0, Reg.x9, Reg.x23, Reg.x24, offset, count, BitVec.add_assoc]
  rfl

def openedHeaderEvents (pc stack dst : Addr) : List InstructionObservation :=
  stepEvents pc stack [[], traceWrites dst [8#64], traceWrites dst [16#64], []]

set_option maxRecDepth 9500 in
set_option maxHeartbeats 3300000 in
private theorem opened_header_trace (s : State) (offset : s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true)
    (count : s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true) :
    decodedEvents outputHeaderWrite s = openedHeaderEvents s.pc s.sp (s.readReg64 .x23) := by
  simp only [Reg.x23] at offset count
  simp (config := {decide := true}) [outputHeaderWrite, decodedEvents, openedHeaderEvents, stepEvents, nextEvent,
    traceWrites, instructionObservation, dataAccesses, execInstWithSvc, execMoveWide, execStr, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Reg.x0, Reg.x9,
    Reg.x23, Reg.x24, offset, count, BitVec.add_assoc]

structure OpenedHeader {base : Addr} (call : Invocation base) (s out : State) : Prop where
  mem : out.mem = openedHeader s
  result : out.readReg64 .x0 = 0#64
  pc : out.pc = base + 0x188#64
  live : out.status = .Running
  sp : out.sp = workspaceBase call.cpu

theorem write_opened_header {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (history : LinkedExecution (imageAt base) call.cpu prior s) (decrypted : Deciphered call s)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) :
    let out := runDecoded outputHeaderWrite s
    ∃ events, LinkedExecution (imageAt base) s events out ∧ OpenedHeader call s out ∧
      events = openedHeaderEvents (base + 0x178#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x4) := by
  let out := runDecoded outputHeaderWrite s
  have extent := output_room call room
  have write (off : Nat) (fit : off + 8 ≤ call.outputExtent) : s.mem.canWrite (s.readReg64 .x23 + BitVec.ofNat 64 off) 8 = true := by
    rw [decrypted.work.output]
    exact caller_region_write _ _ call.outputAccess.valid
      (fun p inside => write_of_run history (call.outputAccess.writes p inside)) off 8 fit
  obtain ⟨memory, result, pc, live, sp⟩ := opened_header_effect s (write 8 (by omega)) (write 16 (by omega))
  have atLeave : out.pc = base + 0x188#64 := by rw [pc, decrypted.pc, BitVec.add_assoc]; rfl
  have active : out.status = .Running := live.trans decrypted.live
  obtain ⟨events, replay, path⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.2.2.2.2.2 decrypted.pc (call.images.kept history) active
  refine ⟨events, path, ⟨memory, result, atLeave, active, sp.trans decrypted.stack⟩, ?_⟩
  rw [replay.decoded_events, opened_header_trace s (write 8 (by omega)) (write 16 (by omega)),
    decrypted.pc, decrypted.stack, decrypted.work.output]

def openedHeaderWord (s : State) (i : Nat) : Addr := if i = 0 then 24#64 else s.readReg64 .x24

theorem opened_header_stores (s : State) :
    openedHeader s = writeWords s.mem (s.readReg64 .x23 + 8#64) (openedHeaderWord s) 2 := by
  simp only [openedHeader, writeWords, openedHeaderWord, Nat.reduceMul, BitVec.add_zero, if_true,
    Nat.one_ne_zero, if_false, BitVec.add_assoc, BitVec.reduceAdd]

theorem header_frame {base : Addr} (call : Invocation base) {s : State} (decrypted : Deciphered call s)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) (p : Addr) (outside : ¬(openedFields call).Contains p) :
    (openedHeader s).cells p = s.mem.cells p := by
  rw [opened_header_stores, decrypted.work.output]
  have valid : (openedFields call).Valid := regionSlice_valid _ _ _ call.outputAccess.valid (by
    have := output_room call room
    change 24 ≤ call.outputExtent
    omega)
  exact writeWords_outside _ _ _ _ p (caller_outside_delta _ valid p outside)

end Crypto.AES128GCMAD.ARM64
