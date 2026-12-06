import Proofs.AES128GCMAD.ARMWorkArguments
import Proofs.AES128GCMAD.ARMHashCall
import Proofs.AES128GCMAE.ARMHashSetupTiming

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside stackRegion)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.AES128GCMAE.ARM64 (Addr Readable inputBuffer aadBuffer callStack workspaceBase wrapperRegisters
  associatedAddr associatedHeader setAssociated)
open Crypto.Poly1305.ARM64 (run_append stepEvents nextEvent)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.AES128GCMAE.ARM64 (aadSetupEvents aad_setup_trace addRegisters)
open AES128GHASH.ARM64 (inputRegion count)

def aadPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (aadBuffer call.cpu call.aadExtent) call.associated.offset call.associated.bytes.size

def ciphertextPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (inputBuffer call.cpu call.sealedExtent) call.sealed.offset (call.sealed.bytes.size - 16)

theorem aad_encoding_kept {base : Addr} (call : Invocation base) {s : State} (initial : OpeningPrefix call s) :
    EncodedByteList s.mem (aadBuffer call.cpu call.aadExtent).base call.associated := by
  apply call.aadEncoding.preserved call.aadLayout call.aadSize call.aadAccess.valid
  intro p hit
  exact initial.frame p (fun stack => call.separate p (.inl stack) (.inr (.inr (.inr (.inl hit)))))

theorem sealed_encoding_kept {base : Addr} (call : Invocation base) {s : State} (initial : OpeningPrefix call s) :
    EncodedByteList s.mem (inputBuffer call.cpu call.sealedExtent).base call.sealed := by
  apply call.sealedEncoding.preserved call.sealedLayout call.sealedSize call.sealedAccess.valid
  intro p hit
  exact initial.frame p (fun stack => call.separate p (.inl stack) (.inr (.inr (.inl hit))))

private theorem aad_extent {base : Addr} (call : Invocation base) : call.associated.offset + call.associated.bytes.size ≤ call.aadExtent := by
  have := call.aadLayout.2.2.1
  have := call.aadLayout.2.2.2
  have := call.aadSize
  omega

private theorem aad_count_fits {base : Addr} (call : Invocation base) : call.associated.bytes.size < 2 ^ 64 := by
  have bound : (call.cpu.readReg64 .x3).toNat + call.aadExtent ≤ 2 ^ 64 := call.aadAccess.valid
  have := aad_extent call
  have := call.aadLayout.1
  omega

def recordedCiphertextEvents (pc stack sealed : Addr) : List InstructionObservation :=
  stepEvents pc stack [[⟨false, sealed + 8#64, 8⟩], []]

def associatedSetupEvents (pc stack sealed aad : Addr) : List InstructionObservation :=
  recordedCiphertextEvents pc stack sealed ++ aadSetupEvents (pc + 8#64) stack aad

set_option maxRecDepth 9500 in
set_option maxHeartbeats 3000000 in
private theorem record_ciphertext_trace (s : State) (readable : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    decodedEvents recordCiphertext s = recordedCiphertextEvents s.pc s.sp (s.readReg64 .x21) := by
  simp only [Reg.x21] at readable
  simp (config := {decide := true}) [recordCiphertext, recordedCiphertextEvents, addRegisters, decodedEvents,
    stepEvents, nextEvent, instructionObservation, dataAccesses, execInstWithSvc, execLdr, evalAddSub,
    addWithCarry64_add, shiftVal, shift64, State.readReg, State.writeReg, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Reg.x21, Reg.x25, readable, BitVec.add_assoc]

private theorem associated_setup_trace (s : State) (sealedOffset : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true)
    (aad : s.mem.canRead (associatedHeader s) 8 = true) (length : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true) :
    decodedEvents (recordCiphertext ++ setAssociated) s =
      associatedSetupEvents s.pc s.sp (s.readReg64 .x21) (s.readReg64 .x22) := by
  obtain ⟨_, mem, sp, a, _, _, pc⟩ := record_ciphertext_effect s sealedOffset
  let recorded := runDecoded recordCiphertext s
  have offsetRead : recorded.mem.canRead (associatedHeader recorded) 8 = true := by
    simpa only [recorded, associatedHeader, mem, a] using aad
  have lengthRead : recorded.mem.canRead (recorded.readReg64 .x22 + 16#64) 8 = true := by
    simpa only [recorded, mem, a] using length
  rw [decodedEvents_append, record_ciphertext_trace s sealedOffset, aad_setup_trace recorded offsetRead lengthRead, pc, sp, a]
  rfl

structure AadReady {base : Addr} (call : Invocation base) (before out : State) : Prop where
  window : HashWindow call .associated out
  work : WorkArguments call out
  memory : out.mem = before.mem
  ciphertext : out.readReg64 .x25 = (ciphertextPayload call).base
  pointer : out.readReg64 .x2 = (aadPayload call).base
  length : (count out).toNat = call.associated.bytes.size
  bytes : ∀ i (inside : i < call.associated.bytes.size),
    out.mem.read8 ((aadPayload call).base + BitVec.ofNat 64 i) = call.associated.bytes[i].toBitVec

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4500000 in
theorem place_associated {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (initial : OpeningPrefix call s) :
    let out := runDecoded (recordCiphertext ++ setAssociated) s
    ∃ obs, LinkedExecution (imageAt base) s obs out ∧ AadReady call s out ∧ obs.length = 9 ∧
      obs = associatedSetupEvents (base + 0xb8#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x2) (call.cpu.readReg64 .x3) := by
  let out := runDecoded (recordCiphertext ++ setAssociated) s
  have fromSealed (p : Addr) (hit : (inputBuffer call.cpu call.sealedExtent).Contains p) : s.mem.canRead p 1 = true :=
    read_of_run start (call.sealedAccess.bytes p hit)
  have fromAad (p : Addr) (hit : (aadBuffer call.cpu call.aadExtent).Contains p) : s.mem.canRead p 1 = true :=
    read_of_run start (call.aadAccess.bytes p hit)
  have enoughSealed : 24 ≤ call.sealedExtent := by
    have := call.sealedLayout.1; have := call.sealedLayout.2.2.1; have := call.sealedSize; omega
  have enoughAad : 24 ≤ call.aadExtent := by have := aad_extent call; have := call.aadLayout.1; omega
  have sealedOffset : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true := by
    rw [initial.arguments.sealed]
    exact caller_region_read s.mem _ call.sealedAccess.valid fromSealed 8 8 (by change 8 + 8 ≤ call.sealedExtent; omega)
  have aadOffset : s.mem.canRead (associatedHeader s) 8 = true := by
    rw [associatedHeader, initial.arguments.aad]
    exact caller_region_read s.mem _ call.aadAccess.valid fromAad 8 8 (by change 8 + 8 ≤ call.aadExtent; omega)
  have aadLength : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true := by
    rw [initial.arguments.aad]
    exact caller_region_read s.mem _ call.aadAccess.valid fromAad 16 8 enoughAad
  obtain ⟨y, h, source, length, mem, stack, live, pc⟩ := first_hash_arguments s sealedOffset aadOffset aadLength
  have atHash : out.pc = base + BitVec.ofNat 64 (HashSite.associated.call.offset) := by rw [pc, initial.pc, BitVec.add_assoc]; rfl
  have active := live.trans initial.running
  obtain ⟨obs, replay, path⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.1 initial.pc (call.images.kept start) active
  have history := start.append path
  have aad := aad_encoding_kept call initial
  have sealed := sealed_encoding_kept call initial
  have aadOffsetWord : s.mem.read64 (call.cpu.readReg64 .x3 + 8#64) = BitVec.ofNat 64 call.associated.offset := aad.offset
  have aadCountWord : s.mem.read64 (call.cpu.readReg64 .x3 + 16#64) = BitVec.ofNat 64 call.associated.bytes.size := aad.count
  have sealedOffsetWord : s.mem.read64 (call.cpu.readReg64 .x2 + 8#64) = BitVec.ofNat 64 call.sealed.offset := sealed.offset
  have pointer : out.readReg64 .x2 = (aadPayload call).base := by
    rw [source, associatedAddr, associatedHeader, initial.arguments.aad, aadOffsetWord]
    rfl
  have byteCount : (count out).toNat = call.associated.bytes.size := by
    change (out.readReg64 .x3).toNat = _
    rw [length, initial.arguments.aad, aadCountWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (aad_count_fits call)]
  have sourceRegion : inputRegion out = aadPayload call := by unfold inputRegion; rw [pointer, byteCount]; rfl
  have aadInside (p : Addr) (hit : (aadPayload call).Contains p) :=
    regionSlice_inside _ _ _ call.aadAccess.valid (aad_extent call) p hit
  have access : Readable out.mem (inputRegion out) := by
    rw [sourceRegion]
    exact ⟨regionSlice_valid _ _ _ call.aadAccess.valid (aad_extent call),
      fun p hit => read_of_run history (call.aadAccess.bytes p (aadInside p hit))⟩
  have disjoint : (stackRegion (workspaceBase call.cpu) 16).Disjoint (inputRegion out) := by
    rw [sourceRegion]
    intro p hit
    exact call.separate p (.inl (child_inside call 16 (by decide) p hit.1))
      (.inr (.inr (.inr (.inl (aadInside p hit.2)))))
  have address : out.readReg64 .x25 = (ciphertextPayload call).base := by
    have stored := (record_ciphertext_effect s sealedOffset).1
    rw [ciphertextAddress, initial.arguments.sealed, sealedOffsetWord] at stored
    change out.readReg64 .x25 = _
    simp only [out, run_append]
    exact ((decoded_register_frame (fun i => i == 25) setAssociated _ (by decide +kernel)).regs 25#5 (by decide)).trans stored
  refine ⟨obs, path, ⟨⟨atHash, active, stack.trans initial.stack, y.trans (congrArg (· + 768#64) initial.stack),
    h.trans (congrArg (· + 704#64) initial.stack), access, disjoint⟩,
    initial.arguments.frame (decoded_register_frame _ _ _ (by decide +kernel)), mem, address, pointer, byteCount, ?_⟩, ?_, ?_⟩
  · intro i fits
    rw [mem]
    simp only [aadPayload, aadBuffer, regionSlice, BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa only [getElem!_pos call.associated.bytes i fits] using aad.bytes ⟨i, fits⟩
  · rw [replay.event_count]; decide +kernel
  · rw [replay.decoded_events, associated_setup_trace s sealedOffset aadOffset aadLength, initial.pc,
      initial.stack, initial.arguments.sealed, initial.arguments.aad]

end Crypto.AES128GCMAD.ARM64
