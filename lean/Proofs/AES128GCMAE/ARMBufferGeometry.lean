import Proofs.AES128GCMAE.ARMFrame
import Proofs.AES128GCMAE.Capacity

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation caller_region_read)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Reference (ByteList gcmRequired)

def inputPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (inputBuffer call.cpu call.inputExtent) call.plaintext.offset call.plaintext.bytes.size

def aadPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (aadBuffer call.cpu call.aadExtent) call.associated.offset call.associated.bytes.size

def ciphertextPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 24 call.plaintext.bytes.size

private theorem byteList_fit (value : ByteList) (layout : value.WellFormed) (extent : Nat)
    (capacity : value.size ≤ extent) : value.offset + value.bytes.size ≤ extent := by
  obtain ⟨_, _, room, within⟩ := layout
  omega

theorem input_payload_valid {base : Addr} (call : Invocation base) : (inputPayload call).Valid :=
  regionSlice_valid _ _ _ call.inputAccess.valid (byteList_fit _ call.inputLayout _ call.inputSize)

theorem input_payload_inside {base : Addr} (call : Invocation base) :
    ∀ p, (inputPayload call).Contains p → (inputBuffer call.cpu call.inputExtent).Contains p :=
  regionSlice_inside _ _ _ call.inputAccess.valid (byteList_fit _ call.inputLayout _ call.inputSize)

theorem aad_payload_valid {base : Addr} (call : Invocation base) : (aadPayload call).Valid :=
  regionSlice_valid _ _ _ call.aadAccess.valid (byteList_fit _ call.aadLayout _ call.aadSize)

theorem aad_payload_inside {base : Addr} (call : Invocation base) :
    ∀ p, (aadPayload call).Contains p → (aadBuffer call.cpu call.aadExtent).Contains p :=
  regionSlice_inside _ _ _ call.aadAccess.valid (byteList_fit _ call.aadLayout _ call.aadSize)

theorem ciphertext_payload_valid {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) : (ciphertextPayload call).Valid := by
  apply regionSlice_valid _ _ _ call.outputAccess.valid
  change 24 + call.plaintext.bytes.size ≤ call.outputExtent
  have := call.capacity
  unfold gcmRequired at room
  omega

theorem ciphertext_payload_inside {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    ∀ p, (ciphertextPayload call).Contains p → (outputBuffer call.cpu call.outputExtent).Contains p := by
  apply regionSlice_inside _ _ _ call.outputAccess.valid
  change 24 + call.plaintext.bytes.size ≤ call.outputExtent
  have := call.capacity
  unfold gcmRequired at room
  omega

theorem input_encoding_kept {base : Addr} (call : Invocation base) {s : State} {obs : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu obs s) : EncodedByteList s.mem (call.cpu.readReg64 .x2) call.plaintext :=
  call.inputEncoding.preserved call.inputLayout call.inputSize call.inputAccess.valid
    (fun p belongs => shared_frame call run p (.inr (.inr (.inl belongs))))

theorem aad_encoding_kept {base : Addr} (call : Invocation base) {s : State} {obs : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu obs s) : EncodedByteList s.mem (call.cpu.readReg64 .x3) call.associated :=
  call.aadEncoding.preserved call.aadLayout call.aadSize call.aadAccess.valid
    (fun p belongs => shared_frame call run p (.inr (.inr (.inr (.inl belongs)))))

theorem source_word_read {base : Addr} (call : Invocation base) {s : State} {obs : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu obs s) (off : Nat) (header : off + 8 ≤ 24) :
    s.mem.canRead (call.cpu.readReg64 .x2 + BitVec.ofNat 64 off) 8 = true := by
  apply caller_region_read _ _ call.inputAccess.valid
    (fun p hit => read_of_run call run (call.inputAccess.bytes p hit))
  change off + 8 ≤ call.inputExtent
  have laidOut := call.inputLayout.1
  have within := call.inputLayout.2.2.1
  have extent := call.inputSize
  omega

theorem aad_word_read {base : Addr} (call : Invocation base) {s : State} {obs : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu obs s) (off : Nat) (header : off + 8 ≤ 24) :
    s.mem.canRead (call.cpu.readReg64 .x3 + BitVec.ofNat 64 off) 8 = true := by
  apply caller_region_read _ _ call.aadAccess.valid
    (fun p hit => read_of_run call run (call.aadAccess.bytes p hit))
  change off + 8 ≤ call.aadExtent
  have laidOut := call.aadLayout.1
  have within := call.aadLayout.2.2.1
  have extent := call.aadSize
  omega

end Crypto.AES128GCMAE.ARM64
