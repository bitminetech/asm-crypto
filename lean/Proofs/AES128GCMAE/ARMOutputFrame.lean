import Proofs.AES128GCMAE.ARMOutput

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset regionSlice_inside)
open Crypto.Reference (gcmRequired)

theorem output_extent {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    24 + call.plaintext.bytes.size + 16 ≤ call.outputExtent := by
  unfold gcmRequired at room
  have := call.capacity
  omega

theorem success_written_inside {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) (p : Addr)
    (inside : (successWritten call).Contains p) : (outputBuffer call.cpu call.outputExtent).Contains p := by
  have fit := output_extent call room
  exact regionSlice_inside _ _ _ call.outputAccess.valid (by change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent; omega) p inside

theorem ciphertext_in_written {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) (p : Addr)
    (inside : (ciphertextPayload call).Contains p) : (successWritten call).Contains p := by
  have fit := output_extent call room
  exact regionSlice_subset _ _ _ _ _ call.outputAccess.valid (by decide) (by omega)
    (by change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent; omega) p inside

private theorem output_store_frame {base : Addr} (call : Invocation base) (off : Nat)
    (lower : 8 ≤ off) (ending : off + 8 ≤ 40 + call.plaintext.bytes.size)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) (p : Addr)
    (outside : ¬(successWritten call).Contains p) (m : Arm64.Memory) (word : Addr) :
    (m.write64 (call.cpu.readReg64 .x4 + BitVec.ofNat 64 off) word).cells p = m.cells p := by
  apply write_width_frame (width := .X64)
  rintro ⟨i, range, eq⟩
  have available := output_extent call room
  let buffer := outputBuffer call.cpu call.outputExtent
  have valid : (regionSlice buffer off 8).Valid := regionSlice_valid buffer _ _ call.outputAccess.valid (by
    change off + 8 ≤ call.outputExtent
    omega)
  have hit : (regionSlice buffer off 8).Contains p := by
    rw [eq]
    exact caller_region_contains_offset _ valid _ range
  exact outside (regionSlice_subset buffer _ _ 8 (32 + call.plaintext.bytes.size) call.outputAccess.valid lower (by omega)
    (by change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent; omega) p hit)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2300000 in
theorem writeback_frame {base : Addr} (call : Invocation base) {s : State} (hash : HashPrefix call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) (p : Addr)
    (outside : ¬(successWritten call).Contains p) : (wroteHeader s).cells p = s.mem.cells p := by
  have tag : tagAddress s = call.cpu.readReg64 .x4 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size) := tag_address call hash
  have tail (m : Arm64.Memory) (off : Nat) (lower : 8 ≤ off) (ending : off + 8 ≤ 40 + call.plaintext.bytes.size) (word : Addr) :=
    output_store_frame call off lower ending room p outside m word
  simp only [wroteHeader, wroteTag, hash.work.output, tag]
  rw [tail _ 16 (by decide) (by omega), tail _ 8 (by decide) (by omega)]
  change ((s.mem.write64 (call.cpu.readReg64 .x4 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size)) _).write64
    (call.cpu.readReg64 .x4 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size) + BitVec.ofNat 64 8) _).cells p = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, tail _ (24 + call.plaintext.bytes.size + 8) (by omega) (by omega),
    tail _ (24 + call.plaintext.bytes.size) (by omega) (by omega)]

end Crypto.AES128GCMAE.ARM64
