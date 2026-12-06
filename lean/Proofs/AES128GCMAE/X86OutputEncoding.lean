import Proofs.AES128GCMAE.X86WritebackValue

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_read64 read64_write64)
open Crypto.HMACSHA256 (EncodedByteList appended_bytes regionSlice regionSlice_subset regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference (ByteList gcmAE_accept gcmRequired gcmCiphertext_size gcmTag gcmSeal gcmSeal_size aes128Expand)

theorem ciphertext_inside_written {base : Val} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) (p : Val)
    (here : (ciphertextPayload call).Contains p) : (successWritten call).Contains p :=
  regionSlice_subset _ 24 call.plaintext.bytes.size 8 (32 + call.plaintext.bytes.size) call.outputAccess.valid
    (by decide) (by omega) (by
      change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent
      have fit := output_size call room
      omega) p here

private theorem keep_output_region {base : Val} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (m : Mem) (v : Val) (off : Nat) (lo : 8 ≤ off) (hi : off + 8 ≤ 40 + call.plaintext.bytes.size)
    (p : Val) (outside : ¬(successWritten call).Contains p) :
    (m.writeSize .q (call.cpu.regs.get .r8 + BitVec.ofNat 64 off) v).read p = m.read p := by
  have span := output_size call room
  apply write_word_keeps call off (by omega)
  exact fun h => outside (regionSlice_subset _ _ _ _ _ call.outputAccess.valid lo (by omega)
    (by change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent; omega) _ h)

attribute [local irreducible] Mem.writeSize Mem.readSize

set_option maxRecDepth 9500 in
theorem writeback_memory_frame {base : Val} (call : Invocation base) {s : Cpu} (work : WorkRegisters call.cpu s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (p : Val) (outside : ¬(successWritten call).Contains p) :
    (writeOutput s).read p = s.mem.read p := by
  have keep := fun off lo hi m v => keep_output_region call room m v off lo hi p outside
  unfold writeOutput writeTag
  rw [work.output, tag_position call work]
  change (((s.mem.writeSize .q (call.cpu.regs.get .r8 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size)) _).writeSize .q
    (call.cpu.regs.get .r8 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size) + 8#64) _).writeSize .q
    (call.cpu.regs.get .r8 + 8#64) _ |>.writeSize .q (call.cpu.regs.get .r8 + 16#64) _).read p = _
  rw [keep 16 (by decide) (by omega), keep 8 (by decide) (by omega),
    BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
    keep (24 + call.plaintext.bytes.size + 8) (by omega) (by omega),
    keep (24 + call.plaintext.bytes.size) (by omega) (by omega)]

theorem writeback_header_bytes {base : Val} (call : Invocation base) {s : Cpu} (work : WorkRegisters call.cpu s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    (writeOutput s).readSize .q (call.cpu.regs.get .r8 + 8#64) = 24#64 ∧
    (writeOutput s).readSize .q (call.cpu.regs.get .r8 + 16#64) =
      BitVec.ofNat 64 (gcmSeal call.key call.iv call.plaintext.bytes call.associated.bytes).size := by
  have fits := output_size call room
  have count : s.regs.get .r15 = BitVec.ofNat 64 call.plaintext.bytes.size := by
    rw [work.count, ← input_count call, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold writeOutput
  rw [work.output]
  constructor
  · have word := read64_write64 (writeTag s) (call.cpu.regs.get .r8 + 8#64) 24#64
    refine Eq.trans ?_ word
    rw [Mem.readSize, Mem.readSize]
    apply Mem.readN_congr _ _ _ 8
    intro i inside
    have addr := caller_region_contains_offset _ (Crypto.HMACSHA256.regionSlice_valid _ 8 8 call.outputAccess.valid (by change 16 ≤ call.outputExtent; omega)) i inside
    apply write_word_keeps call 16 (by omega)
    exact fun hit => regionSlices_disjoint _ 8 8 16 8 call.outputAccess.valid (by decide) (by change 24 ≤ call.outputExtent; omega) _ ⟨addr, hit⟩
  · rw [read64_write64, count, gcmSeal_size, BitVec.ofNat_add]

end Crypto.AES128GCMAE.X86_64
