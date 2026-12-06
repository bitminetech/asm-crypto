import Proofs.AES128GCMAE.RISCVWritebackReplay
import Proofs.AES128GCMAE.RISCVHashCompose

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Crypto.Reference (gcmRequired)

def outputSlot {base : Addr} (call : Invocation base) (off len : Nat) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) off len

theorem output_slot_valid {base : Addr} (call : Invocation base) (off len : Nat) (fits : off + len ≤ call.outputExtent) :
    (outputSlot call off len).Valid :=
  regionSlice_valid _ _ _ call.outputAccess.valid fits

theorem output_slot_cell {base : Addr} (call : Invocation base) (off len i : Nat) (fits : off + len ≤ call.outputExtent)
    (here : i < len) : (outputSlot call off len).Contains (call.cpu.reg 14#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ (output_slot_valid call off len fits) i here

theorem output_word_frame {base : Addr} (call : Invocation base) (off : Nat) (fit : off + 8 ≤ call.outputExtent)
    (m : Arm64.Memory) (value p : Addr) (outside : ¬ (outputSlot call off 8).Contains p) :
    (m.write64 (call.cpu.reg 14#5 + BitVec.ofNat 64 off) value).cells p = m.cells p := by
  apply Crypto.AES128GCMAE.ARM64.write_width_frame (width := .X64)
  rintro ⟨i, hi, rfl⟩
  exact outside (output_slot_cell call off 8 i fit hi)

theorem output_word_disjoint {base : Addr} (call : Invocation base) (a n b m : Nat)
    (fitA : a + n ≤ call.outputExtent) (fitB : b + m ≤ call.outputExtent)
    (outside : a + n ≤ b ∨ b + m ≤ a) : (outputSlot call a n).Disjoint (outputSlot call b m) := by
  rcases outside with left | right
  · exact regionSlices_disjoint _ _ _ _ _ call.outputAccess.valid left fitB
  · intro p both
    exact regionSlices_disjoint _ _ _ _ _ call.outputAccess.valid right fitA p ⟨both.2, both.1⟩

theorem written_contains {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (off len : Nat) (lower : 8 ≤ off) (upper : off + len ≤ 40 + call.plaintext.bytes.size) (p : Addr)
    (hit : (outputSlot call off len).Contains p) : call.written.Contains p := by
  have total := room.trans call.capacity
  unfold gcmRequired at total
  unfold Invocation.written
  rw [if_neg (Nat.not_lt.mpr room)]
  exact regionSlice_subset _ off len 8 (32 + call.plaintext.bytes.size) call.outputAccess.valid lower
    (by omega) (by change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent; omega) p hit

theorem write_output_frame {base : Addr} (call : Invocation base) (s : CPU)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) (p : Addr)
    (outside : ¬call.written.Contains p) : (writeOutput call s).cells p = s.mem.cells p := by
  have fit := room.trans call.capacity
  unfold gcmRequired at fit
  have keep (m : Arm64.Memory) (off : Nat) (v : Addr) (lo : 8 ≤ off) (hi : off + 8 ≤ 40 + call.plaintext.bytes.size) :
      (m.write64 (call.cpu.reg 14#5 + BitVec.ofNat 64 off) v).cells p = m.cells p :=
    output_word_frame call off (by omega) m v p (fun hit => outside (written_contains call room off 8 lo hi p hit))
  simp only [writeOutput, writeTag, tagRegion, regionSlice, outputBuffer]
  rw [keep _ 16 _ (by decide) (by omega), keep _ 8 _ (by decide) (by omega)]
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  rw [keep _ (24 + call.plaintext.bytes.size + 8) _ (by omega) (by omega),
    keep _ (24 + call.plaintext.bytes.size) _ (by omega) (by omega)]

theorem write_tag_frame {base : Addr} (call : Invocation base) (s : CPU)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) (p : Addr)
    (outside : ¬(tagRegion call).Contains p) : (writeTag call s).cells p = s.mem.cells p := by
  have fit := room.trans call.capacity
  unfold gcmRequired at fit
  have keep (m : Arm64.Memory) (off : Nat) (v : Addr) (lo : 24 + call.plaintext.bytes.size ≤ off)
      (hi : off + 8 ≤ 24 + call.plaintext.bytes.size + 16) :
      (m.write64 (call.cpu.reg 14#5 + BitVec.ofNat 64 off) v).cells p = m.cells p := by
    apply output_word_frame call off (by omega) m v p
    exact fun hit => outside (regionSlice_subset _ off 8 (24 + call.plaintext.bytes.size) 16 call.outputAccess.valid lo hi fit p hit)
  simp only [writeTag, tagRegion, regionSlice, outputBuffer, BitVec.add_assoc,
    ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  rw [keep _ (24 + call.plaintext.bytes.size + 8) _ (by omega) (by omega),
    keep _ (24 + call.plaintext.bytes.size) _ (by omega) (by omega)]

theorem output_read64_preserved {base : Addr} (call : Invocation base) (before out : Arm64.Memory) (off : Nat)
    (fit : off + 8 ≤ call.outputExtent)
    (same : ∀ p, (outputSlot call off 8).Contains p → out.cells p = before.cells p) :
    out.read64 (call.cpu.reg 14#5 + BitVec.ofNat 64 off) = before.read64 (call.cpu.reg 14#5 + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  exact same _ (output_slot_cell call off 8 i.val fit i.isLt)

theorem read_written_word (m : Arm64.Memory) (p v : Addr) : (m.write64 p v).read64 p = v := by
  simpa only [writeWords, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    writeWords_word m p (fun _ => v) 1 0 (by decide) (by decide)

end Crypto.AES128GCMAE.RISCV64
