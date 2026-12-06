import Proofs.KzgCellChallenge.X86Index
import Proofs.KzgCellChallenge.X86WriteWord
import Proofs.KzgCellChallenge.X86LocalRights
import Proofs.KzgCellChallenge.Endian

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.ARM64 (writeWords_byte writeWords)

def recordOffset (args : Inputs) (i : Nat) := 72 + 48 * args.commitments.size + 2112 * i
def recordDest {image : Image} {base : Val} (c : Invocation image base) (i : Nat) :=
  c.cpu.regs.get .rdx + BitVec.ofNat 64 (recordOffset c.args i)

def indexRegion {args : Inputs} (layout : args.Layout) (cell : Bool) : Region :=
  ⟨if cell then layout.cellIndices else layout.commitmentIndices, 8 * args.entries.size⟩

def indexSlot (cell : Bool) : Nat := if cell then 32 else 24
def indexStoreOffset (cell : Bool) : Nat := if cell then 8 else 0
def indexStart (cell : Bool) : Nat := if cell then 201 else 187

def indexValue {args : Inputs} (i : Fin args.entries.size) (cell : Bool) : Nat :=
  if cell then args.entries[i].cellIndex.toNat else args.entries[i].commitmentIndex.toNat

theorem index_loaded {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.entries.size) (idx : s.regs.get .r15 = BitVec.ofNat 64 i.val) (cell : Bool) :
    tableAddress s (BitVec.ofNat 64 (indexSlot cell)) = (indexRegion c.request cell).base ∧
    tableEntry s (BitVec.ofNat 64 (indexSlot cell)) = (indexRegion c.request cell).base + BitVec.ofNat 64 (8 * i.val) ∧
      indexedValue s (BitVec.ofNat 64 (indexSlot cell)) = BitVec.ofNat 64 (indexValue i cell) := by
  let r := indexRegion c.request cell
  have member : r ∈ shared c.request (codeRegions image base c.cpu) := by
    apply List.mem_append_left
    cases cell <;> simp [r, indexRegion, RequestLayout.shared]
  have room : 8 * i.val + 8 ≤ r.bytes := by change _ ≤ 8 * _; have := i.isLt; omega
  have pointer : tableAddress s (BitVec.ofNat 64 (indexSlot cell)) = r.base := by
    rw [tableAddress, request]
    cases cell
    · exact view.requestWord 3
    · exact view.requestWord 4
  have selected : tableEntry s (BitVec.ofNat 64 (indexSlot cell)) = r.base + BitVec.ofNat 64 (8 * i.val) := by
    rw [tableEntry, pointer, idx, BitVec.ofNat_mul]
    bv_omega
  refine ⟨pointer, selected, ?_⟩
  rw [indexedValue, selected, view.word member _ room, byteView_read64]
  cases cell
  · exact c.encoded.commitmentIndex i
  · exact c.encoded.cellIndex i

structure IndexEffect {image : Image} {base : Val} (c : Invocation image base)
    (i : Fin c.args.entries.size) (cell : Bool) (s : Cpu) : Prop where
  view : View c (indexState cell s).mem
  bytes : ByteSpan (byteView (indexState cell s).mem)
    (c.cpu.regs.get .rdx + BitVec.ofNat 64 (recordOffset c.args i.val + indexStoreOffset cell))
    (eight (indexValue i cell))
  outside : ∀ p, ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (recordOffset c.args i.val + indexStoreOffset cell)
    8).Contains p → (indexState cell s).mem.read p = s.mem.read p

theorem index_written {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.entries.size) (idx : s.regs.get .r15 = BitVec.ofNat 64 i.val) (cell : Bool)
    (dest : s.regs.get .rdi = recordDest c i.val) : IndexEffect c i cell s := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  let off := recordOffset c.args i.val + indexStoreOffset cell
  let word := BitVec.ofNat 64 (indexValue i cell)
  have member : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by
    simp [work, exclusive]
  have fits : off + 8 ≤ work.bytes := by
    have inside := i.isLt
    cases cell <;> change _ ≤ workExtent _ _ <;>
      simp [off, indexStoreOffset, recordOffset, workExtent, inputExtent] <;> omega
  have value : indexWord cell s = Arm64.rev64 word := by
    have read := (index_loaded view request i idx cell).2.2
    cases cell
    · exact congrArg Arm64.rev64 read
    · exact congrArg Arm64.rev64 read
  have addr : s.regs.get .rdi + (if cell then 8#64 else 0#64) = work.base + BitVec.ofNat 64 off := by
    rw [dest]
    cases cell <;>
      simp [work, off, recordDest, indexStoreOffset, Inputs.work, workspace, BitVec.ofNat_add, BitVec.add_assoc]
  have update : (indexState cell s).mem = s.mem.writeSize .q (work.base + BitVec.ofNat 64 off) (Arm64.rev64 word) := by
    unfold indexState
    rw [value, addr]
  obtain ⟨after, frame⟩ := view.writeWord member off fits (Arm64.rev64 word)
  refine ⟨update.symm ▸ after, ?_, ?_⟩
  · rw [update, byteView_write64]
    intro j
    have width : (eight (indexValue i cell)).size = 8 := by simp [eight, ByteArray.size]
    have jj : j.val < 8 := width ▸ j.isLt
    have bit := writeWords_byte (byteView s.mem) (work.base + BitVec.ofNat 64 off)
      (fun _ => Arm64.rev64 word) 1 0 ⟨j.val, jj⟩ (by decide) (by decide)
    simp only [writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add] at bit
    have wordToNat : word.toNat = indexValue i cell := by
      rw [BitVec.toNat_ofNat]
      cases cell <;> exact Nat.mod_eq_of_lt (BitVec.isLt _)
    rw [word_big_endian, wordToNat] at bit
    rw [getElem!_pos (eight (indexValue i cell)) j.val j.isLt]
    exact bit
  · rw [update]
    exact frame

end Crypto.Kzg.CellChallenge.X86_64
