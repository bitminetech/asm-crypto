import Proofs.KzgCellChallenge.RISCVRecordData

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.Poly1305.RISCV64 (Op execute loaded CodeGrants Replay)

def indexSite (cell : Bool) : EndianSite := if cell then .cellIndex else .commitmentIndex

def indexOffset (args : Inputs) (i : Nat) (cell : Bool) :=
  recordOffset args i + (if cell then 8 else 0)

structure IndexWrite {image : Image} {base : Addr} (c : Invocation image base) (s : CPU)
    (i : Fin c.args.entries.size) (cell : Bool) : Prop where
  grants : ∀ j < 8, s.mem.canWrite (endianAddress (indexSite cell) s j) 1 = true
  view : MemoryView c (endianState (indexSite cell) s).mem
  contents : ByteSpan (endianState (indexSite cell) s).mem
    (c.cpu.reg 12#5 + BitVec.ofNat 64 (indexOffset c.args i.val cell)) (eight (recordIndex i cell))
  outside : ∀ p, ¬(regionSlice (c.args.work (c.cpu.reg 12#5)) (indexOffset c.args i.val cell) 8).Contains p →
    (endianState (indexSite cell) s).mem.cells p = s.mem.cells p

theorem index_write {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (i : Fin c.args.entries.size) (cell : Bool)
    (cursor : s.reg 22#5 = recordDest c i.val) (value : s.reg 14#5 = BitVec.ofNat 64 (recordIndex i cell)) :
    IndexWrite c s i cell := by
  let word := BitVec.ofNat 64 (recordIndex i cell)
  let work := c.args.work (c.cpu.reg 12#5)
  let off := indexOffset c.args i.val cell
  let dest := work.base + BitVec.ofNat 64 off
  have workMem : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by
    simp [work, exclusive]
  have fits : off + 8 ≤ work.bytes := by
    have inside := i.isLt
    cases cell <;> change _ ≤ workExtent _ _ <;>
      simp [off, indexOffset, recordOffset, workExtent, inputExtent] <;> omega
  have cursorWord : s.reg (22 : Reg) = recordDest c i.val := cursor
  have address : s.reg (indexSite cell).dest + BitVec.ofNat 64 (indexSite cell).disp = dest := by
    cases cell <;> simp only [indexSite, Bool.false_eq_true, if_false, if_true, EndianSite.dest,
      EndianSite.disp, cursorWord, recordDest, dest, work, Inputs.work, workspace, off, indexOffset,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
    all_goals rfl
  have source : s.reg (indexSite cell).source = word := by cases cell <;> exact value
  have update : (endianState (indexSite cell) s).mem = writeWords s.mem dest (fun _ => Arm64.rev64 word) 1 := by
    unfold endianState
    rw [Crypto.RISCV64.memory_write, address, source, stored_reverse]
    simp [writeWords]
  obtain ⟨new, frame⟩ := view.updated workMem off 1 fits (fun _ => Arm64.rev64 word)
  refine ⟨?_, update.symm ▸ new, ?_, ?_⟩
  · intro j bound
    have here : endianAddress (indexSite cell) s j = work.base + BitVec.ofNat 64 (off + j) := by
      unfold endianAddress
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, address, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [here]
    exact view.write workMem (off + j) 1 (by omega)
  · rw [update]
    intro j
    have width : (eight (recordIndex i cell)).size = 8 := by simp [eight, ByteArray.size]
    have jj : j.val < 8 := width ▸ j.isLt
    have byte := writeWords_byte s.mem dest (fun _ => Arm64.rev64 word) 1 0 ⟨j.val, jj⟩ (by decide) (by decide)
    simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.zero_add] at byte
    have wordToNat : word.toNat = recordIndex i cell := by
      rw [BitVec.toNat_ofNat]
      cases cell <;> exact Nat.mod_eq_of_lt (BitVec.isLt _)
    rw [word_big_endian, wordToNat] at byte
    rw [getElem!_pos (eight (recordIndex i cell)) j.val j.isLt]
    exact byte
  · rw [update]
    exact frame

end Crypto.Kzg.CellChallenge.RISCV64
