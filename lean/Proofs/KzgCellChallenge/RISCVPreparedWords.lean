import Proofs.KzgCellChallenge.RISCVDomainCounts

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)

theorem read_word_frame {m n : Arm64.Memory} {work : Region} (valid : work.Valid)
    {off other length : Nat} (fitRead : off + 8 ≤ work.bytes) (fitWrite : other + length ≤ work.bytes)
    (apart : (regionSlice work off 8).Disjoint (regionSlice work other length))
    (same : ∀ p, ¬(regionSlice work other length).Contains p → n.cells p = m.cells p) :
    n.read64 (work.base + BitVec.ofNat 64 off) = m.read64 (work.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro k
  have hit := caller_region_contains_offset _ (regionSlice_valid work off 8 valid fitRead) k.val k.isLt
  exact same _ (fun otherHit => apart _ ⟨hit, otherHit⟩)

theorem read_write_same (m : Arm64.Memory) (p v : Addr) :
    (m.write64 p v).read64 p = v := by
  have h := writeWords_word m p (fun _ => v) 1 0 (by decide) (by decide)
  simpa [writeWords] using h

theorem ordered_metadata (work : Region) (valid : work.Valid) (extent : 24 ≤ work.bytes)
    (start : Arm64.Memory) (input count : Addr) :
    let metadata := (((start.write64 (work.base + 16#64) count).write64 work.base input).write64
      (work.base + 8#64) 24#64)
    metadata.read64 work.base = input ∧ metadata.read64 (work.base + 8#64) = 24#64 ∧
      metadata.read64 (work.base + 16#64) = count := by
  let countMem := start.write64 (work.base + 16#64) count
  let sizeMem := countMem.write64 work.base input
  let metadata := sizeMem.write64 (work.base + 8#64) 24#64
  have keep (mem otherMem : Arm64.Memory) (p : Addr) (off : Nat) (within : off + 8 ≤ work.bytes)
      (value : Addr) (away : ¬(regionSlice work off 8).Contains p)
      (changeOne : otherMem = mem.write64 (work.base + BitVec.ofNat 64 off) value) :
      otherMem.cells p = mem.cells p := by
    rw [changeOne]
    exact write64_cells_outside _ _ _ _ (caller_outside_delta _ (regionSlice_valid _ _ _ valid within) p away)
  have sizeWord : metadata.read64 work.base = input := by
    have later := read_word_frame valid (off := 0) (other := 8) (length := 8) (m := sizeMem) (n := metadata)
      (by omega) (by omega) (regionSlices_disjoint _ _ _ _ _ valid (by decide) (by omega))
      (fun p away => keep sizeMem metadata p 8 (by omega) 24#64 away rfl)
    have changed : sizeMem.read64 work.base = input := read_write_same _ _ _
    simp only [BitVec.add_zero] at later
    exact later.trans changed
  have countWord : metadata.read64 (work.base + 16#64) = count := by
    have later := read_word_frame valid (off := 16) (other := 8) (length := 8) (m := sizeMem) (n := metadata)
      (by omega) (by omega) (fun p h => regionSlices_disjoint _ _ _ _ _ valid (by decide) (by omega) p ⟨h.2, h.1⟩)
      (fun p away => keep sizeMem metadata p 8 (by omega) 24#64 away rfl)
    have before := read_word_frame valid (off := 16) (other := 0) (length := 8) (m := countMem) (n := sizeMem)
      (by omega) (by omega) (fun p h => regionSlices_disjoint _ _ _ _ _ valid (by decide) (by omega) p ⟨h.2, h.1⟩)
      (fun p away => keep countMem sizeMem p 0 (by omega) input away (by simp [sizeMem]))
    exact later.trans (before.trans (read_write_same _ _ _))
  exact ⟨sizeWord, read_write_same _ _ _, countWord⟩

theorem fixed_words {image : Image} {base : Addr} (c : Invocation image base) :
    let s := doneDomain c.cpu
    let work := c.cpu.reg 12#5
    s.mem.read64 work = BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size) ∧
    s.mem.read64 (work + 8#64) = 24#64 ∧
    s.mem.read64 (work + 16#64) = BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size) ∧
    ByteSpan s.mem (work + 24#64) (header c.args.commitments.size c.args.entries.size) := by
  let work := c.args.work (c.cpu.reg 12#5)
  let start := (sized c.cpu).mem
  let input := BitVec.ofNat 64 (inputExtent c.args.commitments.size c.args.entries.size)
  let count := BitVec.ofNat 64 (48 + 48 * c.args.commitments.size + 2112 * c.args.entries.size)
  let countMem := start.write64 (work.base + 16#64) count
  let sizeMem := countMem.write64 work.base input
  let metadata := sizeMem.write64 (work.base + 8#64) 24#64
  let m := countValue c.args false
  let n := countValue c.args true
  have member : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ member)
  have extent : 72 ≤ work.bytes := by change _ ≤ workExtent _ _; unfold workExtent inputExtent; omega
  have out : (headerStart c.cpu).mem = metadata := metadata_memory c
  obtain ⟨sizeWord, offsetWord, countWord⟩ := ordered_metadata work valid (by omega) start input count
  let mem := writeWords metadata (work.base + 24#64) (ARM64.prefixWord m n) 6
  have memEq : (doneDomain c.cpu).mem = mem := by rw [done_prefix_words, out]; rfl
  have outside (p : Addr) (away : ¬(regionSlice work 24 48).Contains p) : mem.cells p = metadata.cells p :=
    writeWords_outside _ _ _ 6 _ (caller_outside_delta _ (regionSlice_valid work 24 48 valid extent) p away)
  have remains (off : Nat) (small : off + 8 ≤ 24) :
      mem.read64 (work.base + BitVec.ofNat 64 off) = metadata.read64 (work.base + BitVec.ofNat 64 off) :=
    read_word_frame valid (by omega) extent (regionSlices_disjoint _ _ _ _ _ valid small extent) outside
  have size : mem.read64 work.base = input := by
    have low := remains 0 (by decide)
    simp only [BitVec.add_zero] at low
    exact low.trans sizeWord
  have atOffset : mem.read64 (work.base + 8#64) = 24#64 :=
    (remains 8 (by decide)).trans offsetWord
  have atCount : mem.read64 (work.base + 16#64) = count := (remains 16 (by decide)).trans countWord
  have bound := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at bound
  have mExact : m.toNat = c.args.commitments.size := by
    change (BitVec.ofNat 64 c.args.commitments.size).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.args.commitments.size < 2 ^ 64)]
  have nExact : n.toNat = c.args.entries.size := by
    change (BitVec.ofNat 64 c.args.entries.size).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.args.entries.size < 2 ^ 64)]
  have encoded := ARM64.prefix_written metadata (work.base + 24#64) m n
  rw [mExact, nExact] at encoded
  dsimp only
  rw [memEq]
  exact ⟨size, atOffset, atCount, encoded⟩

end Crypto.Kzg.CellChallenge.RISCV64
