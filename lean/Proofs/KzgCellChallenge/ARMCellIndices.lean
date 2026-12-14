import Proofs.KzgCellChallenge.ARMCellStart
import Proofs.KzgCellChallenge.ARMCellPayload
import Proofs.KzgCellChallenge.Endian

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_perm writeWords_outside writeWords_canRead read64_eq_of_cells writeWords_byte)

def recordDest {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Word :=
  c.cpu.readReg64 .x2 + BitVec.ofNat 64 (recordOffset c.args i)

def indicesRegion {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Region :=
  regionSlice (c.args.work (c.cpu.readReg64 .x2)) (recordOffset c.args i) 16

private theorem request_region {image : Image} {base : Word} (c : Invocation image base) :
    c.request.request ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by
  simp [shared, RequestLayout.shared]

theorem request_register_word {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base) (j : Fin 7) :
    s.mem.read64 (s.readReg64 .x20 + BitVec.ofNat 64 (8 * j.val)) = c.request.header[j] := by
  rw [request]
  exact (view.word (request_region c) (8 * j.val)
    (by change 8 * j.val + 8 ≤ 56; have := j.isLt; omega)).trans (c.encoded.header j)

theorem request_register_read {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base) (j : Fin 7) :
    s.mem.canRead (s.readReg64 .x20 + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  rw [request]
  exact view.read (request_region c) (8 * j.val) 8 (by change 8 * j.val + 8 ≤ 56; have := j.isLt; omega)

theorem index_addresses {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base) (i : Fin c.args.entries.size)
    (index : s.readReg64 .x25 = BitVec.ofNat 64 i.val) :
    indexAddress s 24#64 = c.request.commitmentIndices + BitVec.ofNat 64 (8 * i.val) ∧
    indexAddress s 32#64 = c.request.cellIndices + BitVec.ofNat 64 (8 * i.val) := by
  have ci := request_register_word view request 3
  have ii := request_register_word view request 4
  change recordHeader s 24#64 = c.request.commitmentIndices at ci
  change recordHeader s 32#64 = c.request.cellIndices at ii
  unfold indexAddress
  rw [ci, ii, index, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  constructor <;> bv_omega

theorem index_words {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base) (i : Fin c.args.entries.size)
    (index : s.readReg64 .x25 = BitVec.ofNat 64 i.val) :
    s.mem.read64 (indexAddress s 24#64) = BitVec.ofNat 64 c.args.entries[i].commitmentIndex.toNat ∧
    s.mem.read64 (indexAddress s 32#64) = BitVec.ofNat 64 c.args.entries[i].cellIndex.toNat := by
  obtain ⟨ci, ii⟩ := index_addresses view request i index
  rw [ci, ii]
  have cm : (⟨c.request.commitmentIndices, 8 * c.args.entries.size⟩ : Region) ∈
      shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [shared, RequestLayout.shared]
  have im : (⟨c.request.cellIndices, 8 * c.args.entries.size⟩ : Region) ∈
      shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [shared, RequestLayout.shared]
  have fit : 8 * i.val + 8 ≤ 8 * c.args.entries.size := by have := i.isLt; omega
  exact ⟨(view.word cm (8 * i.val) fit).trans (c.encoded.commitmentIndex i),
    (view.word im (8 * i.val) fit).trans (c.encoded.cellIndex i)⟩

def indicesWord (s : State) (i : Nat) : Word := if i = 0 then indexWord s 24#64 else indexWord s 32#64

theorem indices_memory (s : State) :
    writeIndices s = writeWords s.mem (s.readReg64 .x24) (indicesWord s) 2 := by
  simp [writeIndices, writeWords, indicesWord]

private theorem indices_fit {args : Inputs} {i : Nat} (inside : i < args.entries.size) :
    recordOffset args i + 16 ≤ workExtent args.commitments.size args.entries.size := by
  unfold recordOffset workExtent inputExtent
  omega

theorem cell_start_ready {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base) (i : Fin c.args.entries.size)
    (index : s.readReg64 .x25 = BitVec.ofNat 64 i.val) (dest : s.readReg64 .x24 = recordDest c i.val) :
    CellStartGrants s := by
  obtain ⟨ci, ii⟩ := index_addresses view request i index
  have cm : (⟨c.request.commitmentIndices, 8 * c.args.entries.size⟩ : Region) ∈
      shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [shared, RequestLayout.shared]
  have im : (⟨c.request.cellIndices, 8 * c.args.entries.size⟩ : Region) ∈
      shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [shared, RequestLayout.shared]
  have fit : 8 * i.val + 8 ≤ 8 * c.args.entries.size := by have := i.isLt; omega
  have extent := indices_fit i.isLt
  have wm : c.args.work (c.cpu.readReg64 .x2) ∈
      exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by simp [exclusive]
  refine ⟨request_register_read view request 3, ?_, request_register_read view request 4, ?_, ?_, ?_, ?_⟩
  · rw [ci]
    exact view.read cm (8 * i.val) 8 fit
  · rw [ii]
    exact view.read im (8 * i.val) 8 fit
  · rw [dest]
    exact view.write wm (recordOffset c.args i.val) 8 (by change _ ≤ workExtent _ _; omega)
  · rw [dest, recordDest, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact view.write wm (recordOffset c.args i.val + 8) 8 (by change _ ≤ workExtent _ _; omega)
  · rw [indices_memory]
    exact writeWords_canRead _ _ _ _ _ _ (request_register_read view request 5)

private theorem eight_size (n : Nat) : (eight n).size = 8 := by simp [eight, ByteArray.size]

set_option maxRecDepth 8192 in
theorem cell_indices_written {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base) (i : Fin c.args.entries.size)
    (index : s.readReg64 .x25 = BitVec.ofNat 64 i.val) (dest : s.readReg64 .x24 = recordDest c i.val) :
    let t := runDecoded cellStartCode s
    SharedView c t ∧ t.readReg64 .x9 = cellSource c i.val ∧
      t.readReg64 .x24 = (payloadRegion c i.val).base ∧
      ByteSpan t.mem (recordDest c i.val)
        (eight c.args.entries[i].commitmentIndex.toNat ++ eight c.args.entries[i].cellIndex.toNat) ∧
      ∀ p, ¬(indicesRegion c i.val).Contains p → t.mem.cells p = s.mem.cells p := by
  let t := runDecoded cellStartCode s
  let work := c.args.work (c.cpu.readReg64 .x2)
  have wm : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by
    simp [work, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ wm)
  have fit : recordOffset c.args i.val + 16 ≤ work.bytes := indices_fit i.isLt
  have effect := writes_indices s (cell_start_ready view request i index dest)
  have outside (p : Word) (away : ¬(indicesRegion c i.val).Contains p) : t.mem.cells p = s.mem.cells p := by
    rw [effect.memory, indices_memory, dest]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (regionSlice_valid _ _ _ valid fit) p away)
  have view' : SharedView c t := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      rw [effect.memory, indices_memory, writeWords_perm]
      exact view.permissions p
    · intro p held
      obtain ⟨r, listed, hit⟩ := held
      have away : ¬(indicesRegion c i.val).Contains p := fun point =>
        c.geometry.readWrite _ wm _ listed p ⟨regionSlice_inside _ _ _ valid fit p point, hit⟩
      exact (outside p away).trans (view.cells p ⟨_, listed, hit⟩)
    · intro p n allowed
      rw [effect.memory, indices_memory]
      exact writeWords_canRead _ _ _ _ _ _ (view.readable p n allowed)
  refine ⟨view', ?_, ?_, ?_, outside⟩
  · have cellBase : s.mem.read64 (s.readReg64 .x20 + 40#64) = c.request.cells :=
      request_register_word view request 5
    have preserve : t.mem.read64 (s.readReg64 .x20 + 40#64) = s.mem.read64 (s.readReg64 .x20 + 40#64) := by
      apply read64_eq_of_cells
      intro byte
      rw [request, BitVec.add_assoc, ← show BitVec.ofNat 64 40 = 40#64 from rfl, ← BitVec.ofNat_add]
      have member := request_region c
      have present := caller_region_contains_offset c.request.request
        (c.geometry.valid _ (List.mem_append_left _ member)) (40 + byte.val)
        (by change _ < 56; have := byte.isLt; omega)
      exact (view'.cells _ ⟨_, member, present⟩).trans (view.cells _ ⟨_, member, present⟩).symm
    rw [effect.source, ← effect.memory, preserve, cellBase, index, cellSource,
      BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
    bv_omega
  · rw [effect.destination, dest, recordDest, payloadRegion, regionSlice, BitVec.add_assoc,
      ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
    rfl
  · obtain ⟨low, high⟩ := index_words view request i index
    have span (slot : Nat) (fits : slot < 2) (value : UInt64)
        (encoded : indicesWord s slot = Arm64.rev64 value.toBitVec) :
        ByteSpan t.mem (recordDest c i.val + BitVec.ofNat 64 (8 * slot)) (eight value.toNat) := by
      intro j
      let k : Fin 8 := ⟨j.val, eight_size _ ▸ j.isLt⟩
      have byte := writeWords_byte s.mem (s.readReg64 .x24) (indicesWord s) 2 slot k fits (by decide)
      rw [← indices_memory, ← effect.memory, dest, encoded, word_big_endian value.toBitVec k] at byte
      rw [getElem!_pos (eight value.toNat) j.val j.isLt]
      exact byte
    have ofUInt (v : UInt64) : BitVec.ofNat 64 v.toNat = v.toBitVec := by
      change BitVec.ofNat 64 v.toBitVec.toNat = v.toBitVec
      simp
    have left := span 0 (by decide) c.args.entries[i].commitmentIndex (by
      simp only [indicesWord, indexWord, if_true, low, ofUInt])
    have right := span 1 (by decide) c.args.entries[i].cellIndex (by
      simp only [indicesWord, indexWord, if_neg (by decide : (1 : Nat) ≠ 0), high, ofUInt])
    change ByteSpan t.mem (recordDest c i.val + 0#64) (eight c.args.entries[i].commitmentIndex.toNat) at left
    rw [BitVec.add_zero] at left
    apply left.append
    rw [eight_size]
    exact right

end Crypto.Kzg.CellChallenge.ARM64
