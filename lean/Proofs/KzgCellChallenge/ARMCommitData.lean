import Proofs.KzgCellChallenge.ARMCommitStep
import Proofs.KzgCellChallenge.ARMInvocation
import Proofs.KzgCellChallenge.WorkspaceEncoding
import Proofs.HMACSHA256.RISCV64ShaEntry

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_byte writeWords_perm writeWords_outside read64_eq_of_cells read64_byte)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

structure SharedView {image : Image} {base : Word} (c : Invocation image base) (s : State) : Prop where
  permissions : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  cells : ∀ p, c.scope.shared p → s.mem.cells p = c.cpu.mem.cells p
  readable : ∀ p n, c.cpu.mem.canRead p n = true → s.mem.canRead p n = true

theorem SharedView.read {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) {r : Region} (member : r ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)))
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    s.mem.canRead (r.base + BitVec.ofNat 64 off) bytes = true := by
  have valid := c.geometry.valid _ (List.mem_append_left _ member)
  have cells (j : Nat) (hj : j < bytes) :
      s.mem.cells ((r.base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
        c.cpu.mem.cells ((r.base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view.cells _ ⟨_, member, caller_region_contains_offset _ valid _ (by omega)⟩
  rw [canRead_cells_eq _ _ _ _ cells]
  exact c.read_shared member off bytes fits

theorem SharedView.write {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) {r : Region} (member : r ∈ exclusive c.args (c.cpu.readReg64 .x0)
      (c.cpu.readReg64 .x2) (frame c.cpu)) (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    s.mem.canWrite (r.base + BitVec.ofNat 64 off) bytes = true := by
  unfold Arm64.Memory.canWrite
  rw [allPerm_eq_of_perm view.permissions (fun perm => perm.w && !perm.x) _ _]
  exact c.write_exclusive member off bytes fits

theorem SharedView.word {image : Image} {base : Word} {c : Invocation image base} {s : State}
    (view : SharedView c s) {r : Region} (member : r ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)))
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    s.mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro byte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact view.cells _ ⟨_, member, caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ member))
    _ (by have := byte.isLt; omega)⟩

private theorem selected_table {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base) :
    tableAddress s = c.request.table := by
  unfold tableAddress
  rw [request]
  have member : c.request.request ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by
    simp [shared, RequestLayout.shared]
  have same := view.word member 8 (by change 8 + 8 ≤ 56; decide)
  exact same.trans (c.encoded.header 1)

private theorem selected_entry {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base)
    (i : Fin c.args.commitments.size) (index : s.readReg64 .x25 = BitVec.ofNat 64 i.val) :
    tableEntry s = c.request.table + BitVec.ofNat 64 (8 * i.val) := by
  unfold tableEntry
  rw [selected_table view request, index, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  bv_omega

def commitmentDest {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Word :=
  c.cpu.readReg64 .x2 + BitVec.ofNat 64 (72 + 48 * i)

theorem commitment_ready {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base)
    (i : Fin c.args.commitments.size) (index : s.readReg64 .x25 = BitVec.ofNat 64 i.val)
    (cursor : s.readReg64 .x24 = commitmentDest c i.val) :
    CommitmentReady s ∧ commitmentAddress s = c.request.pointers[i] := by
  let table : Region := ⟨c.request.table, 8 * c.args.commitments.size⟩
  have tm : table ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [table, shared, RequestLayout.shared]
  have rm : c.request.request ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [shared, RequestLayout.shared]
  have tableRead := view.read rm 8 8 (by change 8 + 8 ≤ 56; decide)
  have entryRead := view.read tm (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 8 * c.args.commitments.size; have := i.isLt; omega)
  have tableAddress := selected_entry view request i index
  have pointer : commitmentAddress s = c.request.pointers[i] := by
    unfold commitmentAddress
    rw [tableAddress]
    have word := view.word tm (8 * i.val)
      (by change 8 * i.val + 8 ≤ 8 * c.args.commitments.size; have := i.isLt; omega)
    exact word.trans (c.encoded.pointers i)
  have atRequest : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true := by rw [request]; exact tableRead
  have atTable : s.mem.canRead (tableEntry s) 8 = true := by rw [tableAddress]; exact entryRead
  have loaded := load_commitment s atRequest atTable
  let src : Region := ⟨c.request.pointers[i], 48⟩
  have source : src ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by
    unfold shared RequestLayout.shared
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨c.request.pointers[i], by
        have atIndex : i.val < c.request.pointers.toList.length := by simpa using i.isLt
        simpa using (List.getElem_mem (l := c.request.pointers.toList) atIndex), rfl⟩))
  let work := c.args.work (c.cpu.readReg64 .x2)
  have wm : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by simp [work, exclusive]
  have wv := c.geometry.valid _ (List.mem_append_right _ wm)
  have sv := c.geometry.valid _ (List.mem_append_left _ source)
  let pos := 72 + 48 * i.val
  have fit : pos + 48 ≤ work.bytes := by
    change pos + 48 ≤ workExtent _ _
    unfold pos workExtent inputExtent
    have := i.isLt
    omega
  refine ⟨⟨atRequest, atTable, ?_⟩, pointer⟩
  constructor
  · intro j
    rw [loaded.2.1, loaded.1, show s.mem.read64 (tableEntry s) = commitmentAddress s from rfl, pointer]
    exact view.read source (8 * j.val) 8 (by change _ ≤ 48; have := j.isLt; omega)
  · intro j
    rw [loaded.2.1, loaded.2.2.2.2.2 _ (by decide), cursor, commitmentDest, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view.write wm (pos + 8 * j.val) 8 (by have := j.isLt; omega)
  · intro j
    rw [loaded.1, show s.mem.read64 (tableEntry s) = commitmentAddress s from rfl, pointer,
      loaded.2.2.2.2.2 _ (by decide), cursor]
    let address := src.base + BitVec.ofNat 64 j.val
    have present := caller_region_contains_offset src sv j.val j.isLt
    have outside : ¬(regionSlice work pos 48).Contains address := fun hit =>
      c.geometry.readWrite _ wm _ source address ⟨regionSlice_inside _ _ _ wv fit _ hit, present⟩
    exact caller_outside_delta (regionSlice work pos 48) (regionSlice_valid _ _ _ wv fit) address outside

end Crypto.Kzg.CellChallenge.ARM64

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_byte writeWords_perm writeWords_outside read64_byte writeWords_canRead)

def commitmentSlice {image : Image} {base : Word} (c : Invocation image base) (i : Nat) : Region :=
  regionSlice (c.args.work (c.cpu.readReg64 .x2)) (72 + 48 * i) 48

theorem commitment_written {image : Image} {base : Word} {c : Invocation image base}
    {s out : State} (view : SharedView c s) (effect : CommitmentBodyResult s out)
    (i : Fin c.args.commitments.size) (source : commitmentAddress s = c.request.pointers[i])
    (dest : s.readReg64 .x24 = commitmentDest c i.val) :
    SharedView c out ∧ ByteSpan out.mem (commitmentDest c i.val) ⟨c.args.commitments[i].toArray⟩ ∧
      ∀ p, ¬(commitmentSlice c i.val).Contains p → out.mem.cells p = s.mem.cells p := by
  let work := c.args.work (c.cpu.readReg64 .x2)
  have member : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by
    simp [work, exclusive]
  have whole := c.geometry.valid _ (List.mem_append_right _ member)
  have fits : 72 + 48 * i.val + 48 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold workExtent inputExtent
    have := i.isLt
    omega
  have valid : (commitmentSlice c i.val).Valid := regionSlice_valid _ _ _ whole fits
  have cellFrame (p : Word) (outside : ¬(commitmentSlice c i.val).Contains p) :
      out.mem.cells p = s.mem.cells p := by
    rw [effect.memory, dest]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid p outside)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, cellFrame⟩
  · intro p
    rw [effect.memory, writeWords_perm]
    exact view.permissions p
  · intro p holding
    obtain ⟨region, listed, hit⟩ := holding
    have away : ¬(commitmentSlice c i.val).Contains p := fun inside =>
      c.geometry.readWrite _ member region listed p ⟨regionSlice_inside _ _ _ whole fits p inside, hit⟩
    exact (cellFrame p away).trans (view.cells p ⟨_, listed, hit⟩)
  · intro p n allowed
    rw [effect.memory]
    exact writeWords_canRead _ _ _ _ _ _ (view.readable p n allowed)
  · intro j
    have low : j.val < 48 := by simpa [ByteArray.size] using j.isLt
    let k : Fin 8 := ⟨j.val % 8, Nat.mod_lt _ (by decide)⟩
    have sum : 8 * (j.val / 8) + k.val = j.val := by dsimp [k]; omega
    have byte := writeWords_byte s.mem (s.readReg64 .x24)
      (fun off => s.mem.read64 (commitmentAddress s + BitVec.ofNat 64 (8 * off))) 6 (j.val / 8) k
      (by omega) (by decide)
    rw [← effect.memory, dest, read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, sum,
      BitVec.add_assoc, ← BitVec.ofNat_add, sum, source] at byte
    let region : Region := ⟨c.request.pointers[i], 48⟩
    have listed : region ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by
      unfold shared RequestLayout.shared
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨c.request.pointers[i], by
        have atIndex : i.val < c.request.pointers.toList.length := by simpa using i.isLt
        simpa using (List.getElem_mem (l := c.request.pointers.toList) atIndex), rfl⟩))
    have on := caller_region_contains_offset region (c.geometry.valid _ (List.mem_append_left _ listed)) j.val low
    have stable := read8_of_cell _ (view.cells _ ⟨_, listed, on⟩)
    have model := c.encoded.commitment i ⟨j.val, low⟩
    rw [getElem!_pos (⟨c.args.commitments[i].toArray⟩ : ByteArray) j.val j.isLt]
    exact byte.trans (stable.trans model)

end Crypto.Kzg.CellChallenge.ARM64
