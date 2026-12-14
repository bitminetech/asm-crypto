import Proofs.KzgCellChallenge.RISCVInvocation
import Proofs.Poly1305.RISCV64Replay
import Proofs.KzgCellChallenge.WorkspaceEncoding

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta
  canRead_cells_eq read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells read64_byte writeWords_byte writeWords_outside
  writeWords_perm writeWords_canRead writeWords)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

structure MemoryView {image : Image} {base : Addr} (c : Invocation image base) (mem : Arm64.Memory) : Prop where
  permissions : ∀ p, mem.perm p = c.cpu.mem.perm p
  cells : ∀ p, c.scope.shared p → mem.cells p = c.cpu.mem.cells p
  readable : ∀ p bytes, c.cpu.mem.canRead p bytes = true → mem.canRead p bytes = true

theorem MemoryView.entry {image : Image} {base : Addr} (c : Invocation image base) : MemoryView c c.cpu.mem :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

theorem MemoryView.read {image : Image} {base : Addr} {c : Invocation image base} {mem : Arm64.Memory}
    (view : MemoryView c mem) {src : Region} (member : src ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)))
    (off bytes : Nat) (size : off + bytes ≤ src.bytes) :
    mem.canRead (src.base + BitVec.ofNat 64 off) bytes = true := by
  have valid := c.geometry.valid _ (List.mem_append_left _ member)
  exact view.readable _ _ (caller_region_read _ _ valid (fun p point => c.readable p (.inl ⟨src, member, point⟩))
    off bytes size)

theorem MemoryView.write {image : Image} {base : Addr} {c : Invocation image base} {mem : Arm64.Memory}
    (view : MemoryView c mem) {dst : Region} (member : dst ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5)
      (frame c.cpu)) (off bytes : Nat) (size : off + bytes ≤ dst.bytes) :
    mem.canWrite (dst.base + BitVec.ofNat 64 off) bytes = true := by
  have valid := c.geometry.valid _ (List.mem_append_right _ member)
  unfold Arm64.Memory.canWrite
  rw [allPerm_eq_of_perm view.permissions (fun p => p.w && !p.x)]
  exact caller_region_write _ _ valid (fun p point => c.writable p ⟨dst, member, point⟩) off bytes size

theorem MemoryView.word {image : Image} {base : Addr} {c : Invocation image base} {mem : Arm64.Memory}
    (view : MemoryView c mem) {r : Region} (member : r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)))
    (off : Nat) (size : off + 8 ≤ r.bytes) :
    mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact view.cells _ ⟨r, member, caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ member))
    _ (by have := j.isLt; omega)⟩

theorem MemoryView.requestWord {image : Image} {base : Addr} {c : Invocation image base} {mem : Arm64.Memory}
    (view : MemoryView c mem) (off : Fin 7) :
    mem.read64 (c.request.base + BitVec.ofNat 64 (8 * off.val)) = c.request.header[off] := by
  have member : c.request.request ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by
    simp [shared, RequestLayout.shared]
  exact (view.word member (8 * off.val) (by change _ ≤ 56; have := off.isLt; omega)).trans (c.encoded.header off)

theorem aligned_address (p : Addr) (off : Nat) (base : p.toNat % 8 = 0) (offset : off % 8 = 0) :
    (p + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem copy_rights {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) {src dst : Region}
    (member : src ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)))
    (mutable : dst ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu))
    (srcOff dstOff words : Nat) (srcEnd : srcOff + 8 * words ≤ src.bytes) (dstEnd : dstOff + 8 * words ≤ dst.bytes)
    (srcAlign : src.base.toNat % 8 = 0) (dstAlign : dst.base.toNat % 8 = 0)
    (srcAligned : srcOff % 8 = 0) (dstAligned : dstOff % 8 = 0)
    (source : s.reg 14#5 = src.base + BitVec.ofNat 64 srcOff)
    (target : s.reg 22#5 = dst.base + BitVec.ofNat 64 dstOff) :
    CopyRights s words := by
  have sv := c.geometry.valid _ (List.mem_append_left _ member)
  have dv := c.geometry.valid _ (List.mem_append_right _ mutable)
  refine ⟨?_, ?_, source ▸ aligned_address _ _ srcAlign srcAligned,
    target ▸ aligned_address _ _ dstAlign dstAligned, ?_⟩
  · intro i within
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view.read member (srcOff + 8 * i) 8 (by omega)
  · intro i within
    rw [target, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact view.write mutable (dstOff + 8 * i) 8 (by omega)
  · intro i within
    rw [source, target, BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := caller_region_contains_offset src sv (srcOff + i) (by omega)
    have outside : ¬(regionSlice dst dstOff (8 * words)).Contains (src.base + BitVec.ofNat 64 (srcOff + i)) :=
      fun hit => c.geometry.readWrite _ mutable _ member _ ⟨regionSlice_inside _ _ _ dv dstEnd _ hit, inside⟩
    exact caller_outside_delta _ (regionSlice_valid _ _ _ dv dstEnd) _ outside

theorem copy_bytes {s : CPU} {words : Nat} (positive : 0 < words) (fits : 8 * words < 2 ^ 64)
    (ready : CopyRights s words) (count : s.reg 15#5 = BitVec.ofNat 64 (8 * words)) (j : Fin (8 * words)) :
    (copies s words).mem.read8 (s.reg 22#5 + BitVec.ofNat 64 j.val) =
      s.mem.read8 (s.reg 14#5 + BitVec.ofNat 64 j.val) := by
  have effect := copy_prefix s words words positive fits (by omega) count ready.separate
  let byte : Fin 8 := ⟨j.val % 8, by omega⟩
  have splitIndex : 8 * (j.val / 8) + byte.val = j.val := by dsimp [byte]; omega
  have word := writeWords_byte s.mem (s.reg 22#5) (fun i => s.mem.read64 (s.reg 14#5 + BitVec.ofNat 64 (8 * i)))
    words (j.val / 8) byte (by have := j.isLt; omega) fits
  rw [← effect.memory, read64_byte, BitVec.add_assoc, ← BitVec.ofNat_add, splitIndex,
    BitVec.add_assoc, ← BitVec.ofNat_add, splitIndex] at word
  exact word

theorem MemoryView.updated {image : Image} {base : Addr} {c : Invocation image base}
    {mem : Arm64.Memory} (view : MemoryView c mem) {dst : Region}
    (member : dst ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu))
    (off words : Nat) (fits : off + 8 * words ≤ dst.bytes) (value : Nat → Addr) :
    MemoryView c (writeWords mem (dst.base + BitVec.ofNat 64 off) value words) ∧
      ∀ p, ¬(regionSlice dst off (8 * words)).Contains p →
        (writeWords mem (dst.base + BitVec.ofNat 64 off) value words).cells p = mem.cells p := by
  have valid := c.geometry.valid _ (List.mem_append_right _ member)
  have sliceValid := regionSlice_valid dst off (8 * words) valid fits
  have frame (p : Addr) (h : ¬(regionSlice dst off (8 * words)).Contains p) :
      (writeWords mem (dst.base + BitVec.ofNat 64 off) value words).cells p = mem.cells p :=
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ sliceValid p h)
  refine ⟨⟨?_, ?_, ?_⟩, frame⟩
  · intro p
    rw [writeWords_perm]
    exact view.permissions p
  · intro p hp
    obtain ⟨r, listed, present⟩ := hp
    have apart : ¬(regionSlice dst off (8 * words)).Contains p := fun hit =>
      c.geometry.readWrite _ member _ listed p ⟨regionSlice_inside _ _ _ valid fits _ hit, present⟩
    exact (frame p apart).trans (view.cells p ⟨r, listed, present⟩)
  · intro p bytes h
    exact writeWords_canRead _ _ _ _ _ _ (view.readable p bytes h)

theorem copy_written {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) {src dst : Region}
    (member : src ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)))
    (mutable : dst ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu))
    (srcOff dstOff words : Nat) (srcEnd : srcOff + 8 * words ≤ src.bytes) (dstEnd : dstOff + 8 * words ≤ dst.bytes)
    (srcValue : s.reg 14#5 = src.base + BitVec.ofNat 64 srcOff)
    (destValue : s.reg 22#5 = dst.base + BitVec.ofNat 64 dstOff)
    (nonzero : 0 < words) (bound : 8 * words < 2 ^ 64) (rights : CopyRights s words)
    (count : s.reg 15#5 = BitVec.ofNat 64 (8 * words))
    (data : ByteArray) (width : data.size = 8 * words)
    (bytes : ByteSpan c.cpu.mem (src.base + BitVec.ofNat 64 srcOff) data) :
    MemoryView c (copies s words).mem ∧ ByteSpan (copies s words).mem (dst.base + BitVec.ofNat 64 dstOff) data ∧
      ∀ p, ¬(regionSlice dst dstOff (8 * words)).Contains p → (copies s words).mem.cells p = s.mem.cells p := by
  have effect := copy_prefix s words words nonzero bound (Nat.le_refl _) count rights.separate
  have original := view.updated mutable dstOff words dstEnd
    (fun i => s.mem.read64 (s.reg 14#5 + BitVec.ofNat 64 (8 * i)))
  rw [effect.memory, destValue]
  refine ⟨original.1, ?_, original.2⟩
  intro j
  have within : j.val < 8 * words := width ▸ j.isLt
  have copied := copy_bytes nonzero bound rights count ⟨j.val, within⟩
  rw [effect.memory, destValue, srcValue] at copied
  have valid := c.geometry.valid _ (List.mem_append_left _ member)
  have inside := caller_region_contains_offset src valid (srcOff + j.val) (by omega)
  have stable := read8_of_cell _ (view.cells _ ⟨src, member, inside⟩)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at copied
  have input := bytes j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at input
  simpa only [srcValue, BitVec.add_assoc, ← BitVec.ofNat_add] using copied.trans (stable.trans input)

theorem execute_keeps_register (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) (r : Crypto.RISCV64.Reg)
    (unchanged : ops.all (fun i => !(i.target == some r)) = true) :
    (Crypto.Poly1305.RISCV64.execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at unchanged
    change (Crypto.Poly1305.RISCV64.execute tail (op.step s)).reg r = _
    rw [ih _ unchanged.2, op.keeps_register s r unchanged.1]

end Crypto.Kzg.CellChallenge.RISCV64
