import Proofs.KzgCellChallenge.X86Invocation
import Proofs.KzgCellChallenge.X86Copy
import Proofs.KzgCellChallenge.WorkspaceEncoding
import Proofs.X86_64.Memory64

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_read DataByte)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure View {image : Image} {base : Val} (c : Invocation image base) (mem : Mem) : Prop where
  cells : ∀ p, c.scope.shared p → mem.read p = c.cpu.mem.read p

theorem View.entry {image : Image} {base : Val} (c : Invocation image base) : View c c.cpu.mem :=
  ⟨fun _ _ => rfl⟩

theorem View.word {image : Image} {base : Val} {c : Invocation image base} {mem : Mem}
    (view : View c mem) {r : Region} (member : r ∈ shared c.request (codeRegions image base c.cpu))
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    mem.readSize .q (r.base + BitVec.ofNat 64 off) = c.cpu.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have valid := c.geometry.valid _ (List.mem_append_left _ member)
  have address := caller_region_contains_offset r valid (off + j.val) (by have := j.isLt; omega)
  have same := view.cells _ ⟨r, member, address⟩
  simpa [byteView, Arm64.Memory.ofFn, same]

theorem View.requestWord {image : Image} {base : Val} {c : Invocation image base} {mem : Mem}
    (view : View c mem) (k : Fin 7) :
    mem.readSize .q (c.request.base + BitVec.ofNat 64 (8 * k.val)) = c.request.header[k] := by
  have member : c.request.request ∈ shared c.request (codeRegions image base c.cpu) := by
    simp [shared, RequestLayout.shared]
  exact (view.word member (8 * k.val) (by change _ ≤ 56; have := k.isLt; omega)).trans
    ((byteView_read64 _ _).trans (c.encoded.header k))

theorem copy_separate {image : Image} {base : Val} (c : Invocation image base)
    {src dst : Region} (read : src ∈ shared c.request (codeRegions image base c.cpu))
    (write : dst ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu))
    (a b bytes : Nat) (srcFits : a + bytes ≤ src.bytes) (dstFits : b + bytes ≤ dst.bytes) :
    ∀ i < bytes, bytes ≤
      (src.base + BitVec.ofNat 64 a + BitVec.ofNat 64 i - (dst.base + BitVec.ofNat 64 b)).toNat := by
  intro i inside
  have sv := c.geometry.valid _ (List.mem_append_left _ read)
  have dv := c.geometry.valid _ (List.mem_append_right _ write)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have present := caller_region_contains_offset src sv (a + i) (by omega)
  have absent : ¬(regionSlice dst b bytes).Contains (src.base + BitVec.ofNat 64 (a + i)) := fun hit =>
    c.geometry.readWrite _ write _ read _ ⟨regionSlice_inside _ _ _ dv dstFits _ hit, present⟩
  exact caller_outside_delta _ (regionSlice_valid _ _ _ dv dstFits) _ absent

theorem copy_written {image : Image} {base : Val} {c : Invocation image base} {s t : Cpu} {site : CopySite}
    (view : View c s.mem) (copy : CopyResult site s t)
    {src dst : Region} (read : src ∈ shared c.request (codeRegions image base c.cpu))
    (write : dst ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu))
    (a b : Nat) (srcFits : a + site.count ≤ src.bytes) (dstFits : b + site.count ≤ dst.bytes)
    (source : s.regs.get .rsi = src.base + BitVec.ofNat 64 a)
    (dest : s.regs.get .rdi = dst.base + BitVec.ofNat 64 b)
    (data : ByteArray) (width : data.size = site.count)
    (encoded : ByteSpan (byteView c.cpu.mem) (src.base + BitVec.ofNat 64 a) data) :
    View c t.mem ∧ ByteSpan (byteView t.mem) (dst.base + BitVec.ofNat 64 b) data ∧
      ∀ p, ¬(regionSlice dst b site.count).Contains p → t.mem.read p = s.mem.read p := by
  have sv := c.geometry.valid _ (List.mem_append_left _ read)
  have dv := c.geometry.valid _ (List.mem_append_right _ write)
  have outside (p : Val) (away : ¬(regionSlice dst b site.count).Contains p) : t.mem.read p = s.mem.read p := by
    apply copy.frame
    rw [dest]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ dv dstFits) p away
  refine ⟨⟨?_⟩, ?_, outside⟩
  · intro p held
    obtain ⟨r, listed, present⟩ := held
    have away : ¬(regionSlice dst b site.count).Contains p := fun hit =>
      c.geometry.readWrite _ write _ listed _ ⟨regionSlice_inside _ _ _ dv dstFits p hit, present⟩
    exact (outside p away).trans (view.cells p ⟨r, listed, present⟩)
  · intro j
    have within : j.val < site.count := width ▸ j.isLt
    have moved := copy.bytes j.val within
    simp only [dest, source, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
    have position := caller_region_contains_offset src sv (a + j.val) (by omega)
    have original := view.cells _ ⟨src, read, position⟩
    have value := encoded j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, byteView_read] at value
    simpa only [byteView_read, BitVec.add_assoc, ← BitVec.ofNat_add] using moved.trans (original.trans value)

theorem code_byte {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} {off len : Nat} (pc : s.rip = base + BitVec.ofNat 64 off)
    (range : off + len ≤ byteLength (chunks image)) :
    ∀ p, DataByte ⟨false, s.rip, len⟩ p → canonical p = true ∧ c.authority.executable p := by
  rintro _ ⟨i, hi, rfl⟩
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.wrapper_authority.code (off + i) (by change i < len at hi; omega)

theorem writable_word {image : Image} {base : Val} (c : Invocation image base)
    {r : Region} (member : r ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu)) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    ∀ p, DataByte ⟨true, r.base + BitVec.ofNat 64 off, 8⟩ p → canonical p = true ∧ c.authority.writable p := by
  rintro _ ⟨i, hi, rfl⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have valid := c.geometry.valid r (List.mem_append_right _ member)
  have inside := caller_region_contains_offset r valid (off + i) (by change i < 8 at hi; omega)
  exact ⟨c.canonicalData _ (.inr ⟨_, member, inside⟩), c.writable _ ⟨_, member, inside⟩⟩

theorem readable_word {image : Image} {base : Val} (c : Invocation image base)
    {r : Region} (member : r ∈ shared c.request (codeRegions image base c.cpu)) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    ∀ p, DataByte ⟨false, r.base + BitVec.ofNat 64 off, 8⟩ p → canonical p = true ∧ c.authority.readable p := by
  rintro _ ⟨i, hi, rfl⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have valid := c.geometry.valid r (List.mem_append_left _ member)
  have inside := caller_region_contains_offset r valid (off + i) (by change i < 8 at hi; omega)
  exact ⟨c.canonicalData _ (.inl ⟨_, member, inside⟩), c.readable _ (.inl ⟨_, member, inside⟩)⟩

end Crypto.Kzg.CellChallenge.X86_64
