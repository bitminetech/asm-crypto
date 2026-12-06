import Proofs.KzgCellChallenge.X86Resources

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

theorem write_word_outside (mem : Mem) (start value p : Val)
    (outside : 8 ≤ (p - start).toNat) : (mem.writeSize .q start value).read p = mem.read p := by
  rw [← byteView_read, byteView_write64, ← byteView_read]
  exact read8_of_cell _ (write64_cells_outside _ _ _ _ outside)

theorem View.writeWord {image : Image} {base : Val} {c : Invocation image base} {mem : Mem}
    (view : View c mem) {r : Region}
    (write : r ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu))
    (off : Nat) (fits : off + 8 ≤ r.bytes) (value : Val) :
    View c (mem.writeSize .q (r.base + BitVec.ofNat 64 off) value) ∧
      ∀ p, ¬(regionSlice r off 8).Contains p →
        (mem.writeSize .q (r.base + BitVec.ofNat 64 off) value).read p = mem.read p := by
  have valid := c.geometry.valid r (List.mem_append_right _ write)
  have part := regionSlice_valid _ _ _ valid fits
  have outside (p : Val) (away : ¬(regionSlice r off 8).Contains p) :=
    write_word_outside mem (r.base + BitVec.ofNat 64 off) value p (caller_outside_delta _ part p away)
  refine ⟨⟨?_⟩, outside⟩
  rintro p ⟨src, member, inside⟩
  have away : ¬(regionSlice r off 8).Contains p :=
    fun hit => c.geometry.readWrite _ write _ member p ⟨regionSlice_inside _ _ _ valid fits p hit, inside⟩
  exact (outside p away).trans (view.cells p ⟨src, member, inside⟩)

end Crypto.Kzg.CellChallenge.X86_64
