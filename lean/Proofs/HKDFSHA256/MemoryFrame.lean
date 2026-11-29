import Proofs.HKDFSHA256.ExpandContract
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.HKDFSHA256

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def MemoryFrame (modified : Address → Prop) (before after : Arm64.Memory) : Prop :=
  ∀ p, ¬ modified p → after.cells p = before.cells p

theorem MemoryFrame.append {a b c : Arm64.Memory} {first second : Address → Prop}
    (front : MemoryFrame first a b) (back : MemoryFrame second b c) :
    MemoryFrame (fun p => first p ∨ second p) a c :=
  fun p off => (back p (fun hit => off (.inr hit))).trans (front p (fun hit => off (.inl hit)))

theorem MemoryFrame.widen {a b : Arm64.Memory} {first whole : Address → Prop}
    (frame : MemoryFrame first a b) (subset : ∀ p, first p → whole p) :
    MemoryFrame whole a b :=
  fun p off => frame p (fun hit => off (subset p hit))

theorem MemoryFrame.read8 {a b : Arm64.Memory} {modified : Address → Prop}
    (frame : MemoryFrame modified a b) {p : Address} (off : ¬ modified p) :
    b.read8 p = a.read8 p := by
  unfold Arm64.Memory.read8
  rw [frame p off]

theorem MemoryFrame.read64 {a b : Arm64.Memory} {modified : Address → Prop}
    (frame : MemoryFrame modified a b) (addr : Address)
    (off : ∀ i : Fin 8, ¬ modified (addr + BitVec.ofNat 64 i.val)) :
    b.read64 addr = a.read64 addr :=
  read64_eq_of_cells _ (fun i => frame _ (off i))

theorem MemoryFrame.read_word {a b : Arm64.Memory} {modified : Address → Prop}
    (frame : MemoryFrame modified a b) (r : Region) (valid : r.Valid)
    (avoid : ∀ p, r.Contains p → ¬ modified p) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    b.read64 (r.base + BitVec.ofNat 64 off) = a.read64 (r.base + BitVec.ofNat 64 off) := by
  apply frame.read64
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact avoid _ (caller_region_contains_offset r valid _ (by have := i.isLt; omega))

theorem word_write_frame (m : Arm64.Memory) (r : Region) (offset : Nat) (v : Address)
    (valid : r.Valid) (within : offset + 8 ≤ r.bytes) :
    MemoryFrame r.Contains m (m.write64 (r.base + BitVec.ofNat 64 offset) v) := by
  intro p off
  apply write64_cells_outside
  exact caller_outside_delta (regionSlice r offset 8) (regionSlice_valid _ _ _ valid within) p
    (fun hit => off (regionSlice_inside _ _ _ valid within p hit))

theorem byte_write_frame (m : Arm64.Memory) (r : Region) (offset : Nat) (v : BitVec 8)
    (valid : r.Valid) (within : offset < r.bytes) :
    MemoryFrame r.Contains m (m.write8 (r.base + BitVec.ofNat 64 offset) v) := by
  intro p off
  apply cells_write8_outside
  intro eq
  rw [eq] at off
  exact off (caller_region_contains_offset r valid offset within)

end Crypto.HKDFSHA256
