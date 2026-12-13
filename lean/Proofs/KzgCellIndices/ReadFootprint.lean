import Proofs.KzgCellIndices.IndexWord
import Proofs.Baseline
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.KzgCellIndices

open Crypto.Baseline Crypto.Reference.KzgCellIndices
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)

def indicesRegion (ptr : Address) (n : Nat) : Region := ⟨ptr, 8 * n⟩

def indexAddress (ptr : Address) (i : Nat) : Address :=
  ptr + BitVec.ofNat 64 (8 * i)

def indexAddresses (ptr : Address) (indices : List IndexBytes) : List Address :=
  (List.range (reads indices)).map (indexAddress ptr)

theorem checked_read_within {ptr : Address} {indices : List IndexBytes}
    (extent : (indicesRegion ptr indices.length).Valid) {address : Address}
    (selected : address ∈ indexAddresses ptr indices) (byte : Fin 8) :
    (indicesRegion ptr indices.length).Contains (address + BitVec.ofNat 64 byte.val) := by
  obtain ⟨i, scanned, rfl⟩ := List.mem_map.mp selected
  have scannedIndex : i < reads indices := List.mem_range.mp scanned
  have total := reads_le indices
  have within := byte.isLt
  rw [indexAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ extent _ (by change 8 * i + byte.val < 8 * indices.length; omega)

theorem allowed_index_read (mem : Arm64.Memory) (ptr : Address) (n i : Nat)
    (extent : (indicesRegion ptr n).Valid) (index : i < n)
    (readable : ∀ p, (indicesRegion ptr n).Contains p → mem.canRead p 1 = true) :
    mem.canRead (indexAddress ptr i) 8 = true :=
  caller_region_read mem _ extent readable _ _ (by change 8 * i + 8 ≤ 8 * n; omega)

/-- The bytes in a fixed window are available to this call. -/
def Window (P : Address → Prop) (start : Address) (bytes : Nat) : Prop :=
  ∀ i < bytes, P (start + BitVec.ofNat 64 i)

theorem Window.sub {P : Address → Prop} {start : Address} {size : Nat}
    (window : Window P start size) (offset width : Nat) (fits : offset + width ≤ size) :
    Window P (start + BitVec.ofNat 64 offset) width := by
  intro j inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact window _ (by omega)

theorem Window.head {P : Address → Prop} {start : Address} {n : Nat}
    (window : Window P start (8 * (n + 1))) : Window P start 8 := by
  intro j inside
  exact window j (by omega)

theorem Window.tail {P : Address → Prop} {start : Address} {n : Nat}
    (window : Window P start (8 * (n + 1))) : Window P (start + 8) (8 * n) :=
  window.sub 8 (8 * n) (by omega)

end Crypto.KzgCellIndices
