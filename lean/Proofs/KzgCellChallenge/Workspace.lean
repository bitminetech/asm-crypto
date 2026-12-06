import Reference.KzgCellChallenge
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Kzg.CellChallenge

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

def workspace (base : Address) (m n : Nat) : Region := ⟨base, workExtent m n⟩
def input (base : Address) (m n : Nat) : Region := regionSlice (workspace base m n) 0 (inputExtent m n)
def digest (base : Address) (m n : Nat) : Region := regionSlice (workspace base m n) (inputExtent m n) 32

def committedBytes (work : Address) (m n : Nat) : Region := regionSlice (workspace work m n) 72 (48 * m)
def cellBytes (work : Address) (m n : Nat) : Region := regionSlice (workspace work m n) (72 + 48 * m) (2112 * n)

theorem input_valid {work : Address} {m n : Nat} (valid : (workspace work m n).Valid) :
    (input work m n).Valid :=
  regionSlice_valid _ _ _ valid (by change 0 + inputExtent m n ≤ inputExtent m n + 32; omega)

theorem digest_valid {work : Address} {m n : Nat} (valid : (workspace work m n).Valid) :
    (digest work m n).Valid :=
  regionSlice_valid _ _ _ valid (Nat.le_refl _)

theorem digest_separate {work : Address} {m n : Nat} (valid : (workspace work m n).Valid) :
    (input work m n).Disjoint (digest work m n) :=
  regionSlices_disjoint _ _ _ _ _ valid (by simp) (Nat.le_refl _)

theorem input_inside {work : Address} {m n : Nat} (valid : (workspace work m n).Valid) :
    ∀ p, (input work m n).Contains p → (workspace work m n).Contains p :=
  regionSlice_inside _ _ _ valid (by change 0 + inputExtent m n ≤ inputExtent m n + 32; omega)

theorem digest_inside {work : Address} {m n : Nat} (valid : (workspace work m n).Valid) :
    ∀ p, (digest work m n).Contains p → (workspace work m n).Contains p :=
  regionSlice_inside _ _ _ valid (Nat.le_refl _)

/-- The seven header words describe one fixed local request. The table entries
are public addresses. Their target buffers and the four arrays may overlap
each other because the wrapper reads them all through the shared borrow. -/
structure RequestLayout (m n : Nat) where
  base : Address
  table : Address
  pointers : Vector Address m
  commitmentIndices : Address
  cellIndices : Address
  cells : Address
  proofs : Address

def RequestLayout.request {m n : Nat} (layout : RequestLayout m n) : Region := ⟨layout.base, 56⟩

def RequestLayout.shared {m n : Nat} (layout : RequestLayout m n) : List Region :=
  [layout.request, ⟨layout.table, 8 * m⟩, ⟨layout.commitmentIndices, 8 * n⟩,
    ⟨layout.cellIndices, 8 * n⟩, ⟨layout.cells, 2048 * n⟩, ⟨layout.proofs, 48 * n⟩] ++
    layout.pointers.toList.map (fun base => ⟨base, 48⟩)

def RequestLayout.header {m n : Nat} (layout : RequestLayout m n) : Vector Address 7 :=
  #v[BitVec.ofNat 64 m, layout.table, BitVec.ofNat 64 n,
    layout.commitmentIndices, layout.cellIndices, layout.cells, layout.proofs]

end Crypto.Kzg.CellChallenge
