import Proofs.Secp256k1Sign.Publication
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

/-- The callee-save area at the end of signing still contains the entry spills.
    On x86-64 the region also includes the caller's return address. -/
structure Spills (saved current : Memory) (base output : BitVec 64) (bytes : Nat) : Prop where
  cells : CellsOnRange current saved base bytes
  separate : ∀ i, i < bytes → 64 ≤ (base + BitVec.ofNat 64 i - output).toNat

variable {saved m t : Memory} {base output status : BitVec 64} {bytes : Nat} {r : Result}

theorem Spills.after (h : Spills saved m base output bytes) (done : Delivered m t output status r) :
    Spills saved t base output bytes := by
  refine ⟨?_,h.separate⟩
  intro i hi
  exact (done.outside _ (h.separate i hi)).trans (h.cells i hi)

theorem Spills.word (h : Spills saved m base output bytes) (i : Nat) (hi : i+8 ≤ bytes) :
    CellsOnRange m saved (base + BitVec.ofNat 64 i) 8 := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.cells _ (by omega)

theorem Spills.read (h : Spills saved m base output bytes) (i : Nat) (hi : i+8 ≤ bytes) :
    m.read64 (base + BitVec.ofNat 64 i) = saved.read64 (base + BitVec.ofNat 64 i) :=
  read64_eq_of_cells _ (fun j => h.word i hi j.val j.isLt)

theorem Spills.readable (h : Spills saved m base output bytes) (i : Nat) (hi : i+8 ≤ bytes) :
    m.canRead (base + BitVec.ofNat 64 i) 8 = saved.canRead (base + BitVec.ofNat 64 i) 8 :=
  canRead_cells_eq _ _ _ _ (h.word i hi)

end Crypto.Secp256k1.Sign
