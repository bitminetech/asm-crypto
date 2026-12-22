import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedZeroPad
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.Secp256k1.Verify
open Arm64 (Memory)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

/-- The callee-save area at the end of verification still contains the entry spills.
    On x86-64 the region also includes the caller's return address. -/
structure Spills (saved current : Memory) (base output : BitVec 64) (bytes : Nat) : Prop where
  cells : CellsOnRange current saved base bytes
  separate : ∀ i, i < bytes → 8 ≤ (base + BitVec.ofNat 64 i - output).toNat

variable {saved m t : Memory} {base output : BitVec 64} {bytes : Nat}

theorem Spills.publish (h : Spills saved m base output bytes) (v : BitVec 64) :
    Spills saved (m.write64 output v) base output bytes := by
  refine ⟨?_, h.separate⟩
  intro i hi
  exact (Crypto.ARM64.Imported.write64_cells_outside m output _ v (h.separate i hi)).trans (h.cells i hi)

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

end Crypto.Secp256k1.Verify
