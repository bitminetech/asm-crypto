import Proofs.Secp256k1Sign.BufferUpdate
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq canExec_cells_eq caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

set_option maxHeartbeats 2100000

def Stable (m n : Memory) (sp : BitVec 64) (depth : Nat) :=
  ∀ p, ¬ (work sp depth).Contains p → n.cells p = m.cells p

def ClearRange (sp : BitVec 64) (depth : Nat) (base : BitVec 64) (size : Nat) :=
  ∀ i, i < size → ¬ (work sp depth).Contains (base + BitVec.ofNat 64 i)

variable {m n t : Memory} {sp base : BitVec 64} {depth size : Nat} {r : Region}

theorem Stable.refl (m : Memory) (sp : BitVec 64) (depth : Nat) : Stable m m sp depth :=
  fun _ _ => rfl

theorem Stable.trans (h : Stable m n sp depth) (g : Stable n t sp depth) : Stable m t sp depth :=
  fun p hp => (g p hp).trans (h p hp)

theorem Stable.range (h : Stable m n sp depth) (clear : ClearRange sp depth base size) :
    CellsOnRange n m base size := fun i hi => h _ (clear i hi)

theorem Stable.read8 (h : Stable m n sp depth) (clear : ClearRange sp depth base size)
    (i : Nat) (hi : i < size) :
    n.read8 (base + BitVec.ofNat 64 i) = m.read8 (base + BitVec.ofNat 64 i) := by
  unfold Memory.read8
  rw [h.range clear i hi]

theorem Stable.exec (h : Stable m n sp depth) (clear : ClearRange sp depth base size) :
    n.canExec base size = m.canExec base size := canExec_cells_eq _ _ _ _ (h.range clear)

theorem ClearRange.region (fit : r.Valid) (sep : (work sp depth).Disjoint r) :
    ClearRange sp depth r.base r.bytes :=
  fun i hi hp => sep _ ⟨hp,caller_region_contains_offset _ fit i hi⟩

theorem ClearRange.mac (h : ClearRange sp depth base size) (w : Space sp depth)
    (bound : 896 ≤ depth) : MacClear sp base size :=
  fun i hi cell => h i hi (w.mac bound _ cell)

theorem Stable.read (h : Stable m n sp depth) (sep : (work sp depth).Disjoint r)
    (p : BitVec 64) (inside : r.Contains p) : n.canRead p 1 = m.canRead p 1 := by
  apply canRead_cells_eq
  intro i hi
  have : i = 0 := by omega
  subst i
  simpa only [BitVec.add_zero] using h p (fun hp => sep p ⟨hp,inside⟩)

theorem Stable.block (h : Stable m n sp depth) (clear : ClearRange sp depth base size)
    (off : Nat) (fit : off + 32 ≤ size) :
    readLimbs n (base + BitVec.ofNat 64 off) = readLimbs m (base + BitVec.ofNat 64 off) := by
  apply same_limbs
  intro i
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.range clear _ (by omega)

theorem Stable.first (h : Stable m n sp depth) (clear : ClearRange sp depth base size) (fit : 32 ≤ size) :
    readLimbs n base = readLimbs m base := by
  apply same_limbs
  exact fun i => h.range clear _ (by omega)

theorem Stable.word (h : Stable m n sp depth) (clear : ClearRange sp depth base size)
    (off : Nat) (fit : off + 8 ≤ size) :
    n.read64 (base + BitVec.ofNat 64 off) = m.read64 (base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.range clear _ (by omega)

theorem Stable.push (w : Space sp depth) (cap : 8 ≤ depth) (v : BitVec 64) :
    Stable m (m.write64 (sp - 8#64) v) sp depth := by
  intro p hp
  have valid := (w.stack 0 8 cap).1
  have away : ¬ (substack sp 0 8).Contains p := fun member => hp ((w.stack 0 8 cap).2 _ member)
  rw [Space.link_slot] at valid away
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
    (Crypto.ARM64.Imported.caller_outside_delta _ valid p away)

end Crypto.Secp256k1.Sign
