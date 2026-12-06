import Proofs.KzgShiftVals.ARMInvocation

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64 (Memory State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_canWrite read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)

structure MemoryChange (before after : Memory) (writable : Word → Prop) : Prop where
  readings : ∀ p width, before.canRead p width = true → after.canRead p width = true
  writings : ∀ p width, after.canWrite p width = before.canWrite p width
  untouched : ∀ p, ¬writable p → after.cells p = before.cells p

theorem MemoryChange.refl (m : Memory) (writable : Word → Prop) : MemoryChange m m writable :=
  ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem MemoryChange.trans {a b c : Memory} {writable : Word → Prop}
    (ab : MemoryChange a b writable) (bc : MemoryChange b c writable) : MemoryChange a c writable :=
  ⟨fun p n h => bc.readings p n (ab.readings p n h), fun p n => (bc.writings p n).trans (ab.writings p n),
    fun p h => (bc.untouched p h).trans (ab.untouched p h)⟩

theorem MemoryChange.weaken {a b : Memory} {one many : Word → Prop} (h : MemoryChange a b one)
    (contains : ∀ p, one p → many p) : MemoryChange a b many :=
  ⟨h.readings, h.writings, fun p outside => h.untouched p (mt (contains p) outside)⟩

theorem write_words (m : Memory) (address : Word) (count : Nat) (word : Nat → Word)
    (valid : (⟨address, 8 * count⟩ : Region).Valid) :
    MemoryChange m (writeWords m address word count) (⟨address, 8 * count⟩ : Region).Contains :=
  ⟨fun p n h => writeWords_canRead m address word count p n h,
    fun p n => writeWords_canWrite m address word count p n,
    fun p h => writeWords_outside m address word count p (caller_outside_delta _ valid _ h)⟩

theorem write_scalar (m : Memory) (p : Word) (value : Words) (valid : (⟨p, 32⟩ : Region).Valid) :
    MemoryChange m (writeLimbs m p value) (⟨p, 32⟩ : Region).Contains :=
  write_words m p 4 (wordAt value) valid

theorem read_unchanged {m n : Memory} {r : Region} (valid : r.Valid) (enough : 32 ≤ r.bytes)
    (fixed : ∀ p, r.Contains p → n.cells p = m.cells p) : readLimbs n r.base = readLimbs m r.base := by
  have word (off : Nat) (fits : off + 8 ≤ r.bytes) :
      n.read64 (r.base + BitVec.ofNat 64 off) = m.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fixed _ (caller_region_contains_offset _ valid _ (by omega))
  unfold readLimbs
  rw [show n.read64 r.base = m.read64 r.base from by simpa only [BitVec.add_zero] using word 0 (by omega)]
  rw [word 8 (by omega), word 16 (by omega), word 24 (by omega)]

theorem MemoryChange.read_scalar {m n : Memory} {writable : Word → Prop} {r : Region}
    (effect : MemoryChange m n writable) (valid : r.Valid) (size : 32 ≤ r.bytes)
    (away : ∀ p, r.Contains p → ¬writable p) : readLimbs n r.base = readLimbs m r.base :=
  read_unchanged valid size (fun p inside => effect.untouched p (away p inside))

end Crypto.Kzg.ShiftVals.ARM64
