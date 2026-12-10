import Proofs.BlsFpPow.RISCVStandardCopyLoop

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_word copied_outside)
open Crypto.BlsFp12Conjugate.RISCV64 (target)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def ReadSame (target original : Memory) (r : Region) : Prop :=
  ∀ p, r.Contains p → target.cells p = original.cells p

theorem ReadSame.word {m n : Memory} {r : Region} (h : ReadSame m n r) (valid : r.Valid) (off : Nat)
    (fits : off + 8 ≤ r.bytes) : m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply h
  exact caller_region_contains_offset r valid (off + i.val) (by have := i.isLt; omega)

theorem ReadSame.limbs {m n : Memory} {r : Region} (h : ReadSame m n r) (valid : r.Valid) (fits : 48 ≤ r.bytes) :
    readLimbs m r.base = readLimbs n r.base := by
  have first := h.word valid 0 (by omega)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, h.word valid 8 (by omega), h.word valid 16 (by omega), h.word valid 24 (by omega),
    h.word valid 32 (by omega), h.word valid 40 (by omega)]

theorem Copied.words {s out : CPU} (h : Copied s out 6) :
    readLimbs out.mem (target s) = readLimbs s.mem (Crypto.BlsFp12Conjugate.RISCV64.source s) := by
  have lane (i : Nat) (hi : i < 6) :
      out.mem.read64 (target s + BitVec.ofNat 64 (8 * i)) =
        s.mem.read64 (Crypto.BlsFp12Conjugate.RISCV64.source s + BitVec.ofNat 64 (8 * i)) := by
    rw [h.memory]
    exact copied_word s.mem _ _ 6 i hi (by decide)
  have first := lane 0 (by decide)
  simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, lane 1 (by decide), lane 2 (by decide), lane 3 (by decide), lane 4 (by decide), lane 5 (by decide)]

theorem Copied.preserves {s out : CPU} (h : Copied s out 6)
    (valid : (copiedRegion (target s) 6).Valid) (p : Addr)
    (off : ¬(copiedRegion (target s) 6).Contains p) : out.mem.cells p = s.mem.cells p := by
  rw [h.memory]
  exact copied_outside _ _ _ _ valid p off

theorem Copied.slot_working {base : Addr} {c : Invocation base} {s out : CPU} {events : List (List Crypto.RISCV64.Access)}
    (working : Working c s) (run : Serial base s events out) (h : Copied s out 6) (i : Slot)
    (dest : target s = (slot c.cpu i).base) : Working c out := by
  have exactRegion : copiedRegion (target s) 6 = slot c.cpu i := by
    rw [copiedRegion, dest]
    rfl
  refine ⟨h.stack.trans working.stack, fun p => (run.keeps_permission p).trans (working.perms p),
    fun p size allowed => run.keeps_read p size (working.reads p size allowed), ?_⟩
  intro p outside
  have safe : ¬(copiedRegion (target s) 6).Contains p := fun h =>
    outside (slot_in_stack c i (exactRegion ▸ h))
  exact (Copied.preserves h (exactRegion.symm ▸ slot_valid c i) p safe).trans (working.external p outside)

end Crypto.BlsFpPow.RISCV64.Standard
