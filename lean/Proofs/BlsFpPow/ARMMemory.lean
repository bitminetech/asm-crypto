import Proofs.BlsFpPow.ARMAuthority
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFp12Conjugate (copyWords copied_word copied_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (local_keeps_read)
open Crypto.Kzg.FrInverse.ARM64 (subregion subregion_valid subregion_member subregions_disjoint)

theorem linked_keeps_read {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) (address : Word) (width : Nat)
    (readable : s.mem.canRead address width = true) : t.mem.canRead address width = true := by
  induction run with
  | nil => exact readable
  | @step before after instruction routine actions allow live fetched fromMem rest ih =>
    apply ih
    cases allow with
    | localStep admissible => exact local_keeps_read instruction admissible _ _ _ readable
    | call => exact readable
    | pure effects => rwa [effects.keepsMemory]

theorem linked_keeps_write {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) (address : Word) (width : Nat) :
    t.mem.canWrite address width = s.mem.canWrite address width := by
  unfold Memory.canWrite
  induction width generalizing address with
  | zero => rfl
  | succ width ih =>
    simp only [Memory.allPerm, run.keeps_permissions, ih]

theorem read_words_eq (m n : Memory) (p q : Word)
    (limbs : ∀ i : Fin 6, m.read64 (p + BitVec.ofNat 64 (8 * i.val)) =
      n.read64 (q + BitVec.ofNat 64 (8 * i.val))) : readWords m p = readWords n q := by
  have h0 := limbs 0
  change m.read64 (p + 0#64) = n.read64 (q + 0#64) at h0
  rw [BitVec.add_zero, BitVec.add_zero] at h0
  have h1 : m.read64 (p + 8#64) = n.read64 (q + 8#64) := limbs 1
  have h2 : m.read64 (p + 16#64) = n.read64 (q + 16#64) := limbs 2
  have h3 : m.read64 (p + 24#64) = n.read64 (q + 24#64) := limbs 3
  have h4 : m.read64 (p + 32#64) = n.read64 (q + 32#64) := limbs 4
  have h5 : m.read64 (p + 40#64) = n.read64 (q + 40#64) := limbs 5
  change Words.mk (m.read64 p) (m.read64 (p + 8#64)) (m.read64 (p + 16#64))
    (m.read64 (p + 24#64)) (m.read64 (p + 32#64)) (m.read64 (p + 40#64)) = _
  rw [h0, h1, h2, h3, h4, h5]
  rfl

theorem read_copy (m : Memory) (dst src : Word) :
    readWords (copyWords m dst src 6) dst = readWords m src := by
  apply read_words_eq
  intro i
  exact copied_word _ _ _ _ _ i.isLt (by decide)

theorem read_store (m : Memory) (dst : Word) (value : Words) :
    readWords (writeWords m dst value) dst = value := by
  let mm := writeWords m dst value
  have limb (i : Fin 6) : mm.read64 (dst + BitVec.ofNat 64 (8 * i.val)) =
      nthWord value i.val := writeWords_word _ _ _ _ _ i.isLt (by decide)
  have h0 := limb 0
  change mm.read64 (dst + 0#64) = value.w0 at h0
  rw [BitVec.add_zero] at h0
  have h1 : mm.read64 (dst + 8#64) = value.w1 := limb 1
  have h2 : mm.read64 (dst + 16#64) = value.w2 := limb 2
  have h3 : mm.read64 (dst + 24#64) = value.w3 := limb 3
  have h4 : mm.read64 (dst + 32#64) = value.w4 := limb 4
  have h5 : mm.read64 (dst + 40#64) = value.w5 := limb 5
  change Words.mk (mm.read64 dst) (mm.read64 (dst + 8#64)) (mm.read64 (dst + 16#64))
    (mm.read64 (dst + 24#64)) (mm.read64 (dst + 32#64)) (mm.read64 (dst + 40#64)) = _
  rw [h0, h1, h2, h3, h4, h5]

theorem read_words_of_cells (m n : Memory) (r : Region) (valid : r.Valid)
    (fits : 48 ≤ r.bytes) (cells : SameCellsOn r.Contains m n) :
    readWords m r.base = readWords n r.base := by
  apply read_words_eq
  intro i
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact cells _ (caller_region_contains_offset r valid _ (by have := i.isLt; have := j.isLt; omega))

theorem write_words_outside (m : Memory) (dst : Word) (value : Words)
    (valid : (⟨dst, 48⟩ : Region).Valid) (p : Word) (outside : ¬(⟨dst, 48⟩ : Region).Contains p) :
    (writeWords m dst value).cells p = m.cells p :=
  writeWords_outside m dst (nthWord value) 6 p (caller_outside_delta _ valid p outside)

end Crypto.BlsFpPow.ARM64
