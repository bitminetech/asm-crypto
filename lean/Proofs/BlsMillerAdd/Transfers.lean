import Proofs.BlsMillerAdd.Staging
import Proofs.BlsFp12Conjugate.CopyMemory

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

namespace Crypto.BlsMillerAdd

open Crypto.BlsMiller (Layout Copied)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint copiedRegion
  copied_outside copied_word copyWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {l : Layout}

theorem q_regions (v : l.Valid) (add : l.addition = true) :
    (copiedRegion l.q 24).Valid ∧ (copiedRegion l.work 24).Valid ∧
    (copiedRegion l.work 24).Disjoint (copiedRegion l.q 24) := by
  have src : copiedRegion l.q 24 = l.bank .affine := by simp [copiedRegion, Layout.bank, add]
  have dst : copiedRegion l.work 24 = slice (inputRegion l true) 0 192 := by
    simp [copiedRegion, slice, inputRegion, BlsG2Double.pointRegion]
  rw [src,dst]
  have fits : 0 + 192 ≤ (inputRegion l true).bytes := by change 192 ≤ 288; decide
  refine ⟨v.valid _, slice_valid _ _ _ (staged_valid v true) fits (by decide), ?_⟩
  exact fun p hit => v.disjoint .work .affine (by decide) p
    ⟨staged_inside v true p (slice_inside _ _ _ (staged_valid v true) fits (by decide) p hit.1), hit.2⟩

theorem t_regions (v : l.Valid) :
    (copiedRegion l.t 36).Valid ∧ (copiedRegion (l.work + 288#64) 36).Valid ∧
    (copiedRegion (l.work + 288#64) 36).Disjoint (copiedRegion l.t 36) :=
  ⟨v.valid .state, staged_valid v false,
    fun p hit => (child_separation v false).2.1 p ⟨hit.2, hit.1⟩⟩

theorem z_region (v : l.Valid) :
    (fp2Region (l.work + 192#64)).Valid ∧
    (copiedRegion l.work 24).Disjoint (fp2Region (l.work + 192#64)) ∧
    (∀ p, (fp2Region (l.work + 192#64)).Contains p → (inputRegion l true).Contains p) := by
  have fit : 192 + 96 ≤ (inputRegion l true).bytes := by change 288 ≤ 288; decide
  have sep := slices_disjoint _ 0 192 192 96 (staged_valid v true) (by decide) fit (by decide) (by decide)
  rw [show slice (inputRegion l true) 0 192 = copiedRegion l.work 24 by
    simp [slice, copiedRegion, inputRegion, BlsG2Double.pointRegion]] at sep
  exact ⟨slice_valid _ _ _ (staged_valid v true) fit (by decide), sep,
    slice_inside _ _ _ (staged_valid v true) fit (by decide)⟩

structure SetOne (dst : Word) (m out : Arm64.Memory) : Prop where
  value : (readFp2 out dst).values = one
  frame : ∀ p, ¬(fp2Region dst).Contains p → out.cells p = m.cells p

structure Transfers (l : Layout) (m a b out : Arm64.Memory) : Prop where
  q : a = copyWords m l.work l.q 24
  z : SetOne (l.work + 192#64) a b
  t : out = copyWords b (l.work + 288#64) l.t 36

variable {m a b out : Arm64.Memory}

private theorem xy_inside (_v : l.Valid) (p : Word) :
    (copiedRegion l.work 24).Contains p → (inputRegion l true).Contains p :=
  BlsFp12Conjugate.prefix_subset (base := l.work) (count := 36) (n := 24) (p := p) (by decide)

theorem Transfers.first_frame (tx : Transfers l m a b out) (v : l.Valid) (add : l.addition = true)
    (p : Word) (no : ¬(inputRegion l true).Contains p) : b.cells p = m.cells p := by
  rw [tx.z.frame p (fun h => no ((z_region v).2.2 p h)), tx.q]
  exact copied_outside _ _ _ _ (q_regions v add).2.1 p (fun h => no (xy_inside v p h))

theorem Transfers.frame (tx : Transfers l m a b out) (v : l.Valid) (add : l.addition = true)
    (p : Word) (no : ¬(l.bank .work).Contains p) : out.cells p = m.cells p := by
  rw [tx.t, copied_outside _ _ _ _ (t_regions v).2.1 p (fun h => no (staged_inside v false p h))]
  exact tx.first_frame v add p (fun h => no (staged_inside v true p h))

theorem Transfers.staged (tx : Transfers l m a b out) (v : l.Valid) (add : l.addition = true) :
    Staged l m out := by
  have left (p : Word) (hit : (inputRegion l true).Contains p) : out.cells p = b.cells p := by
    rw [tx.t]
    exact copied_outside _ _ _ _ (t_regions v).2.1 p (fun h => staged_disjoint v p ⟨hit,h⟩)
  constructor
  · intro i
    trans BlsG2Add.wordAt a l.work i.val
    · apply read64_eq_of_cells
      intro j
      have hit : (copiedRegion l.work 24).Contains
          (l.work + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ (q_regions v add).2.1 _ (by change 8*i.val+j.val < 192; omega)
      exact (left _ (xy_inside v _ hit)).trans (tx.z.frame _ (fun h => (z_region v).2.1 _ ⟨hit,h⟩))
    · rw [tx.q]
      exact copied_word m l.work l.q 24 i.val i.isLt (by decide)
  · rw [fp2_bytes_agree out b (z_region v).1 (fun p h => left p ((z_region v).2.2 p h))]
    exact tx.z.value
  · intro i
    rw [tx.t]
    trans BlsG2Add.wordAt b l.t i.val
    · exact copied_word b (l.work + 288#64) l.t 36 i.val i.isLt (by decide)
    · apply read64_eq_of_cells
      intro j
      apply tx.first_frame v add
      intro hit
      apply (child_separation v true).2.1 _ ⟨?_,hit⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (v.valid .state) _ (by change 8*i.val+j.val < 288; omega)

#print axioms q_regions
#print axioms t_regions
#print axioms z_region
#print axioms Transfers.first_frame
#print axioms Transfers.frame
#print axioms Transfers.staged

end Crypto.BlsMillerAdd
