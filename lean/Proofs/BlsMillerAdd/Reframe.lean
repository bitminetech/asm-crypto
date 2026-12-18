import Proofs.BlsMillerAdd.Transfers

set_option autoImplicit false
set_option maxRecDepth 17000
namespace Crypto.BlsMillerAdd

open Crypto.BlsMiller (Layout)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (prefix_subset)

theorem Staged.reframe {l : Layout} {m a b : Arm64.Memory}
    (h : Staged l m a) (v : l.Valid) (add : l.addition = true)
    (same : ∀ p, (l.bank .work).Contains p → b.cells p = a.cells p) :
    Staged l m b := by
  constructor
  · intro i
    apply Eq.trans _ (h.xy i)
    apply read64_eq_of_cells
    intro j
    apply same
    apply staged_inside v true
    apply prefix_subset (base := l.work) (n := 24) (count := 36) (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (q_regions v add).2.1 _ (by change 8*i.val+j.val < 192; omega)
  · rw [fp2_bytes_agree b a (z_region v).1
      (fun p hit => same p (staged_inside v true p ((z_region v).2.2 p hit)))]
    exact h.oneZ
  · intro i
    apply Eq.trans _ (h.original i)
    apply read64_eq_of_cells
    intro j
    apply same
    apply staged_inside v false
    rw [BitVec.add_assoc (l.work + 288#64), ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (t_regions v).2.1 _ (by change 8*i.val+j.val < 288; omega)

#print axioms Staged.reframe

end Crypto.BlsMillerAdd
