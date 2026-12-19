import Proofs.BlsFp12Mul.Memory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def addr (p : Word) (i : Nat) : Word := p + BitVec.ofNat 64 (576*i)
def table (p : Word) (count : Nat) : Region := ⟨p,576*count⟩
def record (p : Word) : Region := ⟨p,576⟩
def source (p : Word) : Region := ⟨p,288⟩
def target (p : Word) : Region := ⟨p + 288#64,288⟩

theorem addr_zero (p : Word) : addr p 0 = p := by
  change p + 0#64 = p
  rw [BitVec.add_zero]

theorem addr_add (p : Word) (i j : Nat) : addr p (i+j) = addr (addr p i) j := by
  rw [addr,addr,addr,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem addr_next (p : Word) (i : Nat) : addr p (i+1) = addr p i + 576#64 :=
  addr_add p i 1

variable {p a : Word} {count i j : Nat}

theorem row_valid (v : (table p count).Valid) (h : i < count) : (record (addr p i)).Valid :=
  slice_valid (table p count) (576*i) 576 v (by change _ ≤ 576*count;omega) (by decide)

theorem row_inside (v : (table p count).Valid) (h : i < count)
    (hit : (record (addr p i)).Contains a) : (table p count).Contains a :=
  slice_inside (table p count) (576*i) 576 v (by change _ ≤ 576*count;omega) (by decide) a hit

theorem rows_disjoint (v : (table p count).Valid) (hi : i < count) (hj : j < count) (ne : i ≠ j) :
    (record (addr p i)).Disjoint (record (addr p j)) := by
  have sep (x y : Nat) (h : x < y) (k : y < count) :
      (record (addr p x)).Disjoint (record (addr p y)) :=
    slices_disjoint (table p count) (576*x) 576 (576*y) 576 v (by omega)
      (by change _ ≤ 576*count;omega) (by decide) (by decide)
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact sep i j lt hj
  · exact fun a h => sep j i gt hi a ⟨h.2,h.1⟩

theorem source_valid (v : (record p).Valid) : (source p).Valid := by
  have h := slice_valid (record p) 0 288 v (by change _ ≤ 576;decide) (by decide)
  simpa only [slice,record,source,BitVec.add_zero] using h

theorem target_valid (v : (record p).Valid) : (target p).Valid :=
  slice_valid (record p) 288 288 v (by change _ ≤ 576;decide) (by decide)

theorem source_inside (hit : (source p).Contains a) : (record p).Contains a := by
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 288 ≤ 576) _)⟩

theorem target_inside (v : (record p).Valid) (hit : (target p).Contains a) : (record p).Contains a :=
  slice_inside (record p) 288 288 v (by change _ ≤ 576;decide) (by decide) a hit

theorem apart (v : (record p).Valid) : (source p).Disjoint (target p) := by
  have h := slices_disjoint (record p) 0 288 288 288 v (by decide) (by change 288+288 ≤ 576;decide) (by decide) (by decide)
  simpa only [slice,record,source,target,BitVec.add_zero] using h

#print axioms addr_zero
#print axioms addr_add
#print axioms addr_next
#print axioms row_valid
#print axioms row_inside
#print axioms rows_disjoint
#print axioms source_valid
#print axioms target_valid
#print axioms source_inside
#print axioms target_inside
#print axioms apart

end Crypto.BlsMillerLoop
