import Proofs.BlsMillerLoop.Alignment
import Proofs.BlsMiller.ARMResources

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMiller (Layout)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {b : Buffers} {k : Stack} {r : Region} {m n : Arm64.Memory}
  {l : Layout} {own i : Nat}

def Preserves (b : Buffers) (k : Stack) (m n : Arm64.Memory) :=
  ∀ p, ¬written b k.full p → n.cells p = m.cells p

theorem Preserves.refl (b : Buffers) (k : Stack) (m : Arm64.Memory) : Preserves b k m m :=
  fun _ _ => rfl

theorem Preserves.trans {o : Arm64.Memory} (h : Preserves b k m n) (g : Preserves b k n o) :
    Preserves b k m o := fun p no => (g p no).trans (h p no)

theorem Protected.field (h : Protected b k r) (fit : 48 ≤ r.bytes) (frame : Preserves b k m n) :
    readWords n r.base = readWords m r.base := by
  have v := h.valid
  change r.base.toNat + r.bytes ≤ 2^64 at v
  apply BlsFp2Mul.read_field_agree
  · change r.base.toNat + 48 ≤ 2^64
    omega
  intro p hit
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 48 at hit
  exact h.stable frame p ⟨hit.1,by omega⟩

theorem Protected.inv (h : Protected b k r) (fit : 56 ≤ r.bytes) (frame : Preserves b k m n) :
    n.read64 (r.base + 48#64) = m.read64 (r.base + 48#64) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  apply h.stable frame
  rw [BitVec.add_assoc,show 48#64 = BitVec.ofNat 64 48 from rfl,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ h.valid _ (by have := j.isLt; omega)

theorem Protected.wide (h : Protected b k r) (width : r.bytes = 96) (frame : Preserves b k m n) :
    BlsFp2Mul.ARM64.readWords n r.base 12 = BlsFp2Mul.ARM64.readWords m r.base 12 := by
  cases r with
  | mk p len =>
    change len = 96 at width
    subst len
    exact BlsFp2Mul.ARM64.readWords_of_cells _ _ h.valid (h.stable frame)

theorem Protected.one (h : Protected b k r) (width : r.bytes = 48) (frame : Preserves b k m n)
    (value : (readWords m r.base).value = 2^384 % BlsFpNeg.modulus)
    (a : AtRow b i l) (incl : Within (l.stack own) k.full) :
    BlsMillerAdd.Constant l own n r.base := by
  cases r with
  | mk p len =>
    change len = 48 at width
    subst len
    exact ⟨h.valid,h.fixed a incl, (congrArg BlsFpNeg.Words.value
      (h.field (Nat.le_refl 48) frame)).trans value⟩

#print axioms Preserves.refl
#print axioms Preserves.trans
#print axioms Protected.field
#print axioms Protected.inv
#print axioms Protected.wide
#print axioms Protected.one

end Crypto.BlsMillerLoop
