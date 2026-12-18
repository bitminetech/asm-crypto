import Proofs.BlsMiller.Native
import Reference.BlsFp2Sub

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
namespace Crypto.BlsMiller

open BlsG2Double (Pair representative bytes_value)
open BlsFp6Neg (readFp2)
open BlsFp2Add (Element Coefficients)
open BlsFp6Mul (reduced)
open Baseline (Region)
open BlsFp12Conjugate (slice slice_inside slice_valid)

/-- The arguments in the leaf contracts are fixed-size byte encodings. -/
def childReference (op : Op) (a b : Element) (p : G1Xy) : Pair :=
  match op with
  | .add => BlsFp2Add.reference a b
  | .sub => BlsFp2Sub.reference a b
  | .mul => BlsFp2Mul.reference a b
  | .square => BlsFp2Square.reference a
  | .neg => BlsFp2Neg.reference a
  | .scaleX => BlsFp2MulFp.reference a p.x
  | .scaleY => BlsFp2MulFp.reference a p.y

theorem child_reference (op : Op) (a b p : Coefficients) :
    childReference op a.bytes b.bytes ⟨p.bytes.c0, p.bytes.c1⟩ =
      eval p.values op a.values b.values := by
  have aux (x y k : Element) : eval (representative k) op (representative x) (representative y) =
      childReference op x y ⟨k.c0, k.c1⟩ := by
    cases op with
    | add | sub | mul =>
      simp only [eval, residue, BlsG2Double.residue, childReference, representative,
        BlsFp2Add.reference, BlsFp2Sub.reference, BlsFp2Mul.reference,
        BlsFpAdd.reference, BlsFpSub.reference, BlsFp6Mul.add, BlsFp6Mul.subtract,
        BlsFp6Mul.product, BlsFp2Mul.subtract]
    | square => exact BlsG2Double.square_reference x
    | neg => exact neg_reference x
    | scaleX => exact scale_reference x k.c0
    | scaleY => exact scale_reference x k.c1
  have h := aux a.bytes b.bytes p.bytes
  rw [bytes_value, bytes_value, bytes_value] at h
  exact h.symm

variable {l : Layout} {s : Stage} {m n : Arm64.Memory}

def operand (l : Layout) (m : Arm64.Memory) (k : Slot) : Element :=
  (readFp2 m (l.slot k).base).bytes

theorem operand_valid {k : Slot} (h : reduced (slotValue l m k)) :
    BlsG2Neg.ValidCoordinate (operand l m k) := by
  have aux (a : Element) (ok : reduced (representative a)) :
      BlsG2Neg.ValidCoordinate a := ⟨ok.1, ok.2⟩
  apply aux
  rw [operand, bytes_value]
  exact h

def scalarSlot (l : Layout) (y : Bool) := slice l.scalar (if y then 48 else 0) 48

theorem scalar_fits (v : l.Valid) (y : Bool) : (scalarSlot l y).Valid :=
  slice_valid _ _ _ v.scalar (by cases y <;> simp [Layout.scalar]) (by decide)

structure Ports (l : Layout) (s : Stage) : Prop where
  left : l.fits s.left
  right : l.fits s.right
  output : l.fits s.out
  writable : s.out.bank ≠ .affine
  leftSep : (l.slot s.out).Disjoint (l.slot s.left)
  rightSep : (l.slot s.out).Disjoint (l.slot s.right)
  scalarSep : ∀ y, (l.slot s.out).Disjoint (scalarSlot l y)

theorem Operands.ports (h : Operands l s m) (v : l.Valid)
    (fresh : s.fresh = true) (fits : l.fits s.out) : Ports l s := by
  rw [Stage.fresh, decide_eq_true_eq] at fresh
  have dest : s.out.bank ≠ .affine := by
    have aux (k : Slot) (x : k ≠ .qx) (y : k ≠ .qy) : k.bank ≠ .affine := by
      cases k <;> first | contradiction | decide
    exact aux _ fresh.2.2.1 fresh.2.2.2
  refine ⟨h.leftFit, h.rightFit, fits, dest, Layout.separate v fits h.leftFit fresh.1,
    Layout.separate v fits h.rightFit fresh.2.1, ?_⟩
  intro y p hit
  exact Layout.scalar_separate v fits dest p ⟨slice_inside _ _ _ v.scalar
    (by cases y <;> simp [Layout.scalar]) (by decide) p hit.2, hit.1⟩

theorem Ports.effect (p : Ports l s)
    (value : slotValue l n s.out = childReference s.op (operand l m s.left) (operand l m s.right) (readP m l.p))
    (frame : ∀ x, ¬l.spill.Contains x → ¬(l.slot s.out).Contains x → n.cells x = m.cells x) :
    StageEffect l s m n :=
  ⟨p.output, p.writable, value.trans (child_reference _ _ _ _), frame⟩

#print axioms child_reference
#print axioms operand_valid
#print axioms scalar_fits
#print axioms Operands.ports
#print axioms Ports.effect

end Crypto.BlsMiller
