import Proofs.BlsMiller.RISCVLinked

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 4800000

namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)

def extent {k : Bool} (s : CPU) (i : Image k) : Region := ⟨i.addr s,byteLength i.bytes + 2⟩

variable {k : Bool} {s child curr out : CPU} {events : List (List Access)}

theorem scale_anchor (k : Bool) (s : CPU) : anchor k s .scaleY = anchor k s .scaleX := by
  cases k <;> rfl

theorem multiply_addr (pc : child.pc = (anchor k s .mul).pc)
    (i : BlsFp2MulStandard.RISCV64.Image) : i.addr child = (Image.multiply i : Image k).addr s := by
  cases i <;> simp only [Image.addr,BlsFp2MulStandard.RISCV64.Image.addr,pc]

theorem Placed.multiply (here : Placed k s curr) (pc : child.pc = (anchor k s .mul).pc) :
    BlsFp2MulStandard.RISCV64.Placed child curr := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [multiply_addr pc]
    exact here.image (Image.multiply i)
  · intro i
    rw [multiply_addr pc]
    exact here.exec (Image.multiply i)
  · intro i
    rw [multiply_addr pc]
    exact here.even (Image.multiply i)

theorem lift_multiply (pc : child.pc = (anchor k s .mul).pc)
    (path : BlsFp2MulStandard.RISCV64.Path child curr events out) : Path k s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment i step _ ih =>
    rw [multiply_addr pc] at step
    exact .segment (Image.multiply i) step ih

theorem addition_addr (dbl : k = false) (pc : child.pc = (anchor k s .add).pc)
    (i : BlsFp2AddStandard.RISCV64.ImageId) : i.addr child = (Image.addition dbl i : Image k).addr s := by
  cases i <;> simp only [Image.addr,BlsFp2AddStandard.RISCV64.ImageId.addr,pc]

theorem Placed.addition (here : Placed k s curr) (dbl : k = false) (pc : child.pc = (anchor k s .add).pc) :
    BlsFp2AddStandard.RISCV64.Placed child curr := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [addition_addr dbl pc]
    exact here.image (Image.addition dbl i)
  · intro i
    rw [addition_addr dbl pc]
    exact here.exec (Image.addition dbl i)
  · intro i
    rw [addition_addr dbl pc]
    exact here.even (Image.addition dbl i)

theorem lift_addition (dbl : k = false) (pc : child.pc = (anchor k s .add).pc)
    (path : BlsFp2AddStandard.RISCV64.Path child curr events out) : Path k s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment i step _ ih =>
    rw [addition_addr dbl pc] at step
    exact .segment (Image.addition dbl i) step ih

theorem subtract_addr (pc : child.pc = (anchor k s .sub).pc)
    (i : BlsFp2SubStandard.RISCV64.ImageId) : i.addr child = (Image.subtract i : Image k).addr s := by
  cases i <;> simp only [Image.addr,BlsFp2SubStandard.RISCV64.ImageId.addr,pc]

theorem Placed.subtract (here : Placed k s curr) (pc : child.pc = (anchor k s .sub).pc) :
    BlsFp2SubStandard.RISCV64.Placed child curr := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [subtract_addr pc]
    exact here.image (Image.subtract i)
  · intro i
    rw [subtract_addr pc]
    exact here.exec (Image.subtract i)
  · intro i
    rw [subtract_addr pc]
    exact here.even (Image.subtract i)

theorem lift_subtract (pc : child.pc = (anchor k s .sub).pc)
    (path : BlsFp2SubStandard.RISCV64.Path child curr events out) : Path k s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment i step _ ih =>
    rw [subtract_addr pc] at step
    exact .segment (Image.subtract i) step ih

theorem square_addr (pc : child.pc = (anchor k s .square).pc)
    (i : BlsFp2SquareStandard.RISCV64.Image) : i.addr child = (Image.square i : Image k).addr s := by
  cases i <;> simp only [Image.addr,BlsFp2SquareStandard.RISCV64.Image.addr,pc]

theorem Placed.square (here : Placed k s curr) (pc : child.pc = (anchor k s .square).pc) :
    BlsFp2SquareStandard.RISCV64.Placed child curr := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [square_addr pc]
    exact here.image (Image.square i)
  · intro i
    rw [square_addr pc]
    exact here.exec (Image.square i)
  · intro i
    rw [square_addr pc]
    exact here.even (Image.square i)

theorem lift_square (pc : child.pc = (anchor k s .square).pc)
    (path : BlsFp2SquareStandard.RISCV64.Path child curr events out) : Path k s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment i step _ ih =>
    rw [square_addr pc] at step
    exact .segment (Image.square i) step ih

theorem scale_addr (pc : child.pc = (anchor k s .scaleX).pc)
    (i : BlsFp2MulFpStandard.RISCV64.ImageId) : i.addr child = (Image.scale i : Image k).addr s := by
  cases i <;> simp only [Image.addr,BlsFp2MulFpStandard.RISCV64.ImageId.addr,pc]

theorem Placed.scale (here : Placed k s curr) (pc : child.pc = (anchor k s .scaleX).pc) :
    BlsFp2MulFpStandard.RISCV64.Placed child curr := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [scale_addr pc]
    exact here.image (Image.scale i)
  · intro i
    rw [scale_addr pc]
    exact here.exec (Image.scale i)
  · intro i
    rw [scale_addr pc]
    exact here.even (Image.scale i)

theorem lift_scale (pc : child.pc = (anchor k s .scaleX).pc)
    (path : BlsFp2MulFpStandard.RISCV64.Path child curr events out) : Path k s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment i step _ ih =>
    rw [scale_addr pc] at step
    exact .segment (Image.scale i) step ih

theorem neg_addr (pc : child.pc = (anchor k s .neg).pc)
    (i : BlsFp2NegStandard.RISCV64.Image) : i.addr child = (Image.neg i : Image k).addr s := by
  cases i <;> simp only [Image.addr,BlsFp2NegStandard.RISCV64.Image.addr,BlsFp2NegStandard.RISCV64.calleeAddr,pc]

theorem Placed.neg (here : Placed k s curr) (pc : child.pc = (anchor k s .neg).pc) :
    BlsFp2NegStandard.RISCV64.Placed child curr := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [neg_addr pc]
    exact here.image (Image.neg i)
  · intro i
    rw [neg_addr pc]
    exact here.exec (Image.neg i)
  · intro i
    rw [neg_addr pc]
    exact here.even (Image.neg i)

theorem lift_neg (pc : child.pc = (anchor k s .neg).pc)
    (path : BlsFp2NegStandard.RISCV64.Path child curr events out) : Path k s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment i step _ ih =>
    rw [neg_addr pc] at step
    exact .segment (Image.neg i) step ih

theorem sum_addr (add : k = true) (pc : child.pc = (sumAnchor s).pc)
    (i : BlsG2Add.RISCV64.Image) : i.addr child = (Image.sum add i : Image k).addr s := by
  cases i with
  | wrapper => exact pc
  | child r =>
    have base : (BlsG2Add.RISCV64.doubleAnchor child).pc =
        (BlsG2Add.RISCV64.doubleAnchor (sumAnchor s)).pc := by
      simp only [BlsG2Add.RISCV64.doubleAnchor,pc]
    cases r with
    | wrapper => exact base
    | multiply i => cases i <;> simp only [Image.addr,BlsG2Add.RISCV64.Image.addr,
        BlsG2Double.RISCV64.Image.addr,BlsFp2MulStandard.RISCV64.Image.addr,
        BlsG2Double.RISCV64.anchor,BlsG2Add.RISCV64.doubleAnchor,pc]
    | square i => cases i <;> simp only [Image.addr,BlsG2Add.RISCV64.Image.addr,
        BlsG2Double.RISCV64.Image.addr,BlsFp2SquareStandard.RISCV64.Image.addr,
        BlsG2Double.RISCV64.anchor,BlsG2Add.RISCV64.doubleAnchor,pc]
    | addition i => cases i <;> simp only [Image.addr,BlsG2Add.RISCV64.Image.addr,
        BlsG2Double.RISCV64.Image.addr,BlsFp2AddStandard.RISCV64.ImageId.addr,
        BlsG2Double.RISCV64.anchor,BlsG2Add.RISCV64.doubleAnchor,pc]
    | subtract i => cases i <;> simp only [Image.addr,BlsG2Add.RISCV64.Image.addr,
        BlsG2Double.RISCV64.Image.addr,BlsFp2SubStandard.RISCV64.ImageId.addr,
        BlsG2Double.RISCV64.anchor,BlsG2Add.RISCV64.doubleAnchor,pc]

theorem Placed.sum (here : Placed k s curr) (add : k = true) (pc : child.pc = (sumAnchor s).pc) :
    BlsG2Add.RISCV64.Placed child curr := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [sum_addr add pc]
    exact here.image (Image.sum add i)
  · intro i
    rw [sum_addr add pc]
    exact here.exec (Image.sum add i)
  · intro i
    rw [sum_addr add pc]
    exact here.even (Image.sum add i)

theorem lift_sum (add : k = true) (pc : child.pc = (sumAnchor s).pc)
    (path : BlsG2Add.RISCV64.Path child curr events out) : Path k s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment i step _ ih =>
    rw [sum_addr add pc] at step
    exact .segment (Image.sum add i) step ih

#print axioms scale_anchor
#print axioms multiply_addr
#print axioms Placed.multiply
#print axioms lift_multiply
#print axioms addition_addr
#print axioms Placed.addition
#print axioms lift_addition
#print axioms subtract_addr
#print axioms Placed.subtract
#print axioms lift_subtract
#print axioms square_addr
#print axioms Placed.square
#print axioms lift_square
#print axioms scale_addr
#print axioms Placed.scale
#print axioms lift_scale
#print axioms neg_addr
#print axioms Placed.neg
#print axioms lift_neg
#print axioms sum_addr
#print axioms Placed.sum
#print axioms lift_sum

end Crypto.BlsMiller.RISCV64
