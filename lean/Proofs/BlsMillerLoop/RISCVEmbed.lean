import Proofs.BlsMillerLoop.RISCVLinked

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

variable {s t : Crypto.RISCV64.CPU} {add : Bool}

theorem square_address (pc : t.pc = squareBase s.pc) (i : BlsFp12Square.RISCV64.Image) :
    i.address t = (Piece.square i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem line_address (pc : t.pc = lineBase s.pc) (i : BlsFp12MulLineStandard.RISCV64.Image) :
    i.address t = (Piece.line i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem point_address (pc : t.pc = stepBase add s.pc) (i : BlsMiller.RISCV64.Image add) :
    i.addr t = (Piece.point add i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

#print axioms square_address
#print axioms line_address
#print axioms point_address

end Crypto.BlsMillerLoop.RISCV64
