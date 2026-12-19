import Proofs.BlsMillerLoop.X86Linked

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

variable {s t : X86.Cpu} {add : Bool}

theorem square_address (pc : t.rip = squareBase s.rip) (i : BlsFp12Square.X86_64.Image) :
    i.address t = (Piece.square i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem line_address (pc : t.rip = lineBase s.rip) (i : BlsFp12MulLineStandard.X86_64.Image) :
    i.address t = (Piece.line i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem point_address (pc : t.rip = stepBase add s.rip) (i : BlsMiller.X86_64.Image add) :
    i.addr t = (Piece.point add i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem point_bytes (s t : X86.Cpu) (i : BlsMiller.X86_64.Image add) :
    i.bytes t = (Piece.point add i).bytes s := by
  cases i with
  | piece r i => cases r <;> rfl
  | neg | sum => rfl

#print axioms square_address
#print axioms line_address
#print axioms point_address
#print axioms point_bytes

end Crypto.BlsMillerLoop.X86_64
