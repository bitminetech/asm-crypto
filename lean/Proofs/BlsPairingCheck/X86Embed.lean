import Proofs.BlsPairingCheck.X86Linked
import Proofs.BlsMillerLoop.X86Embed

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {s t : X86.Cpu}

theorem g1_address (pc : t.rip = g1Base s.rip) (i : BlsG1Affine.X86_64.Image) :
    i.address t = (Piece.g1 i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem g2_address (pc : t.rip = g2Base s.rip) (i : BlsG2Affine.X86_64.Image) :
    i.address t = (Piece.g2 i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem miller_address (pc : t.rip = millerBase s.rip) (i : BlsMillerLoop.X86_64.Piece) :
    i.addr t = (Piece.miller i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem conj_address (pc : t.rip = conjBase s.rip) (i : BlsFp12Conjugate.X86_64.Image) :
    i.address t = (Piece.conj i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem mul_address (pc : t.rip = mulBase s.rip) (i : BlsFp12MulStandard.X86_64.Image) :
    i.address t = (Piece.mul i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem final_address (pc : t.rip = finalBase s.rip) (i : BlsFinalExponentiation.X86_64.Image) :
    i.address t = (Piece.final i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem miller_bytes (s t : X86.Cpu) (i : BlsMillerLoop.X86_64.Piece) :
    i.bytes t = (Piece.miller i).bytes s := by
  cases i with
  | point add i => exact BlsMillerLoop.X86_64.point_bytes _ _ i
  | wrapper | line | square => rfl

#print axioms g1_address
#print axioms g2_address
#print axioms miller_address
#print axioms conj_address
#print axioms mul_address
#print axioms final_address
#print axioms miller_bytes

end Crypto.BlsPairingCheck.X86_64
