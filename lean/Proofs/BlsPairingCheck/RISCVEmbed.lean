import Proofs.BlsPairingCheck.RISCVLinked
import Proofs.BlsMillerLoop.RISCVEmbed

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

variable {s t : Crypto.RISCV64.CPU}

theorem g1_address (pc : t.pc = g1Base s.pc) (i : BlsG1Affine.RISCV64.Image) :
    i.address t = (Piece.g1 i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem g2_address (pc : t.pc = g2Base s.pc) (i : BlsG2Affine.RISCV64.Image) :
    i.address t = (Piece.g2 i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem miller_address (pc : t.pc = millerBase s.pc) (i : BlsMillerLoop.RISCV64.Piece) :
    i.addr t = (Piece.miller i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem conj_address (pc : t.pc = conjBase s.pc) (i : BlsFp12Conjugate.RISCV64.Image) :
    i.addr t = (Piece.conj i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem mul_address (pc : t.pc = mulBase s.pc) (i : BlsFp12MulStandard.RISCV64.Image) :
    i.address t = (Piece.mul i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

theorem final_address (pc : t.pc = finalBase s.pc) (i : BlsFinalExponentiation.RISCV64.Image) :
    i.address t = (Piece.final i).addr s := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases i <;> rfl

#print axioms g1_address
#print axioms g2_address
#print axioms miller_address
#print axioms conj_address
#print axioms mul_address
#print axioms final_address

end Crypto.BlsPairingCheck.RISCV64
