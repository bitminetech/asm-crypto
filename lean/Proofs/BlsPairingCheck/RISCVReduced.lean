import Proofs.BlsPairingCheck.RISCVCoordinates

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Neg (readFp2)

variable {s : Crypto.RISCV64.CPU} {l : Layout} {i k : Nat}

theorem G1Args.reduced (h : G1Args l i k s) (valid : (readPair (memory s) (l.current i)).Valid)
    (j : Fin 3) : BlsG1Affine.reduced (BlsG1Affine.RISCV64.read (BlsG1Affine.RISCV64.layout s) s.mem (.input j)) := by
  have v := valid.1
  rw [← h.point] at v
  rcases v with ⟨x,y,z⟩
  fin_cases j
  · simpa only [BlsG1Affine.RISCV64.inputPoint,BlsFpNeg.Valid,ofLE_words] using x
  · simpa only [BlsG1Affine.RISCV64.inputPoint,BlsFpNeg.Valid,ofLE_words] using y
  · simpa only [BlsG1Affine.RISCV64.inputPoint,BlsFpNeg.Valid,ofLE_words] using z

theorem reduced_fp2 (a : Word) (v : BlsG2Neg.ValidCoordinate (readFp2 (memory s) a).bytes) :
    BlsFp6Mul.reduced ((readLimbs s.mem a).value,(readLimbs s.mem (a + 48#64)).value) := by
  rw [read_limb,read_limb]
  simpa only [BlsG2Neg.ValidCoordinate,BlsFpNeg.Valid,BlsFp2Add.Coefficients.bytes,
    readFp2,ofLE_words] using v

theorem G2Args.reduced (h : G2Args l i k s) (valid : (readPair (memory s) (l.current i)).Valid)
    (j : Fin 3) : BlsFp6Mul.reduced (BlsG2Affine.RISCV64.read (BlsG2Affine.RISCV64.layout s) s.mem (.input j)) := by
  have v : BlsG2Neg.Valid (BlsG2Double.readPoint (memory s) (l.current i + 144#64)) := valid.2
  rw [← h.input] at v
  rcases v with ⟨x,y,z⟩
  fin_cases j
  · have w := reduced_fp2 (s := s) (s.reg 10) x
    change BlsFp6Mul.reduced ((readLimbs s.mem (s.reg 10 + 0#64)).value,
      (readLimbs s.mem ((s.reg 10 + 0#64) + 48#64)).value)
    rw [BitVec.add_zero]
    exact w
  · have w := reduced_fp2 (s := s) (s.reg 10 + 96#64) y
    exact w
  · have w := reduced_fp2 (s := s) (s.reg 10 + 192#64) z
    exact w

#print axioms G1Args.reduced
#print axioms reduced_fp2
#print axioms G2Args.reduced

end Crypto.BlsPairingCheck.RISCV64
