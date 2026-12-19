import Proofs.BlsPairingCheck.RISCVPorts
import Proofs.BlsG1Affine.RISCVPaired
import Proofs.BlsG2Affine.RISCVPaired

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

variable {s t : Crypto.RISCV64.CPU} {l : Layout} {i k : Nat} {base : Word} {p : Pair}

theorem read_limb (s : Crypto.RISCV64.CPU) (a : Word) :
    readLimbs s.mem a = readWords (memory s) a := rfl

theorem G1Args.point (h : G1Args l i k s) :
    BlsG1Affine.RISCV64.inputPoint s = (readPair (memory s) (l.current i)).p := by
  change (⟨(readLimbs s.mem (s.reg 10 + 0#64)).bytes,(readLimbs s.mem (s.reg 10 + 48#64)).bytes,
    (readLimbs s.mem (s.reg 10 + 96#64)).bytes⟩ : BlsG1Neg.Point) = _
  simp only [h.input,BitVec.add_zero,read_limb]
  rfl

theorem G2Args.point (h : G2Args l i k s) :
    BlsG2Affine.RISCV64.inputPoint s = (readPair (memory s) (l.current i)).q := by
  change (⟨(readFp2 (memory s) (s.reg 10 + 0#64)).bytes,
    (readFp2 (memory s) (s.reg 10 + 96#64)).bytes,
    (readFp2 (memory s) (s.reg 10 + 192#64)).bytes⟩ : BlsG2Neg.Point) = _
  rw [h.input,BitVec.add_zero]
  rfl

theorem G1Args.output_value (h : G1Args l i k s) (t : Crypto.RISCV64.CPU) :
    BlsG1Affine.RISCV64.outputValue s t = (readFp2 (memory t) (l.row k + 192#64)).values := by
  change ((readLimbs t.mem (s.reg 11 + 0#64)).value,(readLimbs t.mem (s.reg 11 + 48#64)).value) = _
  simp only [h.output,BitVec.add_zero,read_limb]
  rfl

theorem G2Args.output_value (h : G2Args l i k s) (t : Crypto.RISCV64.CPU) :
    BlsG2Affine.RISCV64.outputValue s t =
      ((readFp2 (memory t) (l.row k)).values,(readFp2 (memory t) (l.row k + 96#64)).values) := by
  change (((readLimbs t.mem (s.reg 11 + 0#64)).value, (readLimbs t.mem ((s.reg 11 + 0#64) + 48#64)).value),
    ((readLimbs t.mem (s.reg 11 + 96#64)).value, (readLimbs t.mem ((s.reg 11 + 96#64) + 48#64)).value)) = _
  simp only [h.output,BitVec.add_zero,read_limb]
  rfl

theorem G1Args.result {call : BlsG1Affine.RISCV64.Invocation base}
    (h : G1Args l i k call.cpu)
    (point : readPair (memory call.cpu) (l.current i) = p)
    (r : BlsG1Affine.RISCV64.SerialResult call t) :
    G1Result (memory t) (l.row k) p := by
  have z := r.value
  rw [h.point,point,h.output_value] at z
  exact z

theorem G2Args.result {call : BlsG2Affine.RISCV64.Invocation base}
    (h : G2Args l i k call.cpu)
    (point : readPair (memory call.cpu) (l.current i) = p)
    (r : BlsG2Affine.RISCV64.SerialResult call t) :
    G2Result (memory t) (l.row k) p := by
  have z := r.value
  rw [h.point,point,h.output_value] at z
  exact z

#print axioms read_limb
#print axioms G1Args.point
#print axioms G2Args.point
#print axioms G1Args.output_value
#print axioms G2Args.output_value
#print axioms G1Args.result
#print axioms G2Args.result

end Crypto.BlsPairingCheck.RISCV64
