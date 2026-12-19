import Proofs.BlsPairingCheck.ARMPorts
import Proofs.BlsG1Affine.ARMPaired
import Proofs.BlsG2Affine.ARMPaired

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

variable {s t : Arm64.State} {l : Layout} {i k : Nat} {base : Word} {p : Pair}

theorem G1Args.point (h : G1Args l i k s) :
    BlsG1Affine.ARM64.inputPoint s = (readPair (memory s) (l.current i)).p := by
  change (⟨(readWords (memory s) (s.readReg64 .x0 + 0#64)).bytes,(readWords (memory s) (s.readReg64 .x0 + 48#64)).bytes,
    (readWords (memory s) (s.readReg64 .x0 + 96#64)).bytes⟩ : BlsG1Neg.Point) = _
  simp only [h.input,BitVec.add_zero]
  rfl

theorem G2Args.point (h : G2Args l i k s) :
    BlsG2Affine.ARM64.inputPoint s = (readPair (memory s) (l.current i)).q := by
  change (⟨(readFp2 (memory s) (s.readReg64 .x0 + 0#64)).bytes,
    (readFp2 (memory s) (s.readReg64 .x0 + 96#64)).bytes,
    (readFp2 (memory s) (s.readReg64 .x0 + 192#64)).bytes⟩ : BlsG2Neg.Point) = _
  rw [h.input,BitVec.add_zero]
  rfl

theorem G1Args.output_value (h : G1Args l i k s) (t : Arm64.State) :
    BlsG1Affine.ARM64.outputValue s t = (readFp2 (memory t) (l.row k + 192#64)).values := by
  change ((readWords (memory t) (s.readReg64 .x1 + 0#64)).value,(readWords (memory t) (s.readReg64 .x1 + 48#64)).value) = _
  simp only [h.output,BitVec.add_zero]
  rfl

theorem G2Args.output_value (h : G2Args l i k s) (t : Arm64.State) :
    BlsG2Affine.ARM64.outputValue s t =
      ((readFp2 (memory t) (l.row k)).values,(readFp2 (memory t) (l.row k + 96#64)).values) := by
  change ((readFp2 (memory t) (s.readReg64 .x1 + 0#64)).values,
    (readFp2 (memory t) (s.readReg64 .x1 + 96#64)).values) = _
  simp only [h.output,BitVec.add_zero]

theorem G1Args.result {call : BlsG1Affine.ARM64.Invocation base}
    (h : G1Args l i k call.cpu)
    (point : readPair (memory call.cpu) (l.current i) = p)
    (r : BlsG1Affine.ARM64.SerialResult call t) :
    G1Result (memory t) (l.row k) p := by
  have z := r.value
  rw [h.point,point,h.output_value] at z
  exact z

theorem G2Args.result {call : BlsG2Affine.ARM64.Invocation base}
    (h : G2Args l i k call.cpu)
    (point : readPair (memory call.cpu) (l.current i) = p)
    (r : BlsG2Affine.ARM64.SerialResult call t) :
    G2Result (memory t) (l.row k) p := by
  have z := r.value
  rw [h.point,point,h.output_value] at z
  exact z

#print axioms G1Args.point
#print axioms G2Args.point
#print axioms G1Args.output_value
#print axioms G2Args.output_value
#print axioms G1Args.result
#print axioms G2Args.result

end Crypto.BlsPairingCheck.ARM64
