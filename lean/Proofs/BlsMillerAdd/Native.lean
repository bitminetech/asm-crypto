import Proofs.BlsMillerAdd.Plan
import Proofs.BlsMiller.Native
import Reference.BlsG2Add

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
namespace Crypto.BlsMillerAdd

open Crypto.BlsMiller
open Crypto.BlsG2Double (readPoint pointValue decode)
open EthLib.Cryptography.Bls (Fp2)

def result (l : Layout) (m : Arm64.Memory) :=
  reference (readPoint m l.t) (readQ m l.q) (readP m l.p)

variable {l : Layout} {m n : Arm64.Memory}

theorem line_computation (add : l.addition = true) :
    (compute l m stages).bind readLine = some (result l m).line := by
  unfold compute nativeSlots affine
  rw [if_pos add]
  exact line_plan (point l m) (readQ m l.q).decode.1 (readQ m l.q).decode.2
    (scalars l m).1 (scalars l m).2

theorem native_line_result (add : l.addition = true) (v : l.Valid) (h : Inputs l m)
    (steps : PlanExecution l stages m n) : pointValue n l.line = (result l m).line :=
  native_line steps v h (line_computation add)

theorem native_sum (t q : BlsG2Neg.Point)
    (left : t = readPoint m l.t)
    (right : decode q = ⟨(readQ m l.q).decode.1, (readQ m l.q).decode.2, Fp2.one⟩) :
    BlsG2Add.reference t q = (result l m).point := by
  rw [BlsG2Add.reference, left, right]
  rfl

#print axioms line_computation
#print axioms native_line_result
#print axioms native_sum

end Crypto.BlsMillerAdd
