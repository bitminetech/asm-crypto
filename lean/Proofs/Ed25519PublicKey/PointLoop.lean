import Proofs.Ed25519PublicKey.PointArithmetic
import Proofs.Ed25519PublicKey.ScalarSchedule

namespace Crypto.Ed25519.PublicKey

def selectionBit (scalar total i : Nat) : Nat :=
  scalar / 2 ^ (total - (i + 1)) % 2

/-- A multiplication round always executes both field-call chains. The
selection stores one of their point representations. -/
inductive MultiplicationCalls (base : PointWords) (scalar total : Nat) : Nat → PointWords → Prop
  | initial {start} (identity : start.point = neutral) : MultiplicationCalls base scalar total 0 start
  | round {i start doubled added output} (fit : i < total)
      (prior : MultiplicationCalls base scalar total i start)
      (doubling : DoublingCalls start doubled)
      (addition : AdditionCalls doubled base added)
      (selected : output = if selectionBit scalar total i = 1 then added else doubled) :
        MultiplicationCalls base scalar total (i + 1) output

theorem MultiplicationCalls.prefix {base : PointWords} {scalar total i : Nat} {out : PointWords}
    (calls : MultiplicationCalls base scalar total i out) :
    out.point = prefixPoint base.point scalar total i := by
  induction calls with
  | initial identity => exact identity
  | @round i start doubled added output fit prior doubling addition selected ih =>
    rw [prefixPoint_next base.point scalar total i fit]
    by_cases bit : selectionBit scalar total i = 1
    · have chosen : output = added := by simpa only [if_pos bit] using selected
      rw [chosen, addition.result, doubling.result, ih]
      exact (if_pos bit).symm
    · have chosen : output = doubled := by simpa only [if_neg bit] using selected
      rw [chosen, doubling.result, ih]
      exact (if_neg bit).symm

theorem MultiplicationCalls.result {base : PointWords} {scalar total : Nat} {out : PointWords}
    (calls : MultiplicationCalls base scalar total total out) :
    out.point = scalarMul base.point total scalar :=
  calls.prefix.trans (prefixPoint_complete base.point scalar total)

end Crypto.Ed25519.PublicKey
