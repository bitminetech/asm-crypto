import Proofs.Ed25519PublicKey.RISCV64PointDataFlow

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Ed25519.PublicKey (DoublingCalls)

def pointDoubled (s : CPU) := fieldCallsRun .doubling s 14

private theorem doubleOutput (s : CPU) (base : Addr) (layout : PointSlots .doubling s)
    (steps : PointCallSchedule .doubling base s) (i : Fin 4) :
    fieldAt (pointDoubled s) (s.reg 8#5 + BitVec.ofNat 64 (32 * i.val)) =
      fieldWritten .doubling s (if i.val = 2 then 13 else 10 + i.val - (if i.val = 3 then 1 else 0)) := by
  let slot := DataArg.result (32 * i.val)
  have valid : ∀ j : Fin 4, DataArg.result (32 * j.val) ∈ PointOperation.doubling.slots := by
    decide +kernel
  rw [← show slot.address s = s.reg 8#5 + BitVec.ofNat 64 (32 * i.val) from rfl]
  exact (fieldHistory_exact .doubling base s layout steps slot (valid i) 14 (by decide)).trans
    ((fieldHistory_lastWrite .doubling s slot 14).trans (by
      have origin : ∀ j : Fin 4, lastWrite .doubling (DataArg.result (32 * j.val)) 14 =
        some (if j.val = 2 then 13 else 10 + j.val - (if j.val = 3 then 1 else 0)) := by decide +kernel
      rw [show lastWrite .doubling slot 14 = _ from origin i]
      rfl))

attribute [local irreducible] fieldAt fieldWritten fieldCallsRun pointDoubled

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def checkedDoubling (s : CPU) (base : Addr) (layout : PointSlots .doubling s)
    (steps : PointCallSchedule .doubling base s) (literal : CoefficientReads .doubling s) :
    DoublingCalls (pointAt s (s.reg 2#5))
      (pointAt (pointDoubled s) (s.reg 8#5)) := by
  rw [← show stackPoint s 0 = pointAt s (s.reg 2#5) from by simpa using stackPoint_eq s 0]
  let value := fieldWritten .doubling s
  let result := pointAt (pointDoubled s) (s.reg 8#5)
  have step00 := savedCall .doubling base s layout steps literal ⟨0, by decide⟩
  have step01 := savedCall .doubling base s layout steps literal ⟨1, by decide⟩
  have step02 := savedCall .doubling base s layout steps literal ⟨2, by decide⟩
  have step03 := savedCall .doubling base s layout steps literal ⟨3, by decide⟩
  have step04 := savedCall .doubling base s layout steps literal ⟨4, by decide⟩
  have step05 := savedCall .doubling base s layout steps literal ⟨5, by decide⟩
  have step06 := savedCall .doubling base s layout steps literal ⟨6, by decide⟩
  have step07 := savedCall .doubling base s layout steps literal ⟨7, by decide⟩
  have step08 := savedCall .doubling base s layout steps literal ⟨8, by decide⟩
  have step09 := savedCall .doubling base s layout steps literal ⟨9, by decide⟩
  have step10 := savedCall .doubling base s layout steps literal ⟨10, by decide⟩
  have step11 := savedCall .doubling base s layout steps literal ⟨11, by decide⟩
  have step12 := savedCall .doubling base s layout steps literal ⟨12, by decide⟩
  have step13 := savedCall .doubling base s layout steps literal ⟨13, by decide⟩
  have x : result.x = value 10 := by
    have output := doubleOutput s base layout steps ⟨0, by decide⟩
    change fieldAt (pointDoubled s) (s.reg 8#5 + 0#64) = value 10 at output
    rw [BitVec.add_zero] at output
    exact output
  have y : result.y = value 11 := by
    have output := doubleOutput s base layout steps ⟨1, by decide⟩
    exact output
  have z : result.z = value 13 := by
    have output := doubleOutput s base layout steps ⟨2, by decide⟩
    exact output
  have t : result.t = value 12 := by
    have output := doubleOutput s base layout steps ⟨3, by decide⟩
    exact output
  change DoublingCalls (stackPoint s 0) result
  refine {
    a := value 0
    b := value 1
    zz := value 2
    c := value 3
    h := value 4
    xy := value 5
    xy2 := value 6
    e := value 7
    g := value 8
    f := value 9
    mulA := ?_
    mulB := ?_
    mulZZ := ?_
    addC := ?_
    addH := ?_
    addXY := ?_
    squareXY := ?_
    subE := ?_
    subG := ?_
    addF := ?_
    mulX := ?_
    mulY := ?_
    mulT := ?_
    mulZ := ?_
  }
  · exact step00
  · exact step01
  · exact step02
  · exact step03
  · exact step04
  · exact step05
  · exact step06
  · exact step07
  · exact step08
  · exact step09
  · rw [x]
    exact step10
  · rw [y]
    exact step11
  · rw [t]
    exact step12
  · rw [z]
    exact step13

end Crypto.Ed25519.PublicKey.RISCV64
