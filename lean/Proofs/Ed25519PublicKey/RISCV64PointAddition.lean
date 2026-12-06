import Proofs.Ed25519PublicKey.RISCV64PointDataFlow

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Ed25519.PublicKey (AdditionCalls)

def pointAdded (s : CPU) := fieldCallsRun .addition s 18

private theorem addOutput (s : CPU) (base : Addr) (layout : PointSlots .addition s)
    (steps : PointCallSchedule .addition base s) (i : Fin 4) :
    fieldAt (pointAdded s) (s.reg 8#5 + BitVec.ofNat 64 (32 * i.val)) =
      fieldWritten .addition s (if i.val = 2 then 17 else 14 + i.val - (if i.val = 3 then 1 else 0)) := by
  let slot := DataArg.result (32 * i.val)
  have valid : ∀ j : Fin 4, DataArg.result (32 * j.val) ∈ PointOperation.addition.slots := by
    decide +kernel
  rw [← show slot.address s = s.reg 8#5 + BitVec.ofNat 64 (32 * i.val) from rfl]
  exact (fieldHistory_exact .addition base s layout steps slot (valid i) 18 (by decide)).trans
    ((fieldHistory_lastWrite .addition s slot 18).trans (by
      have origin : ∀ j : Fin 4, lastWrite .addition (DataArg.result (32 * j.val)) 18 =
        some (if j.val = 2 then 17 else 14 + j.val - (if j.val = 3 then 1 else 0)) := by decide +kernel
      rw [show lastWrite .addition slot 18 = _ from origin i]
      rfl))

attribute [local irreducible] fieldAt fieldWritten fieldCallsRun pointAdded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def checkedAddition (s : CPU) (base : Addr) (layout : PointSlots .addition s)
    (steps : PointCallSchedule .addition base s) (literal : CoefficientReads .addition s) :
    AdditionCalls (pointAt s (s.reg 2#5)) (pointAt s (s.reg 2#5 + 128#64))
      (pointAt (pointAdded s) (s.reg 8#5)) := by
  rw [← show stackPoint s 0 = pointAt s (s.reg 2#5) from by simpa using stackPoint_eq s 0]
  rw [← show stackPoint s 128 = pointAt s (s.reg 2#5 + 128#64) from stackPoint_eq s 128]
  let value := fieldWritten .addition s
  let result := pointAt (pointAdded s) (s.reg 8#5)
  have step00 := savedCall .addition base s layout steps literal ⟨0, by decide⟩
  have step01 := savedCall .addition base s layout steps literal ⟨1, by decide⟩
  have step02 := savedCall .addition base s layout steps literal ⟨2, by decide⟩
  have step03 := savedCall .addition base s layout steps literal ⟨3, by decide⟩
  have step04 := savedCall .addition base s layout steps literal ⟨4, by decide⟩
  have step05 := savedCall .addition base s layout steps literal ⟨5, by decide⟩
  have step06 := savedCall .addition base s layout steps literal ⟨6, by decide⟩
  have step07 := savedCall .addition base s layout steps literal ⟨7, by decide⟩
  have step08 := savedCall .addition base s layout steps literal ⟨8, by decide⟩
  have step09 := savedCall .addition base s layout steps literal ⟨9, by decide⟩
  have step10 := savedCall .addition base s layout steps literal ⟨10, by decide⟩
  have step11 := savedCall .addition base s layout steps literal ⟨11, by decide⟩
  have step12 := savedCall .addition base s layout steps literal ⟨12, by decide⟩
  have step13 := savedCall .addition base s layout steps literal ⟨13, by decide⟩
  have step14 := savedCall .addition base s layout steps literal ⟨14, by decide⟩
  have step15 := savedCall .addition base s layout steps literal ⟨15, by decide⟩
  have step16 := savedCall .addition base s layout steps literal ⟨16, by decide⟩
  have step17 := savedCall .addition base s layout steps literal ⟨17, by decide⟩
  have x : result.x = value 14 := by
    have output := addOutput s base layout steps ⟨0, by decide⟩
    change fieldAt (pointAdded s) (s.reg 8#5 + 0#64) = value 14 at output
    rw [BitVec.add_zero] at output
    exact output
  have y : result.y = value 15 := by
    have output := addOutput s base layout steps ⟨1, by decide⟩
    exact output
  have z : result.z = value 17 := by
    have output := addOutput s base layout steps ⟨2, by decide⟩
    exact output
  have t : result.t = value 16 := by
    have output := addOutput s base layout steps ⟨3, by decide⟩
    exact output
  change AdditionCalls (stackPoint s 0) (stackPoint s 128) result
  refine {
    pMinus := value 0
    qMinus := value 1
    a := value 2
    pPlus := value 3
    qPlus := value 4
    b := value 5
    tt := value 6
    c := value 7
    zz := value 8
    d := value 9
    e := value 10
    f := value 11
    g := value 12
    h := value 13
    subP := ?_
    subQ := ?_
    mulA := ?_
    addP := ?_
    addQ := ?_
    mulB := ?_
    mulTT := ?_
    mulC := ?_
    mulZZ := ?_
    addD := ?_
    subE := ?_
    subF := ?_
    addG := ?_
    addH := ?_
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
  · rw [← Crypto.Ed25519.PublicKey.linkedTwiceCoefficient_correct]
    exact step07
  · exact step08
  · exact step09
  · exact step10
  · exact step11
  · exact step12
  · exact step13
  · rw [x]
    exact step14
  · rw [y]
    exact step15
  · rw [t]
    exact step16
  · rw [z]
    exact step17

end Crypto.Ed25519.PublicKey.RISCV64
