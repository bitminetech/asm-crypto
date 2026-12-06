import Proofs.Ed25519PublicKey.ARM64PointAddition

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (DataArg PointOperation lastWrite)
open Crypto.Ed25519.PublicKey (DoublingCalls PointWords)
open Crypto.Reference.SHA512Block (Word)


private theorem outputField {base s} (place : PointCorePlacement .doubling base s)
    (layout : PointSlots .doubling (pointOperands .doubling s)) (i : Fin 4) :
    fieldAt (pointWorked .doubling s) ((pointOperands .doubling s).readReg64 .x19 + BitVec.ofNat 64 (32 * i.val)) =
      fieldWritten .doubling s (if i.val = 2 then 13 else 10 + i.val - (if i.val = 3 then 1 else 0)) := by
  let slot := DataArg.result (32 * i.val)
  have address : fieldArgument slot (pointOperands .doubling s) =
      (pointOperands .doubling s).readReg64 .x19 + BitVec.ofNat 64 (32 * i.val) := by
    change (pointOperands .doubling s).readReg64 .x19 + (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = _
    congr 1
    have checked : ∀ j : Fin 4, (BitVec.ofNat 12 (32*j.val)).zeroExtend 64 =
        BitVec.ofNat 64 (32*j.val) := by decide +kernel
    exact checked i
  have valid : ∀ j : Fin 4, DataArg.result (32 * j.val) ∈ PointOperation.doubling.slots := by
    decide +kernel
  rw [← address]
  exact (fieldHistory_exact place layout slot (valid i) 14 (by decide)).trans
    ((fieldHistory_lastWrite .doubling s slot 14).trans (by
      have origin : ∀ j : Fin 4, lastWrite .doubling (DataArg.result (32 * j.val)) 14 =
        some (if j.val = 2 then 13 else 10 + j.val - (if j.val = 3 then 1 else 0)) := by decide +kernel
      rw [show lastWrite .doubling slot 14 = _ from origin i]
      rfl))

attribute [local irreducible] fieldAt fieldWritten pointFieldPrefix pointWorked

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def checkedDoubling {base s} (place : PointCorePlacement .doubling base s)
    (layout : PointSlots .doubling (pointOperands .doubling s)) (literal : CoefficientReads .doubling s) :
    DoublingCalls (stackPoint (pointOperands .doubling s) 0)
      (pointAt (pointWorked .doubling s) ((pointOperands .doubling s).readReg64 .x19)) := by
  let value := fieldWritten .doubling s
  let result := pointAt (pointWorked .doubling s) ((pointOperands .doubling s).readReg64 .x19)
  have step00 := savedCall place layout literal ⟨0, by decide⟩
  have step01 := savedCall place layout literal ⟨1, by decide⟩
  have step02 := savedCall place layout literal ⟨2, by decide⟩
  have step03 := savedCall place layout literal ⟨3, by decide⟩
  have step04 := savedCall place layout literal ⟨4, by decide⟩
  have step05 := savedCall place layout literal ⟨5, by decide⟩
  have step06 := savedCall place layout literal ⟨6, by decide⟩
  have step07 := savedCall place layout literal ⟨7, by decide⟩
  have step08 := savedCall place layout literal ⟨8, by decide⟩
  have step09 := savedCall place layout literal ⟨9, by decide⟩
  have step10 := savedCall place layout literal ⟨10, by decide⟩
  have step11 := savedCall place layout literal ⟨11, by decide⟩
  have step12 := savedCall place layout literal ⟨12, by decide⟩
  have step13 := savedCall place layout literal ⟨13, by decide⟩
  have x : result.x = value 10 := by
    have output := outputField place layout ⟨0, by decide⟩
    change fieldAt (pointWorked .doubling s) ((pointOperands .doubling s).readReg64 .x19 + 0#64) = value 10 at output
    rw [BitVec.add_zero] at output
    exact output
  have y : result.y = value 11 := by
    have output := outputField place layout ⟨1, by decide⟩
    exact output
  have z : result.z = value 13 := by
    have output := outputField place layout ⟨2, by decide⟩
    exact output
  have t : result.t = value 12 := by
    have output := outputField place layout ⟨3, by decide⟩
    exact output
  change DoublingCalls (stackPoint (pointOperands .doubling s) 0) result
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

end Crypto.Ed25519.PublicKey.ARM64
