import Proofs.Ed25519PublicKey.X86PointDataFlow

namespace Crypto.Ed25519.PublicKey.X86_64

open Crypto.Ed25519.PublicKey.RISCV64 (DataArg PointOperation lastWrite)
open Crypto.Ed25519.PublicKey (AdditionCalls PointWords)
open X86 Crypto.Baseline

def pointAt (s : Cpu) (p : Val) : PointWords :=
  ⟨fieldAt s p, fieldAt s (p + 32), fieldAt s (p + 64), fieldAt s (p + 96)⟩

def stackPoint (s : Cpu) (off : Nat) : PointWords :=
  ⟨fieldAt s (fieldArgument (.stack off) s), fieldAt s (fieldArgument (.stack (off + 32)) s),
    fieldAt s (fieldArgument (.stack (off + 64)) s), fieldAt s (fieldArgument (.stack (off + 96)) s)⟩

private theorem outputField {base authority s} (place : PointCorePlacement .addition base authority s)
    (access : PointDataPlacement .addition s)
    (layout : PointSlots .addition (pointOperands .addition s)) (i : Fin 4) :
    fieldAt (pointWorked .addition s) ((pointOperands .addition s).regs.get .rbx + BitVec.ofNat 64 (32 * i.val)) =
      fieldWritten .addition s (if i.val = 2 then 17 else 14 + i.val - (if i.val = 3 then 1 else 0)) := by
  let slot := DataArg.result (32 * i.val)
  have address : fieldArgument slot (pointOperands .addition s) =
      (pointOperands .addition s).regs.get .rbx + BitVec.ofNat 64 (32 * i.val) := rfl
  have valid : ∀ j : Fin 4, DataArg.result (32 * j.val) ∈ PointOperation.addition.slots := by
    decide +kernel
  rw [← address]
  exact (fieldHistory_exact place access layout slot (valid i) 18 (by decide)).trans
    ((fieldHistory_lastWrite .addition s slot 18).trans (by
      have origin : ∀ j : Fin 4, lastWrite .addition (DataArg.result (32 * j.val)) 18 =
        some (if j.val = 2 then 17 else 14 + j.val - (if j.val = 3 then 1 else 0)) := by decide +kernel
      rw [show lastWrite .addition slot 18 = _ from origin i]
      rfl))

attribute [local irreducible] fieldAt fieldWritten pointFieldPrefix pointWorked

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def checkedAddition {base authority s} (place : PointCorePlacement .addition base authority s)
    (access : PointDataPlacement .addition s)
    (layout : PointSlots .addition (pointOperands .addition s)) (literal : CoefficientReads .addition s) :
    AdditionCalls (stackPoint (pointOperands .addition s) 0) (stackPoint (pointOperands .addition s) 128)
      (pointAt (pointWorked .addition s) ((pointOperands .addition s).regs.get .rbx)) := by
  let value := fieldWritten .addition s
  let result := pointAt (pointWorked .addition s) ((pointOperands .addition s).regs.get .rbx)
  have step00 := savedCall place access layout literal ⟨0, by decide⟩
  have step01 := savedCall place access layout literal ⟨1, by decide⟩
  have step02 := savedCall place access layout literal ⟨2, by decide⟩
  have step03 := savedCall place access layout literal ⟨3, by decide⟩
  have step04 := savedCall place access layout literal ⟨4, by decide⟩
  have step05 := savedCall place access layout literal ⟨5, by decide⟩
  have step06 := savedCall place access layout literal ⟨6, by decide⟩
  have step07 := savedCall place access layout literal ⟨7, by decide⟩
  have step08 := savedCall place access layout literal ⟨8, by decide⟩
  have step09 := savedCall place access layout literal ⟨9, by decide⟩
  have step10 := savedCall place access layout literal ⟨10, by decide⟩
  have step11 := savedCall place access layout literal ⟨11, by decide⟩
  have step12 := savedCall place access layout literal ⟨12, by decide⟩
  have step13 := savedCall place access layout literal ⟨13, by decide⟩
  have step14 := savedCall place access layout literal ⟨14, by decide⟩
  have step15 := savedCall place access layout literal ⟨15, by decide⟩
  have step16 := savedCall place access layout literal ⟨16, by decide⟩
  have step17 := savedCall place access layout literal ⟨17, by decide⟩
  have x : result.x = value 14 := by
    have output := outputField place access layout ⟨0, by decide⟩
    change fieldAt (pointWorked .addition s) ((pointOperands .addition s).regs.get .rbx + 0#64) = value 14 at output
    rw [BitVec.add_zero] at output
    exact output
  have y : result.y = value 15 := by
    have output := outputField place access layout ⟨1, by decide⟩
    exact output
  have z : result.z = value 17 := by
    have output := outputField place access layout ⟨2, by decide⟩
    exact output
  have t : result.t = value 16 := by
    have output := outputField place access layout ⟨3, by decide⟩
    exact output
  change AdditionCalls (stackPoint (pointOperands .addition s) 0) (stackPoint (pointOperands .addition s) 128) result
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

end Crypto.Ed25519.PublicKey.X86_64
