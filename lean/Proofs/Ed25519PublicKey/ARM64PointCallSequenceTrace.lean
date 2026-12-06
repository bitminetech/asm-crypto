import Proofs.Ed25519PublicKey.ARM64PointFieldTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

attribute [local irreducible] pointFieldPrefix

set_option maxRecDepth 8192 in
theorem pointFieldSequence_linkedTracePublic_count {op : PointOperation} {base s t}
    (left : PointCorePlacement op base s) (right : PointCorePlacement op base t)
    (sameStack : (pointOperands op s).sp = (pointOperands op t).sp)
    (sameDestination : (pointOperands op s).readReg64 .x19 = (pointOperands op t).readReg64 .x19) :
    ∀ n ≤ (pointCallList op).length,
      let u := pointFieldPrefix op s n
      let v := pointFieldPrefix op t n
      u.sp = v.sp ∧ u.readReg64 .x19 = v.readReg64 .x19 ∧
        ∃ events, LinkedReplay (pointOperands op s) events u ∧ LinkedReplay (pointOperands op t) events v ∧ events.length ≤ n * 4096 := by
  intro n bound
  induction n with
  | zero =>
    rw [pointFieldPrefix, pointFieldPrefix]
    have startS := (left.calls ⟨0, by cases op <;> decide⟩).running
    have startT := (right.calls ⟨0, by cases op <;> decide⟩).running
    have initial {w : Arm64.State}
        (h : (fieldCallSiteCpu op ⟨0, by cases op <;> decide⟩ (pointFieldPrefix op w 0)).status = .Running) :
        (pointOperands op w).status = .Running := by
      rw [pointFieldPrefix] at h
      exact (pointArgs_effect (callAt op ⟨0, by cases op <;> decide⟩) (pointOperands op w)).status.symm.trans h
    exact ⟨sameStack, sameDestination, [], .nil _ (initial startS), .nil _ (initial startT), Nat.le_refl 0⟩
  | succ n ih =>
    let i : Fin (pointCallList op).length := ⟨n, by omega⟩
    obtain ⟨sp, dst, before, first, second, beforeCount⟩ := ih (by omega)
    obtain ⟨after, callA, callB, afterCount⟩ := pointCall_linkedTracePublic_count op i (left.calls i) (right.calls i) sp dst
    have endA := pointField_result op i (pointFieldPrefix op s n) (left.calls i).callee
    have endB := pointField_result op i (pointFieldPrefix op t n) (right.calls i).callee
    rw [pointFieldPrefix, dif_pos i.isLt, pointFieldPrefix, dif_pos i.isLt]
    exact ⟨endA.stack.trans (sp.trans endB.stack.symm), endA.result.trans (dst.trans endB.result.symm),
      before ++ after, first.append callA, second.append callB, by rw [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem pointFieldSequence_linkedTracePublic {op : PointOperation} {base s t}
    (left : PointCorePlacement op base s) (right : PointCorePlacement op base t)
    (sameStack : (pointOperands op s).sp = (pointOperands op t).sp)
    (sameDestination : (pointOperands op s).readReg64 .x19 = (pointOperands op t).readReg64 .x19) :
    ∀ n ≤ (pointCallList op).length,
      let u := pointFieldPrefix op s n
      let v := pointFieldPrefix op t n
      u.sp = v.sp ∧ u.readReg64 .x19 = v.readReg64 .x19 ∧
        ∃ events, LinkedReplay (pointOperands op s) events u ∧ LinkedReplay (pointOperands op t) events v := by
  intro n bound
  obtain ⟨stack, dst, es, a', b', _⟩ := pointFieldSequence_linkedTracePublic_count left right sameStack sameDestination n bound
  exact ⟨stack, dst, es, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
