import Proofs.BlsG1Uncompress.ARMPairedCompareSign
import Proofs.BlsG1Uncompress.ARMPairedNegation
import Proofs.BlsG1Uncompress.ARMFiniteSuccess

attribute [local irreducible] Crypto.ARM64.Imported.runDecoded

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)

theorem paired_select_root {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : State} {x : FieldElement} {root : Nat}
    (sa : ThroughSign base a.cpu s x root) (sb : ThroughSign base b.cpu t x root)
    (canonical : root < modulus) :
    ∃ outA outB trace, trace.length ≤ 15 + Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode.length ∧
      LinkedExecution (imageAt base) s trace outA ∧ LinkedExecution (imageAt base) t trace outB ∧
      ChosenRoot base a.cpu s outA root ∧ ChosenRoot base b.cpu t outB root := by
  let u := runDecoded compareSign s
  let v := runDecoded compareSign t
  obtain ⟨front, size, cmpA, cmpB, branch, curA, curB, memA, memB⟩ := paired_sign_compare a b same sa sb
  have sameA (p : Address) : u.mem.cells p = s.mem.cells p := congrArg (fun m : Arm64.Memory => m.cells p) memA
  have sameB (p : Address) : v.mem.cells p = t.mem.cells p := congrArg (fun m : Arm64.Memory => m.cells p) memB
  have ctxA := sa.context.advance cmpA (fun p _ => sameA p) (fun p _ => sameA p)
  have ctxB := sb.context.advance cmpB (fun p _ => sameB p) (fun p _ => sameB p)
  have choice := sign_branch_value sa.cursor root sa.value
  by_cases matched : BlsFpSignBit.reference (toLE 48 root) = BitVec.ofNat 64 ((wireHeader a.cpu).getLsbD 5).toNat
  · have equal : signBranch s = true := choice.trans (beq_iff_eq.mpr matched)
    have equalB : signBranch t = true := branch.symm.trans equal
    rw [equal, if_pos rfl] at curA
    rw [equalB, if_pos rfl] at curB
    refine ⟨u, v, front, ?_, cmpA, cmpB, ⟨curA, ctxA, ?_, fun p _ _ => sameA p⟩,
      ⟨curB, ctxB, ?_, fun p _ _ => sameB p⟩⟩
    · rw [size]; omega
    · rw [memA, sa.yBytes, selectedY, if_pos matched]
    · rw [memB, sb.yBytes, selectedY, ← same_wire_header same, if_pos matched]
  · have different : signBranch s = false := by
      rw [choice]
      exact Bool.eq_false_of_not_eq_true (fun h => matched (eq_of_beq h))
    have differentB : signBranch t = false := branch.symm.trans different
    rw [different, if_neg Bool.false_ne_true] at curA
    rw [differentB, if_neg Bool.false_ne_true] at curB
    have yA : (readWords u.mem (yArea a.cpu).base).bytes = toLE 48 root := by rw [memA, sa.yBytes]
    have yB : (readWords v.mem (yArea b.cpu).base).bytes = toLE 48 root := by rw [memB, sb.yBytes]
    have smallA : (readWords u.mem (yArea a.cpu).base).value < modulus := by
      rw [← ofLE_words, yA, ofLE_toLE, Nat.mod_eq_of_lt
        (canonical.trans (by decide +kernel : modulus < 256 ^ 48))]
      exact canonical
    have smallB : (readWords v.mem (yArea b.cpu).base).value < modulus := by
      rw [← ofLE_words, yB, ofLE_toLE, Nat.mod_eq_of_lt
        (canonical.trans (by decide +kernel : modulus < 256 ^ 48))]
      exact canonical
    obtain ⟨preparedA, copyA, prepA⟩ := prepare_neg_copy a curA ctxA
    obtain ⟨preparedB, copyB, prepB⟩ := prepare_neg_copy b curB ctxB
    have rhsA : (readWords preparedA.mem (rhsArea a.cpu).base).value < modulus := by rw [prepA.value]; exact smallA
    have rhsB : (readWords preparedB.mem (rhsArea b.cpu).base).value < modulus := by rw [prepB.value]; exact smallB
    have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) same.stack
    have copyBsame : LinkedExecution (imageAt base) v (copyNegEvents (base + 0x170#64) (workingStack a.cpu)) preparedB := by
      rw [work]
      exact copyB
    obtain ⟨outA, outB, tail, count, negA, negB, resA, resB⟩ :=
      paired_negate_y a b prepA.cursor prepB.cursor prepA.context prepB.context same.stack rhsA rhsB
    have finalA := prepA.context.advance negA
      (fun p h => resA.frame p (fun hit => a.separated p
        (.inr (local_inside a 1184 48 (by decide) hit)) (.inl h)))
      (fun p ⟨kind, h⟩ => resA.frame p (fun hit => a.separated p
        (.inr (local_inside a 1184 48 (by decide) hit)) (.inr (.inr ⟨kind, h⟩))))
    have finalB := prepB.context.advance negB
      (fun p h => resB.frame p (fun hit => b.separated p
        (.inr (local_inside b 1184 48 (by decide) hit)) (.inl h)))
      (fun p ⟨kind, h⟩ => resB.frame p (fun hit => b.separated p
        (.inr (local_inside b 1184 48 (by decide) hit)) (.inr (.inr ⟨kind, h⟩))))
    refine ⟨outA, outB, _, ?_, (cmpA.append copyA).append negA, (cmpB.append copyBsame).append negB,
      ⟨resA.cursor, finalA, ?_, ?_⟩, ⟨resB.cursor, finalB, ?_, ?_⟩⟩
    · rw [List.length_append, List.length_append, size, count]
      simp [copyNegEvents, Crypto.BlsG1Neg.ARM64.pairEventsSeries, Crypto.BlsG1Neg.ARM64.pairEvents]
      omega
    · rw [resA.yBytes, prepA.value, yA, selectedY, if_neg matched]
    · intro p outside rhsAway; exact (resA.frame p outside).trans ((prepA.frame p rhsAway).trans (sameA p))
    · rw [resB.yBytes, prepB.value, yB, selectedY, ← same_wire_header same, if_neg matched]
    · intro p outside rhsAway; exact (resB.frame p outside).trans ((prepB.frame p rhsAway).trans (sameB p))

end Crypto.BlsG1Uncompress.ARM64
