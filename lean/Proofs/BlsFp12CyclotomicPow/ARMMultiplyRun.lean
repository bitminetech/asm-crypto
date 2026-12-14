import Proofs.BlsFp12CyclotomicPow.ARMEntry
import Proofs.BlsFp12CyclotomicPow.ARMMultiply

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsFp12MulStandard.ARM64
open Crypto.BlsFp12Conjugate (Word)
private theorem product_size (a : Word) :
    (Crypto.BlsFp2MulStandard.ARM64.image a).code.length = 4720 := by
  have frozen : (Crypto.BlsFp2MulStandard.ARM64.image a).code =
      (Crypto.BlsFp2MulStandard.ARM64.image 0#64).code := by
    unfold Crypto.BlsFp2MulStandard.ARM64.image
    simp only [Crypto.HMACSHA256.ARM64.programAt]
  rw [frozen]
  decide +kernel

set_option maxHeartbeats 6000000 in
private theorem mulExtent (base : Word) (i : BlsFp6MulStandard.ARM64.Image) :
    (BlsFp6MulStandard.ARM64.imageAt base i).base = (BlsFp6MulStandard.ARM64.codeArea base i).base ∧
    (BlsFp6MulStandard.ARM64.imageAt base i).code.length ≤ (BlsFp6MulStandard.ARM64.codeArea base i).bytes := by
  cases i with
  | multiply =>
    refine ⟨rfl, ?_⟩
    simp only [BlsFp6MulStandard.ARM64.imageAt, BlsFp6MulStandard.ARM64.codeArea, Crypto.BlsFp2MulStandard.ARM64.codeRegion, product_size, le_refl]
  | wrapper => exact ⟨rfl, le_of_eq rfl⟩
  | add j | subtract j | nonresidue j =>
    cases j <;> exact ⟨rfl, le_of_eq rfl⟩

set_option maxHeartbeats 6000000 in
theorem pow_extent (base : Word) (i : Image) :
    (imageAt base i).base = (codeArea base i).base ∧
    (imageAt base i).code.length ≤ (codeArea base i).bytes := by
  cases i with
  | multiply j => exact mulExtent (multiplyBase base) j
  | wrapper => exact ⟨rfl, le_of_eq rfl⟩
  | subtract j => cases j with
    | wrapper => exact ⟨rfl, le_of_eq rfl⟩
    | child i => cases i <;> exact ⟨rfl, le_of_eq rfl⟩
  | add j => cases j with
    | wrapper => exact ⟨rfl, le_of_eq rfl⟩
    | child i => cases i <;> exact ⟨rfl, le_of_eq rfl⟩
  | rotate j => cases j with
    | wrapper => exact ⟨rfl, le_of_eq rfl⟩
    | fp2 i => cases i <;> exact ⟨rfl, le_of_eq rfl⟩

end Crypto.BlsFp12MulStandard.ARM64

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values element toFp12 fromFp12)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg)
open EthLib.Cryptography.Bls (Fp12)
open Crypto.HMACSHA256.ARM64 (savedRegister)

open Crypto.BlsFp12MulStandard.ARM64 (imageAt codeArea inputValue outputValue otherValue layout)
set_option maxHeartbeats 7000000 in
theorem multiply_stop (base : Word) (i : BlsFp12MulStandard.ARM64.Image) :
    (imageAt (multiplyBase base) i).fetch (base + 304#64) = none := by
  apply fetch_outside
  obtain ⟨loc, len⟩ := BlsFp12MulStandard.ARM64.pow_extent (multiplyBase base) i
  rw [loc]
  apply Nat.le_trans len
  cases i <;> try (rename_i k; cases k)
  all_goals try (rename_i j; cases j)
  all_goals
    simp only [codeArea, multiplyBase, arm64MultiplyDelta,
      BlsFp6Inverse.ARM64.childBase,
      BlsFp12MulStandard.ARM64.subBase, BlsFp12MulStandard.ARM64.addBase,
      BlsFp12MulStandard.ARM64.rotateBase, BlsFp12MulStandard.ARM64.rotateChild,
      BlsFp6MulStandard.ARM64.codeArea, BlsFp6MulStandard.ARM64.childBase,
      BlsFp6AddStandard.ARM64.wrapperRegion, BlsFp6AddStandard.ARM64.childRegion,
      BlsFp6AddStandard.ARM64.scalarRegion, BlsFp6AddStandard.ARM64.childBase,
      BlsFp6SubStandard.ARM64.wrapperRegion, BlsFp6SubStandard.ARM64.childRegion,
      BlsFp6SubStandard.ARM64.scalarRegion, BlsFp6SubStandard.ARM64.childBase, BlsFp2MulStandard.ARM64.codeRegion,
      BlsFp2AddStandard.ARM64.wrapperRegion, BlsFp2AddStandard.ARM64.scalarRegion,
      BlsFp2SubStandard.ARM64.wrapperRegion, BlsFp2SubStandard.ARM64.scalarRegion,
      BlsFp2MulNrStandard.ARM64.wrapperRegion, BlsFp2MulNrStandard.ARM64.scalarRegion]
    simp only [BlsFp2AddStandard.ARM64.scalarBase, BlsFp2SubStandard.ARM64.scalarBase,
      BlsFp2MulNrStandard.ARM64.scalarBase, Crypto.BlsFpAdd.ARM64.Standard.imageRegion,
      Crypto.BlsFpSub.ARM64.Standard.imageRegion, BitVec.add_assoc, cancel_base, Bool.false_eq_true, if_true, if_false]
    decide +kernel


structure MultiplyTranscript (base : Word) (s out : Arm64.State) (events : List InstructionObservation) : Prop where
  run : Crypto.ARM64.Linked.LinkedExecution (imageAt (multiplyBase base)) s events out
  bound : events.length ≤ BlsFp12MulStandard.ARM64.instructionBound
  returns : out.pc = base + 304#64

theorem multiply_trace_unique {base : Word}
    (c d : BlsFp12MulStandard.ARM64.Invocation (multiplyBase base))
    (same : BlsFp12MulStandard.ARM64.SamePublic c.cpu d.cpu)
    (link : c.cpu.readReg64 .lr = base + 304#64)
    {u v : Arm64.State} {a b : List InstructionObservation}
    (one : Crypto.ARM64.Linked.LinkedExecution (imageAt (multiplyBase base)) c.cpu a u)
    (two : Crypto.ARM64.Linked.LinkedExecution (imageAt (multiplyBase base)) d.cpu b v)
    (r : u.pc = base + 304#64) (t : v.pc = base + 304#64) : a = b := by
  obtain ⟨_, _, _, _, l, h, outL, outR⟩ := BlsFp12MulStandard.ARM64.paired c d same
  exact (same_stop one l r (outL.returns.trans link) (multiply_stop base)).trans
    (same_stop two h t (outR.returns.trans (same.lr.symm.trans link)) (multiply_stop base)).symm

theorem run_multiply {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : MultiplyReady c s) (a : Fp12)
    (acc : values s.mem (scratch c.cpu).base = fromFp12 a) :
    ∃ out events, LinkedExecution base s events out ∧ CallReturn s out ∧ SavesFrame c s out ∧
      values out.mem (resultRegion c.cpu).base = fromFp12 (a * toFp12 (element c.cpu.mem (baseRegion c.cpu).base)) ∧
      ∃ child : BlsFp12MulStandard.ARM64.Invocation (multiplyBase base),
        child.cpu = s ∧ MultiplyTranscript base s out events := by
  let child := multiply_invocation c ctx ready (values_canonical _ _ a acc)
  have declared : child.cpu = s := rfl
  obtain ⟨out, _, events, bound, path, _, result, _⟩ :=
    BlsFp12MulStandard.ARM64.paired child child ⟨rfl, rfl, rfl, rfl, rfl⟩
  have input : toFp12 (inputValue child.cpu) = a := by
    rw [← ready.left] at acc
    exact values_recover _ _ a acc
  have other : otherValue child.cpu = element c.cpu.mem (baseRegion c.cpu).base := by
    change element s.mem (s.readReg64 .x1) = _
    rw [ready.right,ctx.base_value]
  have value := result.value
  change outputValue child.cpu out = fromFp12 (toFp12 (inputValue child.cpu) * toFp12 (otherValue child.cpu)) at value
  rw [input, other] at value
  have output : (layout child.cpu).region .result = resultRegion c.cpu := by
    change (⟨s.readReg64 .x2,576⟩ : Region) = _
    rw [ready.dst]
    rfl
  have ret := abi_return result.returns result.live result.abi
  rw [declared] at ret path
  refine ⟨out, events, lift_multiply path, ret, ?_, ?_, child, declared,
    ⟨path, bound, ret.pc.trans ready.link⟩⟩
  · intro p h
    apply result.outside
    · rw [output]
      exact fun hs => c.stackResult p ⟨save_inside c p h,hs⟩
    · rw [declared, multiply_stack ready]
      exact fun hs => BlsFp12Conjugate.slices_disjoint _ 0 2992 3568 96 c.stackValid
        (by decide) (by change _ ≤ 3664; decide) (by decide) (by decide) p ⟨hs, h⟩
  · change values out.mem (s.readReg64 .x2) = _ at value
    rwa [ready.dst] at value

end Crypto.BlsFp12CyclotomicPow.ARM64
