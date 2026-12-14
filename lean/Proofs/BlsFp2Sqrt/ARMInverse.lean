import Proofs.BlsFp2Sqrt.ARMInverseReady

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view_mem view_sp view_reg view_pc view_live restore_linked_path)
open Crypto.BlsFp2Inverse.ARM64
  (InverseReady InverseResult inverseInvocation inverseView kept_of_abi
   inverse_view_input inverse_view_output)
open Crypto.BlsFpInverse.ARM64.Standard (inputValue inverseValue)

private theorem words_view (scope : Crypto.Baseline.BorrowScope) (s : State) (p : Address) :
    readWords (BlsFp12Mul.ARM64.view scope s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, BlsFp6Mul.RISCV64.restricted_read64]

theorem inverse_realize {base : Address} {entry child : State} {events : List InstructionObservation}
    (ready : InverseReady (inverseAnchor base) entry)
    (walk : LinkedExecution (BlsFpInverse.ARM64.Standard.imageAt (BlsFp2Inverse.ARM64.inverseAt (inverseAnchor base)))
      (inverseInvocation ready).cpu events child)
    (result : BlsFpInverse.ARM64.Standard.SerialResult (inverseInvocation ready) child) :
    ∃ out, LinkedExecution (imageAt base) entry events out ∧ InverseResult entry out := by
  obtain ⟨out, path, viewed, outside⟩ :=
    restore_linked_path (scope := BlsFpInverse.ARM64.Standard.scope (BlsFp2Inverse.ARM64.inverseAt (inverseAnchor base)) entry)
      walk entry rfl
  rw [inverse_address] at path
  have x19 := result.saved (2 : Fin 12)
  have x20 := result.saved (3 : Fin 12)
  change child.readReg64 .x19 = (inverseView (inverseAnchor base) entry).readReg64 .x19 at x19
  change child.readReg64 .x20 = (inverseView (inverseAnchor base) entry).readReg64 .x20 at x20
  have bytes := result.value
  change (readWords child.mem (BlsFpInverse.ARM64.Standard.outputArea (inverseView (inverseAnchor base) entry)).base).value =
    inverseValue (inverseView (inverseAnchor base) entry) at bytes
  rw [inverse_view_output, viewed, words_view] at bytes
  have sameInput : inverseValue (inverseView (inverseAnchor base) entry) = inverseValue entry := by
    unfold inverseValue BlsFpInverse.ARM64.Standard.inputValue
    rw [inverse_view_input]
    change BlsFp6Mul.fromFp (BlsFp6Mul.toFp
      (readWords (BlsFp12Mul.ARM64.view _ entry).mem (BlsFpInverse.ARM64.Standard.inputArea entry).base).value).inverse = _
    rw [words_view]
  refine ⟨out, embed_inverse path, ⟨bytes.trans sameInput, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [viewed, view_reg] using result.code
  · simpa only [viewed, view_pc, view_reg, inverseView] using result.pc
  · simpa only [viewed, view_sp, inverseView] using result.stack
  · simpa only [viewed, inverseView, view_reg] using x19
  · simpa only [viewed, inverseView, view_reg] using x20
  · intro p stack output
    exact outside p (fun hit => hit.elim output stack)
  · simpa only [viewed, view_live] using result.live
  · have abi := kept_of_abi (BlsFpInverse.ARM64.Standard.serial_abi _ walk result)
    rw [viewed] at abi
    refine ⟨?_, abi.vectors, abi.fpsr, abi.threadPointer⟩
    intro r h
    simpa only [inverseInvocation, inverseView, view_reg] using abi.regs r h

theorem inverse_pair {base : Address} {s t : State}
    (left : InverseReady (inverseAnchor base) s) (right : InverseReady (inverseAnchor base) t)
    (shared : BlsFpInverse.ARM64.Standard.SamePublic (inverseInvocation left) (inverseInvocation right)) :
    ∃ s' t' trace, trace.length ≤ BlsFpInverse.ARM64.Standard.instructionBound ∧
      LinkedExecution (imageAt base) s trace s' ∧ LinkedExecution (imageAt base) t trace t' ∧
      InverseResult s s' ∧ InverseResult t t' := by
  obtain ⟨_, _, trace, bound, leftPath, rightPath, leftResult, rightResult⟩ :=
    BlsFpInverse.ARM64.Standard.paired shared
  obtain ⟨s', ls, lr⟩ := inverse_realize left leftPath leftResult
  obtain ⟨t', rs, rr⟩ := inverse_realize right rightPath rightResult
  exact ⟨s', t', trace, bound, ls, rs, lr, rr⟩

end Crypto.BlsFp2Sqrt.ARM64
