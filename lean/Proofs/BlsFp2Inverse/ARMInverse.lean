import Proofs.BlsFp2Inverse.ARMInvocation
import Proofs.BlsFpInverse.ARMStandardPaired
import Proofs.BlsFpInverse.ARMStandardABI
import Proofs.BlsFp2Inverse.ARMStable
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_reg view_pc view_sp view_live view_scoped code_view
    restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

open Crypto.BlsFpInverse.ARM64.Standard
  (exponentArea oneArea modulusArea inputValue inverseValue instructionBound)
abbrev inverseInput := Crypto.BlsFpInverse.ARM64.Standard.inputArea
abbrev inverseOutput := Crypto.BlsFpInverse.ARM64.Standard.outputArea
abbrev inverseFrame := Crypto.BlsFpInverse.ARM64.Standard.frame
abbrev inverseConstants := Crypto.BlsFpInverse.ARM64.Standard.constantsMember
abbrev inverseScope := Crypto.BlsFpInverse.ARM64.Standard.scope

structure InverseReady (base : Address) (entry : State) : Prop where
  live : entry.status = .Running
  pc : entry.pc = inverseAt base
  alignedPC : (inverseAt base).toNat % 4 = 0
  alignedSP : entry.spAligned = true
  alignedReturn : (entry.readReg64 .lr).toNat % 4 = 0
  alignedInput : (Crypto.BlsFpInverse.ARM64.Standard.inputArea entry).base.toNat % 8 = 0
  alignedOutput : (Crypto.BlsFpInverse.ARM64.Standard.outputArea entry).base.toNat % 8 = 0
  alignedExponent : (exponentArea (inverseAt base)).base.toNat % 8 = 0
  stackAvailable : Crypto.BlsFpInverse.ARM64.Standard.stackBytes ≤ entry.sp.toNat
  validInput : (Crypto.BlsFpInverse.ARM64.Standard.inputArea entry).Valid
  validOutput : (Crypto.BlsFpInverse.ARM64.Standard.outputArea entry).Valid
  validStack : (Crypto.BlsFpInverse.ARM64.Standard.frame entry).Valid
  validCode : ∀ i, (Crypto.BlsFpInverse.ARM64.Standard.codeArea (inverseAt base) i).Valid
  validExponent : (exponentArea (inverseAt base)).Valid
  validOne : (oneArea (inverseAt base)).Valid
  validModulus : (modulusArea (inverseAt base)).Valid
  apart : (Crypto.BlsFpInverse.ARM64.Standard.outputArea entry).Disjoint (Crypto.BlsFpInverse.ARM64.Standard.inputArea entry)
  stackInput : (Crypto.BlsFpInverse.ARM64.Standard.frame entry).Disjoint (Crypto.BlsFpInverse.ARM64.Standard.inputArea entry)
  stackOutput : (Crypto.BlsFpInverse.ARM64.Standard.frame entry).Disjoint (Crypto.BlsFpInverse.ARM64.Standard.outputArea entry)
  noCodeWrite : ∀ p, (Crypto.BlsFpInverse.ARM64.Standard.scope (inverseAt base) entry).exclusive p →
    ¬ Crypto.BlsFpInverse.ARM64.Standard.codeMember (inverseAt base) p
  noConstantWrite : ∀ p, (Crypto.BlsFpInverse.ARM64.Standard.scope (inverseAt base) entry).exclusive p →
    ¬ Crypto.BlsFpInverse.ARM64.Standard.constantsMember (inverseAt base) p
  loaded : ∀ i, (Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseAt base) i).CodeLoaded entry.mem
  readInput : ∀ p, (Crypto.BlsFpInverse.ARM64.Standard.inputArea entry).Contains p → entry.mem.canRead p 1 = true
  writeOutput : ∀ p, (Crypto.BlsFpInverse.ARM64.Standard.outputArea entry).Contains p → entry.mem.canWrite p 1 = true
  readStack : ∀ p, (Crypto.BlsFpInverse.ARM64.Standard.frame entry).Contains p → entry.mem.canRead p 1 = true
  writeStack : ∀ p, (Crypto.BlsFpInverse.ARM64.Standard.frame entry).Contains p → entry.mem.canWrite p 1 = true
  readConstants : ∀ p, Crypto.BlsFpInverse.ARM64.Standard.constantsMember (inverseAt base) p → entry.mem.canRead p 1 = true
  canonical : inputValue entry < modulus
  exponentValue : (readWords entry.mem (exponentArea (inverseAt base)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords entry.mem (oneArea (inverseAt base)).base).value = Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords entry.mem (modulusArea (inverseAt base)).base = modulusWords
  inverseValue : entry.mem.read64 ((modulusArea (inverseAt base)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

noncomputable def inverseView (base : Address) (entry : State) : State :=
  view (Crypto.BlsFpInverse.ARM64.Standard.scope (inverseAt base) entry) entry

@[simp] theorem inverse_view_input (base : Address) (entry : State) :
    Crypto.BlsFpInverse.ARM64.Standard.inputArea (inverseView base entry) = Crypto.BlsFpInverse.ARM64.Standard.inputArea entry := by
  unfold Crypto.BlsFpInverse.ARM64.Standard.inputArea inverseView
  rw [view_reg]

@[simp] theorem inverse_view_output (base : Address) (entry : State) :
    Crypto.BlsFpInverse.ARM64.Standard.outputArea (inverseView base entry) = Crypto.BlsFpInverse.ARM64.Standard.outputArea entry := by
  unfold Crypto.BlsFpInverse.ARM64.Standard.outputArea inverseView
  rw [view_reg]

@[simp] theorem inverse_view_stack (base : Address) (entry : State) :
    Crypto.BlsFpInverse.ARM64.Standard.frame (inverseView base entry) = Crypto.BlsFpInverse.ARM64.Standard.frame entry := rfl

@[simp] theorem inverse_view_scope (base : Address) (entry : State) :
    Crypto.BlsFpInverse.ARM64.Standard.scope (inverseAt base) (inverseView base entry) = Crypto.BlsFpInverse.ARM64.Standard.scope (inverseAt base) entry := by
  unfold Crypto.BlsFpInverse.ARM64.Standard.scope
  simp only [inverse_view_input, inverse_view_output, inverse_view_stack]

private theorem words_view (sc : BorrowScope) (s : State) (p : Address) :
    readWords (view sc s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, restricted_read64]

private theorem code_base (base : Address) (i : Crypto.BlsFpInverse.ARM64.Standard.Image) :
    (Crypto.BlsFpInverse.ARM64.Standard.imageAt base i).base =
      (Crypto.BlsFpInverse.ARM64.Standard.codeArea base i).base := by cases i <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem code_extent (base : Address) (i : Crypto.BlsFpInverse.ARM64.Standard.Image) :
    (Crypto.BlsFpInverse.ARM64.Standard.imageAt base i).code.length =
      (Crypto.BlsFpInverse.ARM64.Standard.codeArea base i).bytes := by cases i <;> rfl

noncomputable def inverseInvocation {base : Address} {entry : State} (ready : InverseReady base entry) :
    InverseInvocation (inverseAt base) := by
  refine {
    cpu := inverseView base entry
    active := ready.live
    pc := ready.pc
    alignedPC := ready.alignedPC
    alignedSP := ready.alignedSP
    returnAligned := ?_
    inputAligned := by rw [inverse_view_input]; exact ready.alignedInput
    outputAligned := by rw [inverse_view_output]; exact ready.alignedOutput
    exponentAligned := ready.alignedExponent
    stackAvailable := ready.stackAvailable
    inputValid := by rw [inverse_view_input]; exact ready.validInput
    outputValid := by rw [inverse_view_output]; exact ready.validOutput
    stackValid := ready.validStack
    codeValid := ready.validCode
    exponentValid := ready.validExponent
    oneValid := ready.validOne
    modulusValid := ready.validModulus
    disjoint := by rw [inverse_view_input, inverse_view_output]; exact ready.apart
    stackInput := by rw [inverse_view_input, inverse_view_stack]; exact ready.stackInput
    stackOutput := by rw [inverse_view_output, inverse_view_stack]; exact ready.stackOutput
    codeDisjoint := by rw [inverse_view_scope]; exact ready.noCodeWrite
    constantsDisjoint := by rw [inverse_view_scope]; exact ready.noConstantWrite
    loaded := ?_
    permissions := ?_
    readInput := ?_
    writeOutput := ?_
    readStack := ?_
    writeStack := ?_
    readConstants := ?_
    inputReduced := ?_
    exponentValue := ?_
    oneValue := ?_
    modulusValue := ?_
    inverseValue := ?_ }
  · simpa only [inverseView, view_reg] using ready.alignedReturn
  · intro i
    apply code_view (ready.loaded i)
    intro n fits
    rw [code_base]
    exact .inl (.inl ⟨i, caller_region_contains_offset _ (ready.validCode i) n ((code_extent _ i) ▸ fits)⟩)
  · rw [inverse_view_scope]
    exact view_scoped _ _
  · intro p hit
    rw [inverse_view_input] at hit
    exact restrict_byte_read (.inl (.inr (.inr hit))) (ready.readInput p hit)
  · intro p hit
    rw [inverse_view_output] at hit
    exact restrict_byte_write (.inl hit) (ready.writeOutput p hit)
  · intro p hit
    exact restrict_byte_read (.inr (.inr hit)) (ready.readStack p hit)
  · intro p hit
    exact restrict_byte_write (.inr hit) (ready.writeStack p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inl hit))) (ready.readConstants p hit)
  · rw [inverse_view_input, inverseView, words_view]
    exact ready.canonical
  · rw [inverseView, words_view]
    exact ready.exponentValue
  · rw [inverseView, words_view]
    exact ready.oneValue
  · rw [inverseView, words_view]
    exact ready.modulusValue
  · rw [inverseView, view_mem, restricted_read64]
    exact ready.inverseValue

structure InverseResult (entry out : State) : Prop where
  value : (readWords out.mem (Crypto.BlsFpInverse.ARM64.Standard.outputArea entry).base).value = inverseValue entry
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  output : out.readReg64 .x19 = entry.readReg64 .x19
  input : out.readReg64 .x20 = entry.readReg64 .x20
  frame : ∀ p, ¬(Crypto.BlsFpInverse.ARM64.Standard.frame entry).Contains p → ¬(Crypto.BlsFpInverse.ARM64.Standard.outputArea entry).Contains p →
    out.mem.cells p = entry.mem.cells p
  live : out.status = .Running
  kept : Kept entry out

theorem inverse_realize {base : Address} {entry child : State} (ready : InverseReady base entry)
    {events : List InstructionObservation}
    (walk : LinkedExecution (Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseAt base))
      (inverseInvocation ready).cpu events child)
    (result : Crypto.BlsFpInverse.ARM64.Standard.SerialResult (inverseInvocation ready) child) :
    ∃ out, LinkedExecution (imageAt base) entry events out ∧ InverseResult entry out := by
  obtain ⟨out, path, viewed, outside⟩ :=
    restore_linked_path (scope := Crypto.BlsFpInverse.ARM64.Standard.scope (inverseAt base) entry) walk entry rfl
  have x19 := result.saved (2 : Fin 12)
  have x20 := result.saved (3 : Fin 12)
  change child.readReg64 .x19 = (inverseView base entry).readReg64 .x19 at x19
  change child.readReg64 .x20 = (inverseView base entry).readReg64 .x20 at x20
  have bytes := result.value
  change (readWords child.mem (Crypto.BlsFpInverse.ARM64.Standard.outputArea (inverseView base entry)).base).value =
    inverseValue (inverseView base entry) at bytes
  rw [inverse_view_output, viewed, words_view] at bytes
  have sameInput : inverseValue (inverseView base entry) = inverseValue entry := by
    rw [inverseValue, inverseValue, inputValue, inputValue, inverse_view_input, inverseView, words_view]
  refine ⟨out, embed_inverse path, ⟨bytes.trans sameInput, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [viewed, view_reg] using result.code
  · simpa only [viewed, view_pc, view_reg, inverseView] using result.pc
  · simpa only [viewed, view_sp, inverseView] using result.stack
  · simpa only [viewed, inverseView, view_reg] using x19
  · simpa only [viewed, inverseView, view_reg] using x20
  · intro p stack output
    exact outside p (fun hit => hit.elim output stack)
  · simpa only [viewed, view_live] using result.live
  · have abi := kept_of_abi (Crypto.BlsFpInverse.ARM64.Standard.serial_abi _ walk result)
    rw [viewed] at abi
    refine ⟨?_, abi.vectors, abi.fpsr, abi.threadPointer⟩
    intro r h
    simpa only [inverseInvocation, inverseView, view_reg] using abi.regs r h

theorem inverse_pair {base : Address} {s t : State} (left : InverseReady base s) (right : InverseReady base t)
    (shared : Crypto.BlsFpInverse.ARM64.Standard.SamePublic (inverseInvocation left) (inverseInvocation right)) :
    ∃ s' t' trace, trace.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) s trace s' ∧ LinkedExecution (imageAt base) t trace t' ∧
      InverseResult s s' ∧ InverseResult t t' := by
  obtain ⟨_, _, trace, bound, leftPath, rightPath, leftResult, rightResult⟩ :=
    Crypto.BlsFpInverse.ARM64.Standard.paired shared
  obtain ⟨s', ls, lr⟩ := inverse_realize left leftPath leftResult
  obtain ⟨t', rs, rr⟩ := inverse_realize right rightPath rightResult
  exact ⟨s', t', trace, bound, ls, rs, lr, rr⟩

end Crypto.BlsFp2Inverse.ARM64
