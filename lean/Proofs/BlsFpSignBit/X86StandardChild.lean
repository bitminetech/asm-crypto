import Proofs.BlsFpSignBit.X86StandardNested
import Proofs.BlsFpCanonical.X86StandardEqual
import Proofs.BlsFpSignBit.Arithmetic
import Reference.BlsFpSignBit

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack locals nestedEntry)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open Crypto.BlsFpNeg (ofLE_words)
open EthLib.Base.ByteOrder (ofLE)

def childFinish {base : Val} (c : Invocation base) := Crypto.BlsFpCanonical.X86_64.StandardCall.finished c.child.cpu

theorem Invocation.child_path {base : Val} (c : Invocation base) :
    ∃ first product tail, Crypto.BlsFpCanonical.X86_64.StandardCall.Path c.child first product tail ∧
      Crypto.BlsFpCanonical.X86_64.StandardCall.Result c.child (childFinish c) := by
  obtain ⟨first, product, tail, path⟩ := Crypto.BlsFpCanonical.X86_64.StandardCall.native_path c.child
  have same : KeepsBorrowed (Crypto.BlsFpCanonical.X86_64.StandardCall.scope (canonicalBase base) c.child.cpu)
      (childFinish c).mem.read (childFinish c).mem.read := fun _ _ => rfl
  have result := Crypto.BlsFpCanonical.X86_64.StandardCall.transport c.child same path.linked.keeps_platform
  have fixed : ({(childFinish c) with mem := (childFinish c).mem} : Cpu) = childFinish c := by
    cases childFinish c; rfl
  exact ⟨first, product, tail, path, fixed ▸ result⟩

theorem Invocation.child_return {base : Val} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.X86_64.StandardCall.Result c.child (childFinish c)) :
    (childFinish c).rip = continueAt base ∧ (childFinish c).regs.get .rsp = locals c.cpu ∧
      (childFinish c).ms = none ∧ (childFinish c).regs.get .rbx = (outputRegion c.cpu).base := by
  have link : (childFinish c).rip = (called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp) := result.pc
  have atStack : (childFinish c).regs.get .rsp = (called c.cpu).regs.get .rsp + 8#64 := result.stack
  have above := Crypto.BlsFpCanonical.X86_64.StandardCall.literal_relative c.cpu
  have saved : (childFinish c).regs.get .rbx = (called c.cpu).regs.get .rbx := result.saved 0
  exact ⟨link.trans (child_link c), atStack.trans ((congrArg (· + 8#64) c.ready.stack).trans above.symm),
    result.live, saved.trans c.ready.savedOutput⟩

theorem Invocation.reference_after_sign {base : Val} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.X86_64.StandardCall.Result c.child (childFinish c)) :
    signWord (readLimbs (childFinish c).mem (locals c.cpu)) =
      reference (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes := by
  let input := readLimbs c.cpu.mem (inputRegion c.cpu).base
  let normalized := readLimbs (childFinish c).mem (locals c.cpu)
  have bytes := result.bytes
  change (readLimbs (childFinish c).mem
    (Crypto.BlsFpCanonical.X86_64.StandardCall.outputRegion (called c.cpu)).base).bytes =
      Crypto.BlsFpCanonical.referenceBytes (readLimbs (called c.cpu).mem
        (Crypto.BlsFpCanonical.X86_64.StandardCall.inputRegion (called c.cpu)).base).bytes at bytes
  rw [input_ptr c, output_ptr c, c.input_words] at bytes
  change normalized.bytes = Crypto.BlsFpCanonical.referenceBytes input.bytes at bytes
  have valid : ofLE input.bytes < Crypto.BlsFpNeg.modulus := by
    rw [ofLE_words]
    exact c.inputCanonical
  have bound : normalized.value < Crypto.BlsFpNeg.modulus := by
    rw [← ofLE_words, bytes, Crypto.BlsFpCanonical.reference_eq _ valid, EthLib.Base.ByteOrder.ofLE_toLE]
    have reduced : ofLE input.bytes * Crypto.BlsFpMul.radixInverse % Crypto.BlsFpNeg.modulus <
        Crypto.BlsFpNeg.modulus := Nat.mod_lt _ (by decide +kernel)
    rw [Nat.mod_eq_of_lt (reduced.trans (by decide +kernel : Crypto.BlsFpNeg.modulus < 256 ^ 48))]
    exact reduced
  rw [sign_word_value normalized bound, reference_normalized _ valid, ← bytes, ofLE_words]

end Crypto.BlsFpSignBit.X86_64.StandardCall
