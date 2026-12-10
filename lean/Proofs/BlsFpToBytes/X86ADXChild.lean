import Proofs.BlsFpToBytes.X86ADXNested
import Proofs.BlsFpCanonical.X86ADXEqual

namespace Crypto.BlsFpToBytes.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.BlsFpCanonical.X86_64.ADX (stack locals nestedEntry)
open Crypto.BlsFpMul.X86_64.ADX (readLimbs)
open Crypto.BlsFpNeg (ofLE_words)
open EthLib.Base.ByteOrder (ofLE)

def childFinish {base : Val} (c : Invocation base) := Crypto.BlsFpCanonical.X86_64.ADX.finished c.child.cpu

theorem Invocation.child_path {base : Val} (c : Invocation base) :
    ∃ first product tail, Crypto.BlsFpCanonical.X86_64.ADX.Path c.child first product tail ∧
      Crypto.BlsFpCanonical.X86_64.ADX.Result c.child (childFinish c) := by
  obtain ⟨first, product, tail, path⟩ := Crypto.BlsFpCanonical.X86_64.ADX.native_path c.child
  have same : KeepsBorrowed (Crypto.BlsFpCanonical.X86_64.ADX.scope (canonicalBase base) c.child.cpu)
      (childFinish c).mem.read (childFinish c).mem.read := fun _ _ => rfl
  have result := Crypto.BlsFpCanonical.X86_64.ADX.transport c.child same path.linked.keeps_platform
  have fixed : ({(childFinish c) with mem := (childFinish c).mem} : Cpu) = childFinish c := by
    cases childFinish c; rfl
  exact ⟨first, product, tail, path, fixed ▸ result⟩

theorem Invocation.child_return {base : Val} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.X86_64.ADX.Result c.child (childFinish c)) :
    (childFinish c).rip = continueAt base ∧ (childFinish c).regs.get .rsp = locals c.cpu ∧
      (childFinish c).ms = none ∧ (childFinish c).regs.get .rbx = (outputRegion c.cpu).base := by
  have link : (childFinish c).rip = (called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp) := result.pc
  have atStack : (childFinish c).regs.get .rsp = (called c.cpu).regs.get .rsp + 8#64 := result.stack
  have above := Crypto.BlsFpCanonical.X86_64.ADX.literal_relative c.cpu
  have saved : (childFinish c).regs.get .rbx = (called c.cpu).regs.get .rbx := result.saved 0
  exact ⟨link.trans (child_link c), atStack.trans ((congrArg (· + 8#64) c.ready.stack).trans above.symm),
    result.live, saved.trans c.ready.savedOutput⟩

theorem Invocation.reference_after_encoding {base : Val} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.X86_64.ADX.Result c.child (childFinish c)) :
    (reverseWords (readLimbs (childFinish c).mem (locals c.cpu))).bytes.toList =
      reference (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes := by
  have bytes := result.bytes
  have input := input_ptr c
  have output := output_ptr c
  change (readLimbs (childFinish c).mem
    (Crypto.BlsFpCanonical.X86_64.ADX.outputRegion (called c.cpu)).base).bytes =
      Crypto.BlsFpCanonical.referenceBytes (readLimbs (called c.cpu).mem
        (Crypto.BlsFpCanonical.X86_64.ADX.inputRegion (called c.cpu)).base).bytes at bytes
  rw [input, output] at bytes
  change (readLimbs (childFinish c).mem (locals c.cpu)).bytes =
      Crypto.BlsFpCanonical.referenceBytes (readLimbs (called c.cpu).mem (inputRegion c.cpu).base).bytes at bytes
  have valid : ofLE (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes < Crypto.BlsFpNeg.modulus := by
    rw [ofLE_words]
    exact c.inputCanonical
  rw [c.input_words] at bytes
  rw [bytes_reversed, bytes, reverse_normalized _ valid]

end Crypto.BlsFpToBytes.X86_64.ADX
