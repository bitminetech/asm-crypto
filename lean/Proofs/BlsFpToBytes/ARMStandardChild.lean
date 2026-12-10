import Proofs.BlsFpToBytes.ARMStandardNested
import Proofs.BlsFpCanonical.ARMStandardTrace
import Proofs.BlsFpToBytes.Reversal

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open EthLib.Base.ByteOrder (ofLE)

def childFinish {base : Word} (c : Invocation base) := Crypto.BlsFpCanonical.ARM64.StandardCall.finished c.child.cpu

theorem Invocation.child_path {base : Word} (c : Invocation base) :
    ∃ before body after, Crypto.BlsFpCanonical.ARM64.StandardCall.Path c.child before body after ∧
      Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c) ∧
      ∃ w : Words, (childFinish c).mem = writeWords
        (Crypto.BlsFpMul.ARM64.frameMemory (Crypto.BlsFpCanonical.ARM64.StandardCall.called c.child.cpu)) (scratchRegion c.cpu).base w := by
  have ready := Crypto.BlsFpCanonical.ARM64.StandardCall.call_ready c.child
  obtain ⟨w, memory, value, pc, leafSP, live⟩ := ready.multiply
  have frame := Crypto.BlsFpCanonical.ARM64.StandardCall.return_frame ready w memory leafSP
  obtain ⟨before, body, after, path⟩ := Crypto.BlsFpCanonical.ARM64.StandardCall.actual_path c.child ready pc live frame
  have atScratch : (Crypto.BlsFpCanonical.ARM64.StandardCall.outputRegion c.child.cpu).base = (scratchRegion c.cpu).base := by
    change (called c.cpu).readReg64 .x1 = locals c.cpu
    exact c.call_facts.destination
  exact ⟨before, body, after, path, Crypto.BlsFpCanonical.ARM64.StandardCall.serial_result ready w memory value live frame,
    w, frame.memory.trans (memory.trans (congrArg (fun p => writeWords _ p w) atScratch))⟩

theorem Invocation.child_return {base : Word} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c)) :
    (childFinish c).pc = base + 48#64 ∧ (childFinish c).sp = locals c.cpu ∧
    (childFinish c).status = .Running ∧ (childFinish c).readReg64 .x19 = (outputRegion c.cpu).base := by
  have saved := congrFun result.abi.nonvolatile (1 : Fin 13)
  change (childFinish c).readReg64 .x19 = (called c.cpu).readReg64 .x19 at saved
  exact ⟨result.returns.trans c.call_facts.link, result.abi.stack.trans c.call_facts.stack,
    result.running, saved.trans c.call_facts.retained⟩

theorem Invocation.reference_after_encoding {base : Word} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c)) :
    (reverseWords (readWords (childFinish c).mem (locals c.cpu))).bytes.toList =
      reference (readWords c.cpu.mem (inputRegion c.cpu).base).bytes := by
  have bytes := result.bytes
  change (readWords (childFinish c).mem ((called c.cpu).readReg64 .x1)).bytes =
    Crypto.BlsFpCanonical.referenceBytes (readWords (called c.cpu).mem ((called c.cpu).readReg64 .x0)).bytes at bytes
  rw [c.call_facts.destination, c.call_facts.input,
    c.call_facts.readBlock _ c.inputValid c.stackInput (by change 48 ≤ 48; decide)] at bytes
  have valid : ofLE (readWords c.cpu.mem (inputRegion c.cpu).base).bytes < Crypto.BlsFpNeg.modulus := by
    rw [ofLE_words]
    exact c.inputCanonical
  rw [bytes_reversed, bytes, reverse_normalized _ valid]

end Crypto.BlsFpToBytes.ARM64.StandardCall
