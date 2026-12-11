import Proofs.KzgFrToBytes.ARMNested
import Proofs.KzgFrCanonical.ARMTrace
import Proofs.KzgFrToBytes.ARMEncoding
import Proofs.KzgFrToBytes.Bytes

namespace Crypto.Kzg.FrToBytes.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_canRead writeWords_canWrite writeWords_outside
  read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
open EthLib.Base.ByteOrder (toLE)

def childFinish {base : Word} (c : Invocation base) := Crypto.Kzg.FrCanonical.ARM64.finished c.child.cpu

theorem Invocation.child_path {base : Word} (c : Invocation base) :
    ∃ before body after, Crypto.Kzg.FrCanonical.ARM64.Path c.child before body after ∧
      Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c) ∧
      ∃ w : Words, (childFinish c).mem = writeLimbs
        (Crypto.Kzg.FrCanonical.ARM64.called c.child.cpu).mem (scratchRegion c.cpu).base w := by
  have ready := Crypto.Kzg.FrCanonical.ARM64.call_ready c.child
  obtain ⟨w, memory, value, pc, live, ok⟩ := ready.multiply
  have frame := Crypto.Kzg.FrCanonical.ARM64.return_frame ready w memory
  obtain ⟨before, body, after, path⟩ := Crypto.Kzg.FrCanonical.ARM64.actual_path c.child ready pc live frame
  have atScratch : (Crypto.Kzg.FrCanonical.ARM64.outputRegion c.child.cpu).base = (scratchRegion c.cpu).base := by
    change (called c.cpu).readReg64 .x1 = locals c.cpu
    exact c.call_facts.destination
  exact ⟨before, body, after, path, Crypto.Kzg.FrCanonical.ARM64.serial_result ready w memory value live ok frame,
    w, frame.memory.trans (memory.trans (congrArg (fun p => writeLimbs _ p w) atScratch))⟩

theorem Invocation.child_return {base : Word} {c : Invocation base}
    (result : Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c)) :
    (childFinish c).pc = base + 44#64 ∧ (childFinish c).sp = locals c.cpu ∧
    (childFinish c).status = .Running ∧ (childFinish c).readReg64 .x19 = (outputRegion c.cpu).base := by
  have saved := congrFun result.abi.nonvolatile (1 : Fin 13)
  change (childFinish c).readReg64 .x19 = (called c.cpu).readReg64 .x19 at saved
  exact ⟨result.returns.trans c.call_facts.link, result.abi.stack.trans c.call_facts.stack,
    result.running, saved.trans c.call_facts.retained⟩

theorem Invocation.reference_after_encoding {base : Word} {c : Invocation base}
    (result : Crypto.Kzg.FrCanonical.ARM64.Result c.child (childFinish c)) :
    toLE 32 (reverseWords (readLimbs (childFinish c).mem (locals c.cpu))).value =
      referenceBytes (toLE 32 (readLimbs c.cpu.mem (inputRegion c.cpu).base).value) := by
  have bytes := result.bytes
  change toLE 32 (readLimbs (childFinish c).mem ((called c.cpu).readReg64 .x1)).value =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (readLimbs (called c.cpu).mem ((called c.cpu).readReg64 .x0)).value)
    at bytes
  rw [c.call_facts.destination, c.call_facts.input,
    c.call_facts.readBlock _ c.inputValid c.stackInput (by change 32 ≤ 32; decide)] at bytes
  rw [encode_reversed, bytes, canonical_bytes]

end Crypto.Kzg.FrToBytes.ARM64
