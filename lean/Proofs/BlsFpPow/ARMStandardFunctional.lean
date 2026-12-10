import Proofs.BlsFpPow.ARMStandardABI
import Reference.BlsFpPow

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (fullStack)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open EthLib.Base.ByteOrder (toLE ofLE ofLE_toLE)

def encoded (w : Words) : FieldElement := toLE 48 w.value
def inputBytes (s : State) : FieldElement := encoded (readWords s.mem (inputArea s).base)
def exponentBytes {base : Word} (c : Invocation base) : FieldElement := encoded c.exponentWords
def resultBytes (s out : State) : FieldElement := encoded (readWords out.mem (outputArea s).base)

theorem decode_encoded (w : Words) : ofLE (encoded w) = w.value := by
  rw [encoded, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

structure FunctionalResult {base : Word} (c : Invocation base) (out : State) : Prop where
  value : resultBytes c.cpu out = reference (inputBytes c.cpu) (exponentBytes c)
  returns : out.pc = c.cpu.readReg64 .lr
  active : out.status = .Running
  status : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, ¬(fullStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem functional (base : Word) (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ FunctionalResult c out := by
  obtain ⟨out, events, walk, value, pc, stack, live, status, saved, frame⟩ := serial base c
  have abi := serial_abi c walk stack saved
  refine ⟨out, events, walk, ⟨?_, pc, live, status, abi, frame⟩⟩
  unfold resultBytes encoded
  rw [value]
  unfold reference inputBytes exponentBytes exponentValue
  rw [decode_encoded, decode_encoded]
  rfl

#print axioms functional

end Crypto.BlsFpPow.ARM64.Standard
