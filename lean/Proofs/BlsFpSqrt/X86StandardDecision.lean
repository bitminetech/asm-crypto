import Proofs.BlsFpSqrt.X86StandardSquared
import Proofs.BlsFpSqrt.X86Decision
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpSqrt.X86_64 (equalLimbs Decided chosen decide_words)

def accepted (s : Cpu) : Bool := (Crypto.BlsFpSqrt.reference (inputValue s)).isSome

theorem byte_read_words (m : Mem) (p : Val) :
    Crypto.BlsFpNeg.ARM64.readWords (byteView m) p = readLimbs m p := by
  simp [Crypto.BlsFpNeg.ARM64.readWords, readLimbs, byteView_read64]

theorem decision_value {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (value : Squared c s) :
    equalLimbs s = accepted c.cpu := by
  unfold equalLimbs accepted
  simp only [byte_read_words, value.stack, value.savedInput, ← square_address]
  have inputSame : readLimbs s.mem (inputArea c.cpu).base = readLimbs c.cpu.mem (inputArea c.cpu).base := by
    apply limbs_kept _ _ _ c.input.extent (by change 48 ≤ 48; decide)
    intro p h
    exact value.unchanged p (fun put => c.stackInput p ⟨put, h⟩)
  rw [value.value, inputSame, ← inputValue, reference_of_candidate _ c.inputReduced]
  change (squareValue c.cpu == inputValue c.cpu) =
    (if squareValue c.cpu = inputValue c.cpu then some (candidateValue c.cpu) else none).isSome
  by_cases correct : squareValue c.cpu = inputValue c.cpu <;> simp [correct]

theorem decision_result {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (value : Squared c s) :
    Decided s (chosen s) := by
  apply decide_words s value.live
  rw [value.pc, BitVec.add_assoc]
  exact c.canonicalFailure
end Crypto.BlsFpSqrt.X86_64.Standard
