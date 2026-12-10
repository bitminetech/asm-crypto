import Proofs.BlsG1Uncompress.X86ADXParserComposed
import Proofs.BlsFpFromBytes.X86ADXStandardEqual

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardADXX86_64
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

/-- The concrete successful ADX parser endpoint writes the upstream field
    decoder result and returns its successful status. -/
theorem adx_parser_success_result {base : Val} (c : Invocation base) (valid : c.valid) :
    (∀ decoded, Crypto.BlsFpFromBytes.reference c.bytes = some decoded →
      (readLimbs (finished c.cpu).mem (outputRegion c.cpu).base).bytes = decoded) ∧
    (finished c.cpu).regs.get .rax = 0#64 := by
  have ready := call_ready c valid
  have word (i : Fin 6) :
      (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        nthWord (answer c.cpu) i.val := by
    rw [ready.return_facts.memory, byteView_read64, ready.mul_result.memory, ready.destination]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  have f := word 4
  have g := word 5
  have data : readLimbs (finished c.cpu).mem (outputRegion c.cpu).base = answer c.cpu := by
    generalize answer c.cpu = result at a b d e f g ⊢
    cases result
    simp [readLimbs, nthWord] at a b d e f g ⊢
    exact ⟨a, b, d, e, f, g⟩
  refine ⟨?_, ready.return_facts.status⟩
  intro decoded accepted
  have expected := Crypto.BlsFpFromBytes.reference_valid c.bytes valid
  exact (congrArg Words.bytes data).trans (ready.mul_value.trans (Option.some.inj (expected.symm.trans accepted)))

end Crypto.BlsG1Uncompress.X86_64
