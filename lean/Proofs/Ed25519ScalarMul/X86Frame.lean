import Proofs.Ed25519ScalarMul.X86Invocation
import Proofs.P256ModMul.X86Frame

namespace Crypto.Ed25519.ScalarMul.X86_64

variable [layout : ModulusLayout]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModMul.X86_64 (NativeResult computed_output writtenState restore native_result_from_written)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem native_result {base : Val} (c : Invocation base) :
    ∃ answer, NativeResult (reordered c.cpu) (execute code c.cpu) answer ∧
      (execute code c.cpu).regs.get .rax = 0 := by
  let norm := reordered c.cpu
  let written := writtenState norm
  let cleared := X86.step returnCode written
  obtain ⟨word, mem, stack, live, expected⟩ := computed_output norm c.inputs
  obtain ⟨newMem, newStack, newLive, status⟩ := successFrame written live
  have final := native_result_from_written norm cleared word c.stackExtent c.resultExtent
    c.stackResult c.returnCanonical (newMem.trans mem) (newStack.trans stack) newLive expected
  have run : execute code c.cpu = execute restore cleared := by
    unfold code
    rw [run_append, run_append, write_eq _ c.live]
    rfl
  rw [run]
  exact ⟨word, final.1, final.2.trans status⟩

end Crypto.Ed25519.ScalarMul.X86_64
