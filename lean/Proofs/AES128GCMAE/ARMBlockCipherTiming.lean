import Proofs.AES128GCMAE.ARMCipherCall
import Proofs.AES128GCMAE.ARMExpandTiming

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters encrypt4_public_trace)

theorem block_cipher_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} {xs ys : List InstructionObservation} (left : BlockCipherTrace a s xs) (right : BlockCipherTrace b t ys) :
    xs = ys := by
  have stack := workspace_public same
  have args : PublicRegisters [0#5, 1#5, 30#5] (blockCaller s) (blockCaller t) := by
    refine ⟨left.pc.trans right.pc.symm, left.stack.trans (stack.trans right.stack.symm), ?_⟩
    intro r held
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl
    · exact left.schedule.trans (stack.trans right.schedule.symm)
    · exact left.data.trans ((congrArg (· + 704#64) stack).trans right.data.symm)
    · exact left.returns.trans right.returns.symm
  have agree := encrypt4_public_trace args left.pc left.frame right.frame left.access right.access
    left.live right.live left.image right.image
  rw [left.visit, right.visit, stack, agree]

end Crypto.AES128GCMAE.ARM64
