import Proofs.BlsG1Uncompress.X86Return
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory frame_saved_word)

/-- The epilogue restores all six saved registers when the saved stack words remain intact. -/
theorem return_restores_saved (ok : Bool) (initial state : Cpu) (live : state.ms = none)
    (stack : state.regs.get .rsp = initial.regs.get .rsp - 264#64)
    (target : canonical (state.mem.readSize .q (state.regs.get .rsp + 216#64 + 48#64)) = true)
    (saved : ∀ i : Fin 6, state.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
      initial.regs.get (Crypto.X86_64.savedReg i)) :
    ∀ i : Fin 6, (execute (ReturnLane ok) state).regs.get (Crypto.X86_64.savedReg i) =
      initial.regs.get (Crypto.X86_64.savedReg i) := by
  intro i
  rw [return_saved ok state live target i, stack]
  have address : initial.regs.get .rsp - 264#64 + 216#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
      savedBase initial + BitVec.ofNat 64 (savedOffset i) := by
    simp only [savedBase, savedOffset]
    bv_omega
  rw [address]
  exact saved i

theorem pushed_words_intact (initial state : Cpu) (memory : state.mem = pushedMemory initial 6) :
    ∀ i : Fin 6, state.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
      initial.regs.get (Crypto.X86_64.savedReg i) := by
  intro i
  rw [memory, ← frame_saved_memory .key initial]
  exact frame_saved_word .key initial i

end Crypto.BlsG1Uncompress.X86_64
