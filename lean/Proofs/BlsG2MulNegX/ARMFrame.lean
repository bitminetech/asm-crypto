import Proofs.BlsG2MulNegX.ARMGrants
import Proofs.HMACSHA256.ARM64Return
import Proofs.BlsG1Double.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (return_code restoreState restored_register frameMem writeWords_word
  read64_eq_of_cells savedRegister decodedEvents)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read InstructionObservation)
open Crypto.AES128CTR.ARM64 (decoded_register_frame RegisterFrame)

variable {base : Word} {c : Invocation base} {s : State}

structure ExitReady (c : Invocation base) (s : State) : Prop where
  stable : Stable c s
  pc : s.pc = base+60#64
  stack : s.sp = c.cpu.sp-96#64
  live : s.status = .Running
  frameMemEq : ∀ p, (frame c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p

theorem ExitReady.saved (a : ExitReady c s) (i : Fin 12) :
    s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
  rw [a.stack]
  have same : s.mem.read64 ((frame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem c.cpu 96#64).read64 ((frame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply a.frameMemEq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.frame_valid _ (by change 8 * i.val + j.val < 96; omega)
  exact same.trans (writeWords_word _ _ _ 12 _ i.isLt (by decide))

theorem ExitReady.readable (a : ExitReady c s) (i : Fin 12) :
    s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [a.stack]
  exact a.stable.readable _ _ (caller_region_read _ _ c.frame_valid
    (fun p hit => c.readDest .stack p (c.frame_inside p hit)) _ _ (by change 8 * i.val + 8 ≤ 96; omega))

theorem ExitReady.effect (a : ExitReady c s) : finalState s = restoreState s 96#64 :=
  return_code _ _ (by change ((s.sp &&& 15#64) == 0#64) = true; rw [a.stack,c.frame_aligned]; rfl) a.readable

structure Restored (c : Invocation base) (s t : State) : Prop where
  path : LinkedExecution base s (decodedEvents finish s) t
  caller : ReturnFacts c.cpu t
  memory : t.mem = s.mem
  status : t.readReg64 .x0 = s.readReg64 .x0

theorem ExitReady.restore (a : ExitReady c s) : Restored c s (finalState s) := by
  have live : (finalState s).status = .Running := by rw [a.effect]; exact a.live
  refine ⟨fragment checked.2.2.2.2 a.pc (a.stable.code .wrapper) live,⟨?_,?_,live,?_⟩,?_,?_⟩
  · rw [a.effect]; exact a.saved 1
  · rw [a.effect]; change s.sp+96#64 = c.cpu.sp; rw [a.stack,BitVec.sub_add_cancel]
  · intro i; rw [a.effect,restored_register]; exact a.saved i
  · rw [a.effect]; rfl
  · rw [a.effect]; rfl

#print axioms ExitReady.restore
end Crypto.BlsG2MulNegX.ARM64
