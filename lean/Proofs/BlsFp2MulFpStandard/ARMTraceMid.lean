import Proofs.BlsFp2MulFpStandard.ARMTraceFrames

namespace Crypto.BlsFp2MulFpStandard.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public replay_public_after_transfer call_observation_public)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor)

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem invoke_sp (hi : Bool) (base : Word) (s : State) : (invoke hi base s).sp = s.sp := rfl

theorem mid_public (base : Word) {a b : Call base} (l : Routes a) (r : Routes b)
    (same : PublicRegisters [19#5, 20#5, 21#5] (entered a.cpu) (entered b.cpu)) :
    PublicRegisters [19#5, 20#5, 21#5] (finishChild (startLow base a.cpu)) (finishChild (startLow base b.cpu)) := by
  obtain ⟨_, left⟩ := child_effect l.lowReady
  obtain ⟨_, right⟩ := child_effect r.lowReady
  refine ⟨left.pc.trans ((invoke_link (entered a.cpu) base false).trans ((invoke_link (entered b.cpu) base false).symm.trans right.pc.symm)),
    left.stack.trans ((invoke_sp false base (entered a.cpu)).trans
      (same.stack.trans ((invoke_sp false base (entered b.cpu)).symm.trans right.stack.symm))), ?_⟩
  intro reg member
  have saved : Crypto.AES128CTR.ARM64.nativeSaved reg.toNat = true := by
    simp at member
    rcases member with h | h | h <;> subst reg <;> decide
  have notLink : reg ≠ 30#5 := by intro eq; rw [eq] at member; simp at member
  exact (left.saved.regs reg saved).trans ((invoke_reg _ _ _ _ notLink).trans
    ((same.values reg member).trans ((invoke_reg _ _ _ _ notLink).symm.trans (right.saved.regs reg saved).symm)))

end Crypto.BlsFp2MulFpStandard.ARM64
