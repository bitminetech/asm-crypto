import Proofs.Ed25519PublicKey.ARM64CallerEncoderFreezeStages
import Proofs.Ed25519PublicKey.ARM64EncoderRestoreAccess
import Proofs.Ed25519PublicKey.ARM64MulResultGeometry

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller)
open Crypto.Reference.SHA512Block (Word)

private theorem encFinishedAccess {root base dst : Word} {s : Arm64.State}
    (call : EncoderTailState root base dst s 112) : EncodeFinishAccess s := by
  have readX : s.mem.canRead (pointStackAddress root 1056) 8 = true := (call.rights 1056 (by decide)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Arm64.State.spAligned
    rw [call.stack]
    exact beq_iff_eq.mpr (subAligned root 480 (by have := call.available; omega) (by decide) call.aligned)
  · rw [call.stack, show root - 480#64 + 32#64 = pointStackAddress root 1056 from encoderAddress root 32]
    exact readX
  · intro i
    rw [call.stack, show root - 480#64 + 64#64 = pointStackAddress root 1088 from encoderAddress root 64]
    rw [show 8 * i.val = i.val * 8 by omega]
    exact pointField_readFromStack call.rights 1088 (by decide) i
  · intro i
    rw [call.destination, show 8 * i.val = i.val * 8 by omega]
    exact call.outputRights i

private theorem encoderFrameStatus (s : Arm64.State) (aligned : ((s.sp + 96#64) &&& 15#64 == 0#64) = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded encodeRestore s).status = s.status := by
  unfold encodeRestore
  rw [leave_caller s 96#12 aligned read]
  rfl

structure EncoderFinalStage (base : Word) (s : Arm64.State) : Prop where
  access : EncodeFinishAccess (encCanonY base s)
  live : (encodeReturned base s).status = .Running
  restore : EncoderRestoreAccess (encodeStored base s)
  path : LinkedPath (encCanonY base s) (encodeReturned base s)

set_option maxRecDepth 8192 in
theorem encoderFinalStage_fromCaller {root base dst : Word} {s : Arm64.State}
    (call : EncoderTailState root base dst (encCanonY base s) 112) : EncoderFinalStage base s := by
  let t := encCanonY base s
  have grant := encFinishedAccess call
  have effect := encodeFinish_effect t grant
  have done := effect.status.trans call.live
  have store := EncodePath.fragment encode_decodes.2.2.2.2.2.2.2.2.2.2.2.1 call.entry call.code done
  have valid := call.rights.transport store.linked
  have stored : (encodeStored base s).sp = root - 480#64 := effect.stack.trans call.stack
  have frame : (encodeStored base s).sp + 96#64 = root - 384#64 := by
    rw [stored, show 480#64 = 384#64 + 96#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have aligned : (((encodeStored base s).sp + 96#64) &&& 15#64 == 0#64) = true := by
    rw [frame]
    exact beq_iff_eq.mpr (subAligned root 384 (by have := call.available; omega) (by decide) call.aligned)
  have words (i : Fin 12) : (encodeStored base s).mem.canRead
      ((encodeStored base s).sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame, inStack root 384 1120 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (valid (1120 + 8 * i.val) (by have := i.isLt; omega)).1
  have live : (encodeReturned base s).status = .Running :=
    (encoderFrameStatus (encodeStored base s) aligned words).trans done
  have pc : (encodeStored base s).pc = base + 136#64 := by
    rw [show (encodeStored base s).pc = _ from effect.pc, call.entry, BitVec.add_assoc]
    rfl
  have restore := EncodePath.fragment encode_decodes.2.2.2.2.2.2.2.2.2.2.2.2 pc (store.keepCode call.code) live
  exact ⟨grant, live, ⟨aligned, words⟩, store.linked.trans restore.linked⟩

end Crypto.Ed25519.PublicKey.ARM64
