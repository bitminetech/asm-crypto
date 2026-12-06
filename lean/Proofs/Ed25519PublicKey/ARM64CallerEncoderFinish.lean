import Proofs.Ed25519PublicKey.ARM64CallerEncoderFreezeStages
import Proofs.Ed25519PublicKey.ARM64EncoderRestoreGrants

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

structure CallerEncoderAdmission (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  place : PointEncodePlacement (base + 3792#64) (publicKeyEncodeEntry windows s)
  tail : EncoderTailState s.sp (base + 3792#64) ((publicKeyEncodeEntry windows s).readReg64 .x0)
    (encCanonY (base + 3792#64) (publicKeyEncodeEntry windows s)) 112
  restore : EncoderRestoreAccess (encodeStored (base + 3792#64) (publicKeyEncodeEntry windows s))
  path : LinkedPath s (publicKeyEncoded windows base s)

set_option maxRecDepth 8192 in
theorem publicKey_encoderAdmissionFromPower {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (entry : CallerEncodeEntry windows base s)
    (power : CallerEncodePowerEntry windows base s) (finish : CallerPowerFinish windows base s)
    (encoderCode : (encodeProgram (base + 3792#64)).CodeLoaded s.mem)
    (mulCode : (fieldProgram .mul (base + 3792#64 + 1296#64)).CodeLoaded s.mem)
    (freezeCode : (freezeProgram (base + 3792#64 + 1168#64)).CodeLoaded s.mem)
    (outputRights : ∀ i : Fin 4, s.mem.canWrite
      ((publicKeyEncodeEntry windows s).readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    CallerEncoderAdmission windows base s := by
  have powered := callerEncoderAfterPower entry power finish call encoderCode mulCode freezeCode outputRights
  have x := encoderX_fromCaller powered
  have y := encoderY_fromCaller x.next
  have fx := encoderFreezeX_fromCaller y.next
  have fy := encoderFreezeY_fromCaller fx.next
  have tail := encoderFinalStage_fromCaller fy.next
  obtain ⟨_, ran⟩ := entry.path
  have place : PointEncodePlacement (base + 3792#64) (publicKeyEncodeEntry windows s) :=
    ⟨entry.entryPC, ran.keepsCode encoderCode, power.encoderLive, power.link, finish.placement,
    x.link, x.access, x.text, y.link, y.access, y.text, fx.link, fx.text, fx.access, fy.link, fy.text, fy.access,
    tail.access, fy.next.entry, fy.next.code, fy.next.live, tail.live⟩
  exact ⟨place, fy.next, tail.restore, finish.path.trans (x.path.trans (y.path.trans (fx.path.trans (fy.path.trans tail.path))))⟩

end Crypto.Ed25519.PublicKey.ARM64
