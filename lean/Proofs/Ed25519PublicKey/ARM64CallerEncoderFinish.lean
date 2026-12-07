import Proofs.Ed25519PublicKey.ARM64EncoderFinalStage
import Proofs.Ed25519PublicKey.ARM64CallerEncoderPowerTail
import Proofs.Ed25519PublicKey.ARM64EncoderRestoreGrants

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller)
open Crypto.Reference.SHA512Block (Word)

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
