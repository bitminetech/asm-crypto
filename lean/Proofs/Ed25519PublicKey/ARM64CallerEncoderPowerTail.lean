import Proofs.Ed25519PublicKey.ARM64CallerPowerFinish
import Proofs.Ed25519PublicKey.ARM64CallerEncoderTail

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.Reference.SHA512Block (Word)

theorem callerEncoderAfterPower {windows : Bool} {base : Word} {s : Arm64.State}
    (entry : CallerEncodeEntry windows base s) (power : CallerEncodePowerEntry windows base s)
    (finish : CallerPowerFinish windows base s) (call : PublicKeyEntryCall windows base s)
    (encCode : (encodeProgram (base + 3792#64)).CodeLoaded s.mem)
    (mulCode : (fieldProgram .mul (base + 3792#64 + 1296#64)).CodeLoaded s.mem)
    (freezeCode : (freezeProgram (base + 3792#64 + 1168#64)).CodeLoaded s.mem)
    (outputRights : ∀ i : Fin 4, s.mem.canWrite
      ((publicKeyEncodeEntry windows s).readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    EncoderTailState s.sp (base + 3792#64) ((publicKeyEncodeEntry windows s).readReg64 .x0)
      (encPowered (base + 3792#64) (publicKeyEncodeEntry windows s)) 56 := by
  let enc := publicKeyEncodeEntry windows s
  have args := encPowerEntry_arguments enc power.encoderFrame
  obtain ⟨events, ran⟩ := finish.path
  have path : LinkedPath s (encPowered (base + 3792#64) enc) := ⟨events, ran⟩
  have rootRights : PointStackGrants s.sp s := by
    intro off fits
    have rights := publicKey_stackGrants windows s call.available call.read call.stable call.write off 8 fits
    cases windows <;> exact rights
  exact ⟨finish.abi.stack.trans power.entryStack, (finish.abi.registers 2).trans args.2.2.2.1,
    (finish.abi.registers 3).trans (args.2.2.2.2.1.trans entry.pointPtr), finish.abi.returns.trans power.returnPC,
    finish.abi.status.trans power.live, rootRights.transport path, fun i => ran.keepsWritable _ _ (outputRights i),
    ran.keepsCode encCode, ran.keepsCode mulCode, ran.keepsCode freezeCode, call.available, beq_iff_eq.mp call.aligned⟩

end Crypto.Ed25519.PublicKey.ARM64
