import Proofs.Ed25519PublicKey.ARM64ReboundPowerFinish
import Proofs.Ed25519PublicKey.ARM64EncoderFinalStage

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)

structure RootEncoderFinish (base : Word) (s multiplied : Arm64.State) : Prop where
  place : PointEncodePlacement (base + 3792#64) (rootEncodeEntry multiplied)
  tail : EncoderTailState s.sp (base + 3792#64) ((rootEncodeEntry multiplied).readReg64 .x0)
    (encCanonY (base + 3792#64) (rootEncodeEntry multiplied)) 112
  restore : EncoderRestoreAccess (encodeStored (base + 3792#64) (rootEncodeEntry multiplied))
  path : LinkedPath s (encodeReturned (base + 3792#64) (rootEncodeEntry multiplied))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem reboundEncoderFinish {base : Word} {s multiplied : Arm64.State}
    (entry : RootEncodeStart base s multiplied) (power : RootPowerEntry base s multiplied)
    (finish : RootPowerFinish base s multiplied)
    (rights : PointStackGrants s.sp s) (available : 1504 ≤ s.sp.toNat) (aligned : s.sp &&& 15#64 = 0#64)
    (encoderCode : (encodeProgram (base + 3792#64)).CodeLoaded s.mem)
    (mulCode : (fieldProgram .mul (base + 3792#64 + 1296#64)).CodeLoaded s.mem)
    (freezeCode : (freezeProgram (base + 3792#64 + 1168#64)).CodeLoaded s.mem)
    (outputRights : ∀ i : Fin 4, s.mem.canWrite
      ((rootEncodeEntry multiplied).readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    RootEncoderFinish base s multiplied := by
  let enc := rootEncodeEntry multiplied
  let eb := base + 3792#64
  have args := encPowerEntry_arguments enc power.encoderFrame
  obtain ⟨events, ran⟩ := finish.path
  have path : LinkedPath s (encPowered eb enc) := ⟨events, ran⟩
  have powered : EncoderTailState s.sp eb (enc.readReg64 .x0) (encPowered eb enc) 56 :=
    ⟨finish.abi.stack.trans power.entryStack, (finish.abi.registers 2).trans args.2.2.2.1,
      (finish.abi.registers 3).trans (args.2.2.2.2.1.trans entry.source),
      finish.abi.returns.trans power.returnPC, finish.abi.status.trans power.live,
      rights.transport path, fun i => ran.keepsWritable _ _ (outputRights i),
      ran.keepsCode encoderCode, ran.keepsCode mulCode, ran.keepsCode freezeCode, available, aligned⟩
  have x := encoderX_fromCaller powered
  have y := encoderY_fromCaller x.next
  have fx := encoderFreezeX_fromCaller y.next
  have fy := encoderFreezeY_fromCaller fx.next
  have tail := encoderFinalStage_fromCaller fy.next
  obtain ⟨_, opened⟩ := entry.path
  have place : PointEncodePlacement eb enc :=
    ⟨entry.pc, opened.keepsCode encoderCode, power.encoderLive, power.link, finish.placement,
      x.link, x.access, x.text, y.link, y.access, y.text, fx.link, fx.text, fx.access,
      fy.link, fy.text, fy.access, tail.access, fy.next.entry, fy.next.code, fy.next.live, tail.live⟩
  exact ⟨place, fy.next, tail.restore, path.trans (x.path.trans (y.path.trans (fx.path.trans (fy.path.trans tail.path))))⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
