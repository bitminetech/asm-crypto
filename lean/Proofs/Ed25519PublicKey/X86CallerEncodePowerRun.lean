import Proofs.Ed25519PublicKey.X86CallerEncodePowerMemory
import Proofs.Ed25519PublicKey.X86CallerEncodeLeaves
import Proofs.Ed25519PublicKey.X86CallerEncodeFrames
import Proofs.Ed25519PublicKey.X86CallerPowerScope

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta)

structure EncoderPowerRun (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  native : EncoderLeafResult windows root auth .power s
  callee : CallerPowerMemory windows root auth (encodeCallEntry .power s)
  math : PowerReturnMath (imageBase windows root .pointEncode + 1296#64) (encodeCallEntry .power s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem callerEncoder_powerRun {windows root auth s}
    (images : EncoderNativeImages windows root auth s)
    (w : EncoderLocalWindows auth s) (point : s.regs.get .rsi = s.regs.get .rsp + 224#64)
    (pc : s.rip = imageBase windows root .pointEncode + 14#64) (live : s.ms = none)
    (table : EncoderExponentMemory auth (imageBase windows root .pointEncode + 2368#64) s) :
    EncoderPowerRun windows root auth s := by
  let base := imageBase windows root .pointEncode
  let called := encodeCallEntry .power s
  let after := encodeAfter .power base s
  have offset : base + 1296#64 = imageBase windows root .fieldPower := encoderPowerLinkedOffset windows root
  have leafAddr : imageBase windows root .fieldPower + 368#64 = imageBase windows root .fieldMul := by
    rw [← offset, BitVec.add_assoc]
    exact encoderAffineOffset (call := .affineX) (Or.inl rfl) windows root
  have target : canonical (base + 1296#64) = true := by
    rw [offset]
    simpa only [BitVec.add_zero] using (images.powerCode.code 0 (by decide +kernel)).1
  have branch := callerEncoderBranch_fromMemory (call := .power) images.head images.code pc live (encoderLinkWrite w) target
  have pre := encodeBranch_linked branch
  have next := images.follow pre
  have args := encodeBranch_values branch live
  have body := callerEncoder_powerMemory w point pc live branch next.power next.powerCode
    (leafAddr.symm ▸ next.mul) (leafAddr.symm ▸ next.mulCode) images.code table
  have power := callerPower_fromMemory body
  have result : after = powerReturned (imageBase windows root .fieldPower) called := by
    change powerReturned (base + 1296#64) called = _
    rw [offset]
  have linked : LinkedPath windows root auth called after := result.symm ▸ power.path
  have serial := result.trans (powerReturned_afterStatus (imageBase windows root .fieldPower) called)
  have restoredPC : after.rip = called.mem.readSize .q (called.regs.get .rsp) :=
    (congrArg Cpu.rip serial).trans power.restore.pc
  have rsp : after.regs.get .rsp = called.regs.get .rsp + 8#64 :=
    (congrArg (fun t : Cpu => t.regs.get .rsp) serial).trans power.restore.rsp
  have retRbx : after.regs.get .rbx = called.regs.get .rbx :=
    (congrArg (fun t : Cpu => t.regs.get .rbx) serial).trans (power.restore.registers 0)
  have retRbp : after.regs.get .rbp = called.regs.get .rbp :=
    (congrArg (fun t : Cpu => t.regs.get .rbp) serial).trans (power.restore.registers 1)
  have retLive : after.ms = none := (congrArg Cpu.ms serial).trans power.restore.live
  have stack : after.regs.get .rsp = s.regs.get .rsp := by
    rw [rsp, show called.regs.get .rsp = _ from branch.stack, BitVec.sub_add_cancel]
  have callee : EncodeCalleePlacement .power base auth called := by
    change PowerPlacement (base + 1296#64) auth called
    rw [offset]
    exact power.place
  have math : PowerReturnMath (base + 1296#64) called := by
    rw [offset]
    exact power.math
  exact ⟨⟨branch, args, ⟨branch.args, branch.direct, callee⟩, pre.trans linked, pre,
    restoredPC.trans branch.link, stack, retRbx.trans args.out, retRbp.trans args.point, retLive⟩, body, math⟩

theorem encoderPower_keepsByte {windows root auth s} (power : EncoderPowerRun windows root auth s)
    (live : s.ms = none) (j : Nat) (lower : 240 ≤ j) (upper : j < 560) :
    (encodeAfter .power (imageBase windows root .pointEncode) s).mem.read (encodeLocalFloor s + BitVec.ofNat 64 j) =
      s.mem.read (encodeLocalFloor s + BitVec.ofNat 64 j) := by
  let called := encodeCallEntry .power s
  let p := encodeLocalFloor s + BitVec.ofNat 64 j
  have floor : powerOwnFloor called = encodeLocalFloor s := by
    rw [powerOwnFloor, show called.regs.get .rsp = _ from power.native.branch.stack, BitVec.sub_sub]
    rfl
  have distance : (p - powerOwnFloor called).toNat = j := by
    change (encodeLocalFloor s + BitVec.ofNat 64 j - powerOwnFloor called).toNat = j
    rw [floor, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have keep := callerPower_keepsOutside power.callee p (by rw [distance]; omega) (Or.inr (by rwa [distance]))
  have memory : (encodeAfter .power (imageBase windows root .pointEncode) s).mem.read p = called.mem.read p := by
    change (powerReturned (imageBase windows root .pointEncode + 1296#64) called).mem.read p = _
    rw [encoderPowerLinkedOffset]
    exact keep
  exact memory.trans (encoderBranch_keepsByte power.native.branch live j (by omega) upper)

end Crypto.Ed25519.PublicKey.X86_64
