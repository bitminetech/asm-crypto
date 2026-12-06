import Proofs.Ed25519PublicKey.X86CallerEncodeStart
import Proofs.Ed25519PublicKey.X86CallerEncodePowerRun

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline

structure CallerEncoderBody (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  start : CallerEncoderStart windows root auth s
  power : EncoderPowerRun windows root auth (encodeSaved s)
  affineX : EncoderAffineRun windows root auth .affineX (encodePowered (imageBase windows root .pointEncode) s)
  affineY : EncoderAffineRun windows root auth .affineY (encodeX (imageBase windows root .pointEncode) s)
  freezeX : EncoderFreezeRun windows root auth .freezeX (encodeY (imageBase windows root .pointEncode) s)
  freezeY : EncoderFreezeRun windows root auth .freezeY (encodeFrozenX (imageBase windows root .pointEncode) s)
  path : LinkedPath windows root auth s (encodeFrozenY (imageBase windows root .pointEncode) s)
  stack : (encodeFrozenY (imageBase windows root .pointEncode) s).regs.get .rsp = (encodeSaved s).regs.get .rsp
  output : (encodeFrozenY (imageBase windows root .pointEncode) s).regs.get .rbx = s.regs.get .rdi


set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem callerEncoderBody_fromMemory {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s)
    (table : EncoderExponentMemory auth (imageBase windows root .pointEncode + 2368#64) s) :
    CallerEncoderBody windows root auth s := by
  let base := imageBase windows root .pointEncode
  let saved := encodeSaved s
  let p := encodePowered base s
  let x := encodeX base s
  let y := encodeY base s
  let cx := encodeFrozenX base s
  let cy := encodeFrozenY base s
  have start := callerEncoderStart_fromMemory memory
  have power := callerEncoder_powerRun start.image start.bounds start.point start.pc start.live (table.follow start.path)
  have pPath : LinkedPath windows root auth saved p := power.native.path
  have pSP : p.regs.get .rsp = saved.regs.get .rsp := power.native.stack
  have pPoint : p.regs.get .rbp = p.regs.get .rsp + 224#64 := by
    rw [show p.regs.get .rbp = saved.regs.get .rsi from power.native.point, pSP]
    exact start.point
  have affineX := callerEncoder_affineRun (call := .affineX) (Or.inl rfl) (start.image.follow pPath)
    (start.bounds.follow pSP) power.native.pc pPoint power.native.live
  have xPath : LinkedPath windows root auth saved x := pPath.trans affineX.native.path
  have xSP : x.regs.get .rsp = saved.regs.get .rsp := affineX.native.stack.trans pSP
  have xPoint : x.regs.get .rbp = x.regs.get .rsp + 224#64 := by
    rw [show x.regs.get .rbp = p.regs.get .rbp from affineX.native.point, show x.regs.get .rsp = p.regs.get .rsp from affineX.native.stack]
    exact pPoint
  have affineY := callerEncoder_affineRun (call := .affineY) (Or.inr rfl) (start.image.follow xPath)
    (start.bounds.follow xSP) affineX.native.pc xPoint affineX.native.live
  have yPath : LinkedPath windows root auth saved y := xPath.trans affineY.native.path
  have ySP : y.regs.get .rsp = saved.regs.get .rsp := affineY.native.stack.trans xSP
  have freezeX := callerEncoder_freezeRun (call := .freezeX) (Or.inl rfl) (start.image.follow yPath)
    (start.bounds.follow ySP) affineY.native.pc affineY.native.live
  have cxPath : LinkedPath windows root auth saved cx := yPath.trans freezeX.native.path
  have cxSP : cx.regs.get .rsp = saved.regs.get .rsp := freezeX.native.stack.trans ySP
  have freezeY := callerEncoder_freezeRun (call := .freezeY) (Or.inr rfl) (start.image.follow cxPath)
    (start.bounds.follow cxSP) freezeX.native.pc freezeX.native.live
  have result : LinkedPath windows root auth s cy := start.path.trans (cxPath.trans freezeY.native.path)
  have out : cy.regs.get .rbx = s.regs.get .rdi :=
    freezeY.native.out.trans (freezeX.native.out.trans (affineY.native.out.trans
      (affineX.native.out.trans (power.native.out.trans start.dest))))
  exact ⟨start, power, affineX, affineY, freezeX, freezeY, result, freezeY.native.stack.trans cxSP, out⟩

end Crypto.Ed25519.PublicKey.X86_64
