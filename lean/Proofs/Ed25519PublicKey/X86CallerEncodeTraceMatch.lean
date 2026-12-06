import Proofs.Ed25519PublicKey.X86CallerRootEncoder
import Proofs.Ed25519PublicKey.X86CallerPowerTraceMatch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerStack)

structure EncoderEntryPublicArgs (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  dest : s.regs.get .rdi = t.regs.get .rdi
  point : s.regs.get .rsi = t.regs.get .rsi

private theorem branchTraceMatch {windows root a b call s t}
    (xs : EncoderLeafResult windows root a call s) (xt : EncoderLeafResult windows root b call t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    EncodeCallPublicMatch call s t := by
  have ready (u : Cpu) (auth : Authority) (p : EncoderLeafResult windows root auth call u) :
      (encodeCallReady call u).regs.get .rsp = u.regs.get .rsp := by
    have same := p.branch.native.stack.symm.trans p.branch.stack
    exact (BitVec.sub_left_inj (8#64)).mp same
  exact ⟨pc, (ready s a xs).trans (sp.trans (ready t b xt).symm)⟩

private theorem affineTraceAddresses {windows root a b call s t}
    (which : call = .affineX ∨ call = .affineY)
    (xs : EncoderLeafResult windows root a call s) (xt : EncoderLeafResult windows root b call t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (point : s.regs.get .rbp = t.regs.get .rbp) :
    FieldPublicAddresses (encodeCallEntry call s) (encodeCallEntry call t) := by
  refine ⟨xs.branch.stack.trans ((congrArg (· - 8#64) sp).trans xt.branch.stack.symm), ?_, ?_, ?_⟩
  · rw [xs.arguments.left, xt.arguments.left]
    rcases which with rfl | rfl
    · exact point
    · exact congrArg (· + 32#64) point
  · rw [xs.arguments.right, xt.arguments.right]
    rcases which with rfl | rfl <;> exact sp
  · rw [xs.arguments.dest, xt.arguments.dest]
    rcases which with rfl | rfl
    · exact congrArg (· + 32#64) sp
    · exact congrArg (· + 64#64) sp

private theorem freezeTraceAddresses {windows root a b call s t}
    (which : call = .freezeX ∨ call = .freezeY)
    (xs : EncoderLeafResult windows root a call s) (xt : EncoderLeafResult windows root b call t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Crypto.Ed25519.Freeze.X86_64.SameAddress (encodeCallEntry call s) (encodeCallEntry call t) := by
  refine ⟨xs.branch.target.trans xt.branch.target.symm, ?_, ?_,
    xs.branch.stack.trans ((congrArg (· - 8#64) sp).trans xt.branch.stack.symm)⟩
  · intro _
    change (encodeCallEntry call s).regs.get .rsi = (encodeCallEntry call t).regs.get .rsi
    rw [xs.arguments.left, xt.arguments.left]
    rcases which with rfl | rfl
    · exact congrArg (· + 32#64) sp
    · exact congrArg (· + 64#64) sp
  · change (encodeCallEntry call s).regs.get .rdi = (encodeCallEntry call t).regs.get .rdi
    rw [xs.arguments.dest, xt.arguments.dest]
    rcases which with rfl | rfl
    · exact congrArg (· + 32#64) sp
    · exact congrArg (· + 64#64) sp

private theorem pairedStacks {windows root a b call s t}
    (xs : EncoderLeafResult windows root a call s) (xt : EncoderLeafResult windows root b call t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    (encodeAfter call (imageBase windows root .pointEncode) s).regs.get .rsp =
      (encodeAfter call (imageBase windows root .pointEncode) t).regs.get .rsp :=
  xs.stack.trans (sp.trans xt.stack.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem callerEncoder_traceMatch {windows root a b s t}
    (left : CallerEncoderResult windows root a s) (right : CallerEncoderResult windows root b t)
    (pc : s.rip = t.rip) (args : EncoderEntryPublicArgs s t) :
    EncoderPublicMatch (imageBase windows root .pointEncode) s t := by
  let base := imageBase windows root .pointEncode
  have ss : (encodeSaved s).regs.get .rsp = (encodeSaved t).regs.get .rsp := left.body.start.stack.trans
    ((congrArg (fun sp => sp - 48#64 - 104#64) args.stack).trans right.body.start.stack.symm)
  have si : (encodeSaved s).regs.get .rsi = (encodeSaved t).regs.get .rsi :=
    left.body.start.source.trans (args.point.trans right.body.start.source.symm)
  have p := left.body.power.native
  have q := right.body.power.native
  have powArgs : PowerCallPublicArgs (encPowerEntry s) (encPowerEntry t) :=
    ⟨p.branch.stack.trans ((congrArg (· - 8#64) ss).trans q.branch.stack.symm),
      p.arguments.left.trans ((congrArg (· + 64#64) si).trans q.arguments.left.symm),
      p.arguments.dest.trans ((congrArg (· + 0#64) ss).trans q.arguments.dest.symm),
      p.arguments.right.trans ((congrArg (· + 2370#64) (left.body.start.pc.trans right.body.start.pc.symm)).trans q.arguments.right.symm)⟩
  have power := callerPower_traceMatch left.body.power.callee right.body.power.callee powArgs
  rw [← encoderPowerLinkedOffset] at power
  have spPower : (encodePowered base s).regs.get .rsp = (encodePowered base t).regs.get .rsp := pairedStacks p q ss
  have ptPower : (encodePowered base s).regs.get .rbp = (encodePowered base t).regs.get .rbp :=
    p.point.trans (si.trans q.point.symm)
  have x := left.body.affineX.native
  have x' := right.body.affineX.native
  have spX : (encodeX base s).regs.get .rsp = (encodeX base t).regs.get .rsp := pairedStacks x x' spPower
  have ptX : (encodeX base s).regs.get .rbp = (encodeX base t).regs.get .rbp :=
    x.point.trans (ptPower.trans x'.point.symm)
  have y := left.body.affineY.native
  have y' := right.body.affineY.native
  have spY : (encodeY base s).regs.get .rsp = (encodeY base t).regs.get .rsp := pairedStacks y y' spX
  have fx := left.body.freezeX.native
  have fx' := right.body.freezeX.native
  have spFX : (encodeFrozenX base s).regs.get .rsp = (encodeFrozenX base t).regs.get .rsp := pairedStacks fx fx' spY
  have fy := left.body.freezeY.native
  have fy' := right.body.freezeY.native
  have spFY : (encodeFrozenY base s).regs.get .rsp = (encodeFrozenY base t).regs.get .rsp := pairedStacks fy fy' spFX
  have last := encoderFinish_cursor (encodeFrozenY base s) fy.live
  have last' := encoderFinish_cursor (encodeFrozenY base t) fy'.live
  have tail : EncodeFinishPublicMatch base s t :=
    ⟨fy.pc.trans fy'.pc.symm, spFY, left.body.output.trans (args.dest.trans right.body.output.symm),
      last.2.1.trans ((congrArg (· + 47#64) (fy.pc.trans fy'.pc.symm)).trans last'.2.1.symm),
      last.1.trans (spFY.trans last'.1.symm)⟩
  exact ⟨pc, args.stack, branchTraceMatch p q (left.body.start.pc.trans right.body.start.pc.symm) ss, power,
    branchTraceMatch x x' (p.pc.trans q.pc.symm) spPower, affineTraceAddresses (Or.inl rfl) x x' spPower ptPower,
    branchTraceMatch y y' (x.pc.trans x'.pc.symm) spX, affineTraceAddresses (Or.inr rfl) y y' spX ptX,
    branchTraceMatch fx fx' (y.pc.trans y'.pc.symm) spY, freezeTraceAddresses (Or.inl rfl) fx fx' spY,
    branchTraceMatch fy fy' (fx.pc.trans fx'.pc.symm) spFX, freezeTraceAddresses (Or.inr rfl) fy fy' spFX, tail⟩

end Crypto.Ed25519.PublicKey.X86_64
