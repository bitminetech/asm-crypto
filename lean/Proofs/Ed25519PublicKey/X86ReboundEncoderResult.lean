import Proofs.Ed25519PublicKey.X86ReboundRootEncoder
import Proofs.Ed25519PublicKey.X86CallerEncodeTraceMatch

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (encode basePoint pruneScalar reference scalarMul)
open Crypto.Reference.SHA512Block (hashSeed)

theorem reboundEncoder_reference {windows base auth s root} {seed : Vector UInt8 32}
    (dispatch : ReboundEncodeDispatch windows base auth root s)
    (native : CallerEncoderResult windows base auth s)
    (point : (encodingPoint s).point = scalarMul basePoint 256 (pruneScalar (hashSeed seed))) :
    fieldAt (encodeReturned (imageBase windows base .pointEncode) s) (root.regs.get .rsi) = reference seed := by
  have result := native.result
  rw [dispatch.out, point] at result
  exact result

set_option maxRecDepth 8192 in
theorem reboundEncoderTrace_matched {windows base auth rootS rootT s t}
    (x : ReboundEncodeDispatch windows base auth rootS s)
    (y : ReboundEncodeDispatch windows base auth rootT t)
    (a : CallerEncoderResult windows base auth s) (b : CallerEncoderResult windows base auth t)
    (sp : rootS.regs.get .rsp = rootT.regs.get .rsp)
    (output : rootS.regs.get .rsi = rootT.regs.get .rsi) :
    ∃ events,
      Replay windows base auth s events (encodeReturned (imageBase windows base .pointEncode) s) ∧
      Replay windows base auth t events (encodeReturned (imageBase windows base .pointEncode) t) ∧
      events.length ≤ 255 * 8256 + 32768 := by
  have args : EncoderEntryPublicArgs s t :=
    ⟨x.stack.trans ((congrArg (· - 256#64) sp).trans y.stack.symm),
      x.out.trans (output.trans y.out.symm),
      x.source.trans ((congrArg (· - 184#64) sp).trans y.source.symm)⟩
  have same := callerEncoder_traceMatch a b (x.pc.trans y.pc.symm) args
  obtain ⟨events, first, second, count⟩ :=
    encoder_linkedTracePublic_count a.placement b.placement a.referencePlacement b.referencePlacement same
  exact ⟨events, .fromLinked first, .fromLinked second, count⟩

end Crypto.Ed25519.PublicKey.X86_64.Rebound
