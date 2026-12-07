import Proofs.Ed25519PublicKey.X86CallerEncodeEpilogue
import Proofs.Ed25519PublicKey.X86CallerEncodeBodyValues

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline

structure CallerEncoderResult (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  body : CallerEncoderBody windows root auth s
  tail : CallerEncoderTail windows root auth s
  placement : EncodePlacement (imageBase windows root .pointEncode) auth s
  referencePlacement : EncodeReferencePlacement (imageBase windows root .pointEncode) s
  result : fieldAt (encodeReturned (imageBase windows root .pointEncode) s) (s.regs.get .rdi) =
    encode (encodingPoint s).point
  path : LinkedPath windows root auth s (encodeReturned (imageBase windows root .pointEncode) s)

set_option maxRecDepth 8192 in
private theorem encoderNativeResult {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s) (body : CallerEncoderBody windows root auth s)
    (tail : CallerEncoderTail windows root auth s) :
    CallerEncoderResult windows root auth s := by
  let code := imageBase windows root .pointEncode
  have math := callerEncoderBody_values memory body
  have placement : EncodePlacement code auth s :=
    ⟨body.start.save, body.power.native.place, body.affineX.native.place, body.affineY.native.place,
      body.freezeX.native.place, body.freezeY.native.place, tail.write, tail.ret⟩
  have input : EncodeReferencePlacement code s :=
    ⟨body.power.math, math.z, math.x, math.y, math.inverseX, math.inverseY, math.rawX, math.rawY,
      math.savedX, math.savedY, body.freezeX.transfer, body.freezeY.transfer, tail.copy,
      body.output, tail.storedLive, tail.returnTarget⟩
  exact ⟨body, tail, placement, input, encodeReturned_reference placement input, body.path.trans tail.path⟩

set_option maxRecDepth 8192 in
theorem callerEncoder_fromMemory {windows root auth s}
    (start : CallerEncoderStartMemory windows root auth s)
    (table : EncoderExponentMemory auth (imageBase windows root .pointEncode + 2368#64) s)
    (dest : FieldWriteBytes auth (s.regs.get .rdi) 32) (apart : EncoderOutputSeparation s)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    CallerEncoderResult windows root auth s := by
  have body := callerEncoderBody_fromMemory start table
  have tail := callerEncoder_tail start body dest apart link
  exact encoderNativeResult start body tail

end Crypto.Ed25519.PublicKey.X86_64
