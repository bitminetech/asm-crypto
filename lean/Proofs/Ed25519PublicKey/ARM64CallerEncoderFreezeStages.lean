import Proofs.Ed25519PublicKey.ARM64CallerEncoderFreeze

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)

attribute [local irreducible] encY encCanonX encCanonY

set_option maxRecDepth 3072 in
theorem encoderFreezeX_fromCaller {root base dst : Word} {s : Arm64.State}
    (call : EncoderTailState root base dst (encY base s) 88) :
    EncoderFreezeStage root base dst (encY base s) 96 32#12 :=
  encoderFreezeStage call (by decide) (by decide) encode_decodes.2.2.2.2.2.2.2.1 encode_decodes.2.2.2.2.2.2.2.2.1
    (by decide) (encFreezeX_geometry base s)

set_option maxRecDepth 3072 in
theorem encoderFreezeY_fromCaller {root base dst : Word} {s : Arm64.State}
    (call : EncoderTailState root base dst (encCanonX base s) 100) :
    EncoderFreezeStage root base dst (encCanonX base s) 108 64#12 :=
  encoderFreezeStage call (by decide) (by decide) encode_decodes.2.2.2.2.2.2.2.2.2.1 encode_decodes.2.2.2.2.2.2.2.2.2.2.1
    (by decide) (encFreezeY_geometry base s)

end Crypto.Ed25519.PublicKey.ARM64
