import Proofs.Ed25519PublicKey.ARM64EncodeReplay
import Proofs.Ed25519PublicKey.ARM64SnapshotSequence

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Poly1305.ARM64 (enter_caller)

theorem encoderPowerEntry_stack (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (encPowerEntry s).sp = s.sp - 192#64 := by
  have afterSave (t : Arm64.State) : (encodeCallEntry 52 976#64 encodePowerArgs t).sp = t.sp := rfl
  have link : (encPowerEntry s).sp = (encSaved s).sp := afterSave _
  rw [link, encSaved, encodeSave, enter_caller s 96#12 frame.aligned frame.frameAligned frame.write]
  change s.sp - 96#64 - 96#64 = _
  rw [BitVec.sub_sub]
  rfl

end Crypto.Ed25519.PublicKey.ARM64
