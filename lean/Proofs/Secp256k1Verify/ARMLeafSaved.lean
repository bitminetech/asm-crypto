import Proofs.Secp256k1Verify.ARMLeafReplay
import Proofs.Secp256k1Sign.ARMKeepRights

namespace Crypto.Secp256k1.Verify.ARM64
open Sign (order same_limbs)
open Arm64 (State)
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.ARM64.Linked (replay_linked)
open PointAdd.ARM64 (fieldRun fieldCode)

set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

theorem leaf_window {base j sp} {s : State}
    (path : Replay (leafImage base j) s (fieldCode (fieldKind j)) (leafEvents j s) (fieldRun (fieldKind j) s))
    (w : NativeWindow s.mem sp 928) : NativeWindow (fieldRun (fieldKind j) s).mem sp 928 := by
  have permit : (fieldCode (fieldKind j)).all localInstruction = true := by
    rcases field_kind j with add|mul
    · rw [add]; decide +kernel
    · rw [mul]; decide +kernel
  have linked := replay_linked (imageAt := fun _ : Unit => leafImage base j) (routine := ()) path permit
  exact w.keep (Sign.ARM64.linked_grants linked)

end Crypto.Secp256k1.Verify.ARM64
