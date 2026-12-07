import Proofs.Ed25519PublicKey.ARM64ReboundRootSave
import Proofs.Ed25519PublicKey.ARM64ReboundEncoderReturn

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted leave_caller)
open Crypto.HMACSHA256.ARM64 (restoreState decodedEvents)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem reboundRootReturn {base : Word} {s encoded : Arm64.State}
    (entry : RootOpenMemory base s)
    (code : (publicKeyProgram base).CodeLoaded encoded.mem)
    (pc : encoded.pc = base + 76#64)
    (live : encoded.status = .Running)
    (frame : PublicKeySavedFrame s (markPublicKeyResult encoded)) :
    let out := runDecoded publicKeyRestore (markPublicKeyResult encoded)
    LinkedReplay encoded (decodedEvents publicKeyStatusCode encoded ++
      decodedEvents publicKeyRestore (markPublicKeyResult encoded)) out ∧
      PublicKeyABI s out ∧ out.mem = encoded.mem := by
  let ready := markPublicKeyResult encoded
  have statusDecoded : Crypto.Poly1305.ARM64.checkStraightLine publicKeyProgram 76 publicKeyStatusCode = true :=
    publicKey_decodes.2.2.2.2.2.2.2.1
  have leaveDecoded : Crypto.Poly1305.ARM64.checkStraightLine publicKeyProgram 80 publicKeyRestore = true :=
    publicKey_decodes.2.2.2.2.2.2.2.2
  have statusLive : ready.status = .Running := live
  obtain ⟨_, statusRaw⟩ := fragment_replay statusDecoded pc code statusLive
  have statusPath := LinkedReplay.from statusRaw (localLinked (checkStraightLine_permitted statusDecoded))
  have readyPC : ready.pc = base + 80#64 := by
    change encoded.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have abi := epilogueABI s encoded (live.trans entry.live.symm) frame
  have outLive := abi.1.live.trans entry.live
  obtain ⟨_, retRaw⟩ := fragment_replay leaveDecoded readyPC (statusPath.keepsCode code) outLive
  have retPath := LinkedReplay.from retRaw (localLinked (checkStraightLine_permitted leaveDecoded))
  exact ⟨(statusRaw.decoded_events ▸ statusPath).append (retRaw.decoded_events ▸ retPath), abi⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
