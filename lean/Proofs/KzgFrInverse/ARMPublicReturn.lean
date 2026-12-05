import Proofs.KzgFrInverse.ARMPublicStraight
import Proofs.KzgFrInverse.ARMSerial

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (restoreCode decodedEvents)

theorem restore_public {image : Program} {entryS entryT s t : State} {a b : List InstructionObservation}
    (left : Replay image s (restoreCode 96#64) a (runDecoded (restoreCode 96#64) s))
    (right : Replay image t (restoreCode 96#64) b (runDecoded (restoreCode 96#64) t))
    (rs : Restoration entryS s) (rt : Restoration entryT t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (link : entryS.readReg64 .lr = entryT.readReg64 .lr) : a = b := by
  have savedS : s.mem.read64 (s.sp + 8#64) = entryS.readReg64 .lr := rs.preserved 1
  have savedT : t.mem.read64 (t.sp + 8#64) = entryT.readReg64 .lr := rt.preserved 1
  rw [left.decoded_events, right.decoded_events,
    Crypto.HMACSHA256.ARM64.restore_code_events _ _ rs.aligned rs.readable,
    Crypto.HMACSHA256.ARM64.restore_code_events _ _ rt.aligned rt.readable,
    savedS, savedT, stack, pc, link]

end Crypto.Kzg.FrInverse.ARM64
