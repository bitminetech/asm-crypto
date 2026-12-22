import Proofs.Secp256k1Sign.ARMCopyLoop
import Proofs.Secp256k1Sign.ARMRejected

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open SignImage.ARM64 (instructions)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)

set_option maxRecDepth 40000
set_option maxHeartbeats 12500000

theorem copy_checked (os) :
    checkStraightLine (routineImage (instructions os)) 0x4d0 copyCode = true := by
  cases os <;> decide +kernel

theorem copy_replay (os) {base : BitVec 64} {s : State} {b : Bool} (h : CopyReady s b)
    (code : (program os base ()).CodeLoaded s.mem) (pc : s.pc = base + 0x4d0#64)
    (live : s.status = .Running) (n : Nat) (hn : n ≤ 8) :
    LinkedExecution (program os base) s (copyEvents s n) (copyState s n) := by
  induction n with
  | zero => exact .nil _ live
  | succ n ih =>
    have bound : n < 8 := by omega
    have path := ih (by omega)
    have prev := copy_prefix s b h n (by omega)
    have atPC : (copyState s n).pc = base + 0x4d0#64 := by
      rw [prev.pc, if_pos bound, BitVec.add_zero, pc]
    have next : (runDecoded copyCode (copyState s n)).status = .Running :=
      (copy_prefix s b h (n+1) hn).live.trans live
    obtain ⟨_,side⟩ := fragment_replay (copy_checked os) atPC (path.keeps_code code) next
    have step := replay_linked (imageAt := program os base) (routine := ()) side
      (checkStraightLine_permitted (copy_checked os))
    rw [side.decoded_events] at step
    exact path.append step

end Crypto.Secp256k1.Sign.ARM64
