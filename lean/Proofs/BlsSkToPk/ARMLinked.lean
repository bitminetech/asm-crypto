import Proofs.BlsSkToPk.ARMCompress
import Proofs.BlsSkToPk.ARMSecret
import Proofs.BlsG1Mul.ARMStandardAmbient

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.BlsSkToPk.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.BlsSkToPk.Image

abbrev Address := BitVec 64

def secretBase (base : Address) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.arm64SecretDelta
def mulBase (base : Address) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.arm64MultiplyDelta
def compressBase (base : Address) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.arm64CompressDelta

inductive Part where
  | main
  | secret
  | multiply (i : BlsG1Mul.ARM64.Standard.Image)
  | compress (i : BlsG1Compress.ARM64.Image)

def wrapper := routineImage arm64Instructions

def imageAt (base : Address) : Part → Arm64.Program
  | .main => wrapper base
  | .secret => BlsSecretKey.ARM64.image (secretBase base)
  | .multiply i => i.program (mulBase base)
  | .compress i => BlsG1Compress.ARM64.imageAt (compressBase base) i

theorem embed_secret {base : Address} {s t : State} {events} {ok : Bool}
    (run : Crypto.Poly1305.ARM64.Replay (BlsSecretKey.ARM64.image (secretBase base))
      s (BlsSecretKey.ARM64.path ok) events t) : LinkedExecution (imageAt base) s events t := by
  apply replay_linked (routine := .secret) run
  cases ok <;> decide +kernel

theorem embed_multiply {base : Address} {s t : State} {events}
    (run : LinkedExecution (fun i : BlsG1Mul.ARM64.Standard.Image => i.program (mulBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.multiply image) obs
      form live declared fetched ih

theorem embed_compress {base : Address} {s t : State} {events}
    (run : LinkedExecution (BlsG1Compress.ARM64.imageAt (compressBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.compress image) obs
      form live declared fetched ih

theorem segment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (decoded : checkStraightLine wrapper off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .main).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, native⟩ := fragment_replay decoded pc loaded live
  exact native.decoded_events ▸ replay_linked (imageAt := imageAt base) (routine := .main) native
    (checkStraightLine_permitted decoded)

theorem jump {base : Address} {s : State} {off : Nat} {op : Instr}
    (decoded : Crypto.Poly1305.ARM64.decodeAt wrapper off = some op)
    (allowed : Crypto.ARM64.Linked.Operation op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2^64)
    (loaded : (imageAt base .main).CodeLoaded s.mem)
    (live : s.status = .Running)
    (nextLive : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .main).fetch s.pc = some op := by
    change (((imageAt base .main).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact decoded
  exact .step (routine := .main) allowed live declared (loaded_fetch_of_fetch loaded declared)
    (.nil _ nextLive)

end Crypto.BlsSkToPk.ARM64
