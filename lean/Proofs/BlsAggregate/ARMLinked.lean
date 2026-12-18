import Proofs.BlsAggregate.ARMFragments
import Proofs.BlsG2Uncompress.ARMLinked
import Proofs.BlsG2Add.ARMLinked
import Proofs.BlsG2Compress.ARMLinked
import Proofs.Poly1305.ARM64Linked

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.BlsAggregate.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.BlsAggregate.Image

abbrev Address := BitVec 64

def parseBase (base : Address) := base + BitVec.ofInt 64 arm64UncompressDelta
def addBase (base : Address) := base + BitVec.ofInt 64 arm64AddDelta
def compressBase (base : Address) := base + BitVec.ofInt 64 arm64CompressDelta

inductive Part where
  | main
  | parse (i : BlsG2Uncompress.ARM64.Image)
  | add (i : BlsG2Add.ARM64.Image)
  | compress (i : BlsG2Compress.ARM64.Image)

def imageAt (base : Address) : Part → Arm64.Program
  | .main => wrapper base
  | .parse i => BlsG2Uncompress.ARM64.imageAt (parseBase base) i
  | .add i => i.program (addBase base)
  | .compress i => BlsG2Compress.ARM64.imageAt (compressBase base) i

theorem embed_parse {base : Address} {s t : State} {events}
    (run : LinkedExecution (BlsG2Uncompress.ARM64.imageAt (parseBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.parse image) obs
      form live declared fetched ih

theorem embed_add {base : Address} {s t : State} {events}
    (run : LinkedExecution (fun i : BlsG2Add.ARM64.Image => i.program (addBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.add image) obs
      form live declared fetched ih

theorem embed_compress {base : Address} {s t : State} {events}
    (run : LinkedExecution (BlsG2Compress.ARM64.imageAt (compressBase base)) s events t) :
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

#print axioms embed_parse
#print axioms embed_add
#print axioms embed_compress
#print axioms segment
#print axioms jump

end Crypto.BlsAggregate.ARM64
