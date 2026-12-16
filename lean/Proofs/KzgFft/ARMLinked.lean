import Proofs.KzgFft.ARMFragments
import Proofs.KzgFft.ARMReverse
import Proofs.KzgFft.Operands
import Proofs.KzgFrAdd.ARMTrace
import Proofs.KzgFrSub.ARMTrace
import Proofs.KzgBatchInverse.ARMLinked

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.Fft.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Kzg.Fft.Image

abbrev Address := BitVec 64


def reversalBase (base : Address) := base + BitVec.ofInt 64 arm64ReversalDelta
def addBase (base : Address) := base + BitVec.ofInt 64 arm64AddDelta
def subBase (base : Address) := base + BitVec.ofInt 64 arm64SubDelta
def mulBase (base : Address) := base + BitVec.ofInt 64 arm64MulDelta

inductive Part where
  | main
  | reversal
  | mul
  | add
  | sub

def imageAt (base : Address) : Part → Arm64.Program
  | .main => wrapper base
  | .reversal => Crypto.KzgBitReversal.ARM64.image (reversalBase base)
  | .mul => FrMul.ARM64.program (mulBase base)
  | .add => FrAdd.ARM64.program (addBase base)
  | .sub => FrSub.ARM64.program (subBase base)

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

end Crypto.Kzg.Fft.ARM64
