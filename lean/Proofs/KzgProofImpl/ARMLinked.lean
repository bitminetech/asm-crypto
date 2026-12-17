import Proofs.KzgProofImpl.ARMFragments
import Proofs.KzgDomain.Qualified.ARMCode
import Proofs.KzgEvaluate.ARMLinked
import Proofs.KzgQuotientInDomain.ARMLinked
import Proofs.KzgG1Lincomb.ARMRoutes
import Proofs.KzgFrSub.ARMTrace
import Proofs.KzgBatchInverse.ARMLinked

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.ProofImpl.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Kzg.ProofImpl.Image

abbrev Address := BitVec 64


def domainBase (base : Address) := base + BitVec.ofInt 64 arm64DomainDelta
def batchBase (base : Address) := base + BitVec.ofInt 64 arm64BatchDelta
def evalBase (base : Address) := base + BitVec.ofInt 64 arm64EvaluateDelta
def hitBase (base : Address) := base + BitVec.ofInt 64 arm64QuotientDelta
def linearBase (base : Address) := base + BitVec.ofInt 64 arm64LincombDelta
def subBase (base : Address) := base + BitVec.ofInt 64 arm64SubDelta
def mulBase (base : Address) := base + BitVec.ofInt 64 arm64MulDelta

inductive Part where
  | main
  | domain (i : Domain.Qualified.ARM64.Code)
  | batch (i : BatchInverse.ARM64.Part)
  | eval (i : Evaluate.ARM64.Part)
  | hit (i : QuotientInDomain.ARM64.Part)
  | linear (i : G1Lincomb.ARM64.Part)
  | sub

def imageAt (base : Address) : Part → Arm64.Program
  | .main => wrapper base
  | .domain i => Domain.Qualified.ARM64.imageAt (domainBase base) i
  | .batch i => BatchInverse.ARM64.imageAt (batchBase base) i
  | .eval i => Evaluate.ARM64.imageAt (evalBase base) i
  | .hit i => QuotientInDomain.ARM64.imageAt (hitBase base) i
  | .linear i => G1Lincomb.ARM64.programs (linearBase base) i
  | .sub => FrSub.ARM64.program (subBase base)

/-- Multiplication is shared with the batch inverse's exponentiation tree. -/
theorem mul_base (base : Address) :
    BatchInverse.ARM64.mulBase (batchBase base) = mulBase base := by
  simp only [BatchInverse.ARM64.mulBase,batchBase,mulBase,BitVec.add_assoc]
  rfl

theorem embed_batch {base : Address} {s t : State} {events}
    (run : LinkedExecution (BatchInverse.ARM64.imageAt (batchBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s h => exact .nil s h
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.batch image) obs
      form live declared fetched ih

theorem embed_eval {base : Address} {s t : State} {events}
    (run : LinkedExecution (Evaluate.ARM64.imageAt (evalBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s h => exact .nil s h
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.eval image) obs
      form live declared fetched ih

theorem embed_hit {base : Address} {s t : State} {events}
    (run : LinkedExecution (QuotientInDomain.ARM64.imageAt (hitBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s h => exact .nil s h
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.hit image) obs
      form live declared fetched ih

theorem embed_linear {base : Address} {s t : State} {events}
    (run : LinkedExecution (G1Lincomb.ARM64.programs (linearBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s h => exact .nil s h
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.linear image) obs
      form live declared fetched ih

theorem embed_domain {base : Address} {s t : State} {events}
    (run : LinkedExecution (Domain.Qualified.ARM64.imageAt (domainBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s h => exact .nil s h
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Part (imageAt base) before after op (.domain image) obs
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

end Crypto.Kzg.ProofImpl.ARM64
