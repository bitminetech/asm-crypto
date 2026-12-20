import Proofs.BlsFastAggregateVerifyCached.ARMLinked
import Proofs.BlsFastAggregateVerifyCached.ARMHeaderReplay
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.BlsFastAggregateVerifyCached.ARM64
open Crypto.BlsFastAggregateVerifyCached.Image

open Arm64 (State)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (InstructionObservation address_delta dataAccesses instructionObservation
  loaded_fetch_of_fetch runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm call_state checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)


set_option maxHeartbeats 4000000
inductive CallSite where
  | validate
  | add
  | core
  deriving DecidableEq

def CallSite.start : CallSite → Nat
  | .validate => 408
  | .add => 536
  | .core => 640

def CallSite.offset : CallSite → Nat
  | .validate => 416
  | .add => 548
  | .core => 660

def CallSite.delta : CallSite → Int
  | .validate => arm64ValidateDelta
  | .add => arm64AddDelta
  | .core => arm64CoreDelta

def CallSite.arguments : CallSite → List Arm64.Instr
  | .validate => [move .x0 .x27,addImm .x1 .sp 144]
  | .add => [addImm .x0 .sp 0,addImm .x1 .x28 56,addImm .x2 .sp 144]
  | .core => [addImm .x0 .sp 0,move .x1 .x22,move .x2 .x23,move .x3 .x24,move .x4 .x25]

theorem call_offsets : [CallSite.validate.offset,CallSite.add.offset,CallSite.core.offset] = arm64Calls := rfl

def CallSite.branch (site : CallSite) := Arm64.Instr.bl (BitVec.ofInt 64 (site.delta - site.offset))

theorem call_sites (site : CallSite) :
    Crypto.Poly1305.ARM64.checkStraightLine program site.start site.arguments = true ∧
      Crypto.Poly1305.ARM64.decodeAt program site.offset = some site.branch := by
  cases site <;> decide +kernel


def called (site : CallSite) (s : State) := execute site.branch s

theorem call_effect (site : CallSite) (s : State) (base : Address)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    called site s =
      (s.writeReg64 .lr (base + BitVec.ofNat 64 (site.offset+4))).setPC
        (base + BitVec.ofInt 64 site.delta) := by
  unfold called CallSite.branch
  rw [call_state,pc,BitVec.add_assoc,BitVec.add_assoc]
  cases site <;> rfl

theorem call_replay (site : CallSite) (s : State) (base : Address)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s [instructionObservation site.branch s] (called site s) := by
  have fits : site.offset < 2^64 := by cases site <;> decide
  have declared : (imageAt base .wrapper).fetch s.pc = some site.branch := by
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    exact (call_sites site).2
  have running : (called site s).status = .Running := by rw [call_effect site s base pc];exact live
  exact .step (routine := Image.wrapper) (.call _) live declared
    (loaded_fetch_of_fetch image declared) (.nil _ running)

#print axioms call_offsets
#print axioms call_sites
#print axioms call_effect
#print axioms call_replay

end Crypto.BlsFastAggregateVerifyCached.ARM64
