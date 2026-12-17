import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMReplay

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

inductive CallSite where
  | validate
  | indices
  | proof
  | parse
  | hash
  | encode
  deriving DecidableEq

namespace CallSite

def offset : CallSite → Nat
  | .validate => arm64ValidateCall
  | .indices => arm64IndicesCall
  | .proof => arm64ProofCall
  | .parse => arm64ParseCall
  | .hash => arm64HashCall
  | .encode => arm64EncodeCall

def delta : CallSite → Int
  | .validate => arm64ValidateDelta
  | .indices => arm64IndicesDelta
  | .proof => arm64ValidateDelta
  | .parse => arm64ParseDelta
  | .hash => arm64HashDelta
  | .encode => arm64EncodeDelta

def target (c : CallSite) (base : BitVec 64) := base + BitVec.ofInt 64 c.delta
def link (c : CallSite) (base : BitVec 64) := base + BitVec.ofNat 64 (c.offset + 4)

theorem checked (c : CallSite) :
    Crypto.Poly1305.ARM64.decodeAt wrapper c.offset = some (callAt c.offset c.delta) := by
  cases c <;> decide +kernel

def child (c : CallSite) (base : Word) (s : State) :=
  (s.writeReg64 .lr (c.link base)).setPC (c.target base)

theorem dispatch (c : CallSite) (base : Word) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 c.offset)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation (callAt c.offset c.delta) s] (c.child base s) := by
  have effect : execute (callAt c.offset c.delta) s = c.child base s := by
    rw [callAt,Crypto.Poly1305.ARM64.call_state,pc,child,target,link,BitVec.add_assoc,← BitVec.ofNat_add]
    have shift : base + BitVec.ofNat 64 c.offset + BitVec.ofInt 64 (c.delta - c.offset) =
        base + BitVec.ofInt 64 c.delta := by bv_omega
    rw [shift]
  rw [← effect]
  exact jump c.checked (.call _) pc (by cases c <;> decide +kernel) loaded live live

#print axioms dispatch
end CallSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
