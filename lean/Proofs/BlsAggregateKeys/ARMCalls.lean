import Proofs.BlsAggregateKeys.ARMFragments

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

namespace Crypto.BlsAggregateKeys.ARM64
open Crypto.BlsAggregateKeys.Image
open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)

inductive Child where | validate | add deriving DecidableEq

def Child.site : Child → Nat
  | .validate => 148
  | .add => 168

def Child.delta : Child → Int
  | .validate => arm64ValidateDelta
  | .add => arm64AddDelta

def Child.receiver (c : Child) (base : Address) := base + BitVec.ofInt 64 c.delta
def Child.link (c : Child) (base : Address) := base + BitVec.ofNat 64 (c.site + 4)

def Child.entered (c : Child) (s : State) := execute (callAt c.site c.delta) s
def Child.events (c : Child) (s : State) := [instructionObservation (callAt c.site c.delta) s]

theorem Child.effect (c : Child) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 c.site) :
    let t := c.entered s
    t.pc = c.receiver base ∧ t.readReg64 .lr = c.link base ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.mem = s.mem ∧ t.status = s.status := by
  cases c <;> simp (config := {decide := true}) [entered, receiver, link, callAt,
    site, delta, arm64ValidateDelta, arm64AddDelta,
    Crypto.Poly1305.ARM64.call_state, State.readReg64, State.writeReg64, State.setPC,
    RegFile.read, RegFile.write, pc, BitVec.add_assoc]

theorem Child.replay (c : Child) {base : Address} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.site) (code : (wrapper base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (c.events s) (c.entered s) := by
  have dec : Crypto.Poly1305.ARM64.decodeAt wrapper c.site = some (callAt c.site c.delta) := by
    cases c <;> decide +kernel
  exact jump dec (.call _) pc (by cases c <;> decide) code live live

end Crypto.BlsAggregateKeys.ARM64
