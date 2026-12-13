import Proofs.BlsPsi2.ARMCode
import Proofs.BlsG2Affine.ARMEqual
import Proofs.BlsFp2MulFpStandard.ARMEqual
import Proofs.BlsFp2NegStandard.ARMEqual

namespace Crypto.BlsPsi2.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (LinkedOperation Replay routineImage)
open Crypto.ChaCha20.ARM64 (execute)

def childBase (base : Address) (delta : Int) : Address := base + BitVec.ofInt 64 delta

def affineAt (base : Address) : Address := childBase base arm64AffineDelta
def multiplyAt (base : Address) : Address := childBase base arm64MulDelta
def negateAt (base : Address) : Address := childBase base arm64NegDelta

inductive Image where
  | wrapper
  | affine (routine : Crypto.BlsG2Affine.ARM64.Image)
  | multiply (routine : Crypto.BlsFp2MulFpStandard.ARM64.Segment)
  | negate

def imageAt (base : Address) : Image → Program
  | .wrapper => routineImage arm64Instructions base
  | .affine tag => Crypto.BlsG2Affine.ARM64.imageAt (affineAt base) tag
  | .multiply tag => Crypto.BlsFp2MulFpStandard.ARM64.program (multiplyAt base) tag
  | .negate => Crypto.BlsFp2NegStandard.ARM64.program (negateAt base)

def codeArea (base : Address) : Image → Region
  | .wrapper => ⟨base, 388⟩
  | .affine tag => Crypto.BlsG2Affine.ARM64.codeArea (affineAt base) tag
  | .multiply tag => match tag with
    | .wrapper => Crypto.BlsFp2MulFpStandard.ARM64.wrapperRegion (multiplyAt base)
    | .scalar => Crypto.BlsFp2MulFpStandard.ARM64.scalarRegion (multiplyAt base)
  | .negate => Crypto.BlsFp2NegStandard.ARM64.imageRegion (negateAt base)

theorem embed_affine {base : Address} {s t : State} {events}
    (run : LinkedExecution (Crypto.BlsG2Affine.ARM64.imageAt (affineAt base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.affine image) obs
      form live declared fetched ih

theorem embed_multiply {base : Address} {s t : State} {events}
    (run : Crypto.BlsFp2MulFpStandard.ARM64.Path (multiplyAt base) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op (.multiply image) obs
      form live declared fetched ih

theorem embed_negation {base : Address} {s t : State} {events}
    (run : LinkedExecution (Crypto.BlsFp2NegStandard.ARM64.linkedImage (negateAt base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched _ ih =>
    exact @LinkedExecution.step Image (imageAt base) before after op .negate obs
      form live declared fetched ih

def quietEnvironment (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance := fun _ s => s
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu := fun _ _ => rfl
  cells := fun _ _ _ _ _ => rfl
  accesses := fun _ _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem quiet_serial {Tag : Type} {image : Tag → Program} {scope : BorrowScope}
    {tick : Nat} {s t : State} {events}
    (run : Crypto.ARM64.Linked.LinkedSchedule image (quietEnvironment scope) tick s events t)
    (live : t.status = .Running) : LinkedExecution image s events t := by
  induction run with
  | nil => exact .nil _ live
  | step allowed running site fetched _ _ _ ih =>
    exact .step allowed running site fetched (ih live)

private theorem fetched_unique {a b : Program} {s : State} {op other : Instr}
    (first : a.fetchMem s.mem s.pc = some op)
    (second : b.fetchMem s.mem s.pc = some other) : op = other := by
  unfold Program.fetchMem at first second
  split at first
  · contradiction
  split at second
  · contradiction
  exact Option.some.inj (first.symm.trans second)

private theorem linked_same_length {Tag : Type} {image : Tag → Program} {s a b : State} {firstEvents secondEvents}
    (first : LinkedExecution image s firstEvents a) (second : LinkedExecution image s secondEvents b)
    (length : firstEvents.length = secondEvents.length) : a = b := by
  induction first generalizing b secondEvents with
  | nil =>
    cases second with
    | nil => rfl
    | step => simp at length
  | step _ _ _ fromA _ ih =>
    cases second with
    | nil => simp at length
    | step _ _ _ fromB tail =>
      cases fetched_unique fromA fromB
      exact ih tail (Nat.succ.inj length)

theorem linked_unique {Tag : Type} {image : Tag → Program} {s a b : State} {events}
    (first : LinkedExecution image s events a) (second : LinkedExecution image s events b) : a = b :=
  linked_same_length first second rfl

theorem linked_call {base : Address} {s : State} {offset : Nat} {d : Address}
    (pc : s.pc = base + BitVec.ofNat 64 offset) (fits : offset < 2^64)
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) offset = some (.bl d)) :
    LinkedExecution (imageAt base) s [instructionObservation (.bl d) s] (execute (.bl d) s) := by
  have declared : (imageAt base .wrapper).fetch s.pc = some (.bl d) := by
    have atSite : (s.pc - base).toNat = offset := by
      rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl d) s).status = .Running := by
    rw [Crypto.Poly1305.ARM64.call_state]
    exact live
  exact .step (routine := .wrapper) (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

end Crypto.BlsPsi2.ARM64
