import Proofs.BlsG1Add.ARMSelectorLoop
import Proofs.BlsG1Add.ARMStandardDoubleCall

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted Replay)
open Crypto.BlsG1Double.ARM64 (observation)

def selectorBase (base : Word) : Word := base + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.arm64SelectDelta

def loopTrace (s : State) : Nat → List InstructionObservation
  | 0 => []
  | k+1 => loopTrace s k ++ decodedEvents selectionIteration (selectLoop s k)

theorem linked_loop {base : Word} {s : State} (rights : SelectionRights s)
    (arrived : s.pc = selectorBase base + 384#64)
    (live : s.status = .Running) (loaded : ((Image.selector).program base).CodeLoaded s.mem)
    (counter : s.readReg64 .x12 = 9#64) (n : Nat) (fits : n ≤ 9) :
    FamilyPath base s (loopTrace s n) (selectLoop s n) := by
  induction n with
  | zero => exact .nil _ live
  | succ k ih =>
    let t := selectLoop s k
    have past := selection_loop s rights counter k (by omega)
    have step := iteration_effect t (loop_rights rights past (by omega))
    have previous := ih (by omega)
    have nextLive := step.live.trans (past.live.trans live)
    have atSite : t.pc = selectorBase base + BitVec.ofNat 64 384 := by
      rw [past.pc, if_neg (by omega : k ≠ 9), arrived]
    have code := previous.keeps_code loaded
    obtain ⟨seen, replay⟩ :=
      fragment_replay selector_code.2.2.1 atSite code nextLive
    have allowed := checkStraightLine_permitted selector_code.2.2.1
    have events := replay.decoded_events
    subst seen
    exact previous.append (to_family_path (replay_linked (routine := .selector) replay allowed))

structure LoopPublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  addresses : ∀ c : Candidate, c.address s = c.address t
  destination : destination s = destination t
  count : s.readReg64 .x12 = t.readReg64 .x12

theorem pair_events_public {s t : State} (same : LoopPublic s t) :
    pairEvents s = pairEvents t := by
  have a := same.addresses .first
  have b := same.addresses .second
  have c := same.addresses .generic
  have d := same.addresses .doubled
  have e := same.addresses .infinity
  dsimp only [Candidate.address] at a b c d e
  unfold pairEvents
  rw [same.pc, same.sp, a, b, c, d, e, same.destination]

theorem iteration_public {s t : State} (a : IterationRights s) (b : IterationRights t)
    (same : LoopPublic s t) :
    decodedEvents selectionIteration s = decodedEvents selectionIteration t := by
  rw [iteration_trace s (a.reads .first) (a.reads .second) (a.reads .generic) (a.reads .doubled)
    (a.reads .infinity) a.writes,
    iteration_trace t (b.reads .first) (b.reads .second) (b.reads .generic) (b.reads .doubled)
    (b.reads .infinity) b.writes, pair_events_public same, same.pc, same.sp, same.count]

theorem loop_public {s t : State} (start : LoopPublic s t)
    (a : SelectionRights s) (b : SelectionRights t)
    (sCount : s.readReg64 .x12 = 9#64) (tCount : t.readReg64 .x12 = 9#64)
    (n : Nat) (fits : n ≤ 9) : loopTrace s n = loopTrace t n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have xa := selection_loop s a sCount k (by omega)
    have xb := selection_loop t b tCount k (by omega)
    have same : LoopPublic (selectLoop s k) (selectLoop t k) := by
      refine ⟨?_, xa.sp.trans (start.sp.trans xb.sp.symm), ?_, ?_, xa.counter.trans xb.counter.symm⟩
      · rw [xa.pc, xb.pc, start.pc]
      · intro c
        rw [xa.candidates, xb.candidates, start.addresses]
      · rw [xa.target, xb.target, start.destination]
    rw [loopTrace, loopTrace, ih (by omega),
      iteration_public (loop_rights a xa (by omega)) (loop_rights b xb (by omega)) same]

end Crypto.BlsG1Add.Standard.ARM64
