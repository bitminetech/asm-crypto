import Proofs.BlsG2Double.ARMSelectAll
import Proofs.BlsG2Double.ARMWindows

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Double.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay run_append fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.ChaCha20.ARM64 (execute)

theorem select_back_path {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 480#64) (live : s.status = .Running) (code : ImagesLoaded base s) :
    LinkedExecution base s [instructionObservation selectBack s] (execute selectBack s) := by
  have atSite : (s.pc - base).toNat = 480 := by rw [pc, address_delta]; rfl
  have declared : (Image.wrapper.program base).fetch s.pc = some selectBack := by
    change (((Image.wrapper.program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact scalar_fragments.2.2.2.2.1
  exact .step .selectLoop live declared (loaded_fetch_of_fetch (code .wrapper) declared)
    (.nil _ ((branch_keeps s).status.trans live))

inductive SelectionRoute (base : Word) (s : Arm64.State) : Nat → List InstructionObservation → Prop where
  | nil : SelectionRoute base s 0 []
  | cons {n : Nat} {priorEvents body : List InstructionObservation}
      (prior : SelectionRoute base s n priorEvents)
      (step : Replay (Image.wrapper.program base) (runDecoded (pairs n) s) selectPair body
        (runDecoded selectPair (runDecoded (pairs n) s))) :
      SelectionRoute base s (n+1) ((priorEvents ++ body) ++
        [instructionObservation selectBack (runDecoded selectPair (runDecoded (pairs n) s))])

private theorem linear_replay_pc {program : Arm64.Program} {s t : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (run : Replay program s ops events t)
    (linear : ops.all Crypto.Poly1305.ARM64.sequential = true) :
    t.pc = s.pc + BitVec.ofNat 64 (4 * ops.length) := by
  induction run with
  | nil => simp
  | @step s t i tail events _ _ _ later ih =>
    simp only [List.all_cons, Bool.and_eq_true] at linear
    have pc : (execute i s).pc = s.pc + 4#64 := Crypto.Poly1305.ARM64.linear_pc _ linear.1 _ later.running
    rw [ih linear.2, pc,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    simp only [List.length_cons]
    omega

theorem selection_path {base : Word} (s : Arm64.State) (grants : SelectionRights s)
    (counter : s.readReg64 .x14 = 18#64) (initial : s.pc = base + 456#64)
    (live : s.status = .Running) (code : ImagesLoaded base s) (n : Nat) (fits : n ≤ 18) :
    ∃ events, LinkedExecution base s events (runDecoded (pairs n) s) ∧ SelectionRoute base s n events := by
  induction n with
  | zero => exact ⟨[], .nil _ live, .nil⟩
  | succ n ih =>
    obtain ⟨events, before, route⟩ := ih (by omega)
    let mid := runDecoded (pairs n) s
    let last := runDecoded selectPair mid
    have old := selection s grants counter n (by omega)
    have done := selection s grants counter (n+1) fits
    have equation : runDecoded (pairs (n+1)) s = execute selectBack last := by
      rw [pairs, run_append, run_append]
      rfl
    have lastLive : last.status = .Running := by
      have kept := (branch_keeps last).status
      rw [equation] at done
      exact kept.symm.trans (done.live.trans live)
    have loopHead : mid.pc = base + BitVec.ofNat 64 456 := by
      rw [old.pc, if_neg (by omega : n ≠ 18)]
      exact initial
    have loaded := before.keeps_code code
    obtain ⟨body, fragment⟩ := fragment_replay scalar_fragments.2.2.2.1 loopHead (loaded .wrapper) lastLive
    have walked := replay_linked (routine := .wrapper) fragment
      (checkStraightLine_permitted scalar_fragments.2.2.2.1)
    have branchPos : last.pc = base + 480#64 := by
      have effect : last.pc = mid.pc + 24#64 := by
        apply linear_replay_pc fragment
        decide +kernel
      rw [effect, loopHead, BitVec.add_assoc]
      rfl
    have back := select_back_path branchPos lastLive (walked.keeps_code loaded)
    rw [equation]
    exact ⟨_, (before.append walked).append back, .cons route fragment⟩

theorem selection_count {base : Word} {s : Arm64.State} {n : Nat} {events : List InstructionObservation}
    (path : SelectionRoute base s n events) : events.length = 7 * n := by
  induction path with
  | nil => rfl
  | cons earlier step ih =>
    simp only [List.length_append, List.length_singleton, step.event_count, ih]
    have exactLength : selectPair.length = 6 := rfl
    rw [exactLength]
    omega

end Crypto.BlsG2Double.ARM64
