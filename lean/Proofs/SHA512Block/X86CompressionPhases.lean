import Proofs.SHA512Block.X86BlockReplay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline

set_option maxHeartbeats 350000
set_option pp.maxSteps 1200

theorem unpack_replays (base : Val) (authority : Authority) (s : Cpu)
    (n : Nat) (place : ∀ i < n,
      FragmentPlacement base authority (unpackRun s i) unpackWord ∧
      FragmentPlacement base authority (run unpackWord (unpackRun s i)) unpackWordLatch) :
    BlockPhase base authority s (unpackRun s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s⟩
  | succ n ih =>
    have left := ih (fun i hi => place i (by omega))
    let step := place n (by omega)
    exact left.trans ((BlockPhase.fragment step.1).trans (BlockPhase.fragment step.2))

inductive SchedulePlacement (base : Val) (authority : Authority) : Nat → Cpu → Prop where
  | done (s : Cpu) : SchedulePlacement base authority 0 s
  | more {n : Nat} {s : Cpu}
      (body : FragmentPlacement base authority s scheduleWordCode)
      (latch : FragmentPlacement base authority (run scheduleWordCode s) scheduleLatch)
      (later : SchedulePlacement base authority n (run scheduleLatch (run scheduleWordCode s))) :
      SchedulePlacement base authority (n + 1) s

theorem schedule_replays (base : Val) (authority : Authority) (n : Nat) (s : Cpu)
    (place : SchedulePlacement base authority n s) : BlockPhase base authority s (extendScheduleRun n s) := by
  induction place with
  | done s => exact ⟨[], [], .nil s⟩
  | more body latch later ih =>
    exact (BlockPhase.fragment body).trans ((BlockPhase.fragment latch).trans ih)

def groupPlacement (base : Val) (authority : Authority) (s : Cpu) :=
  (∀ i : Fin 8, FragmentPlacement base authority (eightRoundRun s i.val) (instructions (groupRound i.val))) ∧
    FragmentPlacement base authority (eightRoundRun s 8) groupLatch

theorem rounds_replay (base : Val) (authority : Authority) (s : Cpu)
    (n : Nat) (place : ∀ i : Fin 8,
      FragmentPlacement base authority (eightRoundRun s i.val) (instructions (groupRound i.val)))
    (bound : n ≤ 8) : BlockPhase base authority s (eightRoundRun s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s⟩
  | succ n ih => exact (ih (by omega)).trans (BlockPhase.fragment (place ⟨n, by omega⟩))

theorem groups_replay (base : Val) (authority : Authority) (s : Cpu) (n : Nat)
    (place : ∀ i < n, groupPlacement base authority (runGroups s i)) : BlockPhase base authority s (runGroups s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s⟩
  | succ n ih =>
    let step := place n (by omega)
    have front := ih (fun i hi => place i (by omega))
    have rounds := rounds_replay base authority (runGroups s n) 8 step.1 (by decide)
    exact front.trans (rounds.trans (BlockPhase.fragment step.2))

theorem feed_replay (base : Val) (authority : Authority) (s : Cpu) (n : Nat)
    (place : ∀ i < n, ParcelPlacement base authority (feedForward s i) (digestAdd i)) :
    BlockPhase base authority s (feedForward s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s⟩
  | succ n ih =>
    have earlier := ih (fun i hi => place i (by omega))
    have one : FragmentPlacement base authority (feedForward s n) [digestAdd n] := .next (place n (by omega)) (.nil _)
    exact earlier.trans (BlockPhase.fragment one)

end Crypto.SHA512Block.X86_64
