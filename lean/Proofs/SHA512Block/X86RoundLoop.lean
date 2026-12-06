import Proofs.SHA512Block.X86RoundControl

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (DataState project)
open Crypto.Reference.SHA512Block (State Word round)

def runRoundGroup (s : Cpu) := run groupLatch (eightRoundRun s 8)

def runGroups (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => runRoundGroup (runGroups s n)

def groupReference (s : DataState) (state : State) : Nat → State
  | 0 => state
  | n + 1 =>
    let cursor := {s with regs := s.regs.set .rbp (BitVec.ofNat 64 (8 * n))}
    eightRoundRef cursor (groupReference s state n) 8

structure RoundLoopProgress (s out : Cpu) (groups : Nat) : Prop where
  working : workingState (project out) = groupReference (project s) (workingState (project s)) groups
  pc : out.rip = s.rip + (if groups < 10 then 0#64 else 884#64)
  index : out.regs.get .rbp = BitVec.ofNat 64 (8 * groups)
  constants : out.regs.get .rcx = s.regs.get .rcx
  schedule : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = s.mem
  live : out.ms = none

private theorem roleView_eight (s : DataState) : workingState (roleView 8 s) = workingState s := rfl

private theorem group_input_view (start x : DataState) (n : Nat) (mem : x.mem = start.mem)
    (table : x.regs.get .rcx = start.regs.get .rcx) (schedule : x.regs.get .rsp = start.regs.get .rsp)
    (index : x.regs.get .rbp = BitVec.ofNat 64 (8 * n)) (a : State) (k : Nat) :
    eightRoundRef x a k = eightRoundRef
      {start with regs := start.regs.set .rbp (BitVec.ofNat 64 (8 * n))} a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [eightRoundRef, ih, indexedWord, mem, table, schedule, index,
      Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rcx),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rsp)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem runGroups_effect (s : Cpu) (live : s.ms = none) (index : s.regs.get .rbp = 0#64)
    (canonicalEntry : canonical s.rip = true) (n : Nat) (bound : n ≤ 10) :
    RoundLoopProgress s (runGroups s n) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runGroups], index, rfl, rfl, rfl, live⟩
  | succ n ih =>
    let mid := runGroups s n
    have progress := ih (by omega)
    have midPC : mid.rip = s.rip := by
      change (runGroups s n).rip = s.rip
      rw [progress.pc, if_pos (by omega), BitVec.add_zero]
    let endRounds := eightRoundRun mid 8
    have rounds := eightRoundRun_effect mid progress.live 8 (by decide)
    have endPC : endRounds.rip = s.rip + 870#64 := (eightRoundRun_latch mid progress.live).trans
      (congrArg (· + 870#64) midPC)
    have back : canonical (endRounds.rip - 870#64) = true := by
      rw [endPC, BitVec.add_sub_cancel]
      exact canonicalEntry
    have endIndex : endRounds.regs.get .rbp = BitVec.ofNat 64 (8 * n) :=
      rounds.2.2.2.2.2.trans progress.index
    have latch := groupLatch_effect (⟨n, by omega⟩ : Fin 10) endRounds rounds.2.1 endIndex back
    change RoundLoopProgress s (run groupLatch endRounds) (n + 1)
    have endWorking : workingState (project endRounds) =
        eightRoundRef (project mid) (workingState (project mid)) 8 := by
      rw [← roleView_eight]
      exact rounds.1
    refine ⟨?_, ?_, ?_, ?_, ?_, latch.2.2.1.trans (show endRounds.mem = mid.mem from rounds.2.2.1) |>.trans progress.memory,
      latch.2.2.2⟩
    · have regs : (run groupLatch endRounds).regs =
          endRounds.regs.set .rbp (BitVec.ofNat 64 (8 * (n + 1))) := latch.2.1
      unfold workingState project
      rw [regs]
      change workingState (project endRounds) = groupReference (project s) (workingState (project s)) (n + 1)
      rw [endWorking, show workingState (project mid) = _ from progress.working, groupReference]
      exact group_input_view _ _ n progress.memory progress.constants progress.schedule progress.index _ _
    · have pc : (run groupLatch endRounds).rip =
          endRounds.rip + (if n + 1 < 10 then -870#64 else 14#64) := latch.1
      rw [pc, endPC, BitVec.add_assoc]
      split <;> rfl
    · rw [show (run groupLatch endRounds).regs = _ from latch.2.1, Regs.get_set_same]
    · rw [show (run groupLatch endRounds).regs = _ from latch.2.1,
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rcx)]
      exact rounds.2.2.2.2.1.trans progress.constants
    · rw [show (run groupLatch endRounds).regs = _ from latch.2.1,
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rsp)]
      exact rounds.2.2.2.1.trans progress.schedule

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem runGroups_keeps_reg (s : Cpu) (live : s.ms = none) (index : s.regs.get .rbp = 0#64)
    (canonicalEntry : canonical s.rip = true) (n : Nat) (bound : n ≤ 10)
    (r : GPR) (counter : .rbp ≠ r)
    (kept : ∀ i : Fin 8, (groupRound i.val).all (fun op => decide (op.1.destination ≠ r)) = true) :
    (runGroups s n).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := runGroups s n
    have prior := runGroups_effect s live index canonicalEntry n (by omega)
    have midPC : mid.rip = s.rip := by
      change (runGroups s n).rip = s.rip
      rw [prior.pc, if_pos (by omega), BitVec.add_zero]
    let endRounds := eightRoundRun mid 8
    have rounds := eightRoundRun_effect mid prior.live 8 (by decide)
    have endPC : endRounds.rip = s.rip + 870#64 :=
      (eightRoundRun_latch mid prior.live).trans (congrArg (· + 870#64) midPC)
    have back : canonical (endRounds.rip - 870#64) = true := by
      rw [endPC, BitVec.add_sub_cancel]
      exact canonicalEntry
    have endIndex : endRounds.regs.get .rbp = BitVec.ofNat 64 (8 * n) :=
      rounds.2.2.2.2.2.trans prior.index
    have latch := groupLatch_effect (⟨n, by omega⟩ : Fin 10) endRounds rounds.2.1 endIndex back
    change (run groupLatch endRounds).regs.get r = s.regs.get r
    rw [show (run groupLatch endRounds).regs = _ from latch.2.1, Regs.get_set_ne _ _ _ _ counter]
    exact (eightRoundRun_keeps_reg mid prior.live 8 (by decide) r kept).trans (ih (by omega))

end Crypto.SHA512Block.X86_64
