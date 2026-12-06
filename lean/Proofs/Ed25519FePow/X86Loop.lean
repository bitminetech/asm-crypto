import Proofs.Ed25519FePow.X86Round

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText observedDataGrants powerBeforeLatch powerLatchCode
  powerLatch_control powerLatch_regs powerRound)

structure RoundRun (base : Val) (auth : Authority) (s : Cpu) (i : Fin 255) (e : Nat) : Prop where
  probe : ProbeRun base auth s i e
  selected : Selected base auth s i
  latch : PowerAccess base auth (powerBeforeLatch base s) powerLatchCode
  path : LinkedPath base auth s (powerRound base s)
  pc : (powerRound base s).rip = base + (if i.val = 0 then 162#64 else 96#64)
  live : (powerRound base s).ms = none
  stack : (powerRound base s).regs.get .rsp = s.regs.get .rsp
  counter : (powerRound base s).regs.get .r12 = BitVec.ofNat 64 i.val - 1#64
  table : (powerRound base s).regs.get .r13 = s.regs.get .r13
  output : (powerRound base s).regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 8192 in
theorem run_round {base auth s e} (i : Fin 255) (m : LoopMemory base auth s)
    (table : ExponentTable auth s e) (pc : s.rip = base + 96#64) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) : RoundRun base auth s i e := by
  let before := powerBeforeLatch base s
  have probeRun : ProbeRun base auth s i e := run_probe i m table pc live index
  have selected := run_selected probeRun
  have target : canonical (before.rip - 60#64) = true := by
    rw [show before.rip = _ from selected.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact (m.code.code 96 (by decide +kernel)).1
  have latch := powerLatch_control before i selected.live selected.counter target
  have noData : observedDataGrants auth powerLatchCode before :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have placement : PowerAccess base auth before powerLatchCode :=
    fragmentPlacement_fromText (off := 156) (by decide +kernel) selected.pc selected.text m.code noData latch.2.2
  have tail : PowerPath base auth before (powerRound base s) := .fragment (MachineSeedPath.fragment placement)
  have next : (powerRound base s).rip = base + (if i.val = 0 then 162#64 else 96#64) := by
    rw [show (powerRound base s).rip = _ from latch.1, selected.pc]
    by_cases zero : i.val = 0
    · simp [zero, BitVec.add_assoc]
    · have more : 0 < i.val := by omega
      simp only [if_neg zero, if_pos more, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
  have regs : (powerRound base s).regs = before.regs.set .r12 (before.regs.get .r12 - 1#64) :=
    powerLatch_regs before selected.live target
  have kept (r : GPR) (held : r ≠ .r12) : (powerRound base s).regs.get r = before.regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ (Ne.symm held)]
  have cursor : (powerRound base s).regs.get .r12 = BitVec.ofNat 64 i.val - 1#64 := by
    rw [regs, Regs.get_set_same, show before.regs.get .r12 = _ from selected.counter]
  exact ⟨probeRun, selected, placement, selected.path.trans tail.linked, next, latch.2.2,
    latch.2.1.trans selected.stack, cursor,
    (kept .r13 (by decide)).trans selected.table, (kept .rbx (by decide)).trans selected.output⟩

structure LoopState (base : Val) (auth : Authority) (initial : Cpu) (n : Nat) : Prop where
  path : LinkedPath base auth initial (powerLoop base initial n)
  pc : (powerLoop base initial n).rip = base + (if n = 255 then 162#64 else 96#64)
  live : (powerLoop base initial n).ms = none
  stack : (powerLoop base initial n).regs.get .rsp = initial.regs.get .rsp
  table : (powerLoop base initial n).regs.get .r13 = initial.regs.get .r13
  output : (powerLoop base initial n).regs.get .rbx = initial.regs.get .rbx
  counter : (powerLoop base initial n).regs.get .r12 =
    (if n = 255 then (-1#64) else BitVec.ofNat 64 (254 - n))

private theorem next_position (n : Fin 255) :
    (if 254 - n.val = 0 then 162#64 else 96#64) = (if n.val + 1 = 255 then 162#64 else 96#64) := by
  have last : 254 - n.val = 0 ↔ n.val + 1 = 255 := by have := n.isLt; omega
  by_cases done : n.val + 1 = 255
  · simp only [if_pos done, if_pos (last.mpr done)]
  · simp only [if_neg done, if_neg (fun zero => done (last.mp zero))]

private theorem next_counter : ∀ n : Fin 255, BitVec.ofNat 64 (254 - n.val) - 1#64 =
    (if n.val + 1 = 255 then -1#64 else BitVec.ofNat 64 (254 - (n.val + 1))) := by decide +kernel

private theorem step_from_state {base auth initial n e} (mem : LoopMemory base auth initial)
    (table : ExponentTable auth initial e) (prior : LoopState base auth initial n) (more : n < 255) :
    RoundRun base auth (powerLoop base initial n) ⟨254 - n, by omega⟩ e := by
  have pc : (powerLoop base initial n).rip = base + 96#64 := by
    simpa only [if_neg (show n ≠ 255 by omega)] using prior.pc
  have index : (powerLoop base initial n).regs.get .r12 = BitVec.ofNat 64 (254 - n) := by
    simpa only [if_neg (show n ≠ 255 by omega)] using prior.counter
  exact run_round ⟨254 - n, by omega⟩ (memory_after mem prior.path prior.stack)
    (table.follow prior.path prior.table) pc prior.live index

theorem loop_state {base auth initial e} (mem : LoopMemory base auth initial)
    (table : ExponentTable auth initial e) (pc : initial.rip = base + 96#64) (live : initial.ms = none)
    (index : initial.regs.get .r12 = 254#64) (n : Nat) (bound : n ≤ 255) : LoopState base auth initial n := by
  induction n with
  | zero => exact ⟨⟨[], .nil _⟩, pc, live, rfl, rfl, rfl, index⟩
  | succ n ih =>
    have more : n < 255 := by omega
    have old := ih (by omega)
    have next := step_from_state mem table old more
    exact ⟨old.path.trans next.path, next.pc.trans (congrArg (fun k : Val => base + k) (next_position ⟨n, more⟩)),
      next.live, next.stack.trans old.stack, next.table.trans old.table, next.output.trans old.output,
      next.counter.trans (next_counter ⟨n, more⟩)⟩

theorem loop_round {base auth initial e} (mem : LoopMemory base auth initial)
    (table : ExponentTable auth initial e) (pc : initial.rip = base + 96#64) (live : initial.ms = none)
    (index : initial.regs.get .r12 = 254#64) (n : Nat) (more : n < 255) :
    RoundRun base auth (powerLoop base initial n) ⟨254 - n, by omega⟩ e :=
  step_from_state mem table (loop_state mem table pc live index n (by omega)) more

end Crypto.Ed25519.FePow.X86_64
