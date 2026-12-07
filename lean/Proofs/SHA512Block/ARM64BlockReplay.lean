import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64CompressionInput

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Word)

def blockProgram := routineImage Crypto.SHA512Blocks.Image.ARM64

def BlockPath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ (instructions : List Arm64.Instr) (events : List InstructionObservation),
    Replay (blockProgram base) s instructions events out ∧ instructions.all localInstruction = true

theorem BlockPath.keepCode {base : Word} {s out : Arm64.State}
    (path : BlockPath base s out) (image : (blockProgram base).CodeLoaded s.mem) :
    (blockProgram base).CodeLoaded out.mem := by
  obtain ⟨_, _, replay, safe⟩ := path
  exact replay.keeps_code safe image

theorem BlockPath.trans {base : Word} {s mid out : Arm64.State}
    (left : BlockPath base s mid) (right : BlockPath base mid out) : BlockPath base s out := by
  obtain ⟨a, ae, ap, asafe⟩ := left
  obtain ⟨b, be, bp, bsafe⟩ := right
  exact ⟨a ++ b, ae ++ be, ap.append bp, by simp [asafe, bsafe]⟩

theorem BlockPath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine blockProgram off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (blockProgram base).CodeLoaded s.mem) (done : (runDecoded code s).status = .Running) :
    BlockPath base s (runDecoded code s) := by
  obtain ⟨events, ran⟩ := fragment_replay checked pc loaded done
  exact ⟨code, events, ran, checkStraightLine_permitted checked⟩

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

private theorem loadFragment_checked :
    checkStraightLine blockProgram 20 (loadWordCode ++ loadWordLatch) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem loadInputRun_replays (base : Word) (s : Arm64.State) (inv : LoadInputGrant s)
    (pc : s.pc = base + 20#64) (loaded : (blockProgram base).CodeLoaded s.mem)
    (running : s.status = .Running) (n : Nat) (fit : n ≤ 16) :
    BlockPath base s (loadInputRun s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    let mid := loadInputRun s n
    have first := ih (by omega)
    have state := loadInputRun_effect s inv n (by omega)
    have next := loadInputRun_effect s inv (n + 1) fit
    have location : mid.pc = base + 20#64 := by rw [show mid.pc = _ from state.pc, if_neg (by omega), BitVec.add_zero, pc]
    have stepLive : (runDecoded (loadWordCode ++ loadWordLatch) mid).status = .Running := by
      rw [run_append]
      exact next.status.trans running
    have last := BlockPath.fragment loadFragment_checked location (first.keepCode loaded) stepLive
    rw [run_append] at last
    exact first.trans last

private theorem scheduleFragment_checked :
    checkStraightLine blockProgram 44 scheduleIteration = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem extendScheduleRun_replays (n : Nat) (base : Word) (s : Arm64.State)
    (fit : n ≤ 64) (count : s.readReg64 .x15 = BitVec.ofNat 64 n)
    (ready : ScheduleAccess s n) (pc : s.pc = base + 44#64)
    (loaded : (blockProgram base).CodeLoaded s.mem) (running : s.status = .Running) :
    BlockPath base s (extendScheduleRun n s) := by
  induction n generalizing s with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    let mid := runDecoded scheduleIteration s
    have one := scheduleIteration_effect s (initialAccess s n ready)
    have first : BlockPath base s mid :=
      BlockPath.fragment scheduleFragment_checked pc loaded (one.status.trans running)
    change BlockPath base s (extendScheduleRun n mid)
    by_cases last : n = 0
    · subst n
      exact first
    · have middlePC : mid.pc = base + 44#64 := by
        have residual : ∀ i : Fin 64, (BitVec.ofNat 64 (i.val + 1) = 1#64 ↔ i.val = 0) := by decide +kernel
        have switch : BitVec.ofNat 64 (n + 1) ≠ 1#64 := fun h => last ((residual ⟨n, by omega⟩).mp h)
        rw [show mid.pc = _ from one.pc, count, if_neg switch, BitVec.add_zero, pc]
      have left : mid.readReg64 .x15 = BitVec.ofNat 64 n := by
        rw [show mid.readReg64 .x15 = _ from one.count, count, BitVec.ofNat_add, BitVec.add_sub_cancel]
      exact first.trans (ih mid (by omega) left (movedAccess s mid n ready one) middlePC
        (first.keepCode loaded) (one.status.trans running))

private theorem roundFragment_checked : ∀ i : Fin 8,
    checkStraightLine blockProgram (136 + 88 * i.val) (groupRound i.val) = true := by decide +kernel

private theorem wordGroup_replays (base : Word) (s : Arm64.State) (ready : GroupReadAccess s)
    (pc : s.pc = base + 136#64) (loaded : (blockProgram base).CodeLoaded s.mem)
    (running : s.status = .Running) (n : Nat) (fit : n ≤ 8) :
    BlockPath base s (eightRoundRun s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    let mid := eightRoundRun s n
    have first := ih (by omega)
    have before := (eightRoundRun_effect s ready n (by omega)).2
    have after := (eightRoundRun_effect s ready (n + 1) fit).2
    have here : mid.pc = base + BitVec.ofNat 64 (136 + 88 * n) := by
      rw [show mid.pc = _ from before.pc, pc, BitVec.ofNat_add, BitVec.add_assoc]
    change BlockPath base s (runDecoded (groupRound n) mid)
    exact first.trans (BlockPath.fragment (roundFragment_checked ⟨n, by omega⟩) here
      (first.keepCode loaded) (after.status.trans running))

private theorem groupLatch_checked : checkStraightLine blockProgram 840 groupLatch = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem runGroups_replays (base : Word) (s : Arm64.State) (ready : RoundsReadAccess s)
    (count : s.readReg64 .x15 = 10#64) (pc : s.pc = base + 136#64)
    (loaded : (blockProgram base).CodeLoaded s.mem) (running : s.status = .Running)
    (n : Nat) (fit : n ≤ 10) : BlockPath base s (runGroups s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    let mid := runGroups s n
    have first := ih (by omega)
    have prior := runGroups_effect s ready count n (by omega)
    have after := runGroups_effect s ready count (n + 1) fit
    have localAccess := groupAccess s mid n (by omega) ready prior
    have nextPC : mid.pc = base + 136#64 := by
      rw [show mid.pc = _ from prior.pc, if_pos (by omega), BitVec.add_zero, pc]
    have nextLive : mid.status = .Running := prior.status.trans running
    have work := wordGroup_replays base mid localAccess nextPC (first.keepCode loaded) nextLive 8 (by decide)
    have latchPC : (eightRoundRun mid 8).pc = base + BitVec.ofNat 64 840 := by
      rw [(eightRoundRun_effect mid localAccess 8 (by decide)).2.pc, nextPC, BitVec.add_assoc]
      rfl
    change BlockPath base s (runRoundGroup mid)
    exact first.trans (work.trans (BlockPath.fragment groupLatch_checked latchPC
      (work.keepCode (first.keepCode loaded)) (after.status.trans running)))

private theorem feedFragment_checked : ∀ i : Fin 4,
    checkStraightLine blockProgram (848 + 16 * i.val) (feedPair i.val) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem feedRun_replays (base : Word) (s : Arm64.State) (ready : FeedAccess s)
    (pc : s.pc = base + 848#64) (loaded : (blockProgram base).CodeLoaded s.mem)
    (running : s.status = .Running) (n : Nat) (fit : n ≤ 4) : BlockPath base s (feedRun s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    let mid := feedRun s n
    have first := ih (by omega)
    have prior := feedRun_effect s ready n (by omega)
    have result := feedRun_effect s ready (n + 1) fit
    have location : mid.pc = base + BitVec.ofNat 64 (848 + 16 * n) := by
      rw [show mid.pc = _ from prior.pc, pc, BitVec.ofNat_add, BitVec.add_assoc]
    change BlockPath base s (runDecoded (feedPair n) mid)
    exact first.trans (BlockPath.fragment (feedFragment_checked ⟨n, by omega⟩) location
      (first.keepCode loaded) (result.status.trans running))

end Crypto.SHA512Block.ARM64
