import Proofs.SHA512Block.ARM64RoundControl

namespace Crypto.SHA512Block.ARM64

open Crypto.Reference.SHA512Block (State Block round compress messageSchedule roundConstant)

def runGroups (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runRoundGroup (runGroups s n)

private def memoryRound (s : Arm64.State) (state : State) (i : Nat) : State :=
  let off := BitVec.ofNat 64 (8 * i)
  round (s.mem.read64 (s.readReg64 .x4 + off)) (s.mem.read64 (s.readReg64 .x3 + off)) state

private def memoryPrefix (s : Arm64.State) (initial : State) : Nat → State
  | 0 => initial
  | n + 1 => memoryRound s (memoryPrefix s initial n) n

private theorem memoryPrefix_fold (s : Arm64.State) (initial : State) (n : Nat) :
    memoryPrefix s initial n =
      (List.finRange n).foldl (fun state i => memoryRound s state i.val) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons,
      List.foldl_nil, Fin.val_castSucc, Fin.val_last, ← ih]
    rfl

structure RoundsReadAccess (s : Arm64.State) : Prop where
  table : ∀ i : Fin 80, s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  message : ∀ i : Fin 80, s.mem.canRead (s.readReg64 .x4 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure RoundLoopProgress (s out : Arm64.State) (n : Nat) : Prop where
  state : workingState out = memoryPrefix s (workingState s) (8 * n)
  pc : out.pc = s.pc + if n < 10 then 0#64 else 712#64
  table : out.readReg64 .x3 = s.readReg64 .x3 + BitVec.ofNat 64 (64 * n)
  schedule : out.readReg64 .x4 = s.readReg64 .x4 + BitVec.ofNat 64 (64 * n)
  context : out.readReg64 .x0 = s.readReg64 .x0
  source : out.readReg64 .x1 = s.readReg64 .x1
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  counter : out.readReg64 .x15 = BitVec.ofNat 64 (10 - n)
  memory : out.mem = s.mem
  status : out.status = s.status
  stack : out.sp = s.sp

private theorem roundAddress (p : BitVec 64) (n i : Nat) :
    (p + BitVec.ofNat 64 (64 * n)) + BitVec.ofNat 64 (8 * i) =
      p + BitVec.ofNat 64 (8 * (8 * n + i)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, ← Nat.mul_assoc]

theorem groupAccess (s mid : Arm64.State) (n : Nat) (bound : n < 10)
    (ready : RoundsReadAccess s) (prior : RoundLoopProgress s mid n) : GroupReadAccess mid := by
  constructor
  · intro i
    rw [prior.memory, prior.table, roundAddress]
    exact ready.table ⟨8 * n + i.val, by have := i.isLt; omega⟩
  · intro i
    rw [prior.memory, prior.schedule, roundAddress]
    exact ready.message ⟨8 * n + i.val, by have := i.isLt; omega⟩

private theorem groupPrefix (s mid : Arm64.State) (start rounds : Nat) (prior : RoundLoopProgress s mid start) :
    eightRoundRef mid (workingState mid) rounds = memoryPrefix s (workingState s) (8 * start + rounds) := by
  induction rounds with
  | zero => exact prior.state
  | succ n ih =>
    rw [eightRoundRef, ih, Nat.add_succ, memoryPrefix]
    simp only [memoryRound, prior.memory, prior.schedule, prior.table, roundAddress]

attribute [local irreducible] runRoundGroup

set_option maxRecDepth 8192 in
theorem runGroups_effect (s : Arm64.State) (ready : RoundsReadAccess s)
    (counter : s.readReg64 .x15 = 10#64) (n : Nat) (bound : n ≤ 10) :
    RoundLoopProgress s (runGroups s n) n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, counter, rfl, rfl, rfl⟩
    all_goals simp [runGroups]
  | succ n ih =>
    let mid := runGroups s n
    let i : Fin 10 := ⟨n, by omega⟩
    have prior := ih (by omega)
    have progressed := runRoundGroup_effect mid i (groupAccess s mid n i.isLt ready prior) prior.counter
    change RoundLoopProgress s (runRoundGroup mid) (n + 1)
    refine ⟨?_, ?_, ?_, ?_, progressed.context.trans prior.context, progressed.source.trans prior.source,
      progressed.blocks.trans prior.blocks, progressed.counter, progressed.memory.trans prior.memory,
      progressed.status.trans prior.status, progressed.stack.trans prior.stack⟩
    · rw [progressed.state, groupPrefix s mid n 8 prior, Nat.mul_succ]
    · have middlePC : mid.pc = s.pc := prior.pc.trans (by simp [show n < 10 by omega])
      have ending : (runRoundGroup mid).pc = mid.pc + if n + 1 < 10 then 0#64 else 712#64 := progressed.pc
      rw [ending, middlePC]
    · rw [progressed.table, show mid.readReg64 .x3 = _ from prior.table, BitVec.add_assoc,
        Nat.mul_succ, BitVec.ofNat_add]
    · rw [progressed.schedule, show mid.readReg64 .x4 = _ from prior.schedule, BitVec.add_assoc,
        Nat.mul_succ, BitVec.ofNat_add]

theorem eighty_rounds_reference (s : Arm64.State) (block : Block)
    (ready : RoundsReadAccess s) (counter : s.readReg64 .x15 = 10#64)
    (schedule : ∀ i : Fin 80, s.mem.read64 (s.readReg64 .x4 + BitVec.ofNat 64 (8 * i.val)) =
      (messageSchedule block)[i.val]!)
    (table : ∀ i : Fin 80, s.mem.read64 (s.readReg64 .x3 + BitVec.ofNat 64 (8 * i.val)) =
      roundConstant i) :
    (workingState s).addWords (workingState (runGroups s 10)) = compress block (workingState s) := by
  rw [(runGroups_effect s ready counter 10 (by decide)).state, memoryPrefix_fold]
  have one : (fun state (i : Fin 80) => memoryRound s state i.val) =
      (fun state i => round (messageSchedule block)[i.val]! (roundConstant i) state) := by
    funext state i
    simp only [memoryRound, schedule i, table i]
  rw [one]
  rfl

end Crypto.SHA512Block.ARM64
