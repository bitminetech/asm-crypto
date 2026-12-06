import Proofs.SHA512Block.ARM64RoundFrame

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (State round)

def eightRoundRun (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded (groupRound n) (eightRoundRun s n)

def eightRoundRef (s : Arm64.State) (init : State) : Nat → State
  | 0 => init
  | n + 1 =>
    let advance := BitVec.ofNat 64 (8 * n)
    round (s.mem.read64 (s.readReg64 .x4 + advance)) (s.mem.read64 (s.readReg64 .x3 + advance))
      (eightRoundRef s init n)

structure GroupReadAccess (s : Arm64.State) : Prop where
  table : ∀ i : Fin 8, s.mem.canRead (s.readReg64 .x3 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  message : ∀ i : Fin 8, s.mem.canRead (s.readReg64 .x4 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem eightRoundRun_effect (s : Arm64.State) (access : GroupReadAccess s) (n : Nat) (bound : n ≤ 8) :
    let out := eightRoundRun s n
    workingStateAt n out = eightRoundRef s (workingState s) n ∧
      RoundFrame s out (88 * n) (BitVec.ofNat 64 (8 * n)) := by
  induction n with
  | zero =>
    refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩⟩
    all_goals simp [eightRoundRun]
  | succ n ih =>
    let mid := eightRoundRun s n
    let i : Fin 8 := ⟨n, by omega⟩
    have known := ih (by omega)
    have ptr₁ : mid.readReg64 .x3 = s.readReg64 .x3 + BitVec.ofNat 64 (8 * n) := known.2.constants
    have ptr₂ : mid.readReg64 .x4 = s.readReg64 .x4 + BitVec.ofNat 64 (8 * n) := known.2.schedule
    have mem : mid.mem = s.mem := known.2.memory
    have k : mid.mem.canRead (mid.readReg64 .x3) 8 = true := by rw [mem, ptr₁]; exact access.table i
    have w : mid.mem.canRead (mid.readReg64 .x4) 8 = true := by rw [mem, ptr₂]; exact access.message i
    have frame := known.2.append (groupRound_frame i mid k w)
    refine ⟨?_, ?_⟩
    · have data := groupRound_state i mid k w
      change workingStateAt (n + 1) (runDecoded (groupRound n) mid) = _
      rw [show workingStateAt (n + 1) (runDecoded (groupRound n) mid) = _ from data]
      unfold currentMessage currentConstant
      rw [mem, ptr₁, ptr₂]
      exact congrArg (round _ _) known.1
    · rw [show 88 * (n + 1) = 88 * n + 88 by omega, show 8 * (n + 1) = 8 * n + 8 by omega,
        BitVec.ofNat_add]
      exact frame

end Crypto.SHA512Block.ARM64
