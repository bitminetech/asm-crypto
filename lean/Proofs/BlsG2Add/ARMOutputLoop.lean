import Proofs.BlsG2Add.ARMMaskedWord
import Proofs.BlsG2Add.Output
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (Reg State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_word)

def valueRegisters : List Reg := [.x26,.sp,.x27,.x19,.x20]

def stableRegisters : List Reg := [.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

def selectedAt (s : State) (n : Nat) : Word :=
  let value (r : Reg) := wordAt s.mem (s.readReg64 r) n
  mixWord (mixWord (mixWord (mixWord (value .x26) (value .sp) (s.readReg64 .x23))
    (value .x27) (s.readReg64 .x22)) (value .x19) (s.readReg64 .x25)) (value .x20) (s.readReg64 .x24)

def loopMemory (s : State) (n : Nat) : Arm64.Memory :=
  writeWords s.mem (s.readReg64 .x21) (selectedAt s) n

structure SelectionReady (s : State) : Prop where
  index : s.readReg64 .x13 = 0#64
  aligned : s.spAligned = true
  output : (pointRegion (s.readReg64 .x21)).Valid
  input : ∀ r ∈ valueRegisters, (pointRegion (s.readReg64 r)).Valid
  aliases : ∀ r ∈ valueRegisters,
    s.readReg64 .x21 = s.readReg64 r ∨
      (pointRegion (s.readReg64 .x21)).Disjoint (pointRegion (s.readReg64 r))
  reads : ∀ r ∈ valueRegisters, ∀ i : Fin 36,
    s.mem.canRead (s.readReg64 r + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writes : ∀ i : Fin 36, s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true

def selectedStates (s : State) : Nat → State
  | 0 => s
  | n+1 => execute loopBack (runDecoded selectCycle (selectedStates s n))

structure SelectionPrefix (initial out : State) (n : Nat) : Prop where
  memory : out.mem = loopMemory initial n
  index : out.readReg64 .x13 = BitVec.ofNat 64 (8*n)
  pc : out.pc = initial.pc + (if n = 36 then 84#64 else 0#64)
  stack : out.sp = initial.sp
  live : out.status = initial.status
  stable : ∀ r ∈ stableRegisters, out.readReg64 r = initial.readReg64 r

private theorem source_stable {s t : State} {n : Nat} (walked : SelectionPrefix s t n)
    {r : Reg} (held : r ∈ valueRegisters) : t.readReg64 r = s.readReg64 r := by
  simp only [valueRegisters,List.mem_cons,List.mem_nil_iff,or_false] at held
  rcases held with rfl | rfl | rfl | rfl | rfl
  · exact walked.stable _ (by simp [stableRegisters,valueRegisters])
  · exact walked.stack
  · exact walked.stable _ (by simp [stableRegisters,valueRegisters])
  · exact walked.stable _ (by simp [stableRegisters,valueRegisters])
  · exact walked.stable _ (by simp [stableRegisters,valueRegisters])

theorem loop_access {s t : State} {n : Nat} (g : SelectionReady s) (walked : SelectionPrefix s t n)
    (narrow : n < 36) : WordAccess t := by
  have read (r : Reg) (held : r ∈ valueRegisters) : t.mem.canRead (wordAddress t r) 8 = true := by
    rw [wordAddress,source_stable walked held,walked.index,walked.memory]
    exact writeWords_canRead _ _ _ _ _ _ (g.reads r held ⟨n,narrow⟩)
  have writable : t.mem.canWrite (wordAddress t .x21) 8 = true := by
    rw [wordAddress,walked.stable _ (by simp [stableRegisters,valueRegisters]),walked.index,walked.memory]
    simpa only [loopMemory,writeWords_canWrite] using g.writes ⟨n,narrow⟩
  exact ⟨by simpa only [State.spAligned,walked.stack] using g.aligned,
    read _ (by simp [stableRegisters,valueRegisters]),read _ (by simp [stableRegisters,valueRegisters]),read _ (by simp [stableRegisters,valueRegisters]),read _ (by simp [stableRegisters,valueRegisters]),read _ (by simp [stableRegisters,valueRegisters]),writable⟩

private theorem later_input {s t : State} {n : Nat} (g : SelectionReady s) (walked : SelectionPrefix s t n)
    (narrow : n < 36) (r : Reg) (held : r ∈ valueRegisters) :
    readWord t r = wordAt s.mem (s.readReg64 r) n := by
  rw [readWord,wordAddress,walked.memory,walked.index,source_stable walked held]
  exact later_read s.mem (s.readReg64 .x21) (s.readReg64 r) (selectedAt s) n n 36
    g.output (g.input r held) (g.aliases r held) (Nat.le_refl _) narrow

private theorem selected_before {s t : State} {n : Nat} (g : SelectionReady s)
    (walked : SelectionPrefix s t n) (narrow : n < 36) : finalWord t = selectedAt s n := by
  unfold finalWord selectedAt
  rw [later_input g walked narrow .x26 (by simp [stableRegisters,valueRegisters]),later_input g walked narrow .sp (by simp [stableRegisters,valueRegisters]),
    later_input g walked narrow .x27 (by simp [stableRegisters,valueRegisters]),later_input g walked narrow .x19 (by simp [stableRegisters,valueRegisters]),
    later_input g walked narrow .x20 (by simp [stableRegisters,valueRegisters]),
    walked.stable .x23 (by simp [stableRegisters,valueRegisters]),walked.stable .x22 (by simp [stableRegisters,valueRegisters]),walked.stable .x25 (by simp [stableRegisters,valueRegisters]),
    walked.stable .x24 (by simp [stableRegisters,valueRegisters])]

theorem loop_branch (s : State) :
    execute loopBack s = if s.pstate.z then s.advancePC else s.setPC (s.pc-80#64) := by
  cases flag : s.pstate.z <;>
    simp [loopBack,execute,Arm64.execInstWithSvc,Arm64.ConditionHolds,BitVec.sub_eq_add_neg,flag]

theorem selectedStates_zero (s : State) : selectedStates s 0 = s := rfl

theorem selectedStates_succ (s : State) (n : Nat) :
    selectedStates s (n+1) = execute loopBack (runDecoded selectCycle (selectedStates s n)) := rfl

attribute [local irreducible] selectedStates runDecoded

theorem selection_prefix (s : State) (g : SelectionReady s) (n : Nat) (fits : n ≤ 36) :
    SelectionPrefix s (selectedStates s n) n := by
  induction n with
  | zero =>
    rw [selectedStates_zero]
    exact ⟨rfl,g.index,(BitVec.add_zero s.pc).symm,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let t := selectedStates s n
    have narrow : n < 36 := by omega
    have prev : SelectionPrefix s t n := ih (by omega)
    let after := runDecoded selectCycle t
    have step : CycleEffect t after := cycle_effect t (loop_access g prev narrow)
    have index : t.readReg64 .x13 + 8#64 = BitVec.ofNat 64 (8*(n+1)) := by
      rw [prev.index,Nat.mul_succ,BitVec.ofNat_add]
    have flag : after.pstate.z = (n+1 == 36) := by
      rw [step.limit,index]
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,beq_iff_eq]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
        change 8*(n+1) = 288 at this
        omega
      · intro h
        rw [h]
    have mem : after.mem = loopMemory s (n+1) := by
      rw [step.value,wordAddress,prev.stable .x21 (by simp [stableRegisters,valueRegisters]),prev.index,prev.memory,
        selected_before g prev narrow]
      rfl
    have prior : t.pc = s.pc := by
      simpa only [if_neg (by omega : n ≠ 36),BitVec.add_zero] using prev.pc
    rw [selectedStates_succ]
    change SelectionPrefix s (execute loopBack after) (n+1)
    rw [loop_branch,flag]
    by_cases done : n+1 = 36
    · simp [beq_iff_eq.mpr done]
      refine ⟨mem,step.index.trans index,?_,step.stack.trans prev.stack,step.status.trans prev.live,?_⟩
      · change after.pc+4#64 = s.pc + (if n+1 = 36 then 84#64 else 0#64)
        rw [step.pc,prior,if_pos done,BitVec.add_assoc]
        rfl
      · intro r held
        exact (step.frame r held).trans (prev.stable r held)
    · simp [show (n+1 == 36) = false from beq_eq_false_iff_ne.mpr done]
      refine ⟨mem,step.index.trans index,?_,step.stack.trans prev.stack,step.status.trans prev.live,?_⟩
      · change after.pc-80#64 = s.pc + (if n+1 = 36 then 84#64 else 0#64)
        rw [step.pc,prior,if_neg done,BitVec.add_zero,BitVec.add_sub_cancel]
      · intro r held
        exact (step.frame r held).trans (prev.stable r held)

theorem selection_words (s : State) (g : SelectionReady s) (i : Fin 36) :
    wordAt (selectedStates s 36).mem (s.readReg64 .x21) i.val = selectedAt s i.val := by
  rw [(selection_prefix s g 36 (by decide)).memory]
  exact writeWords_word _ _ _ 36 _ i.isLt (by decide)

end Crypto.BlsG2Add.ARM64
