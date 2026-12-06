import Proofs.KzgBlobToPoly.RISCVIteration

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance pc_advance)
open Crypto.Poly1305.RISCV64 (observations execute fragment_replay)

def checkedStatus (s : CPU) := testStatus.step s

def clearedStatus (s : CPU) := success.step s

def successfulTailTrace (s : CPU) : List (List Access) :=
  observations testIndex s ++ observations [success] (tested s)

def failingTailTrace (s : CPU) : List (List Access) :=
  observations [testStatus] s

def resumeTrace (s : CPU) : List (List Access) :=
  failingTailTrace s ++ observations increment (checkedStatus s)

def nextState (s : CPU) := next (checkedStatus s)

structure ExitPoint {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 62#64
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 112#64

private theorem clear_effect (s : CPU) : clearedStatus s = (s.put 10#5 0).advance 2 := by
  rfl

theorem exit_on_success {base : Addr} {c : Invocation base} {s : CPU}
    (point : Cursor c s c.n) (res : ParserResources c s) :
    Path base s (successfulTailTrace s) (clearedStatus (tested s)) ∧
      ExitPoint c (clearedStatus (tested s)) ∧
      (clearedStatus (tested s)).reg 10#5 = 0 ∧ (clearedStatus (tested s)).mem = s.mem := by
  have site : (tested s).pc = base + 60#64 := by
    rw [test_pc point.pc point.index point.count (Nat.le_refl _) c.count_fits, if_pos rfl]
  obtain ⟨_, head⟩ := fragment_replay fragments_checked.2.1 point.pc (res.loaded .wrapper) (res.code .wrapper)
    ⟨rfl, trivial⟩
  obtain ⟨code, rights⟩ := head.keeps_code (res.loaded .wrapper) (res.code .wrapper)
  obtain ⟨_, last⟩ := fragment_replay fragments_checked.2.2.2.2.2.1 site code rights ⟨rfl, trivial⟩
  have a : Path base s (observations testIndex s) (tested s) := head.observations_eq ▸ Path.single .wrapper head
  have b : Path base (tested s) (observations [success] (tested s)) (clearedStatus (tested s)) :=
    last.observations_eq ▸ Path.single .wrapper last
  refine ⟨a.append b, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [clear_effect, pc_advance]
    change (tested s).pc + 2#64 = _
    rw [site, BitVec.add_assoc]; rfl
  · rw [clear_effect, reg_advance, reg_put, test_effect, reg_advance]
    exact point.stack
  · rw [clear_effect, reg_advance, reg_put]
    rfl
  · rw [clear_effect, test_effect]
    rfl

theorem exit_on_reject {base : Addr} {c : Invocation base} {before s : CPU} {i : Nat}
    {events : List (List Access)} (point : Cursor c before i)
    (step : Iteration c before s i events) (res : ParserResources c s)
    (failure : s.reg 10#5 = 10) :
    Path base s (failingTailTrace s) (checkedStatus s) ∧
      ExitPoint c (checkedStatus s) ∧
      (checkedStatus s).reg 10#5 = 10 ∧ (checkedStatus s).mem = s.mem := by
  obtain ⟨_, ran⟩ := fragment_replay fragments_checked.2.2.2.1 step.returned
    (res.loaded .wrapper) (res.code .wrapper) ⟨rfl, trivial⟩
  have stopped : checkedStatus s = s.advance 8 := by
    rw [checkedStatus, status_effect, failure, if_neg (by decide : (10 : Addr) ≠ 0)]
  have traced := Path.single (base := base) .wrapper ran
  rw [ran.observations_eq] at traced
  refine ⟨traced, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [stopped, pc_advance, step.returned, BitVec.add_assoc]; rfl
  · rw [stopped, reg_advance]
    exact step.stack.trans point.stack
  · rw [stopped, reg_advance]
    exact failure
  · rw [stopped]
    rfl

theorem resume {base : Addr} {c : Invocation base} {before s : CPU} {i : Nat}
    {events : List (List Access)} (point : Cursor c before i)
    (step : Iteration c before s i events) (res : ParserResources c s)
    (ok : s.reg 10#5 = 0) :
    Path base s (resumeTrace s) (nextState s) ∧
      Cursor c (nextState s) (i + 1) ∧ (nextState s).mem = s.mem := by
  obtain ⟨_, first⟩ := fragment_replay fragments_checked.2.2.2.1 step.returned
    (res.loaded .wrapper) (res.code .wrapper) ⟨rfl, trivial⟩
  have continued : checkedStatus s = s.advance 2 := by
    rw [checkedStatus, status_effect, ok, if_pos rfl]
  have pc : (checkedStatus s).pc = base + 56#64 := by
    rw [continued, pc_advance, step.returned, BitVec.add_assoc]; rfl
  obtain ⟨code, rights⟩ := first.keeps_code (res.loaded .wrapper) (res.code .wrapper)
  obtain ⟨_, last⟩ := fragment_replay fragments_checked.2.2.2.2.1 pc code rights ⟨rfl, rfl, trivial⟩
  have head : Path base s (failingTailTrace s) (checkedStatus s) := by
    have traced := Path.single (base := base) .wrapper first
    rw [first.observations_eq] at traced
    exact traced
  have tail : Path base (checkedStatus s) (observations increment (checkedStatus s)) (nextState s) :=
    last.observations_eq ▸ Path.single .wrapper last
  refine ⟨head.append tail, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [nextState, next_effect]
    change (checkedStatus s).pc - 20#64 = _
    rw [pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  · rw [nextState, next_effect, continued]
    change ((s.advance 2).put 20#5 (s.reg 20#5 + 1#64)).reg 2#5 = _
    simpa (config := {decide := true}) only [reg_put, reg_advance, if_false] using step.stack.trans point.stack
  · rw [nextState, next_effect, continued]
    change ((s.advance 2).put 20#5 (s.reg 20#5 + 1#64)).reg 9#5 = _
    simpa (config := {decide := true}) only [reg_put, reg_advance, if_false] using step.output.trans point.output
  · rw [nextState, next_effect, continued]
    change ((s.advance 2).put 20#5 (s.reg 20#5 + 1#64)).reg 18#5 = _
    simpa (config := {decide := true}) only [reg_put, reg_advance, if_false] using step.input.trans point.input
  · rw [nextState, next_effect, continued]
    change ((s.advance 2).put 20#5 (s.reg 20#5 + 1#64)).reg 19#5 = _
    simpa (config := {decide := true}) only [reg_put, reg_advance, if_false] using step.count.trans point.count
  · rw [nextState, next_effect, continued]
    change ((s.advance 2).put 20#5 (s.reg 20#5 + 1#64)).reg 20#5 = _
    rw [reg_put, if_pos rfl, if_neg (by decide : (20#5 : Reg) ≠ 0), step.index, point.index, BitVec.ofNat_add]
  · rw [nextState, next_effect, continued]
    rfl

end Crypto.Kzg.BlobToPoly.RISCV64
