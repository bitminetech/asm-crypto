import Proofs.BlsFp12Frobenius.RISCVRunLane
import Proofs.BlsFp12Frobenius.RISCVFrames

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.ARM64.Imported (caller_outside_delta)

def savedMem (s : CPU) := writeWords s.mem (savedBase s) (fun j => s.reg (frameSlot j).register) 13

structure LoopPosition (base : Addr) (initial current : CPU) (n : Nat) : Prop where
  pointers : Pointers base initial current n
  pc : current.pc = (if n = 6 then base + 130#64 else base + 42#64)
  status : n ≠ 0 → current.reg 10#5 = 0#64
  pref : Prefix (input initial) (output initial) (stack initial) initial.mem current.mem n
  saved : ∀ p, (spill initial).Contains p → current.mem.cells p = (savedMem initial).cells p
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → current.reg r = initial.reg r

inductive LoopTrace {base : Addr} (c : Invocation base) : Nat → CPU → List (List Observation) → Prop where
  | captured : LoopTrace c 0 (run capture c.cpu) (observations capture c.cpu)
  | iteration {n : Nat} {start temporary product : CPU} {before prepare multiply : List (List Observation)}
      (fits : n < 6) (prior : LoopTrace c n start before)
      (ready : ReadyLane base c.cpu start ⟨n, fits⟩)
      (prepared : PrepareTrace c start ⟨n, fits⟩ prepare)
      (scratchFacts : ScratchLane base c.cpu start temporary ⟨n, fits⟩)
      (applied : ProductTrace c temporary ⟨n, fits⟩ multiply)
      (completed : CompletedLane base c.cpu start product ⟨n, fits⟩) :
      LoopTrace c (n + 1) (run count product) (((before ++ prepare) ++ multiply) ++ observations count product)

set_option maxRecDepth 15000 in
theorem loop_start {base : Addr} (c : Invocation base) :
    Path base c.cpu (observations capture c.cpu) (run capture c.cpu) ∧ LoopPosition base c.cpu (run capture c.cpu) 0 := by
  have save := capture_effect c.cpu
  have location : c.cpu.pc = base + BitVec.ofNat 64 0 := by rw [c.pc]; exact (BitVec.add_zero _).symm
  have captureRun := local_fragment c (.nil c.cpu) fragments_checked.1 location (capture_grants c)
  have initial (p : Addr) (away : ¬ (stack c.cpu).Contains p) : (run capture c.cpu).mem.cells p = c.cpu.mem.cells p := by
    rw [save.mem]
    apply writeWords_outside
    have h := caller_outside_delta _ (spill_valid c) p (fun hit => away (spill_inside c p hit))
    rw [spill_base] at h
    exact h
  have ptr : Pointers base c.cpu (run capture c.cpu) 0 :=
    ⟨save.pointers.result, save.pointers.input, save.pointers.table.trans (congrArg powers c.pc),
      save.pointers.count, save.pointers.work⟩
  refine ⟨captureRun, ⟨ptr, save.pc.trans (congrArg (· + 42#64) c.pc), fun h => False.elim (h rfl), ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro i h; exact (Nat.not_lt_zero _ h).elim
  · intro i _
    apply fp2_bytes_agree _ _ (lane_valid c.inputValid i)
    intro p held
    exact initial p (fun hit => c.stackInput p ⟨hit, lane_inside c.inputValid i p held⟩)
  · exact fun p away _ => initial p away
  · intro p _; rw [save.mem]; rfl
  · exact fun r kept => (fragments_keep c.cpu r kept).1

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem loop_next {base : Addr} (c : Invocation base) {s : CPU} {events : List (List Observation)}
    (prior : Path base c.cpu events s) (i : Fin 6) (position : LoopPosition base c.cpu s i.val)
    (trace : LoopTrace c i.val s events) :
    ∃ out next, Path base c.cpu next out ∧ LoopPosition base c.cpu out (i.val+1) ∧ LoopTrace c (i.val+1) out next := by
  have Ready : ReadyLane base c.cpu s i :=
    ⟨position.pointers, by simpa only [if_neg (Nat.ne_of_lt i.isLt)] using position.pc, position.pref⟩
  obtain ⟨scratchState, prepare, before, ready, prepareObserved⟩ := prepare_lane c prior i Ready
  have copied := prior.append before
  obtain ⟨product, multiply, after, result, mulObserved⟩ := run_lane c copied i ready
  have worked := copied.append after
  have step := count_effect i result.pointers result.pc
  have countStep := local_fragment c worked fragments_checked.2.2.2.2.2.2.2.2.1 result.pc (pure_grants product).2.2.2.2.2
  have next := Prefix.advance position.pref result.result c.inputValid c.outputValid (.inr c.placement) c.stackInput c.stackOutput
  refine ⟨_, _, worked.append countStep, ⟨step.2.2, step.1, fun _ => (run_keeps_register count product 10#5 (by decide +kernel)).trans result.status, ?_, ?_, ?_⟩, ?_⟩
  · rw [step.2.1]; exact next
  · intro p hit
    rw [step.2.1]
    exact (result.spill p hit).trans (position.saved p hit)
  · intro r h
    exact ((fragments_keep product r h).2.2.2.2.2.2.2.1).trans ((result.platform r h).trans (position.platform r h))
  · exact .iteration i.isLt trace Ready prepareObserved ready mulObserved result

theorem loop_complete {base : Addr} (c : Invocation base) :
    ∃ out events, Path base c.cpu events out ∧ LoopPosition base c.cpu out 6 ∧ LoopTrace c 6 out events := by
  have limit (n : Nat) (fits : n ≤ 6) :
      ∃ out events, Path base c.cpu events out ∧ LoopPosition base c.cpu out n ∧ LoopTrace c n out events := by
    induction n with
    | zero =>
      obtain ⟨start, facts⟩ := loop_start c
      exact ⟨_, _, start, facts, .captured⟩
    | succ n ih =>
      obtain ⟨s, events, prior, facts, trace⟩ := ih (by omega)
      exact loop_next c prior ⟨n, by omega⟩ facts trace
  exact limit 6 (by decide)

end Crypto.BlsFp12Frobenius.RISCV64
