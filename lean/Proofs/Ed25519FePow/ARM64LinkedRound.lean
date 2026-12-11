import Proofs.Ed25519FePow.ARM64Caller
import Proofs.Ed25519FePow.ARM64ProbeReplay
import Proofs.Ed25519FePow.ARM64RoundValue
import Proofs.ARM64.LinkedExecution

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.Ed25519.PublicKey.ARM64 (BranchPath)
open Crypto.X25519.Invert.ARM64 (variableShift)

inductive Routine where
  | wrapper
  | multiplier

def imageAt (base : Word) : Routine → Program
  | .wrapper => powerProgram base
  | .multiplier => Crypto.Ed25519.FeMul.ARM64.image (base + BitVec.ofNat 64 multiplierOffset)

def Path (base : Word) (s t : State) :=
  ∃ events, LinkedExecution (imageAt base) s events t

theorem Path.trans {base : Word} {s t u : State} (a : Path base s t) (b : Path base t u) : Path base s u := by
  obtain ⟨_, left⟩ := a
  obtain ⟨_, right⟩ := b
  exact ⟨_, left.append right⟩

theorem Path.code {base : Word} {s t : State} (run : Path base s t) {image : Program}
    (loaded : image.CodeLoaded s.mem) : image.CodeLoaded t.mem := by
  obtain ⟨_, trace⟩ := run
  exact trace.keeps_code loaded

private theorem wrapper_path {base : Word} {s t : State} (candidate : PowerPath base s t) : Path base s t := by
  obtain ⟨ops, events, replay, localForms⟩ := candidate
  exact ⟨events, replay_linked (imageAt := imageAt base) (routine := Routine.wrapper) replay localForms⟩

private theorem replay_operations {base : Word} {s t : State} {ops : List Instr} {events : List InstructionObservation}
    (native : Replay (imageAt base .wrapper) s ops events t)
    (ready : ∀ op ∈ ops, Operation op) : LinkedExecution (imageAt base) s events t := by
  induction native with
  | nil s live => exact .nil s live
  | step live site fetched tail ih =>
    refine .step (routine := Routine.wrapper) (ready _ List.mem_cons_self) live site fetched (ih ?_)
    intro op belongs
    exact ready op (List.mem_cons_of_mem _ belongs)

private theorem one_path {base : Word} {s t : State} {op : Instr} {events : List InstructionObservation}
    (native : Replay (powerProgram base) s [op] events t)
    (operation : Operation op) : Path base s t := by
  refine ⟨events, replay_operations native ?_⟩
  intro i belongs
  rwa [List.mem_singleton.mp belongs]

theorem probe_path {base : Word} {s : State} (probe : PowerProbeExecution base s) : Path base s (powerChosen s) := by
  obtain ⟨events, load⟩ := probe.load
  have loading : Path base s (powerLoaded s) := ⟨events, replay_linked (imageAt := imageAt base) (routine := Routine.wrapper) load (by decide +kernel)⟩
  have shift : Path base (powerLoaded s) (powerShifted s) :=
    one_path probe.shift (.pure (PureOperation.variableShiftRight64 .x9 .x9 .x20))
  have branch : Path base (powerShifted s) (powerChosen s) :=
    one_path probe.branch (.pure (PureOperation.testBit .W32 false .x9 0 24#64))
  exact loading.trans (shift.trans branch)

theorem child_path (square : Bool) (base : Word) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (mulArgPC square))
    (live : s.status = .Running) (caller : (powerProgram base).CodeLoaded s.mem)
    (child : (imageAt base .multiplier).CodeLoaded s.mem) (grants : MulGrants square s) :
    Path base s (mulOutput square s) ∧ (mulOutput square s).pc = base + BitVec.ofNat 64 (mulCallPC square + 4) := by
  obtain ⟨⟨frontEvents, front⟩, branch, ⟨childEvents, after⟩, ret⟩ := mulOutput_replays square base s pc live caller child grants
  have allowed : (mulArgs square).all localInstruction = true := by cases square <;> decide +kernel
  have first : Path base s (mulSite square s) := ⟨frontEvents, replay_linked (imageAt := imageAt base) (routine := Routine.wrapper) front allowed⟩
  have middle := one_path branch (.call (mulDisp square))
  have last : Path base (mulEntry square s) (mulOutput square s) :=
    ⟨childEvents, replay_linked (imageAt := imageAt base) (routine := Routine.multiplier) after (by decide +kernel)⟩
  exact ⟨first.trans (middle.trans last), ret⟩

theorem copy_path (base : Word) (s : State) (ready : CopyAccess s)
    (pc : s.pc = base + 124#64) (text : (powerProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) : Path base s (squareCopy s) := by
  obtain ⟨events, replay⟩ := squareCopy_replays base s ready pc text live
  exact ⟨events, replay_linked (imageAt := imageAt base) (routine := Routine.wrapper) replay (by decide +kernel)⟩

theorem product_join (base : Word) (s : State)
    (pc : s.pc = base + 120#64) (text : (powerProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) : Path base s (runDecoded [.b 20#64] s) := by
  have decode := power_decodes.2.2.2.2.2.2.2.1
  have requested := power_fetch base s 120 (.b 20#64) (by decide) pc decode
  have pureJump : PureOperation (.b 20#64) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact ⟨_, .step (imageAt := imageAt base) (routine := Routine.wrapper) (.pure pureJump) live requested
    (loaded_fetch_of_fetch text requested) (.nil _ live)⟩

theorem latch_path (base : Word) (s : State)
    (pc : s.pc = base + 140#64) (text : (powerProgram base).CodeLoaded s.mem)
    (live : (runDecoded powerLatch s).status = .Running) : Path base s (runDecoded powerLatch s) :=
  wrapper_path (PowerPath.fragment power_decodes.2.2.2.2.2.2.2.2.2.1 pc text live)

theorem Path.running {base : Word} {s t : State} (path : Path base s t) :
    t.status = .Running := by
  obtain ⟨_, run⟩ := path
  induction run with
  | nil _ ready => exact ready
  | step _ _ _ _ _ ih => exact ih

private theorem latch_status (s : State) :
    (runDecoded powerLatch s).status = s.status := by
  let t := execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s
  change (if ConditionHolds .GE t.pstate then t.setPC (t.pc + (-72#64)) else t.advancePC).status = _
  split <;> rfl

private theorem product_join_position (s : State) :
    (runDecoded [.b 20#64] s).pc = s.pc + 20#64 := rfl

attribute [local irreducible] runDecoded mulOutput powerChosen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem round_joined {base : Word} {s : State} {index : Fin 255} {e : Nat}
    (ready : RoundValues base s index e)
    (pc : s.pc = base + 72#64) (live : s.status = .Running)
    (text : (powerProgram base).CodeLoaded s.mem)
    (child : (imageAt base .multiplier).CodeLoaded s.mem) :
    Path base s (joined base s) ∧ (joined base s).pc = base + 140#64 := by
  obtain ⟨square, _⟩ := child_path true base s pc live text child ready.square
  have probe := probe_path (powerProbe_replays base _ index e ready.bit ready.squareReturn
    (square.code text) square.running)
  change Path base (mulOutput true s) (afterProbe s) at probe
  have start := square.trans probe
  have branch : (afterProbe s).pc = base + (if e.testBit index.val then 104#64 else 124#64) := by
    rw [show (afterProbe s).pc = _ from (power_chosen _ index e ready.bit).1, ready.squareReturn]
    cases e.testBit index.val <;> simp [BitVec.add_assoc]
  have joinedPath : Path base (afterProbe s) (joined base s) ∧ (joined base s).pc = base + 140#64 := by
    cases bit : e.testBit index.val
    · have skip : (afterProbe s).pc = base + 124#64 := by rw [branch, bit]; rfl
      have notProduct : (afterProbe s).pc ≠ base + 104#64 := by rw [skip]; simp
      rw [joined, if_neg notProduct]
      refine ⟨copy_path base _ (ready.copy bit) skip (start.code text) start.running, ?_⟩
      rw [(squareCopy_effect _ (ready.copy bit)).2.2.1, skip, BitVec.add_assoc]
      rfl
    · have taken : (afterProbe s).pc = base + 104#64 := by rw [branch, bit]; rfl
      rw [joined, if_pos taken]
      obtain ⟨product, exit⟩ := child_path false base _ taken start.running (start.code text)
        (start.code child) (ready.product bit)
      have here : (mulOutput false (afterProbe s)).pc = base + 120#64 := exit
      refine ⟨product.trans (product_join base _ here (product.code (start.code text)) product.running), ?_⟩
      rw [product_join_position, here, BitVec.add_assoc]
      rfl
  exact ⟨start.trans joinedPath.1, joinedPath.2⟩

theorem round_path {base : Word} {s : State} {index : Fin 255} {e : Nat}
    (ready : RoundValues base s index e)
    (pc : s.pc = base + 72#64) (live : s.status = .Running)
    (text : (powerProgram base).CodeLoaded s.mem)
    (child : (imageAt base .multiplier).CodeLoaded s.mem) :
    Path base s (round base s) := by
  obtain ⟨path, site⟩ := round_joined ready pc live text child
  exact path.trans (latch_path base _ site (path.code text) ((latch_status _).trans path.running))


section Iterate

open EthLib.Base.ByteOrder (ofLE toLE)

theorem iterate_path (base : Word) (s : State) (e : Nat)
    (live : s.status = .Running)
    (text : (powerProgram base).CodeLoaded s.mem)
    (child : (imageAt base .multiplier).CodeLoaded s.mem)
    (sites : ∀ n, n < 255 → (iterate base s n).pc = base + 72#64)
    (inputs : ∀ n (h : n < 255), RoundValues base (iterate base s n) ⟨254 - n, by omega⟩ e)
    (n : Nat) (bound : n ≤ 255) : Path base s (iterate base s n) := by
  induction n with
  | zero => exact ⟨[], .nil s live⟩
  | succ n ih =>
    have cut : n < 255 := by omega
    have previous := ih (by omega)
    exact previous.trans (round_path (inputs n cut) (sites n cut) previous.running
      (previous.code text) (previous.code child))

theorem iterate_path_rfc (base : Word) (s : State) (exponent : Crypto.X25519.Add.FieldElement)
    (fits : ofLE exponent < 2 ^ 255)
    (live : s.status = .Running)
    (text : (powerProgram base).CodeLoaded s.mem)
    (child : (imageAt base .multiplier).CodeLoaded s.mem)
    (init : accumulator s = toLE 32 1)
    (sites : ∀ n, n < 255 → (iterate base s n).pc = base + 72#64)
    (inputs : ∀ n (h : n < 255),
      RoundValues base (iterate base s n) ⟨254 - n, by omega⟩ (ofLE exponent)) :
    Path base s (iterate base s 255) ∧
      accumulator (iterate base s 255) = foldedReference (input s) exponent ∧
      RepresentsPower (input s) exponent (accumulator (iterate base s 255)) :=
  ⟨iterate_path base s (ofLE exponent) live text child sites inputs 255 (by decide),
    iterate_rfc base s exponent fits init inputs⟩

end Iterate

end Crypto.Ed25519.FePow.ARM64
