import Proofs.KzgFrInverse.ARMRound

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

structure IterationResult (base : Word) (s out : State) (index : Nat) (e : ExponentWords := inverseWords) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events out
  resources : RoundResources base out e
  pc : out.pc = powerBase base + (if 0 < index then 0x7c#64 else 0xb4#64)
  counter : 0 < index → out.readReg64 .x21 = BitVec.ofNat 64 (index - 1)
  output : squareValue out = updatePower (copyValue s) (squareValue s) (e.value.testBit index)
  input : copyValue out = copyValue s
  pointer : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  frame : AccumulatorFrame s out

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem iteration {base : Word} {s : State} {e : ExponentWords} (resources : RoundResources base s e)
    (pc : s.pc = powerBase base + 0x7c#64) (index : Nat) (range : index < 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index) :
    IterationResult base s (roundResultFor e s index) index e := by
  let before := choseMultiplyFor e s index
  let out := roundResultFor e s index
  have products := products resources pc index range counter
  have reg : before.readReg64 .x21 = BitVec.ofNat 64 index := products.register.trans counter
  have frame : ControlFrame before out := latch_frame before 52
  have latch := round_latch before ⟨index, by omega⟩ reg
  obtain ⟨_, body⟩ := products.run
  have doneStatus : out.status = .Running := frame.status.trans products.after.live
  obtain ⟨_, path⟩ := fragment_replay round_latch_fetched products.pc products.after.powerCode doneStatus
  have next := replay_linked (imageAt := imageAt base) (routine := Image.power) path
    (checkStraightLine_permitted round_latch_fetched)
  refine ⟨⟨_, body.append next⟩, products.after.after_control frame, ?_, ?_, ?_, ?_,
    frame.pointer.trans products.destination, frame.stack.trans products.stack, ?_⟩
  · have p : out.pc = (if 0 < index then before.pc + 4 - 52#64 else before.pc + 8#64) := latch.1
    rw [p, products.pc]
    by_cases h : 0 < index
    · rw [if_pos h, if_pos h, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · rw [if_neg h, if_neg h, BitVec.add_assoc]
      rfl
  · intro positive
    have c : out.readReg64 .x21 = before.readReg64 .x21 - 1#64 := latch.2.1
    rw [c, reg]
    have sum : (index - 1) + 1 = index := by omega
    calc
      BitVec.ofNat 64 index - 1#64 = BitVec.ofNat 64 ((index - 1) + 1) - 1#64 :=
        congrArg (fun n => BitVec.ofNat 64 n - 1#64) sum.symm
      _ = BitVec.ofNat 64 (index - 1) := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  · have same : squareValue out = squareValue before := by simp [squareValue, show out.mem = _ from frame.memory,
      show out.sp = _ from frame.stack]
    exact same.trans products.output
  · have same : copyValue out = copyValue before := by simp [copyValue, show out.mem = _ from frame.memory,
      show out.sp = _ from frame.stack]
    exact same.trans products.input
  · intro p outside
    rw [show out.mem = _ from frame.memory]
    exact products.frame p outside

def runRoundsFor (e : ExponentWords) : Nat → State → State
  | 0, s => roundResultFor e s 0
  | n + 1, s => runRoundsFor e n (roundResultFor e s (n + 1))

def runRounds : Nat → State → State
  | 0, s => roundResult s 0
  | n + 1, s => runRounds n (roundResult s (n + 1))

theorem runRounds_agrees (n : Nat) (s : State) :
    runRounds n s = runRoundsFor inverseWords n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih _

structure LoopResult (base : Word) (s out : State) (index : Nat) (e : ExponentWords := inverseWords) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events out
  resources : RoundResources base out e
  pc : out.pc = powerBase base + 0xb4#64
  value : squareValue out =
    (bitsFromHigh e.value (index + 1)).foldl (updatePower (copyValue s)) (squareValue s)
  pointer : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  frame : AccumulatorFrame s out

attribute [local irreducible] roundResultFor

private theorem fold_zero {α : Type} (exp : Nat) (step : α → Bool → α) (value : α) :
    (bitsFromHigh exp 1).foldl step value = step value (exp.testBit 0) := rfl

attribute [local irreducible] inverseExponent updatePower

private theorem loop_zero {base : Word} {s out : State} {e : ExponentWords} (one : IterationResult base s out 0 e) :
    LoopResult base s out 0 e :=
  ⟨one.path, one.resources, one.pc, one.output.trans (fold_zero e.value _ _).symm,
    one.pointer, one.stack, one.frame⟩

private theorem loop_more {base : Word} {s t out : State} {i : Nat} {e : ExponentWords}
    (first : IterationResult base s t (i + 1) e) (later : LoopResult base t out i e) :
    LoopResult base s out (i + 1) e := by
  obtain ⟨a, start⟩ := first.path
  obtain ⟨b, rest⟩ := later.path
  refine ⟨⟨a ++ b, start.append rest⟩, later.resources, later.pc, ?_,
    later.pointer.trans first.pointer, later.stack.trans first.stack,
    first.frame.trans later.frame first.stack⟩
  change squareValue out =
    (bitsFromHigh e.value ((i + 1) + 1)).foldl (updatePower (copyValue s)) (squareValue s)
  rw [bitsFromHigh, List.foldl_cons, later.value, first.input, first.output]

theorem loop_for {base : Word} {e : ExponentWords} (s : State) (index : Nat) (range : index < 256)
    (resources : RoundResources base s e) (pc : s.pc = powerBase base + 0x7c#64)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index) :
    LoopResult base s (runRoundsFor e index s) index e := by
  induction index generalizing s with
  | zero =>
    rw [runRoundsFor]
    exact loop_zero (iteration resources pc 0 range counter)
  | succ i ih =>
    let after := roundResultFor e s (i + 1)
    have first := iteration resources pc (i + 1) range counter
    have nextPC : after.pc = powerBase base + 0x7c#64 := by simpa only [Nat.zero_lt_succ, if_true] using first.pc
    have nextCounter : after.readReg64 .x21 = BitVec.ofNat 64 i := first.counter (by omega)
    have later := ih after (by omega) first.resources nextPC nextCounter
    change LoopResult base s (runRoundsFor e i after) (i + 1) e
    exact loop_more first later

theorem loop {base : Word} (s : State) (index : Nat) (range : index < 255)
    (resources : RoundResources base s) (pc : s.pc = powerBase base + 0x7c#64)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index) :
    LoopResult base s (runRounds index s) index := by
  rw [runRounds_agrees]
  exact loop_for s index (by omega) resources pc counter

end Crypto.Kzg.FrInverse.ARM64
