import Proofs.KzgFrPow.ARMIteration
import Proofs.KzgFrInverse.PowBits

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Kzg.FrInverse (updatePower bitsFromHigh)
open Crypto.Kzg.FrInverse.ARM64 (counter_latch)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrMul (referenceValue)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)

structure IterationResult (base : Word) (e : ExponentWords) (s t : State) (i : Nat) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events t ∧ events.length ≤ 453
  state : RoundState base e t
  site : t.pc = base + (if i = 0 then 0xc8#64 else 0x7c#64)
  sp : t.sp = s.sp
  dest : t.readReg64 .x19 = s.readReg64 .x19
  exponent : t.readReg64 .x20 = s.readReg64 .x20
  input : original t = original s
  value : acc t = updatePower (original s) (acc s) (e.value.testBit i)
  next : 0 < i → t.readReg64 .x21 = BitVec.ofNat 64 (i - 1)
  frame : ∀ a, ¬(activeScratch s).Contains a → t.mem.cells a = s.mem.cells a

private theorem round_latch_fetched : checkStraightLine powerImage 0xc0 roundLatch = true := by decide +kernel

theorem BodyResult.latch {base : Word} {e : ExponentWords} {s t : State} {i : Nat}
    (round : BodyResult base e s t i) (range : i < 256) :
    IterationResult base e s (runDecoded roundLatch t) i := by
  let out := runDecoded roundLatch t
  obtain ⟨events, before, beforeBound⟩ := round.path
  obtain ⟨progress, counter, _, status⟩ := counter_latch t ⟨i, range⟩ 72 round.index
  have done : out.status = .Running := status.trans round.state.live
  obtain ⟨tail, path⟩ := fragment_replay round_latch_fetched round.site round.state.code done
  have taken := replay_linked (imageAt := imageAt base) (routine := Image.power) path
    (checkStraightLine_permitted round_latch_fetched)
  have frame : ControlFrame t out := latch_frame t 72
  have count : tail.length = 2 := path.event_count
  refine ⟨⟨events ++ tail, before.append taken, by simp only [List.length_append, count]; omega⟩,
    round.state.keep frame, ?_, frame.stack.trans round.sp, frame.pointer.trans round.dest,
    frame.exponent.trans round.exponent,
    ?_, ?_, ?_, ?_⟩
  · change out.pc = _ at progress
    by_cases h : i = 0
    · rw [progress, if_neg (by change ¬0 < i; omega), if_pos h, round.site, BitVec.add_assoc]
      rfl
    · rw [progress, if_pos (by change 0 < i; omega), if_neg h, round.site,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
      rfl
  · exact (congrArg Crypto.P256.ModAdd.Words.value (memory_slot_value frame.stack frame.memory 32)).trans round.copiedBase
  · exact (congrArg Crypto.P256.ModAdd.Words.value (memory_slot_value frame.stack frame.memory 0)).trans round.value
  · intro positive
    change out.readReg64 .x21 = _ at counter
    rw [counter, round.index]
    have add : i - 1 + 1 = i := by omega
    exact (congrArg (· - 1#64) (congrArg (BitVec.ofNat 64) add).symm).trans
      (by rw [BitVec.ofNat_add, BitVec.add_sub_cancel])
  · intro a away
    rw [frame.memory]
    exact round.frame a away

def runRounds (e : ExponentWords) : Nat → State → State
  | 0, s => iteration e s 0
  | n + 1, s => runRounds e n (iteration e s (n + 1))

structure LoopResult (base : Word) (e : ExponentWords) (s t : State) (i : Nat) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events t ∧ events.length ≤ 453 * (i + 1)
  state : RoundState base e t
  site : t.pc = base + 0xc8#64
  sp : t.sp = s.sp
  dest : t.readReg64 .x19 = s.readReg64 .x19
  value : acc t = (bitsFromHigh e.value (i + 1)).foldl (updatePower (original s)) (acc s)
  frame : ∀ a, ¬(activeScratch s).Contains a → t.mem.cells a = s.mem.cells a

private theorem loop_step {base : Word} {e : ExponentWords} {s t out : State} {i : Nat}
    (first : IterationResult base e s t (i + 1)) (later : LoopResult base e t out i) :
    LoopResult base e s out (i + 1) := by
  obtain ⟨a, before, aBound⟩ := first.path
  obtain ⟨b, after, bBound⟩ := later.path
  refine ⟨⟨a ++ b, before.append after, by rw [List.length_append]; omega⟩,
    later.state, later.site, later.sp.trans first.sp, later.dest.trans first.dest, ?_, ?_⟩
  · change acc out = (bitsFromHigh e.value ((i + 1) + 1)).foldl (updatePower (original s)) (acc s)
    rw [bitsFromHigh, List.foldl_cons, later.value, first.input, first.value]
  · intro p away
    have stillAway : ¬(activeScratch t).Contains p := by simpa [activeScratch, first.sp] using away
    exact (later.frame p stillAway).trans (first.frame p away)

theorem updated_canonical (original acc : Nat) (bit : Bool) :
    updatePower original acc bit < modulus := by
  have canonical (a b : Nat) : referenceValue a b < modulus := Nat.mod_lt _ (by decide)
  unfold updatePower
  split <;> apply canonical

theorem run_rounds {base : Word} {e : ExponentWords} (s : State) (i : Nat) (range : i < 256)
    (r : RoundState base e s) (pc : s.pc = base + 0x7c#64)
    (count : s.readReg64 .x21 = BitVec.ofNat 64 i)
    (canonical : acc s < modulus) (baseCanonical : original s < modulus) :
    LoopResult base e s (runRounds e i s) i := by
  induction i generalizing s with
  | zero =>
    have first := (iteration_body r pc range count canonical baseCanonical).latch range
    rw [runRounds]
    obtain ⟨events, path, bound⟩ := first.path
    exact ⟨⟨events, path, bound⟩, first.state, first.site, first.sp, first.dest, first.value, first.frame⟩
  | succ i ih =>
    let after := iteration e s (i + 1)
    have first : IterationResult base e s after (i + 1) :=
      (iteration_body r pc range count canonical baseCanonical).latch range
    have nextPC : after.pc = base + 0x7c#64 := by simpa using first.site
    have nextCount : after.readReg64 .x21 = BitVec.ofNat 64 i := first.next (by omega)
    have nextCanonical : acc after < modulus := first.value.symm ▸ updated_canonical _ _ _
    have incoming : original after < modulus := first.input.symm ▸ baseCanonical
    have rest := ih after (by omega) first.state nextPC nextCount nextCanonical incoming
    exact loop_step first rest

end Crypto.Kzg.FrPow.ARM64
