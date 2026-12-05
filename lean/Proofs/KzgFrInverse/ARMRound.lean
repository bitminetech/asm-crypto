import Proofs.KzgFrInverse.ARMIteration

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrMul (referenceValue)

def squareValue (s : State) : Nat := (readLimbs s.mem s.sp).value
def copyValue (s : State) : Nat := (readLimbs s.mem (s.sp + 32#64)).value

def choseMultiplyFor (e : ExponentWords) (s : State) (index : Nat) : State :=
  let examined := testedFor e .round (ProductSite.square.result s) index
  if e.value.testBit index then ProductSite.multiply.result examined else examined

def roundResultFor (e : ExponentWords) (s : State) (index : Nat) : State :=
  runDecoded roundLatch (choseMultiplyFor e s index)

abbrev choseMultiply := choseMultiplyFor inverseWords
def roundResult := roundResultFor inverseWords

structure BeforeLatch (base : Word) (s t : State) (index : Nat) (e : ExponentWords := inverseWords) : Prop where
  run : ∃ events, LinkedExecution (imageAt base) s events t
  after : RoundResources base t e
  pc : t.pc = powerBase base + 0xac#64
  register : t.readReg64 .x21 = s.readReg64 .x21
  destination : t.readReg64 .x19 = s.readReg64 .x19
  stack : t.sp = s.sp
  input : copyValue t = copyValue s
  frame : AccumulatorFrame s t
  output : squareValue t = updatePower (copyValue s) (squareValue s) (e.value.testBit index)

structure Squared (base : Word) (s t : State) (e : ExponentWords := inverseWords) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events t
  resources : RoundResources base t e
  pc : t.pc = powerBase base + 0x8c#64
  destination : t.readReg64 .x19 = s.readReg64 .x19
  counter : t.readReg64 .x21 = s.readReg64 .x21
  stack : t.sp = s.sp
  input : copyValue t = copyValue s
  frame : AccumulatorFrame s t
  value : squareValue t = referenceValue (squareValue s) (squareValue s)

theorem at_round_bit {base : Word} {s : State} {e : ExponentWords} (resources : RoundResources base s e)
    (atSquare : s.pc = powerBase base + 0x7c#64) : Squared base s (ProductSite.square.result s) e := by
  obtain ⟨path, after, pc, sp, dest, counter, input, value⟩ := resources.after_product .square atSquare
  refine ⟨path, after, ?_, dest, counter, sp, input, product_writes_accumulator resources .square atSquare, ?_⟩
  · rw [pc, atSquare, BitVec.add_assoc]
    rfl
  · have offset : ProductSite.square.rightOffset.zeroExtend 64 = 0#64 := rfl
    rw [offset, BitVec.add_zero] at value
    exact value

structure Tested {base : Word} (s t out : State) (index : Nat) (e : ExponentWords := inverseWords) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events out
  resources : RoundResources base out e
  pc : out.pc = BitSite.next .round t.pc (e.value.testBit index)
  destination : out.readReg64 .x19 = s.readReg64 .x19
  counter : out.readReg64 .x21 = s.readReg64 .x21
  stack : out.sp = s.sp
  input : copyValue out = copyValue s
  frame : AccumulatorFrame s out
  value : squareValue out = referenceValue (squareValue s) (squareValue s)

set_option maxRecDepth 8192 in
theorem inspected {base : Word} {s t : State} {e : ExponentWords} (squared : Squared base s t e)
    (index : Nat) (range : index < 256) (counter : s.readReg64 .x21 = BitVec.ofNat 64 index) :
    Tested (base := base) s t (testedFor e .round t index) index e := by
  have within : index < 256 := by omega
  have x21 := squared.counter.trans counter
  obtain ⟨testPath, pc, _, _⟩ := BitSite.path_trace_for e .round squared.pc squared.resources.powerCode
    within x21 (squared.resources.exponent.readable index within)
    (squared.resources.exponent.literal index within) squared.resources.live
  obtain ⟨a, start⟩ := squared.path
  let b := Crypto.HMACSHA256.ARM64.decodedEvents (examineBit ++ [BitSite.round.instruction]) t
  let mid := testedFor e .round t index
  have frame := BitSite.frame_for e .round t index
  have stable : ControlFrame t mid := frame.1
  have input : copyValue mid = copyValue t := by
    change (readLimbs mid.mem (mid.sp + 32#64)).value = _
    rw [stable.memory, stable.stack]
    rfl
  have value : squareValue mid = squareValue t := by
    change (readLimbs mid.mem mid.sp).value = _
    rw [stable.memory, stable.stack]
    rfl
  refine ⟨⟨a ++ b, start.append testPath⟩, squared.resources.after_control stable,
    pc, stable.pointer.trans squared.destination, frame.2.trans squared.counter,
    stable.stack.trans squared.stack, input.trans squared.input, ?_, value.trans squared.value⟩
  intro p outside
  rw [stable.memory]
  exact squared.frame p outside

set_option maxRecDepth 8192 in
theorem finish_choice {base : Word} {s t out : State} {index : Nat} {e : ExponentWords}
    (checked : Tested (base := base) s t out index e) (pc : t.pc = powerBase base + 0x8c#64) :
    BeforeLatch base s (if e.value.testBit index then ProductSite.multiply.result out else out) index e := by
  cases bit : e.value.testBit index
  · have atLatch : out.pc = powerBase base + 0xac#64 := by
      rw [checked.pc]
      simp only [BitSite.next, bit, Bool.false_eq_true, if_false, pc, BitVec.add_assoc]
      rfl
    rw [if_neg (by decide : false ≠ true)]
    refine ⟨checked.path, checked.resources, atLatch, checked.counter, checked.destination, checked.stack, checked.input, checked.frame, ?_⟩
    simpa only [updatePower, bit, Bool.false_eq_true, if_false] using checked.value
  · have atMultiply : out.pc = powerBase base + BitVec.ofNat 64 ProductSite.multiply.prepareOffset := by
      rw [checked.pc]
      simp only [BitSite.next, bit, if_true, pc, BitVec.add_assoc]
      rfl
    obtain ⟨⟨a, enter⟩, after, ret, stack, dest, count, copy, numeric⟩ :=
      checked.resources.after_product .multiply atMultiply
    obtain ⟨b, testedPath⟩ := checked.path
    rw [if_pos rfl]
    refine ⟨⟨b ++ a, testedPath.append enter⟩, after, ?_, count.trans checked.counter,
      dest.trans checked.destination, stack.trans checked.stack, copy.trans checked.input,
      checked.frame.trans (product_writes_accumulator checked.resources .multiply atMultiply) checked.stack, ?_⟩
    · rw [ret, atMultiply, BitVec.add_assoc]
      rfl
    · simp only [updatePower, bit, if_true]
      exact numeric.trans (congrArg₂ referenceValue checked.value checked.input)

theorem products {base : Word} {s : State} {e : ExponentWords} (resources : RoundResources base s e)
    (atSquare : s.pc = powerBase base + 0x7c#64) (index : Nat) (range : index < 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index) :
    BeforeLatch base s (choseMultiplyFor e s index) index e := by
  have squared := at_round_bit resources atSquare
  have checked := inspected squared index range counter
  exact finish_choice checked squared.pc

end Crypto.Kzg.FrInverse.ARM64
