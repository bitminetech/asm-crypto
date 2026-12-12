import Proofs.KzgFrPow.ARMRoundState

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 600000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.FrInverse (updatePower)
open Crypto.Kzg.FrInverse.ARM64 (examineBit decrement counter_latch written_limbs)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrMul (referenceValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.ARM64 (decodeAt fragment_replay checkStraightLine_permitted)

def acc (s : State) : Nat := (readLimbs s.mem (slot s 0).base).value
def original (s : State) : Nat := (readLimbs s.mem (slot s 32).base).value
def temporary (s : State) : Nat := (readLimbs s.mem (slot s 64).base).value

theorem memory_slot_value {s t : State} (sp : t.sp = s.sp) (memory : t.mem = s.mem) (off : Nat) :
    readLimbs t.mem (slot t off).base = readLimbs s.mem (slot s off).base := by
  simp only [slot, activeScratch, sp, memory]

def roundTest (e : ExponentWords) (s : State) (i : Nat) : State :=
  testedFor e .round (Product.square.result s) i

def skipCopy : Instr := .b 20

def afterBit (e : ExponentWords) (s : State) (i : Nat) : State :=
  if e.value.testBit i then execute skipCopy (Product.multiply.result (roundTest e s i))
  else squareCopied (roundTest e s i)

def roundLatch : List Instr := [decrement, .bCond .GE (-72#64)]

def iteration (e : ExponentWords) (s : State) (i : Nat) : State := runDecoded roundLatch (afterBit e s i)

theorem skip_copy_step (s : State) : execute skipCopy s = s.setPC (s.pc + 20#64) := rfl

theorem skip_copy_pure : PureOperation skipCopy where
  noAccess := by intro s; simp [skipCopy, dataAccesses]
  keepsMemory := by intro s; rw [skip_copy_step]; rfl
  projects := by intro s; cases s; rfl
  keepsPlatform := by intro s; cases s; rfl

structure BodyResult (base : Word) (e : ExponentWords) (s t : State) (i : Nat) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events t ∧ events.length ≤ 451
  state : RoundState base e t
  site : t.pc = base + 0xc0#64
  sp : t.sp = s.sp
  dest : t.readReg64 .x19 = s.readReg64 .x19
  exponent : t.readReg64 .x20 = s.readReg64 .x20
  index : t.readReg64 .x21 = BitVec.ofNat 64 i
  copiedBase : original t = original s
  value : acc t = updatePower (original s) (acc s) (e.value.testBit i)
  frame : ∀ a, ¬(activeScratch s).Contains a → t.mem.cells a = s.mem.cells a

attribute [local irreducible] Product.result squareCopied

structure RoundPrefix (base : Word) (e : ExponentWords) (s tested : State) (i : Nat) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events tested ∧ events.length = 227
  state : RoundState base e tested
  pc : tested.pc = base + (if e.value.testBit i then 0x9c#64 else 0xb0#64)
  sp : tested.sp = s.sp
  dest : tested.readReg64 .x19 = s.readReg64 .x19
  exponent : tested.readReg64 .x20 = s.readReg64 .x20
  index : tested.readReg64 .x21 = BitVec.ofNat 64 i
  baseValue : original tested = original s
  squareValue : temporary tested = referenceValue (acc s) (acc s)
  frame : ∀ a, ¬(activeScratch s).Contains a → tested.mem.cells a = s.mem.cells a

theorem round_prefix {base : Word} {e : ExponentWords} {s : State} {i : Nat}
    (r : RoundState base e s) (pc : s.pc = base + 0x7c#64)
    (range : i < 256) (count : s.readReg64 .x21 = BitVec.ofNat 64 i)
    (canonical : acc s < modulus) :
    RoundPrefix base e s (roundTest e s i) i := by
  let sq := Product.square.result s
  let tested := roundTest e s i
  obtain ⟨square, squareCount, squarePC, squareValue⟩ := Product.square.step r pc canonical
  have squareAt : sq.pc = base + 0x8c#64 := by
    change (Product.square.result s).pc = _
    rw [squarePC, pc, BitVec.add_assoc]
    rfl
  have sqCounter := square.index.trans count
  have inspect := BitSite.round.path_trace_for e squareAt square.state.code range sqCounter
    (square.state.exponent.readable i range) (square.state.exponent.literal i range) square.state.live
  have testedFrame : ControlFrame sq tested := (BitSite.round.frame_for e sq i).1
  have testedIndex : tested.readReg64 .x21 = BitVec.ofNat 64 i := (BitSite.round.frame_for e sq i).2.trans sqCounter
  have testedState := square.state.keep testedFrame
  have testedPC : tested.pc = base + (if e.value.testBit i then 0x9c#64 else 0xb0#64) := by
    change (testedFor e .round sq i).pc = _
    rw [show (testedFor e .round sq i).pc = _ from inspect.2.1, BitSite.next, squareAt, BitVec.add_assoc]
    cases e.value.testBit i <;> rfl
  have readOther := regionSlices_disjoint (activeScratch s) 32 32 64 32 r.memory.locals
    (by decide) (by change 96 ≤ 96; decide)
  obtain ⟨sqWords, sqMemory⟩ := square.memory
  have baseAtSquare : original sq = original s := congrArg Crypto.P256.ModAdd.Words.value
    (r.otherSlot 64 32 (by decide) (by decide) (fun a hit => readOther a ⟨hit.2, hit.1⟩) sqWords square.sp sqMemory)
  have baseAtTest : original tested = original s := (congrArg Crypto.P256.ModAdd.Words.value
    (memory_slot_value testedFrame.stack testedFrame.memory 32)).trans baseAtSquare
  have squareAtTest : temporary tested = referenceValue (acc s) (acc s) :=
    (congrArg Crypto.P256.ModAdd.Words.value (memory_slot_value testedFrame.stack testedFrame.memory 64)).trans squareValue
  have testCount : (decodedEvents (examineBit ++ [BitSite.round.instruction]) sq).length = 4 := by
    simp [decodedEvents, examineBit]
  have testSp : tested.sp = s.sp := testedFrame.stack.trans square.sp
  have testDest : tested.readReg64 .x19 = s.readReg64 .x19 := testedFrame.pointer.trans square.dest
  have testExp : tested.readReg64 .x20 = s.readReg64 .x20 := testedFrame.exponent.trans square.exponent
  have testMem : ∀ a, ¬(activeScratch s).Contains a → tested.mem.cells a = s.mem.cells a := by
    intro a beyond
    rw [testedFrame.memory]
    exact square.frame a beyond
  have before := square.path.append inspect.1
  refine ⟨⟨_, before, ?_⟩, testedState, testedPC, testSp, testDest, testExp, testedIndex,
    baseAtTest, squareAtTest, testMem⟩
  simp only [List.length_append, squareCount, testCount]

def afterTest (e : ExponentWords) (tested : State) (i : Nat) : State :=
  if e.value.testBit i then execute skipCopy (Product.multiply.result tested)
  else squareCopied tested

private theorem copied_acc (s : State) :
    acc (squareCopied s) = temporary s := by
  unfold acc temporary
  have raw : (squareCopied s).mem = Crypto.P256.ModAdd.ARM64.writeLimbs s.mem s.sp (squareWords s) := by unfold squareCopied; rfl
  have stack : (squareCopied s).sp = s.sp := by unfold squareCopied squareLoaded; rfl
  simp only [slot, activeScratch, Crypto.HMACSHA256.regionSlice, BitVec.add_zero, stack]
  rw [raw, written_limbs]
  rfl

private theorem zero_value {a b t : Nat} {bit : Bool}
    (square : t = referenceValue a a) (noMul : bit = false) : t = updatePower b a bit := by
  simpa only [updatePower, noMul, Bool.false_eq_true, if_false] using square

private theorem join_zero {base : Word} {e : ExponentWords} {s t out : State} {i : Nat}
    (pre : RoundPrefix base e s t i) (write : WrittenStep base e t out 0)
    (copyCount : write.events.length = 4) (whereCopy : out.pc = base + 0xc0#64)
    (keptBase : original out = original t) (accCopy : acc out = temporary t)
    (bit : e.value.testBit i = false) : BodyResult base e s out i := by
  obtain ⟨events, before, beforeCount⟩ := pre.path
  refine ⟨⟨_, before.append write.path, ?_⟩, write.state, whereCopy, write.sp.trans pre.sp,
    write.dest.trans pre.dest, write.exponent.trans pre.exponent, write.index.trans pre.index,
    keptBase.trans pre.baseValue, accCopy.trans (zero_value pre.squareValue bit), ?_⟩
  · simp only [List.length_append, beforeCount, copyCount]
    decide
  · intro a away
    have outside : ¬(activeScratch t).Contains a := by simpa [activeScratch, pre.sp] using away
    exact (write.frame a outside).trans (pre.frame a away)

private theorem after_test_zero {base : Word} {e : ExponentWords} {s tested : State} {i : Nat}
    (pre : RoundPrefix base e s tested i) (bit : e.value.testBit i = false) :
    BodyResult base e s (squareCopied tested) i := by
  have whereCopy : tested.pc = base + 0xb0#64 := by simpa [bit] using pre.pc
  obtain ⟨copied, copiedCount, copiedPC⟩ := copy_square_step pre.state whereCopy
  obtain ⟨words, copiedMem⟩ := copied.memory
  have baseApart := regionSlices_disjoint (activeScratch tested) 0 32 32 32 pre.state.memory.locals
    (by decide) (by change 64 ≤ 96; decide)
  have baseCopy : original (squareCopied tested) = original tested :=
    congrArg Crypto.P256.ModAdd.Words.value
      (pre.state.otherSlot 0 32 (by decide) (by decide) baseApart words copied.sp copiedMem)
  exact join_zero pre copied copiedCount copiedPC baseCopy (copied_acc tested) bit

private theorem one_value {a b old tmp orig : Nat} {bit : Bool}
    (math : old = referenceValue tmp orig) (square : tmp = referenceValue a a)
    (input : orig = b) (yes : bit = true) : old = updatePower b a bit := by
  simpa only [updatePower, yes, if_true, ← square, ← input] using math

private theorem join_one {base : Word} {e : ExponentWords} {s t times : State} {i : Nat}
    (pre : RoundPrefix base e s t i) (write : WrittenStep base e t times 0)
    (bound : write.events.length = 223) (position : times.pc = base + 0xac#64)
    (keptBase : original times = original t)
    (value : acc times = referenceValue (temporary t) (original t))
    (bit : e.value.testBit i = true) : BodyResult base e s (execute skipCopy times) i := by
  have skipBytes : decodeAt powerImage 0xac = some skipCopy := by decide +kernel
  have skipLive : (execute skipCopy times).status = .Running := by rw [skip_copy_step]; exact write.state.live
  have skip := pure_fetched skip_copy_pure position (by decide) skipBytes write.state.code
    write.state.live skipLive
  have skipFrame : ControlFrame times (execute skipCopy times) := by
    rw [skip_copy_step]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have copiedPC : (execute skipCopy times).pc = base + 0xc0#64 := by
    rw [skip_copy_step]
    change times.pc + 20#64 = _
    rw [position, BitVec.add_assoc]
    rfl
  obtain ⟨events, before, beforeCount⟩ := pre.path
  refine ⟨⟨_, before.append (write.path.append skip), ?_⟩, write.state.keep skipFrame, copiedPC,
    skipFrame.stack.trans (write.sp.trans pre.sp),
    skipFrame.pointer.trans (write.dest.trans pre.dest),
    skipFrame.exponent.trans (write.exponent.trans pre.exponent), write.index.trans pre.index,
    (congrArg Crypto.P256.ModAdd.Words.value
      (memory_slot_value skipFrame.stack skipFrame.memory 32)).trans (keptBase.trans pre.baseValue),
    (congrArg Crypto.P256.ModAdd.Words.value (memory_slot_value skipFrame.stack skipFrame.memory 0)).trans
      (one_value value pre.squareValue pre.baseValue bit), ?_⟩
  · simp only [List.length_append, List.length_singleton, beforeCount, bound]
    decide
  · intro a away
    have outside : ¬(activeScratch t).Contains a := by simpa [activeScratch, pre.sp] using away
    rw [skipFrame.memory]
    exact (write.frame a outside).trans (pre.frame a away)

private theorem after_test_one {base : Word} {e : ExponentWords} {s tested : State} {i : Nat}
    (pre : RoundPrefix base e s tested i) (baseCanonical : original s < modulus)
    (bit : e.value.testBit i = true) :
    BodyResult base e s (execute skipCopy (Product.multiply.result tested)) i := by
  have whereMul : tested.pc = base + 0x9c#64 := by simpa [bit] using pre.pc
  have bound : original tested < modulus := pre.baseValue ▸ baseCanonical
  obtain ⟨multiplied, multiplyCount, multiplyPC, multiplyValue⟩ := Product.multiply.step pre.state whereMul bound
  let times := Product.multiply.result tested
  have position : times.pc = base + 0xac#64 := by
    change (Product.multiply.result tested).pc = _
    rw [multiplyPC, whereMul, BitVec.add_assoc]
    rfl
  obtain ⟨words, copiedMem⟩ := multiplied.memory
  have baseApart := regionSlices_disjoint (activeScratch tested) 0 32 32 32 pre.state.memory.locals
    (by decide) (by change 64 ≤ 96; decide)
  have baseCopy : original times = original tested := congrArg Crypto.P256.ModAdd.Words.value
    (pre.state.otherSlot 0 32 (by decide) (by decide) baseApart words multiplied.sp copiedMem)
  exact join_one pre multiplied multiplyCount position baseCopy multiplyValue bit

theorem after_test {base : Word} {e : ExponentWords} {s tested : State} {i : Nat}
    (pre : RoundPrefix base e s tested i) (baseCanonical : original s < modulus) :
    BodyResult base e s (afterTest e tested i) i := by
  cases bit : e.value.testBit i
  · simpa only [afterTest, bit, Bool.false_eq_true, if_false] using after_test_zero pre bit
  · simpa only [afterTest, bit, if_true] using after_test_one pre baseCanonical bit

theorem iteration_body {base : Word} {e : ExponentWords} {s : State} {i : Nat}
    (r : RoundState base e s) (pc : s.pc = base + 0x7c#64)
    (range : i < 256) (count : s.readReg64 .x21 = BitVec.ofNat 64 i)
    (canonical : acc s < modulus) (baseCanonical : original s < modulus) :
    BodyResult base e s (afterBit e s i) i :=
  after_test (round_prefix r pc range count canonical) baseCanonical

end Crypto.Kzg.FrPow.ARM64
