import Proofs.KzgFrInverse.ARMLoop
import Proofs.KzgFrInverse.ARMPublicLatch
import Proofs.KzgFrInverse.ARMPublicProduct

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

private theorem ProductSite.exponent_preserved (site : ProductSite) {base : Word} {s : State}
    (resources : RoundResources base s) (atSite : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset) :
    (site.result s).readReg64 .x20 = s.readReg64 .x20 := by
  obtain ⟨_, _, _, _, _, _, stable⟩ := site.serial_product s (powerBase base) atSite
    (resources.productMemory.operands site atSite)
  exact stable 1

structure PairedProducts {base : Word} (originalS originalT s t : State) (index : Nat) : Prop where
  samePath : ∃ events, events.length ≤ 448 ∧ LinkedExecution (imageAt base) originalS events s ∧ LinkedExecution (imageAt base) originalT events t
  left : BeforeLatch base originalS s index
  right : BeforeLatch base originalT t index
  exponent : s.readReg64 .x20 = t.readReg64 .x20

set_option maxRecDepth 8192 in
private theorem choose_pair {base : Word} {s t squareS squareT bitS bitT : State} {i : Nat}
    (testS : Tested (base := base) s squareS bitS i) (testT : Tested (base := base) t squareT bitT i)
    (pcS : squareS.pc = powerBase base + 0x8c#64) (pcT : squareT.pc = powerBase base + 0x8c#64)
    (path : ∃ events, events.length ≤ 226 ∧ LinkedExecution (imageAt base) s events bitS ∧ LinkedExecution (imageAt base) t events bitT)
    (stack : s.sp = t.sp) (table : bitS.readReg64 .x20 = bitT.readReg64 .x20) :
    PairedProducts (base := base) s t
      (if inverseExponent.testBit i then ProductSite.multiply.result bitS else bitS)
      (if inverseExponent.testBit i then ProductSite.multiply.result bitT else bitT) i := by
  have afterS := finish_choice testS pcS
  have afterT := finish_choice testT pcT
  cases bit : inverseExponent.testBit i
  · simp only [bit, Bool.false_eq_true, if_false] at afterS afterT ⊢
    obtain ⟨events, count, left, right⟩ := path
    exact ⟨⟨events, by omega, left, right⟩, afterS, afterT, table⟩
  · have mulSite (square tested : State) (one : tested.pc = BitSite.next .round square.pc (inverseExponent.testBit i))
        (head : square.pc = powerBase base + 0x8c#64) :
      tested.pc = powerBase base + BitVec.ofNat 64 ProductSite.multiply.prepareOffset := by
      rw [one]
      simp only [BitSite.next, bit, if_true, head, BitVec.add_assoc]
      rfl
    have ms := mulSite squareS bitS testS.pc pcS
    have mt := mulSite squareT bitT testT.pc pcT
    have sameStack := testS.stack.trans (stack.trans testT.stack.symm)
    obtain ⟨a, count, left, right⟩ := path
    obtain ⟨b, mulCount, mulS, mulT⟩ := ProductSite.paired .multiply ms mt testS.resources testT.resources sameStack
    have fromS := ProductSite.exponent_preserved .multiply testS.resources ms
    have fromT := ProductSite.exponent_preserved .multiply testT.resources mt
    simp only [bit, if_true] at afterS afterT ⊢
    have budget : (a ++ b).length ≤ 448 := by rw [List.length_append, mulCount]; omega
    exact ⟨⟨a ++ b, budget, left.append mulS, right.append mulT⟩, afterS, afterT, fromS.trans (table.trans fromT.symm)⟩

attribute [local irreducible] ProductSite.result

private theorem square_pair {base : Word} {s t : State} (i : Fin 255)
    (pcS : s.pc = powerBase base + 0x7c#64) (pcT : t.pc = powerBase base + 0x7c#64)
    (left : RoundResources base s) (right : RoundResources base t)
    (stack : s.sp = t.sp) (table : s.readReg64 .x20 = t.readReg64 .x20)
    (indexS : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (indexT : t.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    PairedProducts (base := base) s t (choseMultiply s i.val) (choseMultiply t i.val) i.val := by
  let a := ProductSite.square.result s
  let b := ProductSite.square.result t
  have aq := at_round_bit left pcS
  have bq := at_round_bit right pcT
  have ta := inspected aq i.val i.isLt indexS
  have tb := inspected bq i.val i.isLt indexT
  have expA : a.readReg64 .x20 = s.readReg64 .x20 := ProductSite.exponent_preserved .square left pcS
  have expB : b.readReg64 .x20 = t.readReg64 .x20 := ProductSite.exponent_preserved .square right pcT
  have data := expA.trans (table.trans expB.symm)
  have same := aq.stack.trans (stack.trans bq.stack.symm)
  have indexA := aq.counter.trans indexS
  have indexB := bq.counter.trans indexT
  obtain ⟨x, countX, firstS, firstT⟩ := ProductSite.paired .square pcS pcT left right stack
  obtain ⟨y, countY, testedS, testedT⟩ := BitSite.paired_test .round ⟨i.val, by have := i.isLt; omega⟩
    aq.pc bq.pc aq.resources.powerCode bq.resources.powerCode same data indexA indexB
    aq.resources.exponent bq.resources.exponent aq.resources.live bq.resources.live
  have afterS := (BitSite.frame .round a i.val).1.exponent
  have afterT := (BitSite.frame .round b i.val).1.exponent
  have limit : (x ++ y).length ≤ 226 := by rw [List.length_append, countX, countY]
  exact choose_pair ta tb aq.pc bq.pc ⟨x ++ y, limit, firstS.append testedS, firstT.append testedT⟩ stack
    (afterS.trans (data.trans afterT.symm))

structure PairedIteration {base : Word} (s t nextS nextT : State) (index : Nat) : Prop where
  path : ∃ events, events.length ≤ 450 ∧ LinkedExecution (imageAt base) s events nextS ∧ LinkedExecution (imageAt base) t events nextT
  left : IterationResult base s nextS index
  right : IterationResult base t nextT index
  table : nextS.readReg64 .x20 = nextT.readReg64 .x20
  stack : nextS.sp = nextT.sp

theorem paired_iteration {base : Word} {s t : State} (i : Fin 255)
    (pcS : s.pc = powerBase base + 0x7c#64) (pcT : t.pc = powerBase base + 0x7c#64)
    (left : RoundResources base s) (right : RoundResources base t)
    (stack : s.sp = t.sp) (table : s.readReg64 .x20 = t.readReg64 .x20)
    (indexS : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (indexT : t.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    PairedIteration (base := base) s t (roundResult s i.val) (roundResult t i.val) i.val := by
  let lastS := choseMultiply s i.val
  let lastT := choseMultiply t i.val
  have steps := square_pair i pcS pcT left right stack table indexS indexT
  obtain ⟨a, lenA, mainS, mainT⟩ := steps.samePath
  obtain ⟨b, lenB, tailS, tailT⟩ := LatchSite.paired .round ⟨i.val, by have := i.isLt; omega⟩
    steps.left.pc steps.right.pc (steps.left.stack.trans (stack.trans steps.right.stack.symm))
    (steps.left.register.trans indexS) (steps.right.register.trans indexT)
    steps.left.after.powerCode steps.right.after.powerCode steps.left.after.live steps.right.after.live
  have outS := iteration left pcS i.val i.isLt indexS
  have outT := iteration right pcT i.val i.isLt indexT
  have frameS : ControlFrame lastS (roundResult s i.val) := latch_frame lastS 52
  have frameT : ControlFrame lastT (roundResult t i.val) := latch_frame lastT 52
  have limit : (a ++ b).length ≤ 450 := by rw [List.length_append, lenB]; omega
  exact ⟨⟨a ++ b, limit, mainS.append tailS, mainT.append tailT⟩, outS, outT,
    frameS.exponent.trans (steps.exponent.trans frameT.exponent.symm), outS.stack.trans (stack.trans outT.stack.symm)⟩

end Crypto.Kzg.FrInverse.ARM64
