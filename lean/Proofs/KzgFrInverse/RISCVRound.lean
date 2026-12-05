import Proofs.KzgFrInverse.RISCVRoundProduct

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Kzg.FrPow (ExponentWords inverseWords)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations)
open EthLib.Cryptography.Bls (Fr)

def squared (s : CPU) : CPU := ProductSite.square.result s
def inspected (s : CPU) : CPU := run (readExponent .round) (squared s)
def selected (s : CPU) (bit : Bool) : CPU :=
  if bit then ProductSite.multiply.result (inspected s) else inspected s

def afterRound (s : CPU) (bit : Bool) : CPU := runLatch TestSite.round.displacement (selected s bit)

def beforeLatchEvents (s : CPU) (bit : Bool) : List (List Access) :=
  (ProductSite.square.events s ++ observations (readExponent .round) (squared s)) ++
    (if bit then ProductSite.multiply.events (inspected s) else [])

def roundEvents (s : CPU) (bit : Bool) : List (List Access) :=
  beforeLatchEvents s bit ++ observations TestSite.round.latch (selected s bit)

structure RoundReady (base : Addr) (s : CPU) (i : Fin 256) (e : ExponentWords := inverseWords) : Prop where
  square : RoundProductReady .square base s
  exponent : ExponentLoaded (squared s) e
  readable : (squared s).mem.canRead (tableAddress (squared s) i.val) 8 = true
  aligned : (tableAddress (squared s) i.val).toNat % 8 = 0
  multiply : e.value.testBit i.val = true → RoundProductReady .multiply base (inspected s)

structure BeforeRoundLatch (base : Addr) (s t : CPU) (i : Fin 256) (a accumulatorValue : Fr) (e : ExponentWords := inverseWords) : Prop where
  path : LinkedReplay base s (beforeLatchEvents s (e.value.testBit i.val)) t
  pc : t.pc = powerBase base + 0xac#64
  stack : t.reg 2#5 = s.reg 2#5
  destination : t.reg 9#5 = s.reg 9#5
  exponent : t.reg 18#5 = s.reg 18#5
  count : t.reg 19#5 = s.reg 19#5
  value : (readLimbs t.mem (accumulator t)).value =
    encodeValue (if e.value.testBit i.val then (accumulatorValue * accumulatorValue) * a else
      accumulatorValue * accumulatorValue)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem RoundReady.before_latch {e : ExponentWords} {base : Addr} {s : CPU} {i : Fin 256} (ready : RoundReady base s i e)
    (a current : Fr) (count : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (word : (readLimbs s.mem (accumulator s)).value = encodeValue current)
    (input : (readLimbs (inspected s).mem (copyAddress (inspected s))).value = encodeValue a) :
    BeforeRoundLatch base s (selected s (e.value.testBit i.val)) i a current e := by
  have right : (readLimbs s.mem (s.reg 2#5 + ProductSite.square.rightOffset)).value = encodeValue current := by
    change (readLimbs s.mem (s.reg 2#5 + 0#64)).value = _
    rw [BitVec.add_zero]
    exact word
  have sq := ready.square.retire current current word right
  have squareExec := sq.path
  have toTest : (squared s).pc = powerBase base + BitVec.ofNat 64 TestSite.round.offset := sq.registers.pc
  have index : (squared s).reg 19#5 = BitVec.ofNat 64 i.val := sq.registers.counter.trans count
  have testExec := TestSite.round.replay toTest sq.code (squareExec.keeps_exec ready.square.powerExec)
    i index ready.readable ready.aligned
  have first := squareExec.append testExec
  have tested := read_exponent_effect .round (squared s) i index ready.exponent
  have sp : (inspected s).reg 2#5 = (squared s).reg 2#5 :=
    TestSite.round.control_keeps _ _ (by decide)
  have dst : (inspected s).reg 9#5 = s.reg 9#5 :=
    (TestSite.round.control_keeps _ _ (by decide)).trans sq.registers.destination
  have exp : (inspected s).reg 18#5 = s.reg 18#5 :=
    (TestSite.round.control_keeps _ _ (by decide)).trans sq.registers.exponent
  have cnt : (inspected s).reg 19#5 = s.reg 19#5 := tested.2.1.trans sq.registers.counter
  have numeric : (readLimbs (inspected s).mem (accumulator (inspected s))).value = encodeValue (current * current) := by
    have memory : (inspected s).mem = (squared s).mem := tested.2.2
    have address : accumulator (inspected s) = accumulator (squared s) := sp
    rw [memory, address]
    exact sq.output
  cases bit : e.value.testBit i.val
  · have pc : (inspected s).pc = powerBase base + 0xac#64 := by
      have atSite : (inspected s).pc = TestSite.round.next ((squared s).pc + 12#64)
          (e.value.testBit i.val) := tested.1
      rw [atSite, bit, toTest]
      simp only [TestSite.next, Bool.false_eq_true, if_false, BitVec.add_assoc]
      rfl
    simp only [selected, bit, Bool.false_eq_true, if_false]
    refine ⟨?_, pc, sp.trans sq.registers.stack, dst, exp, cnt, by simpa only [bit, Bool.false_eq_true, if_false] using numeric⟩
    simpa only [beforeLatchEvents, bit, Bool.false_eq_true, if_false, List.append_nil] using first
  · have mul := ready.multiply bit
    have rightOperand : (readLimbs (inspected s).mem ((inspected s).reg 2#5 + ProductSite.multiply.rightOffset)).value =
        encodeValue a := input
    have result := mul.retire (current * current) a numeric rightOperand
    have rest := result.path
    simp only [selected, bit, if_true]
    refine ⟨?_, result.registers.pc,
      result.registers.stack.trans (sp.trans sq.registers.stack),
      result.registers.destination.trans dst, result.registers.exponent.trans exp, result.registers.counter.trans cnt,
      by simpa only [bit, if_true] using result.output⟩
    simpa only [beforeLatchEvents, bit, if_true] using first.append rest

end Crypto.Kzg.FrInverse.RISCV64
