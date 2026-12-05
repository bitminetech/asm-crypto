import Proofs.KzgFrInverse.RISCVRoundResources

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

private theorem latch_keeps (site : TestSite) (s : CPU) (r : Reg) (outside : r ≠ 19#5) :
    (runLatch site.displacement s).reg r = s.reg r := by
  apply run_keeps_register site.latch
  have regs : site.latch.map Crypto.X25519.Invert.RISCV64.Op.registerTarget = [some 19#5, none] := by
    cases site <;> decide +kernel
  have all : (site.latch.map Crypto.X25519.Invert.RISCV64.Op.registerTarget).all (· != some r) = true := by
    rw [regs]
    simp [Ne.symm outside]
  simpa only [List.all_map, Function.comp_def] using all

def RoundFrame (s t : CPU) : Prop :=
  ∀ p, ¬(roundStack s).Contains p → t.mem.cells p = s.mem.cells p

theorem RoundFrame.trans {s t u : CPU} (left : RoundFrame s t) (right : RoundFrame t u)
    (same : t.reg 2#5 = s.reg 2#5) : RoundFrame s u := by
  have region : roundStack t = roundStack s :=
    congrArg (fun p => (⟨p - 80#64, 144⟩ : Crypto.Baseline.Region)) same
  intro p outside
  exact (right p (region.symm ▸ outside)).trans (left p outside)

structure RoundState (base : Addr) (s t : CPU) (i : Fin 256) (a current : Fr) : Prop where
  trace : LinkedReplay base s (roundEvents s (inverseExponent.testBit i.val)) t
  resources : RoundResources base t
  frame : RoundFrame s t
  pc : t.pc = powerBase base + (if i.val = 0 then 0xb2#64 else 0x80#64)
  stack : t.reg 2#5 = s.reg 2#5
  destination : t.reg 9#5 = s.reg 9#5
  exponentPtr : t.reg 18#5 = s.reg 18#5
  atLatch : (selected s (inverseExponent.testBit i.val)).pc = powerBase base + 0xac#64
  count : t.reg 19#5 = BitVec.ofNat 64 i.val - 1#64
  input : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  value : (readLimbs t.mem (accumulator t)).value =
    encodeValue (if inverseExponent.testBit i.val then (current * current) * a else current * current)

private theorem same_memory_at_copy {s t : CPU} (mem : t.mem = s.mem) (stack : t.reg 2#5 = s.reg 2#5) :
    readLimbs t.mem (copyAddress t) = readLimbs s.mem (copyAddress s) := by
  rw [mem, show copyAddress t = copyAddress s from congrArg (· + 32#64) stack]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem RoundResources.step {base : Addr} {s : CPU} (resources : RoundResources base s)
    (pc : s.pc = powerBase base + 0x80#64) (i : Fin 256) (a current : Fr)
    (idx : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (input : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (value : (readLimbs s.mem (accumulator s)).value = encodeValue current) :
    RoundState base s (afterRound s (inverseExponent.testBit i.val)) i a current := by
  have square := resources.product .square pc
  have arg : (readLimbs s.mem (s.reg 2#5 + ProductSite.square.rightOffset)).value = encodeValue current := by
    change (readLimbs s.mem (s.reg 2#5 + 0#64)).value = _
    rw [BitVec.add_zero]
    exact value
  have sq := square.retire current current value arg
  have afterSquare : RoundResources base (squared s) := resources.after_product sq pc
  have grant := afterSquare.exponent_access i
  have counted := sq.registers.counter.trans idx
  have bit := read_exponent_effect .round (squared s) i counted afterSquare.exponent
  have memBit : (inspected s).mem = (squared s).mem := bit.2.2
  have spBit : (inspected s).reg 2#5 = (squared s).reg 2#5 := TestSite.round.control_keeps _ _ (by decide)
  have expBit : (inspected s).reg 18#5 = (squared s).reg 18#5 := TestSite.round.control_keeps _ _ (by decide)
  have afterTest := afterSquare.after_control memBit spBit expBit
  have copy : (readLimbs (inspected s).mem (copyAddress (inspected s))).value = encodeValue a := by
    rw [same_memory_at_copy memBit spBit, squared, sq.keeps_copy pc resources.memory.frame]
    exact input
  have atMul (set : inverseExponent.testBit i.val = true) :
      (inspected s).pc = powerBase base + BitVec.ofNat 64 ProductSite.multiply.prepareOffset := by
    have seen : (inspected s).pc = TestSite.round.next ((squared s).pc + 12#64) (inverseExponent.testBit i.val) := bit.1
    rw [seen, set, show (squared s).pc = powerBase base + 0x8a#64 from sq.registers.pc]
    simp only [TestSite.next, if_true, BitVec.add_assoc]
    rfl
  have ready : RoundReady base s i :=
    ⟨square, afterSquare.exponent, grant.1, grant.2, fun yes => afterTest.product .multiply (atMul yes)⟩
  let before := selected s (inverseExponent.testBit i.val)
  have middle : BeforeRoundLatch base s before i a current := ready.before_latch a current idx value copy
  have testFrame : RoundFrame s (inspected s) := by
    intro p outside
    rw [memBit]
    exact sq.outside_round pc resources.memory.frame p outside
  have selectedEvidence : RoundResources base before ∧
      (readLimbs before.mem (copyAddress before)).value = encodeValue a ∧ RoundFrame s before := by
    cases chosen : inverseExponent.testBit i.val
    · change RoundResources base (selected s (inverseExponent.testBit i.val)) ∧
        (readLimbs (selected s (inverseExponent.testBit i.val)).mem (copyAddress (selected s (inverseExponent.testBit i.val)))).value = _ ∧ RoundFrame s (selected s (inverseExponent.testBit i.val))
      simpa only [selected, chosen, Bool.false_eq_true, if_false] using And.intro afterTest (And.intro copy testFrame)
    · have readyMul := ready.multiply chosen
      have squareValue : (readLimbs (inspected s).mem (accumulator (inspected s))).value = encodeValue (current * current) := by
        have cursor : accumulator (inspected s) = accumulator (squared s) := spBit
        rw [memBit, cursor]
        exact sq.output
      have mul := readyMul.retire (current * current) a squareValue copy
      have afterMul := afterTest.after_product mul (atMul chosen)
      have copyMul : (readLimbs (ProductSite.multiply.result (inspected s)).mem
          (copyAddress (ProductSite.multiply.result (inspected s)))).value = encodeValue a := by
        rw [mul.keeps_copy (atMul chosen) afterTest.memory.frame]
        exact copy
      have mulFrame : RoundFrame s (ProductSite.multiply.result (inspected s)) :=
        testFrame.trans (mul.outside_round (atMul chosen) afterTest.memory.frame) (spBit.trans sq.registers.stack)
      change RoundResources base (selected s (inverseExponent.testBit i.val)) ∧
        (readLimbs (selected s (inverseExponent.testBit i.val)).mem (copyAddress (selected s (inverseExponent.testBit i.val)))).value = _ ∧
        RoundFrame s (selected s (inverseExponent.testBit i.val))
      simpa only [selected, chosen, if_true] using And.intro afterMul (And.intro copyMul mulFrame)
  obtain ⟨afterChoice, copyChoice, frameChoice⟩ := selectedEvidence

  have latch := TestSite.round.latch_replay middle.pc afterChoice.code afterChoice.powerExec
  have latchCount : before.reg 19#5 = BitVec.ofNat 64 i.val := middle.count.trans idx
  have effect := latch_effect before i TestSite.round.displacement latchCount
  let out := afterRound s (inverseExponent.testBit i.val)
  have sp : out.reg 2#5 = before.reg 2#5 := latch_keeps .round before _ (by decide)
  have exp : out.reg 18#5 = before.reg 18#5 := latch_keeps .round before _ (by decide)
  have dst : out.reg 9#5 = before.reg 9#5 := latch_keeps .round before _ (by decide)
  have mem : out.mem = before.mem := effect.2.2
  have position : out.pc = powerBase base + (if i.val = 0 then 0xb2#64 else 0x80#64) := by
    have whereAt : out.pc = (if 0 < i.val then before.pc + (2#64 + TestSite.round.displacement) else before.pc + 6#64) := effect.1
    rw [whereAt, middle.pc]
    by_cases last : i.val = 0 <;> simp [last, TestSite.displacement, BitVec.add_assoc, Nat.pos_iff_ne_zero]
  have counter : out.reg 19#5 = BitVec.ofNat 64 i.val - 1#64 := effect.2.1.trans (congrArg (· - 1#64) latchCount)
  have saved : (readLimbs out.mem (copyAddress out)).value = encodeValue a := by
    rw [same_memory_at_copy mem sp]
    exact copyChoice
  have acc : accumulator out = accumulator before := sp
  have frame : RoundFrame s out := by
    intro p untouched
    rw [mem]
    exact frameChoice p untouched
  refine ⟨middle.path.append latch, afterChoice.after_control mem sp exp, frame, position, sp.trans middle.stack,
    dst.trans middle.destination, exp.trans middle.exponent, middle.pc, counter, saved, ?_⟩
  rw [mem, acc]
  exact middle.value

end Crypto.Kzg.FrInverse.RISCV64
