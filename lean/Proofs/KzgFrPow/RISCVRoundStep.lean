import Proofs.KzgFrPow.RISCVRoundValues

set_option maxRecDepth 16000

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Kzg.FrInverse.RISCV64 (latch_effect)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open EthLib.Cryptography.Bls (Fr)

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute

def squared (s : CPU) := ProductSite.square.result s
def inspected (s : CPU) := run (readExponent .round) (squared s)
def selected (s : CPU) (bit : Bool) :=
  if bit then skipSquare.step (ProductSite.multiply.result (inspected s)) else squareSelected (inspected s)
def roundResult (s : CPU) (bit : Bool) := runLatch TestSite.round.displacement (selected s bit)

def selectedEvents (s : CPU) (bit : Bool) : List (List Access) :=
  if bit then ProductSite.multiply.events s ++ observations [skipSquare] (ProductSite.multiply.result s)
  else squareSelectionEvents s

def roundEvents (s : CPU) (bit : Bool) : List (List Access) :=
  ((ProductSite.square.events s ++ observations (readExponent .round) (squared s)) ++
    selectedEvents (inspected s) bit) ++ observations TestSite.round.latch (selected s bit)

def RoundFrame (s t : CPU) := ∀ p, ¬(roundStack s).Contains p → t.mem.cells p = s.mem.cells p

theorem RoundFrame.trans {s t u : CPU} (a : RoundFrame s t) (b : RoundFrame t u) (sp : t.reg 2#5 = s.reg 2#5) :
    RoundFrame s u := by
  have same : roundStack t = roundStack s := congrArg (fun p => (⟨p - 80#64, 176⟩ : Region)) sp
  intro p h
  exact (b p (same.symm ▸ h)).trans (a p h)

structure Selection (base : Addr) (s t : CPU) (a value : Fr) (bit : Bool) : Prop where
  path : LinkedReplay base s (selectedEvents s bit) t
  pc : t.pc = base + 0xc8#64
  frame : RoundFrame s t
  stack : t.reg 2#5 = s.reg 2#5
  exponent : t.reg 18#5 = s.reg 18#5
  destination : t.reg 9#5 = s.reg 9#5
  counter : t.reg 19#5 = s.reg 19#5
  input : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  output : (readLimbs t.mem (accumulator t)).value = encodeValue (if bit then value * a else value)

theorem select_product {base : Addr} {s : CPU} {e : ExponentWords}
    (r : RoundResources base s e) (pc : s.pc = base + 0xa2#64) (a v : Fr)
    (left : (readLimbs s.mem (s.reg 2#5 + 64#64)).value = encodeValue v)
    (right : (readLimbs s.mem (copyAddress s)).value = encodeValue a) :
    Selection base s (skipSquare.step (ProductSite.multiply.result s)) a v true := by
  have product := (r.product .multiply pc).retire v a left right
  have jump := skip_square_path product.registers.pc product.code (product.path.keeps_exec r.powerExec)
  refine ⟨product.path.append jump.1, jump.2, product.outside_round pc r.memory.frame,
    product.registers.stack, product.registers.exponent, product.registers.destination, product.registers.counter, ?_, ?_⟩
  · change (readLimbs (ProductSite.multiply.result s).mem (copyAddress (ProductSite.multiply.result s))).value = _
    rw [product.keeps_base pc r.memory.frame, right]
  · have numeric := product.output
    change (readLimbs (ProductSite.multiply.result s).mem ((ProductSite.multiply.result s).reg 2#5 + 0#64)).value = _ at numeric
    rw [BitVec.add_zero] at numeric
    exact numeric

theorem select_copied {base : Addr} {s : CPU} {e : ExponentWords}
    (r : RoundResources base s e) (pc : s.pc = base + 0xae#64) (a v : Fr)
    (left : (readLimbs s.mem (s.reg 2#5 + 64#64)).value = encodeValue v)
    (right : (readLimbs s.mem (copyAddress s)).value = encodeValue a) :
    Selection base s (squareSelected s) a v false := by
  have m := r.memory
  have tmp : (temporaryArea s).Valid := regionSlice_valid _ 144 32 m.frame (by change 176 ≤ 176; decide)
  have acc : (accumulatorArea s).Valid := regionSlice_valid _ 80 32 m.frame (by change 112 ≤ 176; decide)
  have read (i : Fin 4) :
      (Access.read (s.reg 2#5 + 64#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true := by
    rw [← temporary_base s]
    exact read_access s.mem _ tmp (temporary_base s ▸ aligned_add _ 64#64 m.aligned (by decide))
      (fun p h => m.stackRead p (regionSlice_inside _ 144 32 m.frame (by change 176 ≤ 176; decide) p h))
      _ (by omega) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  have write (i : Fin 4) :
      (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true := by
    rw [← accumulator_base s]
    exact write_access s.mem _ acc ((accumulator_base s).symm ▸ m.aligned)
      (fun p h => m.stackWrite p (regionSlice_inside _ 80 32 m.frame (by change 112 ≤ 176; decide) p h))
      _ (by omega) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  obtain ⟨trace, position⟩ := select_square_path pc r.code r.powerExec read write
  obtain ⟨accState, baseState, frame⟩ := select_square_values s m.frame
  have keep (reg : Reg) (a : reg ≠ 28#5) (b : reg ≠ 29#5) (c : reg ≠ 30#5) (d : reg ≠ 7#5) :=
    square_selection_keeps s reg a b c d
  exact ⟨trace, position, frame, keep 2#5 (by decide) (by decide) (by decide) (by decide),
    keep 18#5 (by decide) (by decide) (by decide) (by decide),
    keep 9#5 (by decide) (by decide) (by decide) (by decide),
    keep 19#5 (by decide) (by decide) (by decide) (by decide),
    congrArg _ baseState |>.trans right, congrArg _ accState |>.trans left⟩

structure RoundResult (base : Addr) (e : ExponentWords) (s t : CPU) (i : Fin 256) (a acc : Fr) : Prop where
  path : LinkedReplay base s (roundEvents s (e.value.testBit i.val)) t
  resources : RoundResources base t e
  frame : RoundFrame s t
  pc : t.pc = base + (if i.val = 0 then 0xce#64 else 0x80#64)
  stack : t.reg 2#5 = s.reg 2#5
  destination : t.reg 9#5 = s.reg 9#5
  expPtr : t.reg 18#5 = s.reg 18#5
  counter : t.reg 19#5 = BitVec.ofNat 64 i.val - 1#64
  source : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  squarePublic : (squared s).pc = base + 0x8a#64 ∧ (squared s).reg 18#5 = s.reg 18#5 ∧
    (squared s).reg 19#5 = BitVec.ofNat 64 i.val
  inspectPublic : (inspected s).pc = base + (if e.value.testBit i.val then 0xa2#64 else 0xae#64)
  inspectStack : (inspected s).reg 2#5 = s.reg 2#5
  beforeLatch : (selected s (e.value.testBit i.val)).pc = base + 0xc8#64
  result : (readLimbs t.mem (accumulator t)).value =
    encodeValue (if e.value.testBit i.val then (acc * acc) * a else acc * acc)

set_option maxHeartbeats 5000000 in
theorem RoundResources.step {base : Addr} {s : CPU} {e : ExponentWords}
    (r : RoundResources base s e) (pc : s.pc = base + 0x80#64) (i : Fin 256) (a acc : Fr)
    (counter : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (source : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (value : (readLimbs s.mem (accumulator s)).value = encodeValue acc) :
    RoundResult base e s (roundResult s (e.value.testBit i.val)) i a acc := by
  let q := squared s
  let v := inspected s
  have square := (r.product .square pc).retire acc acc
    (by change (readLimbs s.mem (s.reg 2#5 + 0#64)).value = _; rw [BitVec.add_zero]; exact value)
    (by change (readLimbs s.mem (s.reg 2#5 + 0#64)).value = _; rw [BitVec.add_zero]; exact value)
  have frameQ := square.outside_round pc r.memory.frame
  have baseQ := square.keeps_base pc r.memory.frame
  have accQ := square.square_keeps_acc pc r.memory.frame
  have afterQ := r.after_path square.path square.registers.stack square.registers.exponent frameQ
    (by rw [accQ]; exact r.memory.canonicalAcc) (by rw [baseQ]; exact r.memory.canonicalCopy)
  have countQ := square.registers.counter.trans counter
  have effect := read_exponent_effect .round q i countQ afterQ.exponent
  have bitTrace := TestSite.round.replay square.registers.pc afterQ.code afterQ.powerExec i countQ
    (afterQ.exponent_access i).1 (afterQ.exponent_access i).2
  have memV : v.mem = q.mem := effect.2.2
  have keepV (reg : Reg) (outside : reg ≠ 5#5) : v.reg reg = q.reg reg :=
    TestSite.round.control_keeps q reg outside
  have afterV := afterQ.after_control memV (keepV 2#5 (by decide)) (keepV 18#5 (by decide))
  have baseV : (readLimbs v.mem (copyAddress v)).value = encodeValue a := by
    rw [memV, show copyAddress v = copyAddress q from congrArg (· + 32#64) (keepV 2#5 (by decide))]
    change (readLimbs (ProductSite.square.result s).mem (copyAddress (ProductSite.square.result s))).value = _
    exact (congrArg (fun w => w.value) baseQ).trans source
  have powerV : (readLimbs v.mem (v.reg 2#5 + 64#64)).value = encodeValue (acc * acc) := by
    rw [memV, keepV 2#5 (by decide)]
    exact square.output
  let bit := e.value.testBit i.val
  let middle := selected s bit
  have pcV : v.pc = TestSite.round.next (q.pc + 12#64) bit := effect.1
  have choice : Selection base v middle a (acc * acc) bit := by
    have atQ : q.pc = base + 0x8a#64 := square.registers.pc
    cases choose : e.value.testBit i.val
    · have address : v.pc = base + 0xae#64 := by
        rw [pcV, atQ, show bit = false from choose]
        simp only [TestSite.next, Bool.false_eq_true, if_false, BitVec.add_assoc]
        rfl
      simpa only [middle, bit, selected, choose, Bool.false_eq_true, if_false] using
        select_copied afterV address a (acc * acc) powerV baseV
    · have address : v.pc = base + 0xa2#64 := by
        rw [pcV, atQ, show bit = true from choose]
        simp only [TestSite.next, if_true, BitVec.add_assoc]
        rfl
      simpa only [middle, bit, selected, choose, if_true] using
        select_product afterV address a (acc * acc) powerV baseV
  have grants := afterV.after_path choice.path choice.stack choice.exponent choice.frame
    (by rw [choice.output]; exact encoded_canonical _) (by rw [choice.input]; exact encoded_canonical _)
  have latch := TestSite.round.latch_replay choice.pc grants.code grants.powerExec
  have beforeCount : middle.reg 19#5 = BitVec.ofNat 64 i.val := choice.counter.trans (effect.2.1.trans countQ)
  obtain ⟨nextPC, nextCount, nextMem⟩ := latch_effect middle i TestSite.round.displacement beforeCount
  let out := roundResult s bit
  have keep (reg : Reg) (outside : reg ≠ 19#5) : out.reg reg = middle.reg reg := by
    apply run_keeps_register TestSite.round.latch
    have slots : TestSite.round.latch.map Op.registerTarget = [some 19#5, none] := by decide
    have allowed : (TestSite.round.latch.map Op.registerTarget).all (· != some reg) = true := by
      rw [slots]; simp [Ne.symm outside]
    simpa only [List.all_map, Function.comp_def] using allowed
  have after := grants.after_control nextMem (keep 2#5 (by decide)) (keep 18#5 (by decide))
  have frameV : RoundFrame s v := by intro p outside; rw [memV]; exact frameQ p outside
  have atEnd : out.pc = base + (if i.val = 0 then 0xce#64 else 0x80#64) := by
    change out.pc = _ at nextPC
    rw [nextPC, choice.pc]
    by_cases last : i.val = 0 <;> simp [last, TestSite.displacement, BitVec.add_assoc, Nat.pos_iff_ne_zero]
  refine ⟨((square.path.append bitTrace).append choice.path).append latch, after,
    (fun p away => by rw [show out.mem = _ from nextMem]; exact (frameV.trans choice.frame
      ((keepV 2#5 (by decide)).trans square.registers.stack)) p away), atEnd,
    (keep 2#5 (by decide)).trans (choice.stack.trans ((keepV 2#5 (by decide)).trans square.registers.stack)),
    (keep 9#5 (by decide)).trans (choice.destination.trans ((keepV 9#5 (by decide)).trans square.registers.destination)),
    (keep 18#5 (by decide)).trans (choice.exponent.trans ((keepV 18#5 (by decide)).trans square.registers.exponent)),
    nextCount.trans (congrArg (· - 1#64) beforeCount), ?_,
    ⟨square.registers.pc, square.registers.exponent, countQ⟩, ?_,
    (keepV 2#5 (by decide)).trans square.registers.stack, choice.pc, ?_⟩
  · change (readLimbs out.mem (copyAddress out)).value = _
    rw [show out.mem = _ from nextMem, show copyAddress out = copyAddress middle from congrArg (· + 32#64) (keep 2#5 (by decide))]
    exact choice.input
  · have atQ : q.pc = base + 0x8a#64 := square.registers.pc
    change v.pc = _
    rw [pcV, atQ]
    cases choose : e.value.testBit i.val <;> simp only [bit, choose, TestSite.next, Bool.false_eq_true, if_false, if_true, BitVec.add_assoc] <;> rfl
  · change (readLimbs out.mem (accumulator out)).value = _
    rw [show out.mem = _ from nextMem, show accumulator out = accumulator middle from keep 2#5 (by decide)]
    exact choice.output

end Crypto.Kzg.FrPow.RISCV64
