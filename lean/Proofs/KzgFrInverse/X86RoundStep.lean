import Proofs.KzgFrInverse.X86ControlFrame
import Proofs.KzgFrInverse.PowBits

noncomputable section

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.X86_64 (Event byteView)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def squared (s : Cpu) := ProductSite.square.result s
def inspected (s : Cpu) := readExponent .round (squared s)
def selected (s : Cpu) (bit : Bool) := if bit then ProductSite.multiply.result (inspected s) else inspected s
def afterRound (s : Cpu) (bit : Bool) := latchState .round (selected s bit)

def beforeLatchEvents (s : Cpu) (bit : Bool) : List Event :=
  (ProductSite.square.events s ++ publicEvents TestKind.round.code (squared s)) ++
    (if bit then ProductSite.multiply.events (inspected s) else [])

def roundEvents (s : Cpu) (bit : Bool) : List Event :=
  beforeLatchEvents s bit ++ publicEvents TestKind.round.latch (selected s bit)

def RoundFrame (s t : Cpu) : Prop :=
  ∀ p, ¬(roundStack s).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p

theorem RoundFrame.trans {s t u : Cpu} (a : RoundFrame s t) (b : RoundFrame t u)
    (sp : t.regs.get .rsp = s.regs.get .rsp) : RoundFrame s u := by
  have region : roundStack t = roundStack s :=
    congrArg (fun p => (⟨p - 48#64, 112⟩ : Region)) sp
  intro p outside
  exact (b p (region.symm ▸ outside)).trans (a p outside)

structure ProductStep (site : ProductSite) (base : Val) (auth : Authority) (s t : Cpu) (a b : Fr) (e : ExponentWords := inverseWords) : Prop where
  path : LinkedReplay base auth s (site.events s) t
  registers : ProductRegisters site base s t
  memory : RoundResources base auth t e
  frame : RoundFrame s t
  copy : readLimbs t.mem (copyAddress t) = readLimbs s.mem (copyAddress s)
  product : (readLimbs t.mem (accumulator t)).value = encodeValue (a * b)

theorem RoundResources.multiply {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu} (res : RoundResources base auth s e)
    (site : ProductSite) (pc : s.rip = powerBase base + BitVec.ofNat 64 site.offset)
    (a b : Fr) (left : (readLimbs s.mem (accumulator s)).value = encodeValue a)
    (right : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 site.right)).value = encodeValue b) :
    ProductStep site base auth s (site.result s) a b e := by
  have ready := res.product site pc
  have input := site.enter pc res.live ready.target
  have regions := site.regions input
  have value := ready.output_value res.memory.call_extent (regions.left.symm ▸ res.memory.call_separate_left)
    (regions.right.symm ▸ res.memory.call_separate_right site) a b left right
  exact ⟨ready.linked, ready.retire_registers.2, res.after_product ready a b value,
    ready.frame_outside res.memory.span, ready.copy_held res.memory, value⟩

structure RoundState (base : Val) (auth : Authority) (s t : Cpu) (i : Fin 256) (a current : Fr) (e : ExponentWords := inverseWords) : Prop where
  trace : LinkedReplay base auth s (roundEvents s (e.value.testBit i.val)) t
  resources : RoundResources base auth t e
  frame : RoundFrame s t
  pc : t.rip = powerBase base + (if i.val = 0 then 0xe0#64 else 0xa1#64)
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  exponent : t.regs.get .rbp = s.regs.get .rbp
  count : t.regs.get .r12 = BitVec.ofNat 64 i.val - 1#64
  input : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  value : (readLimbs t.mem (accumulator t)).value =
    encodeValue (if e.value.testBit i.val then (current * current) * a else current * current)

structure BeforeLatch (base : Val) (auth : Authority) (s t : Cpu) (i : Fin 256) (a current : Fr) (e : ExponentWords := inverseWords) : Prop where
  trace : LinkedReplay base auth s (beforeLatchEvents s (e.value.testBit i.val)) t
  resources : RoundResources base auth t e
  frame : RoundFrame s t
  pc : t.rip = powerBase base + 0xda#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  exponent : t.regs.get .rbp = s.regs.get .rbp
  count : t.regs.get .r12 = s.regs.get .r12
  input : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  value : (readLimbs t.mem (accumulator t)).value =
    encodeValue (if e.value.testBit i.val then (current * current) * a else current * current)

set_option maxRecDepth 8192 in
theorem RoundResources.before_latch {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s e)
    (pc : s.rip = powerBase base + 0xa1#64) (i : Fin 256) (a current : Fr)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (input : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (value : (readLimbs s.mem (accumulator s)).value = encodeValue current) :
    BeforeLatch base auth s (selected s (e.value.testBit i.val)) i a current e := by
  have rhs : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 ProductSite.square.right)).value = encodeValue current := by
    change (readLimbs s.mem (s.regs.get .rsp + 0#64)).value = _
    rw [BitVec.add_zero]
    exact value
  have sq := r.multiply .square pc current current value rhs
  let t := squared s
  let u := inspected s
  have loc : t.rip = powerBase base + 0xb2#64 := sq.registers.pc
  have branches : canonical (t.rip + (22#64 + TestKind.round.displacement)) = true := by
    rw [loc, BitVec.add_assoc]
    exact r.branch_target 0xda (by decide +kernel)
  have index : t.regs.get .r12 = BitVec.ofNat 64 i.val := sq.registers.counter.trans count
  have tested := read_exponent_effect .round t i sq.memory.live index sq.memory.exponent branches
  have permitted := TestKind.round.replay loc sq.memory.code sq.memory.powerExec i sq.memory.live index
    (sq.memory.exp_grant i) sq.memory.exponent branches
  have afterTest := sq.path.append permitted
  have sp : u.regs.get .rsp = t.regs.get .rsp :=
    read_exponent_keeps .round t _ (by decide) (by decide) sq.memory.live i index branches
  have out : u.regs.get .rbx = t.regs.get .rbx :=
    read_exponent_keeps .round t _ (by decide) (by decide) sq.memory.live i index branches
  have mem : u.mem = t.mem := tested.2.2.1
  have resource := sq.memory.after_control tested.2.1 mem sp tested.2.2.2.2
  have exposed : (readLimbs u.mem (copyAddress u)).value = encodeValue a := by
    rw [mem, show copyAddress u = copyAddress t from congrArg (· + 32#64) sp]
    change (readLimbs (ProductSite.square.result s).mem (copyAddress (ProductSite.square.result s))).value = _
    rw [sq.copy]
    exact input
  have afterValue : (readLimbs u.mem (accumulator u)).value = encodeValue (current * current) := by
    rw [mem, show accumulator u = accumulator t from sp]
    exact sq.product
  have goes : u.rip = t.rip + (if TestKind.round.taken (e.value.testBit i.val) then
      22#64 + TestKind.round.displacement else 22#64) := tested.1
  have frame : RoundFrame s u := fun p outside =>
    (congrArg (fun m : Mem => (byteView m).cells p) mem).trans (sq.frame p outside)
  cases bit : e.value.testBit i.val
  · have now : u.rip = powerBase base + 0xda#64 := by
      rw [goes, bit, loc]
      simp only [TestKind.taken, TestKind.displacement, Bool.not_false, if_true, BitVec.add_assoc]; rfl
    simp only [selected, Bool.false_eq_true, if_false]
    refine ⟨?_, resource, frame, now, sp.trans sq.registers.stack, out.trans sq.registers.destination,
      tested.2.2.2.2.trans sq.registers.exponent, tested.2.2.2.1.trans sq.registers.counter, exposed,
      by simpa only [bit, Bool.false_eq_true, if_false] using afterValue⟩
    simpa only [beforeLatchEvents, bit, Bool.false_eq_true, if_false, List.append_nil] using afterTest
  · have now : u.rip = powerBase base + 0xc8#64 := by
      rw [goes, bit, loc]
      simp only [TestKind.taken, Bool.not_true, Bool.false_eq_true, if_false, BitVec.add_assoc]; rfl
    have mul := resource.multiply .multiply now (current * current) a afterValue exposed
    simp only [selected, if_true]
    refine ⟨?_, mul.memory, frame.trans mul.frame (sp.trans sq.registers.stack), mul.registers.pc,
      mul.registers.stack.trans (sp.trans sq.registers.stack), mul.registers.destination.trans (out.trans sq.registers.destination),
      mul.registers.exponent.trans (tested.2.2.2.2.trans sq.registers.exponent),
      mul.registers.counter.trans (tested.2.2.2.1.trans sq.registers.counter), ?_,
      by simpa only [bit, if_true] using mul.product⟩
    · simpa only [beforeLatchEvents, bit, if_true] using afterTest.append mul.path
    · exact (congrArg Crypto.P256.ModAdd.Words.value mul.copy).trans exposed

set_option maxRecDepth 8192 in
theorem RoundResources.step {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s e)
    (pc : s.rip = powerBase base + 0xa1#64) (i : Fin 256) (a current : Fr)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (input : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (value : (readLimbs s.mem (accumulator s)).value = encodeValue current) :
    RoundState base auth s (afterRound s (e.value.testBit i.val)) i a current e := by
  let before := selected s (e.value.testBit i.val)
  let out := afterRound s (e.value.testBit i.val)
  have ready := r.before_latch pc i a current count input value
  have live := ready.resources.live
  have target : canonical (before.rip + (6#64 + TestKind.round.latchDisplacement)) = true := by
    rw [ready.pc, BitVec.add_assoc]
    exact r.branch_target 0xa1 (by decide +kernel)
  have idx := ready.count.trans count
  have effect := latch_effect before i TestKind.round.latchDisplacement live idx target
  have stack : out.regs.get .rsp = before.regs.get .rsp := latch_keeps .round before _ (by decide) live target
  have dest : out.regs.get .rbx = before.regs.get .rbx := latch_keeps .round before _ (by decide) live target
  have exp : out.regs.get .rbp = before.regs.get .rbp := latch_keeps .round before _ (by decide) live target
  have memory : out.mem = before.mem := effect.2.2.1
  have path := TestKind.round.latch_replay ready.pc ready.resources.code ready.resources.powerExec effect.2.2.2
  refine ⟨ready.trace.append path, ready.resources.after_control effect.2.2.2 memory stack exp, ?_, ?_,
    stack.trans ready.stack, dest.trans ready.destination, exp.trans ready.exponent,
    effect.2.1.trans (congrArg (· - 1#64) idx), ?_, ?_⟩
  · intro p untouched
    rw [memory]
    exact ready.frame p untouched
  · have address : out.rip = (if 0 < i.val then before.rip + (6#64 + TestKind.round.latchDisplacement) else before.rip + 6#64) :=
      effect.1
    rw [address, ready.pc]
    by_cases last : i.val = 0 <;> simp [last, Nat.pos_iff_ne_zero, TestKind.latchDisplacement, BitVec.add_assoc]
  · rw [memory, show copyAddress out = copyAddress before from congrArg (· + 32#64) stack]
    exact ready.input
  · rw [memory, show accumulator out = accumulator before from stack]
    exact ready.value

end Crypto.Kzg.FrInverse.X86_64
