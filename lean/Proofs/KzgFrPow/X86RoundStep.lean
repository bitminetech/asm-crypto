import Proofs.KzgFrPow.X86ControlFrame
import Proofs.KzgFrPow.X86Selection
import Proofs.KzgFrInverse.PowBits

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

noncomputable section

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.X86_64 (Event byteView)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def squared (s : Cpu) := ProductSite.square.result s
def inspected (s : Cpu) := readExponent .round (squared s)
def skippedCopy (s : Cpu) := s.setRip (s.rip + 25#64)
def selected (s : Cpu) (bit : Bool) := if bit then skippedCopy (ProductSite.multiply.result (inspected s)) else squareCopied (inspected s)
def afterRound (s : Cpu) (bit : Bool) := latchState .round (selected s bit)

def beforeLatchEvents (s : Cpu) (bit : Bool) : List Event :=
  (ProductSite.square.events s ++ powEvents TestKind.round.code (squared s)) ++
    (if bit then ProductSite.multiply.events (inspected s) ++
      powEvents [skipCopy] (ProductSite.multiply.result (inspected s)) else powEvents copySquare (inspected s))

def roundEvents (s : Cpu) (bit : Bool) : List Event :=
  beforeLatchEvents s bit ++ powEvents TestKind.round.latch (selected s bit)

def RoundFrame (s t : Cpu) : Prop :=
  ∀ p, ¬(roundStack s).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p

theorem RoundFrame.trans {s t u : Cpu} (a : RoundFrame s t) (b : RoundFrame t u)
    (sp : t.regs.get .rsp = s.regs.get .rsp) : RoundFrame s u := by
  have region : roundStack t = roundStack s :=
    congrArg (fun p => (⟨p - 48#64, 144⟩ : Region)) sp
  intro p outside
  exact (b p (region.symm ▸ outside)).trans (a p outside)

structure RoundState (base : Val) (auth : Authority) (s t : Cpu) (i : Fin 256) (a current : Fr) (e : ExponentWords) : Prop where
  trace : LinkedReplay base auth s (roundEvents s (e.value.testBit i.val)) t
  resources : RoundResources base auth t e
  frame : RoundFrame s t
  pc : t.rip = base + (if i.val = 0 then 0xfb#64 else 0xa1#64)
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  exponent : t.regs.get .rbp = s.regs.get .rbp
  count : t.regs.get .r12 = BitVec.ofNat 64 i.val - 1#64
  input : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  value : (readLimbs t.mem (accumulator t)).value =
    encodeValue (if e.value.testBit i.val then (current * current) * a else current * current)

structure BeforeLatch (base : Val) (auth : Authority) (s t : Cpu) (i : Fin 256) (a current : Fr) (e : ExponentWords) : Prop where
  trace : LinkedReplay base auth s (beforeLatchEvents s (e.value.testBit i.val)) t
  resources : RoundResources base auth t e
  frame : RoundFrame s t
  pc : t.rip = base + 0xf5#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  exponent : t.regs.get .rbp = s.regs.get .rbp
  count : t.regs.get .r12 = s.regs.get .r12
  input : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  value : (readLimbs t.mem (accumulator t)).value =
    encodeValue (if e.value.testBit i.val then (current * current) * a else current * current)

private theorem RoundResources.after_skip {e : ExponentWords} {base : Val} {auth : Authority} {u : Cpu}
    (r : RoundResources base auth u e) : RoundResources base auth (skippedCopy u) e :=
  r.after_control r.live rfl rfl rfl

attribute [local irreducible] ProductSite.result

set_option maxRecDepth 8192 in
theorem RoundResources.before_latch {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s e)
    (pc : s.rip = base + 0xa1#64) (i : Fin 256) (a current : Fr)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (input : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (value : (readLimbs s.mem (accumulator s)).value = encodeValue current) :
    BeforeLatch base auth s (selected s (e.value.testBit i.val)) i a current e := by
  have rhs : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 ProductSite.square.right)).value = encodeValue current := by
    change (readLimbs s.mem (s.regs.get .rsp + 0#64)).value = _
    rw [BitVec.add_zero]
    exact value
  have square := r.product .square pc
  have sq := square.retire_registers.2
  have squareValue := r.product_numeric .square pc current current rhs rhs
  have squareFrame := square.frame_outside r.memory.span
  have squareCopy := square.copy_held r.memory
  have squareResources := r.after_product square (by rw [square.square_keeps_acc r.memory]; exact r.memory.accumulatorCanonical)
  let t := squared s
  let u := inspected s
  have loc : t.rip = base + 0xb3#64 := sq.pc
  have branches : canonical (t.rip + (22#64 + TestKind.round.displacement)) = true := by
    rw [loc, BitVec.add_assoc]
    exact r.branch_target 0xde (by decide +kernel)
  have index : t.regs.get .r12 = BitVec.ofNat 64 i.val := sq.counter.trans count
  have tested := read_exponent_effect .round t i squareResources.live index squareResources.exponent branches
  have permitted := TestKind.round.replay loc squareResources.code squareResources.powerExec i squareResources.live index
    (squareResources.exp_grant i) squareResources.exponent branches
  have afterTest := square.linked.append permitted
  have sp : u.regs.get .rsp = t.regs.get .rsp :=
    read_exponent_keeps .round t _ (by decide) (by decide) squareResources.live i index branches
  have out : u.regs.get .rbx = t.regs.get .rbx :=
    read_exponent_keeps .round t _ (by decide) (by decide) squareResources.live i index branches
  have mem : u.mem = t.mem := tested.2.2.1
  have resource := squareResources.after_control tested.2.1 mem sp tested.2.2.2.2
  have exposed : (readLimbs u.mem (copyAddress u)).value = encodeValue a := by
    rw [mem, show copyAddress u = copyAddress t from congrArg (· + 32#64) sp]
    change (readLimbs (ProductSite.square.result s).mem (copyAddress (ProductSite.square.result s))).value = _
    rw [squareCopy]
    exact input
  have afterValue : (readLimbs u.mem (u.regs.get .rsp + 64#64)).value = encodeValue (current * current) := by
    rw [mem, sp]
    exact squareValue
  have goes : u.rip = t.rip + (if TestKind.round.taken (e.value.testBit i.val) then
      22#64 + TestKind.round.displacement else 22#64) := tested.1
  have frame : RoundFrame s u := fun p outside =>
    (congrArg (fun m : Mem => (byteView m).cells p) mem).trans (squareFrame p outside)
  cases bit : e.value.testBit i.val
  · have now : u.rip = base + 0xde#64 := by
      rw [goes, bit, loc]
      simp only [TestKind.taken, TestKind.displacement, Bool.not_false, if_true, BitVec.add_assoc]; rfl
    have copy := square_copy_path now resource.code resource.powerExec resource.live
      (square_copy_grants resource.memory resource.live)
    have regs := square_copy_registers u
    have copiedPc : (squareCopied u).rip = base + 0xf5#64 := by rw [regs.2.2, now, BitVec.add_assoc]; rfl
    have copiedVal : (readLimbs (squareCopied u).mem (accumulator (squareCopied u))).value = encodeValue (current * current) :=
      (congrArg (·.value) (square_copy_value resource.memory)).trans afterValue
    have copiedFrame : RoundFrame u (squareCopied u) := fun p away =>
      square_copy_frame resource.memory p (fun hit => away
        (regionSlice_inside _ 48 32 resource.memory.span (by change 80 ≤ 144; decide) p hit))
    have copiedBase := square_copy_held resource.memory
    have spCopy := congrArg (fun regs => regs.get .rsp) regs.1
    have expCopy := congrArg (fun regs => regs.get .rbp) regs.1
    have copiedRes := resource.after_write copy (regs.2.1.trans resource.live) spCopy expCopy
      copiedFrame copiedBase (copiedVal.symm ▸ encoded_canonical _)
    simp only [selected, Bool.false_eq_true, if_false]
    refine ⟨?_, copiedRes, frame.trans copiedFrame (sp.trans sq.stack), copiedPc,
      spCopy.trans (sp.trans sq.stack),
      (congrArg (fun regs => regs.get .rbx) regs.1).trans (out.trans sq.destination),
      expCopy.trans (tested.2.2.2.2.trans sq.exponent),
      (congrArg (fun regs => regs.get .r12) regs.1).trans (tested.2.2.2.1.trans sq.counter),
      (congrArg (·.value) copiedBase).trans exposed,
      by simpa only [bit, Bool.false_eq_true, if_false] using copiedVal⟩
    simpa only [beforeLatchEvents, bit, Bool.false_eq_true, if_false] using afterTest.append copy
  · have now : u.rip = base + 0xc9#64 := by
      rw [goes, bit, loc]
      simp only [TestKind.taken, Bool.not_true, Bool.false_eq_true, if_false, BitVec.add_assoc]; rfl
    have mul := resource.product .multiply now
    have mulResult := resource.product_numeric .multiply now (current * current) a afterValue exposed
    change (readLimbs (ProductSite.multiply.result u).mem ((ProductSite.multiply.result u).regs.get .rsp + 0#64)).value = _ at mulResult
    simp only [BitVec.add_zero] at mulResult
    have mulRegisters := mul.retire_registers.2
    have mulResources := resource.after_product mul (mulResult.symm ▸ encoded_canonical _)
    have skip := skip_copy_path mulRegisters.pc mulResources
    have skippedPc : (skippedCopy (ProductSite.multiply.result u)).rip = base + 0xf5#64 := by
      change (ProductSite.multiply.result u).rip + 25#64 = _
      rw [show (ProductSite.multiply.result u).rip = base + 0xdc#64 from mulRegisters.pc, BitVec.add_assoc]; rfl
    simp only [selected, if_true]
    refine ⟨?_, mulResources.after_skip,
      frame.trans (mul.frame_outside resource.memory.span) (sp.trans sq.stack), skippedPc,
      mulRegisters.stack.trans (sp.trans sq.stack), mulRegisters.destination.trans (out.trans sq.destination),
      mulRegisters.exponent.trans (tested.2.2.2.2.trans sq.exponent),
      mulRegisters.counter.trans (tested.2.2.2.1.trans sq.counter), ?_,
      by simpa only [bit, if_true] using mulResult⟩
    · simpa only [beforeLatchEvents, bit, if_true] using afterTest.append (mul.linked.append skip)
    · exact (congrArg (·.value) (mul.copy_held resource.memory)).trans exposed

set_option maxRecDepth 8192 in
theorem RoundResources.step {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s e)
    (pc : s.rip = base + 0xa1#64) (i : Fin 256) (a current : Fr)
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

end Crypto.Kzg.FrPow.X86_64
