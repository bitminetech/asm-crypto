import Proofs.BlsFp12CyclotomicSquareStandard.RISCVShortBounds
import Proofs.BlsFp2MulNrStandard.RISCVResult
import Proofs.BlsFp2MulNrStandard.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64.Nonresidue

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Mul (reduced nonresidue)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp2MulNrStandard.RISCV64
  (Resources ImageId childBase codeRegion left right destination lane
    trace native native_path serial_result serial_words saved differenceLane)


private def kind (hi : Bool) : BlsFp2MulStandard.Operation := if hi then .add else .subtract

private theorem table_link {s curr : CPU} (pc : curr.pc = (anchor s riscvNonresidueDelta).pc) (hi : Bool) :
    Crypto.BlsFp2MulNrStandard.RISCV64.constants curr hi = arithmeticPool s (kind hi) := by
  cases hi
  · change Crypto.BlsFpSub.RISCV64.Standard.modulusRegion (childBase curr.pc false) = _
    rw [pc]
    change (⟨childBase (s.pc + BitVec.ofInt 64 riscvNonresidueDelta) false +
      BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset, 48⟩ : Region) =
      ⟨s.pc + BitVec.ofInt 64 riscvMulDelta +
        BitVec.ofInt 64 Crypto.BlsFp2MulStandard.Image.riscvSubDelta +
        BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset, 48⟩
    simp only [childBase, BitVec.add_assoc]
    rfl
  · change Crypto.BlsFpAdd.RISCV64.Standard.modulusRegion (childBase curr.pc true) = _
    rw [pc]
    change (⟨childBase (s.pc + BitVec.ofInt 64 riscvNonresidueDelta) true +
      BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset, 48⟩ : Region) =
      ⟨s.pc + BitVec.ofInt 64 riscvMulDelta +
        BitVec.ofInt 64 Crypto.BlsFp2MulStandard.Image.riscvAddDelta +
        BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset, 48⟩
    simp only [childBase, BitVec.add_assoc]
    rfl

private theorem lift {base : Addr} {c : Invocation base} {child curr out : CPU} {events : List (List Access)}
    (pc : child.pc = (anchor c.cpu riscvNonresidueDelta).pc)
    (path : Crypto.BlsFp2MulNrStandard.RISCV64.Path child curr events out) (ctx : Context c curr) :
    Native c curr events out ∧ Context c out := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | segment image one _ ih =>
    have located : Crypto.P256.ModAdd.RISCV64.Linked.Replay (Image.nonresidue image).bytes
        ((Image.nonresidue image).address c.cpu) _ _ _ := nonresidue_at pc image ▸ one
    obtain ⟨tail, final⟩ := ih (ctx.advance located)
    exact ⟨.append (.segment ctx located) tail, final⟩

def invocation {base : Addr} (c : Invocation base) {s : CPU} {off : Nat} (ctx : Context c s)
    (i : Fin 11) (a : Operand) (go : Entered c.cpu s ⟨i, .nonresidue a⟩ off)
    (even : off % 2 = 0) (fresh : Operand.work i ≠ a)
    (canA : reduced (read (layout c.cpu) s.mem a)) :
    Crypto.BlsFp2MulNrStandard.RISCV64.Resources (anchor c.cpu riscvNonresidueDelta).pc := by
  have l : left s = a.region (layout c.cpu) := by unfold left; rw [go.argument0 a rfl]; rfl
  have r : right s = a.region (layout c.cpu) := by unfold right left; rw [go.argument0 a rfl]; rfl
  have d : destination s = (Operand.work i).region (layout c.cpu) := by
    unfold destination; rw [go.argument1 (.work i) rfl]; rfl
  have f : Crypto.BlsFp2MulNrStandard.RISCV64.stack s = childFrame c.cpu 32 := by
    change Region.mk (s.reg 2#5 - 32#64) 32 = Region.mk ((layout c.cpu).workBase - 32#64) 32
    rw [go.pointers.work]
  have pool (hi : Bool) : Crypto.BlsFp2MulNrStandard.RISCV64.constants s hi = arithmeticPool c.cpu (kind hi) :=
    table_link go.pc hi
  have img (j : ImageId) : j.addr s = (Image.nonresidue j).address c.cpu := nonresidue_at go.pc j
  have ccode (j : ImageId) : codeRegion s j = (Image.nonresidue j).region c.cpu := by
    unfold codeRegion Image.region Image.bytes
    rw [img]
  have frameSpill (p : Addr) (h : (Crypto.BlsFp2MulNrStandard.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    child_frame_inside c (by decide) p (f ▸ h)
  have frameStack (p : Addr) (h : (Crypto.BlsFp2MulNrStandard.RISCV64.stack s).Contains p) : (scope c.cpu).exclusive p :=
    .inr (child_inside c p (frameSpill p h))
  have destStack (p : Addr) (h : (destination s).Contains p) : (scope c.cpu).exclusive p :=
    output_exclusive c i p (d ▸ h)
  have stk := child_frame_valid c (n := 32) (by decide)
  have tableValid (hi : Bool) := (c.arithmetic (kind hi)).extent
  have valid := valid_layout c
  refine {
    cpu := s
    pc := go.pc
    placed := ⟨fun id => img id ▸ ctx.mapped.code (.nonresidue id),
      fun id => img id ▸ ctx.mapped.exec (.nonresidue id), fun id => img id ▸ ctx.mapped.aligned (.nonresidue id)⟩
    codeExtent := fun id => (ccode id).symm ▸ (c.placement (.nonresidue id)).window.noWrap
    alignedSP := go.pointers.work.symm ▸ (work_start c).1
    stackNoWrap := by rw [go.pointers.work]; exact Nat.le_trans (by decide) (work_start c).2
    linkAligned := child_even go even (c.mapped.aligned .wrapper)
    alignedLeft := l.symm ▸ address_aligned c a
    alignedRight := r.symm ▸ address_aligned c a
    alignedOut := d.symm ▸ address_aligned c (.work i)
    alignedTable := fun hi => (pool hi).symm ▸ (c.arithmetic (kind hi)).aligned
    leftReadable := l.symm ▸ ⟨a.valid valid, read_bytes (a.valid valid)
      (by change 96 % 8 = 0; decide) (read_operand c ctx a)⟩
    rightReadable := r.symm ▸ ⟨a.valid valid, read_bytes (a.valid valid)
      (by change 96 % 8 = 0; decide) (read_operand c ctx a)⟩
    tableReadable := fun hi => (pool hi).symm ▸ ⟨tableValid hi, read_bytes (tableValid hi)
      (by cases hi <;> change 48 % 8 = 0 <;> decide) (arithmetic_read c ctx (kind hi))⟩
    stackReadable := f.symm ▸ ⟨stk, read_bytes stk (by change 32 % 8 = 0; decide)
      (child_read c ctx (by decide) (by decide))⟩
    outExtent := d.symm ▸ (Operand.work i).valid valid
    writeStack := f.symm ▸ write_bytes stk (by change 32 % 8 = 0; decide)
      (child_write c ctx (by decide) (by decide))
    writeOut := d.symm ▸ write_bytes ((Operand.work i).valid valid) (by change 96 % 8 = 0; decide) (write_operand c ctx i)
    outSepLeft := by rw [d, l]; exact Operand.disjoint valid fresh
    outSepRight := by rw [d, r]; exact Operand.disjoint valid fresh
    outSepCode := fun id p h => c.separated p (destStack p h.1) (.inl ⟨.nonresidue id, ccode id ▸ h.2⟩)
    outSepTable := fun hi p h => c.separated p (destStack p h.1) (.inr (.inl ⟨kind hi, pool hi ▸ h.2⟩))
    stackSepLeft := fun p h => a.outsideChild valid (l ▸ h.2) (frameSpill p h.1)
    stackSepRight := fun p h => a.outsideChild valid (r ▸ h.2) (frameSpill p h.1)
    stackSepCode := fun id p h => c.separated p (frameStack p h.1) (.inl ⟨.nonresidue id, ccode id ▸ h.2⟩)
    stackSepTable := fun hi p h => c.separated p (frameStack p h.1) (.inr (.inl ⟨kind hi, pool hi ▸ h.2⟩))
    stackSepOut := fun p h => (Operand.work i).outsideChild valid (d ▸ h.2) (frameSpill p h.1)
    poolMatches := fun hi => by rw [pool]; exact arithmetic_match c ctx (kind hi)
    leftCanonical := ?_
    rightCanonical := ?_ }
  · intro upper
    rw [l]
    cases upper
    · change (readWords s.mem ((a.region (layout c.cpu)).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact canA.1
    · exact canA.2
  · intro upper
    rw [r]
    cases upper
    · change (readWords s.mem ((a.region (layout c.cpu)).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact canA.1
    · exact canA.2

attribute [local irreducible] native

theorem execute {base : Addr} (c : Invocation base) {s : CPU} {off : Nat} (ctx : Context c s)
    (i : Fin 11) (a : Operand) (go : Entered c.cpu s ⟨i, .nonresidue a⟩ off)
    (even : off % 2 = 0) (fresh : Operand.work i ≠ a)
    (canA : reduced (read (layout c.cpu) s.mem a)) :
    ChildResult c s (native s) ⟨i, .nonresidue a⟩ (trace s) := by
  let child := invocation c ctx i a go even fresh canA
  have cpu : child.cpu = s := rfl
  have path := native_path child
  have serial := serial_result child
  rw [cpu] at path serial
  obtain ⟨steps, final⟩ := lift go.pc path ctx
  have unchanged (p : Addr) (spill : ¬(layout c.cpu).child.Contains p)
      (work : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      (native s).mem.cells p = s.mem.cells p := by
    apply serial.unchanged
    intro h
    rcases h with stk | dst
    · apply spill
      apply child_frame_inside c (n := 32) (by decide)
      change (⟨s.reg 2#5 - 32#64, 32⟩ : Region).Contains p at stk
      rw [go.pointers.work] at stk
      exact stk
    · apply work
      change (⟨s.reg 11#5, 96⟩ : Region).Contains p at dst
      rw [go.argument1 (.work i) rfl] at dst
      exact dst
  refine ⟨steps, final, ⟨?_, ?_⟩, unchanged, serial.pc, serial.registers _ (by decide), ?_⟩
  · let dest := ((Operand.work i).region (layout c.cpu)).base
    let lhs := (a.region (layout c.cpu)).base
    have ports0 : s.reg 11#5 = dest := go.argument1 (.work i) rfl
    have ports1 : s.reg 10#5 = lhs := go.argument0 a rfl
    have words (hi : Bool) : readLimbs (native s).mem (lane (destination s) hi).base = differenceLane s hi := by
      rw [serial.mem]
      exact serial_words s hi
    have low := (congrArg Crypto.BlsFpNeg.Words.value (words false)).trans
      (Crypto.BlsFpSub.residues_reference (readLimbs s.mem (lane (left s) false).base)
        (readLimbs s.mem (lane (right s) true).base)
        (by simpa only [cpu] using child.leftCanonical false) (by simpa only [cpu] using child.rightCanonical true))
    have high := (congrArg Crypto.BlsFpNeg.Words.value (words true)).trans
      (Crypto.BlsFpAdd.residues_reference (readLimbs s.mem (lane (left s) false).base)
        (readLimbs s.mem (lane (right s) true).base)
        (by simpa only [cpu] using child.leftCanonical false) (by simpa only [cpu] using child.rightCanonical true))
    have equation := congrArg₂ (Prod.mk : Nat → Nat → Nat × Nat) low high
    simp only [lane, Crypto.BlsFp2MulNrStandard.RISCV64.offset, Crypto.HMACSHA256.regionSlice,
      Bool.false_eq_true, if_false, if_pos rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      destination, left, right, ports0, ports1, Crypto.BlsFpSub.reference, Crypto.BlsFpAdd.reference,
      Crypto.BlsFpNeg.ofLE_words] at equation
    change (readFp2 (native s).mem dest).values = nonresidue (readFp2 s.mem lhs).values
    exact equation
  · intro arg diff
    exact preserved_read (valid_layout c) diff.symm unchanged
  · intro reg held
    exact serial.registers reg (by rw [show saved = 1 :: 2 :: AbiRegs by rfl, List.mem_cons, List.mem_cons]; exact Or.inr (Or.inr held))

end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64.Nonresidue
