import Proofs.BlsFp12CyclotomicSquareStandard.RISCVShortBounds
import Proofs.BlsFp2SubStandard.RISCVResult
import Proofs.BlsFp2SubStandard.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64.Sub

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Mul (reduced subtract)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp2SubStandard.RISCV64
  (Resources ImageId childBase codeRegion left right destination lane
    trace native native_path serial_result serial_words saved differenceLane)


private theorem table_link {s curr : CPU} (pc : curr.pc = (anchor s riscvSubDelta).pc) :
    Crypto.BlsFp2SubStandard.RISCV64.constants curr = arithmeticPool s .subtract := by
  change Crypto.BlsFpSub.RISCV64.Standard.modulusRegion (childBase curr.pc) = _
  rw [pc]
  change (⟨childBase (s.pc + BitVec.ofInt 64 riscvSubDelta) +
    BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset, 48⟩ : Region) =
    ⟨s.pc + BitVec.ofInt 64 riscvMulDelta +
      BitVec.ofInt 64 Crypto.BlsFp2MulStandard.Image.riscvSubDelta +
      BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset, 48⟩
  simp only [childBase, BitVec.add_assoc]
  rfl

private theorem lift {base : Addr} {c : Invocation base} {child curr out : CPU} {events : List (List Access)}
    (pc : child.pc = (anchor c.cpu riscvSubDelta).pc)
    (path : Crypto.BlsFp2SubStandard.RISCV64.Path child curr events out) (ctx : Context c curr) :
    Native c curr events out ∧ Context c out := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | segment image one _ ih =>
    have located : Crypto.P256.ModAdd.RISCV64.Linked.Replay (Image.subtract image).bytes
        ((Image.subtract image).address c.cpu) _ _ _ := subtract_at pc image ▸ one
    obtain ⟨tail, final⟩ := ih (ctx.advance located)
    exact ⟨.append (.segment ctx located) tail, final⟩

def invocation {base : Addr} (c : Invocation base) {s : CPU} {off : Nat} (ctx : Context c s)
    (i : Fin 11) (a b : Operand) (go : Entered c.cpu s ⟨i, .subtract a b⟩ off)
    (even : off % 2 = 0) (fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b)
    (canA : reduced (read (layout c.cpu) s.mem a))
    (canB : reduced (read (layout c.cpu) s.mem b)) :
    Crypto.BlsFp2SubStandard.RISCV64.Resources (anchor c.cpu riscvSubDelta).pc := by
  have l : left s = a.region (layout c.cpu) := by unfold left; rw [go.argument0 a rfl]; rfl
  have r : right s = b.region (layout c.cpu) := by unfold right; rw [go.argument1 b rfl]; rfl
  have d : destination s = (Operand.work i).region (layout c.cpu) := by
    unfold destination; rw [go.argument2 (.work i) rfl]; rfl
  have f : Crypto.BlsFp2SubStandard.RISCV64.stack s = childFrame c.cpu 32 := by
    change Region.mk (s.reg 2#5 - 32#64) 32 = Region.mk ((layout c.cpu).workBase - 32#64) 32
    rw [go.pointers.work]
  have pool : Crypto.BlsFp2SubStandard.RISCV64.constants s = arithmeticPool c.cpu .subtract := table_link go.pc
  have img (j : ImageId) : j.addr s = (Image.subtract j).address c.cpu := subtract_at go.pc j
  have ccode (j : ImageId) : codeRegion s j = (Image.subtract j).region c.cpu := by
    unfold codeRegion Image.region Image.bytes
    rw [img]
  have frameSpill (p : Addr) (h : (Crypto.BlsFp2SubStandard.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    child_frame_inside c (by decide) p (f ▸ h)
  have frameStack (p : Addr) (h : (Crypto.BlsFp2SubStandard.RISCV64.stack s).Contains p) : (scope c.cpu).exclusive p :=
    .inr (child_inside c p (frameSpill p h))
  have destStack (p : Addr) (h : (destination s).Contains p) : (scope c.cpu).exclusive p :=
    output_exclusive c i p (d ▸ h)
  have stk := child_frame_valid c (n := 32) (by decide)
  have tableValid := (c.arithmetic .subtract).extent
  have valid := valid_layout c
  refine {
    cpu := s
    pc := go.pc
    placed := ⟨fun id => img id ▸ ctx.mapped.code (.subtract id),
      fun id => img id ▸ ctx.mapped.exec (.subtract id), fun id => img id ▸ ctx.mapped.aligned (.subtract id)⟩
    codeExtent := fun id => (ccode id).symm ▸ (c.placement (.subtract id)).window.noWrap
    alignedSP := go.pointers.work.symm ▸ (work_start c).1
    stackNoWrap := by rw [go.pointers.work]; exact Nat.le_trans (by decide) (work_start c).2
    linkAligned := child_even go even (c.mapped.aligned .wrapper)
    alignedLeft := l.symm ▸ address_aligned c a
    alignedRight := r.symm ▸ address_aligned c b
    alignedOut := d.symm ▸ address_aligned c (.work i)
    alignedTable := pool.symm ▸ (c.arithmetic .subtract).aligned
    leftReadable := l.symm ▸ ⟨a.valid valid, read_bytes (a.valid valid)
      (by change 96 % 8 = 0; decide) (read_operand c ctx a)⟩
    rightReadable := r.symm ▸ ⟨b.valid valid, read_bytes (b.valid valid)
      (by change 96 % 8 = 0; decide) (read_operand c ctx b)⟩
    tableReadable := pool.symm ▸ ⟨tableValid, read_bytes tableValid (by change 48 % 8 = 0; decide)
      (arithmetic_read c ctx .subtract)⟩
    stackReadable := f.symm ▸ ⟨stk, read_bytes stk (by change 32 % 8 = 0; decide)
      (child_read c ctx (by decide) (by decide))⟩
    outExtent := d.symm ▸ (Operand.work i).valid valid
    writeStack := f.symm ▸ write_bytes stk (by change 32 % 8 = 0; decide)
      (child_write c ctx (by decide) (by decide))
    writeOut := d.symm ▸ write_bytes ((Operand.work i).valid valid) (by change 96 % 8 = 0; decide) (write_operand c ctx i)
    outSepLeft := by rw [d, l]; exact Operand.disjoint valid fresh.1
    outSepRight := by rw [d, r]; exact Operand.disjoint valid fresh.2
    outSepCode := fun id p h => c.separated p (destStack p h.1) (.inl ⟨.subtract id, ccode id ▸ h.2⟩)
    outSepTable := fun p h => c.separated p (destStack p h.1) (.inr (.inl ⟨_, pool ▸ h.2⟩))
    stackSepLeft := fun p h => a.outsideChild valid (l ▸ h.2) (frameSpill p h.1)
    stackSepRight := fun p h => b.outsideChild valid (r ▸ h.2) (frameSpill p h.1)
    stackSepCode := fun id p h => c.separated p (frameStack p h.1) (.inl ⟨.subtract id, ccode id ▸ h.2⟩)
    stackSepTable := fun p h => c.separated p (frameStack p h.1) (.inr (.inl ⟨_, pool ▸ h.2⟩))
    stackSepOut := fun p h => (Operand.work i).outsideChild valid (d ▸ h.2) (frameSpill p h.1)
    poolMatches := by rw [pool]; exact arithmetic_match c ctx .subtract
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
    · change (readWords s.mem ((b.region (layout c.cpu)).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact canB.1
    · exact canB.2

attribute [local irreducible] native

theorem execute {base : Addr} (c : Invocation base) {s : CPU} {off : Nat} (ctx : Context c s)
    (i : Fin 11) (a b : Operand) (go : Entered c.cpu s ⟨i, .subtract a b⟩ off)
    (even : off % 2 = 0) (fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b)
    (canA : reduced (read (layout c.cpu) s.mem a))
    (canB : reduced (read (layout c.cpu) s.mem b)) :
    ChildResult c s (native s) ⟨i, .subtract a b⟩ (trace s) := by
  let child := invocation c ctx i a b go even fresh canA canB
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
      change (⟨s.reg 12#5, 96⟩ : Region).Contains p at dst
      rw [go.argument2 (.work i) rfl] at dst
      exact dst
  refine ⟨steps, final, ⟨?_, ?_⟩, unchanged, serial.pc, serial.registers _ (by decide), ?_⟩
  · let dest := ((Operand.work i).region (layout c.cpu)).base
    let lhs := (a.region (layout c.cpu)).base
    let rhs := (b.region (layout c.cpu)).base
    have ports0 : s.reg 12#5 = dest := go.argument2 (.work i) rfl
    have ports1 : s.reg 10#5 = lhs := go.argument0 a rfl
    have ports2 : s.reg 11#5 = rhs := go.argument1 b rfl
    have words (hi : Bool) : readLimbs (native s).mem (lane (destination s) hi).base = differenceLane s hi := by
      rw [serial.mem]
      exact serial_words s hi
    have value (hi : Bool) :
        (readLimbs (native s).mem (lane (destination s) hi).base).value =
          Crypto.BlsFpSub.reference (readLimbs s.mem (lane (left s) hi).base).bytes
            (readLimbs s.mem (lane (right s) hi).base).bytes := by
      rw [words]
      exact Crypto.BlsFpSub.residues_reference _ _
        (by simpa only [cpu] using child.leftCanonical hi)
        (by simpa only [cpu] using child.rightCanonical hi)
    have low := value false
    have high := value true
    have equation := congrArg₂ (Prod.mk : Nat → Nat → Nat × Nat) low high
    simp only [lane, Crypto.BlsFp2SubStandard.RISCV64.offset, Crypto.HMACSHA256.regionSlice,
      Bool.false_eq_true, if_false, if_pos rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      destination, left, right, ports0, ports1, ports2, Crypto.BlsFpSub.reference,
      Crypto.BlsFpNeg.ofLE_words] at equation
    change (readFp2 (native s).mem dest).values =
      subtract (readFp2 s.mem lhs).values (readFp2 s.mem rhs).values
    exact equation
  · intro arg diff
    exact preserved_read (valid_layout c) diff.symm unchanged
  · intro reg held
    exact serial.registers reg (by rw [show saved = 1 :: 2 :: AbiRegs by rfl, List.mem_cons, List.mem_cons]; exact Or.inr (Or.inr held))

end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64.Sub
