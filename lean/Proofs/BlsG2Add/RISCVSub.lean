import Proofs.BlsG2Add.RISCVShortBounds
import Proofs.BlsFp2SubStandard.RISCVResult
import Proofs.BlsFp2SubStandard.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Add.RISCV64.Sub

open Crypto.BlsG2Double (Callee residue pointRegion)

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


private theorem table_link {s curr : CPU} (pc : curr.pc = (BlsG2Double.RISCV64.anchor (doubleAnchor s) .sub).pc) :
    Crypto.BlsFp2SubStandard.RISCV64.constants curr = arithmeticPool s .subtract := by
  change Crypto.BlsFpSub.RISCV64.Standard.modulusRegion (childBase curr.pc) = _
  rw [pc]
  change (⟨childBase ((doubleAnchor s).pc + BitVec.ofInt 64 BlsG2Double.riscvSubDelta) +
    BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset, 48⟩ : Region) =
    ⟨(doubleAnchor s).pc + BitVec.ofInt 64 BlsG2Double.riscvMulDelta +
      BitVec.ofInt 64 Crypto.BlsFp2MulStandard.Image.riscvSubDelta +
      BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset, 48⟩
  simp only [childBase, BitVec.add_assoc]
  rfl

def invocation {base : Addr} (c : Invocation base) {s : CPU} (placed : Placed c.cpu s) (ctx : Context c.cpu s)
    (i : Fin 11) (a b : Operand) (go : Located c.cpu s ⟨.sub, i, a, b⟩)
    (fresh : (⟨.sub, i, a, b⟩ : Stage).fresh)
    (canA : reduced (operandValue (layout c.cpu) s.mem a))
    (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    BlsFp2SubStandard.RISCV64.Resources (BlsG2Double.RISCV64.anchor (doubleAnchor c.cpu) .sub).pc := by
  have aReg : s.reg 10#5 = (operandRegion (layout c.cpu) a).base := go.first
  have bReg : s.reg 11#5 = (operandRegion (layout c.cpu) b).base := go.second (by simp [Stage.callee])
  have outReg : s.reg 12#5 = (workSlot (layout c.cpu) i).base := go.output
  have l : left s = operandRegion (layout c.cpu) a := by
    unfold left; rw [aReg]; exact operand_pair _ _
  have r : right s = operandRegion (layout c.cpu) b := by
    unfold right; rw [bReg]; exact operand_pair _ _
  have d : destination s = workSlot (layout c.cpu) i := by unfold destination; rw [outReg]; rfl
  have f : Crypto.BlsFp2SubStandard.RISCV64.stack s = shortFrame c.cpu 32 := short_frame go.stack 32 (by decide)
  have pool : Crypto.BlsFp2SubStandard.RISCV64.constants s = arithmeticPool c.cpu .subtract := table_link go.pc
  have img (j : ImageId) : j.addr s = (Image.child (.subtract j)).addr c.cpu := by
    cases j <;> simp only [Image.addr, BlsG2Double.RISCV64.Image.addr, ImageId.addr, go.pc, Stage.callee]
  have ccode (j : ImageId) : codeRegion s j = extent c.cpu (Image.child (.subtract j)) := by
    unfold codeRegion extent Image.bytes BlsG2Double.RISCV64.Image.bytes
    rw [img]
  have frameSpill (p : Addr) (h : (Crypto.BlsFp2SubStandard.RISCV64.stack s).Contains p) : (layout c.cpu).spill.Contains p :=
    short_inside c 32 (by decide) (by decide) p (f ▸ h)
  have frameStack (p : Addr) (h : (Crypto.BlsFp2SubStandard.RISCV64.stack s).Contains p) : (stackRegion c.cpu).Contains p :=
    spill_inside c p (frameSpill p h)
  have destStack (p : Addr) (h : (destination s).Contains p) : (stackRegion c.cpu).Contains p :=
    work_inside c p (workSlot_inside (layout_valid c) i p (d ▸ h))
  have stk := short_valid c 32 (by decide) (by decide)
  have tableValid := c.arithmeticValid .subtract
  refine {
    cpu := s
    pc := go.pc
    placed := ⟨fun id => img id ▸ placed.image (Image.child (.subtract id)),
      fun id => img id ▸ placed.exec (Image.child (.subtract id)), fun id => img id ▸ placed.even (Image.child (.subtract id))⟩
    codeExtent := fun id => (ccode id).symm ▸ c.codeValid (Image.child (.subtract id))
    alignedSP := go.stack.symm ▸ work_aligned c
    stackNoWrap := by rw [go.stack, work_valid_nat c]; omega
    linkAligned := go.link
    alignedLeft := l.symm ▸ operand_aligned c a
    alignedRight := r.symm ▸ operand_aligned c b
    alignedOut := d.symm ▸ operand_aligned c (.temporary i)
    alignedTable := ?_
    leftReadable := l.symm ▸ ⟨operand_valid c a, read_bytes (operand_valid c a)
      (by rw [operand_width]) (operand_read c ctx a)⟩
    rightReadable := r.symm ▸ ⟨operand_valid c b, read_bytes (operand_valid c b)
      (by rw [operand_width]) (operand_read c ctx b)⟩
    tableReadable := pool.symm ▸ ⟨tableValid, read_bytes tableValid (by change 48 % 8 = 0; decide)
      (fun o h k => ctx.grants _ (c.readArithmetic .subtract o h k))⟩
    stackReadable := f.symm ▸ ⟨stk, read_bytes stk (by change 32 % 8 = 0; decide)
      (short_read c ctx 32 (by decide) (by decide))⟩
    outExtent := d.symm ▸ workSlot_valid (layout_valid c) i
    writeStack := f.symm ▸ write_bytes stk (by change 32 % 8 = 0; decide)
      (short_write c ctx 32 (by decide) (by decide))
    writeOut := d.symm ▸ write_bytes (workSlot_valid (layout_valid c) i) (by change 96 % 8 = 0; decide) (operand_write c ctx i)
    outSepLeft := by rw [d, l]; exact operand_disjoint c i a fresh.1
    outSepRight := by rw [d, r]; exact operand_disjoint c i b fresh.2
    outSepCode := fun id p h => c.stackCode (Image.child (.subtract id)) p ⟨destStack p h.1, ccode id ▸ h.2⟩
    outSepTable := fun p h => c.stackArithmetic .subtract p ⟨destStack p h.1, pool ▸ h.2⟩
    stackSepLeft := fun p h => child_operand c a p ⟨frameSpill p h.1, l ▸ h.2⟩
    stackSepRight := fun p h => child_operand c b p ⟨frameSpill p h.1, r ▸ h.2⟩
    stackSepCode := fun id p h => c.stackCode (Image.child (.subtract id)) p ⟨frameStack p h.1, ccode id ▸ h.2⟩
    stackSepTable := fun p h => c.stackArithmetic .subtract p ⟨frameStack p h.1, pool ▸ h.2⟩
    stackSepOut := fun p h => child_operand c (.temporary i) p
      ⟨frameSpill p h.1, show (workSlot (layout c.cpu) i).Contains p from d ▸ h.2⟩
    poolMatches := by rw [pool]; exact ctx.arithmetic .subtract
    leftCanonical := ?_
    rightCanonical := ?_
  }
  · rw [pool]
    have align := c.readArithmetic .subtract 0 (by decide) (by change 8 ≤ 48; decide)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      Bool.and_eq_true, beq_iff_eq] at align
    exact align.1
  · intro upper
    rw [l]
    cases upper
    · change (readWords s.mem ((operandRegion (layout c.cpu) a).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact canA.1
    · exact canA.2
  · intro upper
    rw [r]
    cases upper
    · change (readWords s.mem ((operandRegion (layout c.cpu) b).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact canB.1
    · exact canB.2

attribute [local irreducible] native

theorem execute {base : Addr} (c : Invocation base) {s : CPU} (placed : Placed c.cpu s) (ctx : Context c.cpu s)
    (i : Fin 11) (a b : Operand) (go : Located c.cpu s ⟨.sub, i, a, b⟩)
    (fresh : (⟨.sub, i, a, b⟩ : Stage).fresh)
    (canA : reduced (operandValue (layout c.cpu) s.mem a))
    (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    Path c.cpu s (trace s) (native s) ∧
      StageEffect (layout c.cpu) ⟨.sub, i, a, b⟩ s.mem (native s).mem ∧
      (native s).pc = s.reg 1#5 ∧ (native s).reg 2#5 = (layout c.cpu).work ∧
      (∀ j : Fin 13, (native s).reg (frameSlot j.val).register = s.reg (frameSlot j.val).register) ∧
      ((native s).reg 3#5 = s.reg 3#5 ∧ (native s).reg 4#5 = s.reg 4#5) := by
  let child := invocation c placed ctx i a b go fresh canA canB
  have cpu : child.cpu = s := rfl
  have path := native_path child
  have serial := serial_result child
  rw [cpu] at path serial
  have preserved := serial.registers
  refine ⟨lift_child (BlsG2Double.RISCV64.lift_subtract go.pc path), ⟨?_, ?_⟩, serial.pc,
    (preserved _ (by decide)).trans go.stack, ?_,
    ⟨preserved _ (by decide), preserved _ (by decide)⟩⟩
  · let dest := (workSlot (layout c.cpu) i).base
    let lhs := (operandRegion (layout c.cpu) a).base
    let rhs := (operandRegion (layout c.cpu) b).base
    have ports0 : s.reg 12#5 = dest := go.output
    have ports1 : s.reg 10#5 = lhs := go.first
    have ports2 : s.reg 11#5 = rhs := go.second (by simp [Stage.callee])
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
  · intro p spill work
    apply serial.unchanged
    intro h
    rcases h with stk | dst
    · exact spill (short_inside c 32 (by decide) (by decide) p
        ((show Crypto.BlsFp2SubStandard.RISCV64.stack s = shortFrame c.cpu 32 from short_frame go.stack 32 (by decide)) ▸ stk))
    · apply work
      have output : s.reg 12#5 = (workSlot (layout c.cpu) i).base := go.output
      change (⟨s.reg 12#5, 96⟩ : Region).Contains p at dst
      rw [output] at dst
      exact dst
  · intro j
    apply preserved
    fin_cases j <;> decide

end Crypto.BlsG2Add.RISCV64.Sub
