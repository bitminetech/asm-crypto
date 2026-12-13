import Proofs.BlsFp2MulStandard.ARMCode
import Proofs.BlsFp2Mul.ARMProductPlan

namespace Crypto.BlsFp2MulStandard.ARM64

open Crypto.BlsFp2Mul.ARM64 hiding firstOperands firstTerm load_first first_term preparesProducts ProductBoundary prepare_products
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64 addWithCarry64_add)
open Crypto.Poly1305.ARM64 (adc adds run_append addWithCarry64_word)
open Crypto.Kzg.FrMul (pack addWords addWords_no_wrap)
open Crypto.Kzg.FrMul.ARM64 (adcs)
open Crypto.BlsFpMul (radix wordRadix)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.ARM64 (pstate_write pstate_after_advance pstate_after_set)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

private def loadSix (base : Arm64.Reg) (off : Nat) (reg : Nat → Arm64.Reg) : List Arm64.Instr :=
  [ldp (reg 0) (reg 1) base off, ldp (reg 2) (reg 3) base (off+16), ldp (reg 4) (reg 5) base (off+32)]

def firstOperands : List Arm64.Instr :=
  [move .x26 .x0, move .x28 .x1] ++ loadSix .x26 0 multiplicandRegister ++ [move .x25 .x28]

def firstTerm : List Arm64.Instr := (firstOperands ++ productCode) ++ stackStoreWide 0

def preparesProducts : List Arm64.Instr := (firstTerm ++ secondTerm) ++ crossTerm

structure ProductBoundary (s : Arm64.State) : Prop where
  scratch : (workRegion s).Valid
  left : (wordRegion (s.readReg64 .x0) 12).Valid
  right : (wordRegion (s.readReg64 .x1) 12).Valid
  leftApart : (workRegion s).Disjoint (wordRegion (s.readReg64 .x0) 12)
  rightApart : (workRegion s).Disjoint (wordRegion (s.readReg64 .x1) 12)
  readLeft : ReadWords s.mem (s.readReg64 .x0) 12
  readRight : ReadWords s.mem (s.readReg64 .x1) 12
  readScratch : ReadWords s.mem s.sp 36
  writeScratch : WriteWords s.mem s.sp 36
  aligned : s.sp &&& 15#64 = 0#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem load_first (s : Arm64.State) (reads : ReadWords s.mem (s.readReg64 .x0) 6) :
    let out := runDecoded firstOperands s
    multiplicand out = readWords s.mem (s.readReg64 .x0) 6 ∧
    out.readReg64 .x25 = s.readReg64 .x1 ∧
    out.readReg64 .x26 = s.readReg64 .x0 ∧ out.readReg64 .x28 = s.readReg64 .x1 ∧ Stable s out := by
  have h0 := reads 0 (by decide)
  have h1 := reads 1 (by decide)
  have h2 := reads 2 (by decide)
  have h3 := reads 3 (by decide)
  have h4 := reads 4 (by decide)
  have h5 := reads 5 (by decide)
  simp [Arm64.Reg.x0, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [firstOperands, loadSix, indices, lane, wideRegisters, rowWords,
      multiplicand, multiplicandRegister, multiplicandRegisters, runDecoded, readWords, range_six,
      ldp, move, addPtr, adds, adcs, adc, addWords, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set, addWithCarry64_add,
      BitVec.add_assoc, BitVec.ofNat_add, h0, h1, h2, h3, h4, h5,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
      Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27,
      Arm64.Reg.x28, Arm64.Reg.xzr, Arm64.Reg.lr]

attribute [local irreducible] runDecoded

theorem first_term (s : Arm64.State) (align : s.sp &&& 15#64 = 0#64)
    (a : ReadWords s.mem (s.readReg64 .x0) 6) (b : ReadWords s.mem (s.readReg64 .x1) 6)
    (scratch : WriteWords s.mem s.sp 12) :
    Nonempty (WrittenTerm s (runDecoded firstTerm s) (s.readReg64 .x0) (s.readReg64 .x1) 0
      (pack (readWords s.mem (s.readReg64 .x0) 6) * pack (readWords s.mem (s.readReg64 .x1) 6))) := by
  let inputs := runDecoded firstOperands s
  let product := runDecoded productCode inputs
  let out := runDecoded (stackStoreWide 0) product
  obtain ⟨left, source, aSaved, bSaved, before⟩ := load_first s a
  have bRead : ReadWords inputs.mem (inputs.readReg64 .x25) 6 := by
    change ReadWords (runDecoded firstOperands s).mem ((runDecoded firstOperands s).readReg64 .x25) 6
    rw [before.memory, source]
    exact b
  obtain ⟨value, after⟩ := product_value inputs (readWords_grants_from_table bRead)
  have all := before.trans after.toStable
  have tempWrite : WriteWords product.mem (product.sp + BitVec.ofNat 64 0) 12 := by
    change WriteWords (runDecoded productCode inputs).mem ((runDecoded productCode inputs).sp + _) 12
    simpa [all.memory, all.stack] using scratch
  obtain ⟨store, final⟩ := store_wide product 0 (all.stack ▸ align) tempWrite
  have nativeWords : rightWords inputs = readWords s.mem (s.readReg64 .x1) 6 := by
    have base : inputs.readReg64 .x25 = s.readReg64 .x1 := source
    have mem : inputs.mem = s.mem := before.memory
    simp [rightWords, digit, readWords, range_six, base, mem]
  have writeFrame : out.mem = writeWords s.mem (s.sp + BitVec.ofNat 64 0) (atLane product 0) 12 := by
    rw [store, all.memory, all.stack]
  have stackFrame := final.stack.trans all.stack
  rw [firstTerm, run_append, run_append]
  refine ⟨⟨atLane product 0, writeFrame, ?_, stackFrame, final.status.trans all.status, ?_, ?_, ?_, ?_⟩⟩
  · change pack (readWords out.mem (out.sp + BitVec.ofNat 64 0) 12) = _
    rw [writeFrame, stackFrame, readWords_written _ _ _ _ (by decide), (read_at_lane product).1]
    exact value.trans (by rw [nativeWords]; exact congrArg (fun w => pack w * pack (readWords s.mem (s.readReg64 .x1) 6)) left)
  all_goals
    change out.readReg64 (.gpr _) = _
    have same (r : BitVec 5) : out.readReg64 (.gpr r) = product.readReg64 (.gpr r) := by
      have kept : out.regs = product.regs := final.regs
      simp only [Arm64.State.readReg64, kept]
    rw [same]
  · exact all.destination
  · exact after.inputA.trans aSaved
  · exact after.inputB.trans bSaved
  · exact all.link

set_option maxRecDepth 14000 in
set_option maxHeartbeats 14000000 in
theorem prepare_products (s : Arm64.State) (b : ProductBoundary s)
    (a0 a1 b0 b1 : Nat)
    (ea0 : pack (coefficient s.mem (s.readReg64 .x0) 0) = a0)
    (ea1 : pack (coefficient s.mem (s.readReg64 .x0) 1) = a1)
    (eb0 : pack (coefficient s.mem (s.readReg64 .x1) 0) = b0)
    (eb1 : pack (coefficient s.mem (s.readReg64 .x1) 1) = b1)
    (ha0 : a0 < modulus) (ha1 : a1 < modulus) (hb0 : b0 < modulus) (hb1 : b1 < modulus) :
    PreparedProducts s (runDecoded (preparesProducts) s) a0 a1 b0 b1 := by
  let first := runDecoded firstTerm s
  let second := runDecoded secondTerm first
  let cross := runDecoded crossTerm second
  obtain ⟨p0⟩ := first_term s b.aligned (fun _ some => b.readLeft _ (by omega))
    (fun _ some => b.readRight _ (by omega)) (fun _ some => b.writeScratch _ (by omega))
  have m0 : first.mem = _ := p0.memory
  have stack0 : first.sp = s.sp := p0.stack
  have a0p : first.readReg64 .x26 = s.readReg64 .x0 := p0.left
  have b0p : first.readReg64 .x28 = s.readReg64 .x1 := p0.right
  have out0 := write_work_outside s.mem s b.scratch 0 12 (by decide) (by decide) p0.words
  have frame0 (p : Word) (outside : ¬(workRegion s).Contains p) : first.mem.cells p = s.mem.cells p := by
    rw [m0]
    exact out0 p outside
  have scratchR0 : ReadWords first.mem s.sp 36 := by rw [m0]; exact keep_read s _ _ _ 0 _ b.readScratch
  have scratchW0 : WriteWords first.mem s.sp 36 := by rw [m0]; exact keep_write s _ _ _ 0 _ b.writeScratch
  have left0 : ReadWords first.mem (s.readReg64 .x0) 12 := by rw [m0]; exact keep_read s _ _ _ 0 _ b.readLeft
  have right0 : ReadWords first.mem (s.readReg64 .x1) 12 := by rw [m0]; exact keep_read s _ _ _ 0 _ b.readRight
  obtain ⟨p1⟩ := second_term first (stack0 ▸ b.aligned)
    (by rw [a0p]; exact sub_read (offset := 6) left0 (by decide))
    (by rw [b0p]; exact sub_read (offset := 6) right0 (by decide))
    (by rw [stack0]; exact sub_write (offset := 12) scratchW0 (by decide))
  have m1 : second.mem = writeWords first.mem (s.sp + 96#64) p1.words 12 := by
    have actual : second.mem = _ := p1.memory
    rwa [stack0] at actual
  have stack1 : second.sp = s.sp := p1.stack.trans stack0
  have a1p : second.readReg64 .x26 = s.readReg64 .x0 := p1.left.trans a0p
  have b1p : second.readReg64 .x28 = s.readReg64 .x1 := p1.right.trans b0p
  have frame1 (p : Word) (outside : ¬(workRegion s).Contains p) : second.mem.cells p = s.mem.cells p := by
    rw [m1]
    exact (write_work_outside first.mem s b.scratch 96 12 (by decide) (by decide) p1.words p outside).trans (frame0 p outside)
  have scratchR1 : ReadWords second.mem s.sp 36 := by rw [m1]; exact keep_read s _ _ _ 96 _ scratchR0
  have scratchW1 : WriteWords second.mem s.sp 36 := by rw [m1]; exact keep_write s _ _ _ 96 _ scratchW0
  have left1 : ReadWords second.mem (second.readReg64 .x26) 12 := by
    rw [m1, a1p]
    exact keep_read s _ _ _ 96 _ left0
  have right1 : ReadWords second.mem (second.readReg64 .x28) 12 := by
    rw [m1, b1p]
    exact keep_read s _ _ _ 96 _ right0
  have origA (i : Fin 2) :
      coefficient second.mem (second.readReg64 .x26) i = coefficient s.mem (s.readReg64 .x0) i := by
    rw [a1p]
    exact restore_input b.left b.leftApart frame1 i
  have origB (i : Fin 2) :
      coefficient second.mem (second.readReg64 .x28) i = coefficient s.mem (s.readReg64 .x1) i := by
    rw [b1p]
    exact restore_input b.right b.rightApart frame1 i
  obtain ⟨p2⟩ := cross_term second (stack1 ▸ b.aligned) left1 right1
    (by rw [crossAddress, stack1]; exact sub_read (offset := 24) scratchR1 (by decide))
    (by rw [crossAddress, stack1]; exact sub_write (offset := 24) scratchW1 (by decide))
    a0 a1 b0 b1
    (by simpa [coefficient] using (congrArg pack (origA 0)).trans ea0)
    (by simpa [coefficient] using (congrArg pack (origA 1)).trans ea1)
    (by simpa [coefficient] using (congrArg pack (origB 0)).trans eb0)
    (by simpa [coefficient] using (congrArg pack (origB 1)).trans eb1)
    ha0 ha1 hb0 hb1
  have m2 : cross.mem =
      writeWords (writeWords second.mem (s.sp + 192#64) p2.temporary 6) (s.sp + 192#64) p2.words 12 := by
    have native : cross.mem = _ := p2.memory
    rwa [crossAddress, stack1] at native
  have stack2 : cross.sp = s.sp := p2.stack.trans stack1
  have scratchVal0 : pack (readWords first.mem s.sp 12) = a0*b0 := by
    have value : pack (readWords first.mem (first.sp + 0#64) 12) = _ := p0.result
    rw [stack0, BitVec.add_zero] at value
    have x : pack (readWords s.mem (s.readReg64 .x0) 6) = a0 := by simpa [coefficient] using ea0
    have y : pack (readWords s.mem (s.readReg64 .x1) 6) = b0 := by simpa [coefficient] using eb0
    exact value.trans (congrArg₂ (· * ·) x y)
  have scratchVal1 : pack (readWords second.mem (s.sp + 96#64) 12) = a1*b1 := by
    have value : pack (readWords second.mem (second.sp + 96#64) 12) = _ := p1.result
    have fromA := congrArg pack (restore_input b.left b.leftApart frame0 1)
    have fromB := congrArg pack (restore_input b.right b.rightApart frame0 1)
    have x : pack (readWords first.mem (first.readReg64 .x26 + 48#64) 6) = a1 := by
      rw [a0p]
      simpa [coefficient] using fromA.trans ea1
    have y : pack (readWords first.mem (first.readReg64 .x28 + 48#64) 6) = b1 := by
      rw [b0p]
      simpa [coefficient] using fromB.trans eb1
    rw [stack1] at value
    exact value.trans (congrArg₂ (· * ·) x y)
  have other (m : Arm64.Memory) (so sn wo wn : Nat) (w : Nat → Word)
      (hso : so + 8*sn ≤ 288) (hw : wo+8*wn ≤ 288) (sa : 0 < sn) (wa : 0 < wn)
      (apart : (slice (workRegion s) so (8*sn)).Disjoint (slice (workRegion s) wo (8*wn))) :
      readWords (writeWords m (s.sp + BitVec.ofNat 64 wo) w wn)
        (s.sp + BitVec.ofNat 64 so) sn = readWords m (s.sp + BitVec.ofNat 64 so) sn :=
    readWords_other m _ _ _ _ w (word_slice_valid b.scratch hso sa) (word_slice_valid b.scratch hw wa) apart
  have aSheet (m : Arm64.Memory) (w : Nat → Word) :
      readWords (writeWords m (s.sp + 96#64) w 12) s.sp 12 = readWords m s.sp 12 := by
    simpa using other m 0 12 96 12 w (by decide) (by decide) (by decide) (by decide)
      (slices_disjoint _ _ _ _ _ b.scratch (by decide) (by change _ ≤ 288; decide) (by decide) (by decide))
  have bSheet (m : Arm64.Memory) (so : Nat) (w : Nat → Word) (n : Nat)
      (soFits : so + 96 ≤ 192) (nFits : 8*n ≤ 96) (positive : 0 < n) :
      readWords (writeWords m (s.sp + 192#64) w n) (s.sp + BitVec.ofNat 64 so) 12 =
        readWords m (s.sp + BitVec.ofNat 64 so) 12 :=
    other m so 12 192 n w (by omega) (by omega) (by decide) positive
      (slices_disjoint _ _ _ _ _ b.scratch soFits (by change 192+8*n ≤ 288; omega) (by decide) (by omega))
  simp only [preparesProducts, run_append]
  refine ⟨?_, ?_, ?_, ?_, stack2, p2.status.trans (p1.running.trans p0.running),
    p2.destination.trans (p1.destination.trans p0.destination), p2.link.trans (p1.link.trans p0.link), ?_⟩
  · change pack (readWords cross.mem cross.sp 12) = _
    rw [stack2, m2,
      show readWords _ s.sp 12 = readWords _ s.sp 12 by
        simpa using (bSheet (writeWords second.mem (s.sp + 192#64) p2.temporary 6) 0 p2.words 12
          (by decide) (by decide) (by decide)),
      show readWords (writeWords second.mem (s.sp + 192#64) p2.temporary 6) s.sp 12 = _ by
        simpa using bSheet second.mem 0 p2.temporary 6 (by decide) (by decide) (by decide),
      m1, aSheet, scratchVal0]
  · change pack (readWords cross.mem (cross.sp + 96#64) 12) = _
    rw [stack2, m2, bSheet _ 96 _ _ (by decide) (by decide) (by decide),
      bSheet _ 96 _ _ (by decide) (by decide) (by decide), scratchVal1]
  · change pack (readWords cross.mem (crossAddress cross) 12) = _
    exact p2.result
  · intro p outside
    change cross.mem.cells p = _
    rw [m2]
    exact (write_work_outside _ s b.scratch 192 12 (by decide) (by decide) _ p outside).trans
      ((write_work_outside _ s b.scratch 192 6 (by decide) (by decide) _ p outside).trans (frame1 p outside))
  · change ReadWords cross.mem cross.sp 36
    rw [stack2, m2]
    exact keep_read s _ _ _ 192 _ (fun i hi => writeWords_canRead _ _ _ _ _ _ (scratchR1 i hi))

end Crypto.BlsFp2MulStandard.ARM64
