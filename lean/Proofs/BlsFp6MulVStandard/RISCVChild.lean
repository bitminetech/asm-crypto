import Proofs.BlsFp6MulVStandard.RISCVWrapperPath
import Proofs.BlsFp2MulNrStandard.RISCVResult

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp2 readFp6 fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.BlsFp2MulNrStandard.RISCV64
  (Resources ImageId codeRegion constants left destination lane lane_valid lane_inside serial_result)
open Crypto.BlsFpSub.RISCV64.Standard (Readable)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def nestedCode (s : CPU) (id : ImageId) := codeRegion (child s) id
def sourceHigh (s : CPU) := slice (fullRegion (input s)) 192 96

structure Inputs (s : CPU) where
  stackExtent : (stack s).Valid
  stackNoWrap : 240 ≤ (s.reg 2#5).toNat
  spAligned : (s.reg 2#5).toNat % 16 = 0
  pcAligned : s.pc.toNat % 2 = 0
  inputAligned : (input s).toNat % 8 = 0
  inputExtent : (fullRegion (input s)).Valid
  canonical : (readFp6 s.mem (input s)).canonical
  codeExtent : ∀ id, (nestedCode s id).Valid
  tableExtent : ∀ hi, (constants (child s) hi).Valid
  tableAligned : ∀ hi, (constants (child s) hi).base.toNat % 8 = 0
  stackInput : (stack s).Disjoint (fullRegion (input s))
  stackCode : ∀ id, (stack s).Disjoint (nestedCode s id)
  stackTable : ∀ hi, (stack s).Disjoint (constants (child s) hi)
  readInput : ∀ p, (fullRegion (input s)).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true
  readTable : ∀ hi p, (constants (child s) hi).Contains p → s.mem.canRead p 1 = true
  tableWords : ∀ hi, readLimbs s.mem (constants (child s) hi).base = modulusWords

attribute [local irreducible] child entered

theorem frame_base (s : CPU) : (frame s).base = frameAddress s := by
  simp only [frame, stack, slice, frameAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem before_child (s : CPU) (b : Inputs s) (p : Entered s) (q : Addr)
    (away : ¬ (stack s).Contains q) : (child s).mem.cells q = s.mem.cells q := by
  have within := slice_inside (stack s) 128 112 b.stackExtent (by change 128 + 112 ≤ 240; decide) (by decide)
  have valid := slice_valid (stack s) 128 112 b.stackExtent (by change 128 + 112 ≤ 240; decide) (by decide)
  have far := caller_outside_delta (frame s) valid q (fun h => away (within q h))
  change 112 ≤ (q - (frame s).base).toNat at far
  rw [frame_base] at far
  rw [child_mem s p, frameMemory]
  exact writeWords_outside _ _ _ 13 q (by omega)

theorem input_words (s : CPU) (i : Inputs s) (p : Entered s) :
    readFp2 (child s).mem (left (child s)).base = (readFp6 s.mem (input s)).c2 := by
  change readFp2 (child s).mem (input (child s)) = readFp2 s.mem (input s + 192#64)
  have source : (entered s).reg 10#5 = input s + 192#64 := p.source
  change readFp2 (child s).mem ((child s).reg 10#5) = _
  rw [child_reg s 10#5 (by decide), source]
  apply fp2_bytes_agree _ _ (slice_valid (fullRegion (s.reg 10#5)) 192 96 i.inputExtent
    (by change 192 + 96 ≤ 288; decide) (by decide))
  intro q h
  exact before_child s i p q (fun hit => i.stackInput q ⟨hit,
    slice_inside _ 192 96 i.inputExtent (by change 192 + 96 ≤ 288; decide) (by decide) _ h⟩)

theorem child_window (s : CPU) (p : Entered s) :
    left (child s) = sourceHigh s ∧ destination (child s) = scratch s ∧
    Crypto.BlsFp2MulNrStandard.RISCV64.stack (child s) = fp2Frame s := by
  refine ⟨?_, ?_, ?_⟩
  · change Region.mk ((child s).reg 10#5) 96 = _
    have source : (entered s).reg 10#5 = input s + 192#64 := p.source
    rw [child_reg s 10#5 (by decide), source]; rfl
  · change Region.mk ((child s).reg 11#5) 96 = _
    have target : (entered s).reg 11#5 = temporary s := p.target
    rw [child_reg s 11#5 (by decide), target]
    simp only [scratch, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · change Region.mk ((child s).reg 2#5 - 32#64) 32 = _
    rw [child_reg s 2#5 (by decide), p.stack]
    simp [fp2Frame, slice, stack, temporary, BitVec.sub_sub]

private theorem residue_alignment (a b : Addr) (n : Nat) (divides : n ∣ (2 ^ 64))
    (ha : a.toNat % n = 0) (hb : b.toNat % n = 0) : (a + b).toNat % n = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, ha, hb, Nat.zero_add, Nat.zero_mod]

private theorem bytes_read (s : CPU) (p : Entered s) (q : Addr) (h : s.mem.canRead q 1 = true) :
    (child s).mem.canRead q 1 = true := by
  rw [child_mem s p, frameMemory]
  exact writeWords_canRead _ _ _ _ _ _ h

private theorem bytes_write (s : CPU) (p : Entered s) (q : Addr) (h : s.mem.canWrite q 1 = true) :
    (child s).mem.canWrite q 1 = true := by
  rw [child_mem s p, frameMemory]
  simpa only [writeWords_canWrite] using h

def childResources (s : CPU) (i : Inputs s) (placed : Placed s (child s)) : Resources (calleeAddr s) := by
  have p := entered_effect s
  have regions := child_window s p
  have src := regions.1
  have out := regions.2.1
  have work := regions.2.2
  have srcFit : (sourceHigh s).Valid := slice_valid _ 192 96 i.inputExtent
    (by change 192 + 96 ≤ 288; decide) (by decide)
  have outFit : (scratch s).Valid := slice_valid _ 32 96 i.stackExtent
    (by change 32 + 96 ≤ 240; decide) (by decide)
  have workFit : (fp2Frame s).Valid := slice_valid _ 0 32 i.stackExtent
    (by change 0 + 32 ≤ 240; decide) (by decide)
  have srcIn q := slice_inside _ 192 96 i.inputExtent (by change 192 + 96 ≤ 288; decide) (by decide) q
  have outIn q := slice_inside _ 32 96 i.stackExtent (by change 32 + 96 ≤ 240; decide) (by decide) q
  have workIn q := slice_inside _ 0 32 i.stackExtent (by change 0 + 32 ≤ 240; decide) (by decide) q
  have sp : ((child s).reg 2#5).toNat = (s.reg 2#5).toNat - 208 := by
    rw [child_reg s 2#5 (by decide), p.stack, temporary]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 208 ≤ _; have := i.stackNoWrap; omega))
  have bodyReader : Readable (left (child s)) (child s).mem := by
    rw [src]
    exact ⟨srcFit, fun q h => bytes_read s p q (i.readInput q (srcIn q h))⟩
  refine {
    cpu := child s, pc := child_pc s p,
    placed := ⟨fun id => placed.image (.child id), fun id => placed.exec (.child id),
      fun id => placed.even (.child id)⟩,
    codeExtent := i.codeExtent, alignedSP := by rw [sp]; have := i.spAligned; have := i.stackNoWrap; omega,
    stackNoWrap := by rw [sp]; have := i.stackNoWrap; omega,
    linkAligned := by
      rw [child_link s p]
      exact residue_alignment _ _ _ (by decide) i.pcAligned (by decide),
    alignedLeft := ?_, alignedRight := ?_, alignedOut := ?_, alignedTable := i.tableAligned,
    leftReadable := bodyReader, rightReadable := bodyReader,
    tableReadable := fun hi => ⟨i.tableExtent hi, fun q h => bytes_read s p q (i.readTable hi q h)⟩,
    stackReadable := ?_, outExtent := out.symm ▸ outFit, writeStack := ?_, writeOut := ?_,
    outSepLeft := ?_, outSepRight := ?_, outSepCode := ?_, outSepTable := ?_,
    stackSepLeft := ?_, stackSepRight := ?_, stackSepCode := ?_, stackSepTable := ?_,
    stackSepOut := ?_, poolMatches := ?_, leftCanonical := ?_, rightCanonical := ?_ }
  · rw [src]
    exact residue_alignment _ _ _ (by decide) i.inputAligned (by decide)
  · change (left (child s)).base.toNat % 8 = 0
    rw [src]
    exact residue_alignment _ _ _ (by decide) i.inputAligned (by decide)
  · change ((child s).reg 11#5).toNat % 8 = 0
    have target : (entered s).reg 11#5 = temporary s := p.target
    rw [child_reg s 11#5 (by decide), target]
    have location := (child_reg s 2#5 (by decide)).trans p.stack
    rw [← location, sp]
    have := i.spAligned
    have := i.stackNoWrap
    omega
  · rw [work]; exact ⟨workFit, fun q h => bytes_read s p q (i.readStack q (workIn q h))⟩
  · rw [work]; exact fun q h => bytes_write s p q (i.writeStack q (workIn q h))
  · rw [out]; exact fun q h => bytes_write s p q (i.writeStack q (outIn q h))
  · rw [out, src]; exact fun q ⟨h,g⟩ => i.stackInput q ⟨outIn q h,srcIn q g⟩
  · change (destination (child s)).Disjoint (left (child s))
    rw [out, src]; exact fun q ⟨h,g⟩ => i.stackInput q ⟨outIn q h,srcIn q g⟩
  · intro id
    rw [out]; exact fun q ⟨h,g⟩ => i.stackCode id q ⟨outIn q h,g⟩
  · intro hi
    rw [out]; exact fun q ⟨h,g⟩ => i.stackTable hi q ⟨outIn q h,g⟩
  · rw [work, src]; exact fun q ⟨h,g⟩ => i.stackInput q ⟨workIn q h,srcIn q g⟩
  · change (Crypto.BlsFp2MulNrStandard.RISCV64.stack (child s)).Disjoint (left (child s))
    rw [work, src]; exact fun q ⟨h,g⟩ => i.stackInput q ⟨workIn q h,srcIn q g⟩
  · intro id
    rw [work]; exact fun q ⟨h,g⟩ => i.stackCode id q ⟨workIn q h,g⟩
  · intro hi
    rw [work]; exact fun q ⟨h,g⟩ => i.stackTable hi q ⟨workIn q h,g⟩
  · rw [work, out]
    exact slices_disjoint _ 0 32 32 96 i.stackExtent (by decide) (by change 32+96 ≤ 240; decide)
      (by decide) (by decide)
  · intro hi
    apply Eq.trans (b := readLimbs s.mem (constants (child s) hi).base) _ (i.tableWords hi)
    have shape : Region.mk (constants (child s) hi).base 48 = constants (child s) hi := by cases hi <;> rfl
    apply words_agree _ _ (shape.symm ▸ i.tableExtent hi)
    exact fun q h => before_child s i p q (fun hit => i.stackTable hi q ⟨hit,shape ▸ h⟩)
  · intro hi
    change (readLimbs (child s).mem (lane (left (child s)) hi).base).value < modulus
    have val := input_words s i p
    cases hi
    · have h := congrArg Crypto.BlsFp2Add.Coefficients.c0 val
      simp only [Crypto.BlsFp2MulNrStandard.RISCV64.laneLow]
      change Crypto.BlsFpNeg.ARM64.readWords (child s).mem (left (child s)).base = _ at h
      change (Crypto.BlsFpNeg.ARM64.readWords _ _).value < _
      rw [h]; exact i.canonical.2.2.1
    · have h := congrArg Crypto.BlsFp2Add.Coefficients.c1 val
      simp only [Crypto.BlsFp2MulNrStandard.RISCV64.laneHigh]
      change Crypto.BlsFpNeg.ARM64.readWords (child s).mem ((left (child s)).base + 48#64) = _ at h
      change (Crypto.BlsFpNeg.ARM64.readWords _ _).value < _
      rw [h]; exact i.canonical.2.2.2
  · intro hi
    change (readLimbs (child s).mem (lane (left (child s)) hi).base).value < modulus
    have val := input_words s i p
    cases hi
    · have h := congrArg Crypto.BlsFp2Add.Coefficients.c0 val
      simp only [Crypto.BlsFp2MulNrStandard.RISCV64.laneLow]
      change Crypto.BlsFpNeg.ARM64.readWords (child s).mem (left (child s)).base = _ at h
      change (Crypto.BlsFpNeg.ARM64.readWords _ _).value < _
      rw [h]; exact i.canonical.2.2.1
    · have h := congrArg Crypto.BlsFp2Add.Coefficients.c1 val
      simp only [Crypto.BlsFp2MulNrStandard.RISCV64.laneHigh]
      change Crypto.BlsFpNeg.ARM64.readWords (child s).mem ((left (child s)).base + 48#64) = _ at h
      change (Crypto.BlsFpNeg.ARM64.readWords _ _).value < _
      rw [h]; exact i.canonical.2.2.2

def afterChild (s : CPU) := Crypto.BlsFp2MulNrStandard.RISCV64.native (child s)

structure ChildState (s t : CPU) : Prop where
  cursor : t.pc = s.pc + 42#64
  stack : t.reg 2#5 = temporary s
  src : t.reg 18#5 = input s
  dst : t.reg 9#5 = output s
  status : t.reg 10#5 = 0#64
  registers : ∀ r ∈ Crypto.BlsFp2MulNrStandard.RISCV64.saved, t.reg r = (child s).reg r
  values : readFp2 t.mem (temporary s) = Crypto.BlsFp2MulNr.multiplyNonresidue (readFp6 s.mem (input s)).c2
  outside : ∀ q, ¬ (fp2Frame s).Contains q → ¬ (scratch s).Contains q → t.mem.cells q = (child s).mem.cells q

private theorem arithmetic (t : CPU) (v : Crypto.BlsFp2Add.Coefficients)
    (words : readFp2 t.mem (left t).base = v) :
    readFp2 (Crypto.BlsFp2MulNrStandard.RISCV64.finalMemory t) (destination t).base =
      Crypto.BlsFp2MulNr.multiplyNonresidue v := by
  have lo := Crypto.BlsFp2MulNrStandard.RISCV64.serial_words t false
  have hi := Crypto.BlsFp2MulNrStandard.RISCV64.serial_words t true
  have a := congrArg Crypto.BlsFp2Add.Coefficients.c0 words
  have b := congrArg Crypto.BlsFp2Add.Coefficients.c1 words
  unfold Crypto.BlsFp2MulNrStandard.RISCV64.differenceLane at lo hi
  simp only [Crypto.BlsFp2MulNrStandard.RISCV64.laneLow,
    Crypto.BlsFp2MulNrStandard.RISCV64.laneHigh, if_true, Bool.false_eq_true, if_false] at lo hi
  change readLimbs t.mem (left t).base = _ at a
  change readLimbs t.mem ((left t).base + 48#64) = _ at b
  rw [a, b] at lo hi
  unfold readFp2 Crypto.BlsFp2MulNr.multiplyNonresidue
  exact congrArg₂ Crypto.BlsFp2Add.Coefficients.mk lo hi

private theorem transfer (s t : CPU) (i : Inputs s) (c : Resources (calleeAddr s))
    (before : c.cpu = child s) (r : Crypto.BlsFp2MulNrStandard.RISCV64.SerialResult c.cpu t) :
    ChildState s t := by
  have p := entered_effect s
  obtain ⟨_, out, work⟩ := child_window s p
  have stack := r.registers 2#5 (by decide)
  have src := r.registers 18#5 (by decide)
  have dst := r.registers 9#5 (by decide)
  have words := input_words s i p
  have mem := r.mem
  rw [before] at stack src dst mem
  refine ⟨r.pc.trans (before.symm ▸ child_link s p), ?_, ?_, ?_, r.zero, ?_, ?_, ?_⟩
  · exact stack.trans ((child_reg s 2#5 (by decide)).trans p.stack)
  · exact src.trans ((child_reg s 18#5 (by decide)).trans p.srcSaved)
  · exact dst.trans ((child_reg s 9#5 (by decide)).trans p.dstSaved)
  · rw [← before]
    exact r.registers
  · have dest : (destination (child s)).base = temporary s := by
      change (child s).reg 11#5 = temporary s
      exact (child_reg s 11#5 (by decide)).trans p.target
    rw [← dest, mem]
    exact arithmetic _ _ words
  · intro q f o
    rw [← before]
    apply r.unchanged
    intro overlap
    rw [before] at overlap
    rcases overlap with frame | dest
    · exact f (work ▸ frame)
    · exact o (out ▸ dest)

theorem child_cpu (s : CPU) (i : Inputs s) (placed : Placed s (child s)) :
    (childResources s i placed).cpu = child s := rfl

attribute [local irreducible] childResources

theorem child_effect (s : CPU) (i : Inputs s) (placed : Placed s (child s)) :
    Path s (child s) (Crypto.BlsFp2MulNrStandard.RISCV64.trace (child s)) (afterChild s) ∧
      ChildState s (afterChild s) := by
  let c := childResources s i placed
  have path := Crypto.BlsFp2MulNrStandard.RISCV64.native_path c
  have data := serial_result c
  have eq : c.cpu = child s := child_cpu s i placed
  rw [eq] at path
  have data' : Crypto.BlsFp2MulNrStandard.RISCV64.SerialResult c.cpu (afterChild s) := by
    simpa only [eq, afterChild] using data
  exact ⟨lift_child path, transfer s _ i c eq data'⟩

#print axioms childResources
#print axioms child_effect

end Crypto.BlsFp6MulVStandard.RISCV64
