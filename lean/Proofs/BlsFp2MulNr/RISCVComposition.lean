import Proofs.BlsFp2MulNr.RISCVLinked
import Proofs.BlsFp2MulNr.Limbs
import Proofs.BlsFp12Conjugate.Fp6Memory
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFp2MulNr.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (runDecoded run_keeps_register)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside words_agree)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.ARM64.Imported (caller_outside_delta)

set_option maxRecDepth 18000

def field (base : Addr) : Region := ⟨base, 48⟩
def frame (s : CPU) : Region := slice (stack s) 48 112
def scratch (s : CPU) : Region := slice (stack s) 0 48
def readCoefficients (m : Arm64.Memory) (base : Addr) : Crypto.BlsFp2Add.Coefficients :=
  ⟨readWords m base, readWords m (base + 48#64)⟩

structure Boundary (s : CPU) : Prop where
  evenPC : s.pc.toNat % 2 = 0
  evenReturn : (s.reg 1#5).toNat % 2 = 0
  stackValid : (stack s).Valid
  sourceValid : (left s).Valid
  resultValid : (destination s).Valid
  tableValid : (constants s).Valid
  stackSource : (stack s).Disjoint (left s)
  stackResult : (stack s).Disjoint (destination s)
  stackTable : (stack s).Disjoint (constants s)
  resultTable : (destination s).Disjoint (constants s)
  canonical : (readCoefficients s.mem (input s)).canonical
  modulus : readWords s.mem (constants s).base = modulusWords

def subArgs (s : CPU) := runDecoded beforeSub s
def subEntry (s : CPU) := subtractCall.step (subArgs s)
def afterSub (s : CPU) := runDecoded Crypto.BlsFpSub.RISCV64.code (subEntry s)
def addArgs (s : CPU) := runDecoded beforeAdd (afterSub s)
def addEntry (s : CPU) := additionCall.step (addArgs s)
def afterAdd (s : CPU) := runDecoded Crypto.BlsFpAdd.RISCV64.code (addEntry s)

def difference (s : CPU) :=
  Crypto.BlsFpSub.subtractResidues (readWords s.mem (input s)) (readWords s.mem (input s + 48#64))
def total (s : CPU) :=
  Crypto.BlsFpAdd.addResidues (readWords s.mem (input s)) (readWords s.mem (input s + 48#64))

theorem frame_addr (s : CPU) : (frame s).base = savedBase s := by
  simp [frame, slice, stack, temporary, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem scratch_eq (s : CPU) : scratch s = field (temporary s) := by simp [scratch, slice, stack, field]

private theorem frame_unchanged (s : CPU) (b : Boundary s) (addr : Addr) (away : ¬(stack s).Contains addr) :
    (frameMemory s).cells addr = s.mem.cells addr := by
  have valid : (frame s).Valid := slice_valid _ 48 112 b.stackValid (by change 48+112 ≤ 160; decide) (by decide)
  have outside : ¬(frame s).Contains addr := fun hit =>
    away (slice_inside _ 48 112 b.stackValid (by change 48+112 ≤ 160; decide) (by decide) _ hit)
  have gap := caller_outside_delta _ valid addr outside
  rw [frame_addr] at gap
  exact writeWords_outside _ _ _ 13 addr (Nat.le_trans (by decide : 104 ≤ 112) gap)

private theorem scratch_unchanged (s : CPU) (b : Boundary s) (addr : Addr) (away : ¬(stack s).Contains addr) :
    (writeWords (frameMemory s) (temporary s) (difference s)).cells addr = s.mem.cells addr := by
  have valid : (field (temporary s)).Valid :=
    scratch_eq s ▸ slice_valid _ 0 48 b.stackValid (by change 0+48 ≤ 160; decide) (by decide)
  have outside : ¬(field (temporary s)).Contains addr := by
    intro hit
    have scr : (scratch s).Contains addr := (scratch_eq s).symm ▸ hit
    exact away (slice_inside _ 0 48 b.stackValid (by change 0+48 ≤ 160; decide) (by decide) addr scr)
  exact (writeWords_outside _ _ _ 6 addr (caller_outside_delta _ valid addr outside)).trans
    (frame_unchanged s b addr away)

private theorem source_bounds (s : CPU) (b : Boundary s) (off : Nat) (fit : off+48 ≤ 96) :
    (field (input s + BitVec.ofNat 64 off)).Valid ∧
    ∀ addr, (field (input s + BitVec.ofNat 64 off)).Contains addr → (left s).Contains addr :=
  ⟨slice_valid (left s) off 48 b.sourceValid fit (by decide),
    slice_inside (left s) off 48 b.sourceValid fit (by decide)⟩

private theorem original_words (s : CPU) (b : Boundary s) (m : Arm64.Memory)
    (frame : ∀ addr, ¬(stack s).Contains addr → m.cells addr = s.mem.cells addr)
    (off : Nat) (fit : off+48 ≤ 96) :
    readWords m (input s + BitVec.ofNat 64 off) = readWords s.mem (input s + BitVec.ofNat 64 off) := by
  obtain ⟨valid, held⟩ := source_bounds s b off fit
  apply words_agree _ _ valid
  exact fun addr inside => frame addr (fun hit => b.stackSource addr ⟨hit, held addr inside⟩)

private theorem modulus_words (s : CPU) (b : Boundary s) (m : Arm64.Memory)
    (frame : ∀ addr, ¬(stack s).Contains addr → m.cells addr = s.mem.cells addr) :
    readWords m (constants s).base = modulusWords := by
  rw [← b.modulus]
  apply words_agree _ _ b.tableValid
  exact fun addr held => frame addr (fun hit => b.stackTable addr ⟨hit, held⟩)

private theorem even_plus (x : Addr) (n : Nat) (even : x.toNat % 2 = 0) (evenN : n % 2 = 0) :
    (x + BitVec.ofNat 64 n).toNat % 2 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

structure Subtracted (s : CPU) : Prop where
  memory : (afterSub s).mem = writeWords (frameMemory s) (temporary s) (difference s)
  pc : (afterSub s).pc = s.pc + 44#64
  stack : (afterSub s).reg 2#5 = temporary s
  savedDst : (afterSub s).reg 9#5 = output s
  savedSrc : (afterSub s).reg 18#5 = input s

set_option maxHeartbeats 4000000 in
theorem subtract_effect (s : CPU) (b : Boundary s) : Subtracted s := by
  have p : Prepared s (subArgs s) := prepared s
  have enter := call_pc .difference s.pc (subArgs s) p.pc
  have link := call_link .difference (subArgs s)
  have mem : (subEntry s).mem = frameMemory s := (call_memory .difference (subArgs s)).trans p.memory
  have pointer : (subEntry s).reg 10#5 = temporary s := (call_register .difference _ _ (by decide)).trans p.target
  have low : (subEntry s).reg 11#5 = input s := (call_register .difference _ _ (by decide)).trans p.left
  have high : (subEntry s).reg 12#5 = input s + 48#64 := (call_register .difference _ _ (by decide)).trans p.right
  have table : Crypto.BlsFpSub.RISCV64.readLimbs (subEntry s).mem
      (Crypto.BlsFpSub.RISCV64.constantAddr (subEntry s).pc) = modulusWords := by
    change readWords (subEntry s).mem (Crypto.BlsFpSub.RISCV64.constantAddr (subEntry s).pc) = _
    have base : (subEntry s).pc = CallSite.callee .difference s.pc := enter
    rw [mem, base]
    exact modulus_words s b _ (frame_unchanged s b)
  obtain ⟨written, returns, stack⟩ := Crypto.BlsFpSub.RISCV64.serial_effect _ table
  have shape : afterSub s = Crypto.BlsFpSub.RISCV64.execute Crypto.BlsFpSub.RISCV64.program (subEntry s) :=
    Crypto.BlsFpSub.RISCV64.execute_lift _ _
  have lo : readWords (frameMemory s) (input s) = readWords s.mem (input s) := by
    simpa only [BitVec.add_zero] using original_words s b _ (frame_unchanged s b) 0 (by decide)
  have hi := original_words s b _ (frame_unchanged s b) 48 (by decide)
  have resume : (subEntry s).reg 1#5 = s.pc + 44#64 := by
    change (CallSite.difference.op.step (subArgs s)).reg 1#5 = _
    rw [link, p.pc, BitVec.add_assoc]
    rfl
  constructor
  · rw [shape, written, pointer, low, high, mem]
    change writeWords (frameMemory s) (temporary s)
      (Crypto.BlsFpSub.subtractResidues (readWords (frameMemory s) (input s)) (readWords (frameMemory s) (input s + 48#64))) = _
    rw [lo, hi]
    rfl
  · rw [shape, returns, resume]
    exact aligned_link _ (even_plus s.pc 44 b.evenPC (by decide))
  · rw [shape, stack]
    exact (call_register .difference _ _ (by decide)).trans p.stack
  · exact (run_keeps_register Crypto.BlsFpSub.RISCV64.code (subEntry s) 9#5 (by decide +kernel)).trans
      ((call_register .difference _ _ (by decide)).trans p.savedDst)
  · exact (run_keeps_register Crypto.BlsFpSub.RISCV64.code (subEntry s) 18#5 (by decide +kernel)).trans
      ((call_register .difference _ _ (by decide)).trans p.savedSrc)

structure Added (s : CPU) : Prop where
  memory : (afterAdd s).mem = writeWords (writeWords (frameMemory s) (temporary s) (difference s))
    (output s + 48#64) (total s)
  pc : (afterAdd s).pc = s.pc + 58#64
  stack : (afterAdd s).reg 2#5 = temporary s
  savedDst : (afterAdd s).reg 9#5 = output s

set_option maxHeartbeats 6500000 in
theorem add_effect (s : CPU) (b : Boundary s) (f : Subtracted s) : Added s := by
  have p : SumArgs (afterSub s) (addArgs s) := sum_args _
  have addSite : (addArgs s).pc = s.pc + 54#64 := by rw [p.pc, f.pc, BitVec.add_assoc]; rfl
  have entry := call_pc .sum s.pc (addArgs s) addSite
  have link := call_link .sum (addArgs s)
  have mem : (addEntry s).mem = (afterSub s).mem := (call_memory .sum (addArgs s)).trans p.memory
  have target : (addEntry s).reg 10#5 = output s + 48#64 :=
    (call_register .sum _ _ (by decide)).trans (p.target.trans (congrArg (· + 48#64) f.savedDst))
  have lhs : (addEntry s).reg 11#5 = input s :=
    (call_register .sum _ _ (by decide)).trans (p.left.trans f.savedSrc)
  have rhs : (addEntry s).reg 12#5 = input s + 48#64 :=
    (call_register .sum _ _ (by decide)).trans (p.right.trans (congrArg (· + 48#64) f.savedSrc))
  have clean : ∀ addr, ¬(stack s).Contains addr → (addEntry s).mem.cells addr = s.mem.cells addr := by
    intro addr away
    rw [mem, f.memory]
    exact scratch_unchanged s b addr away
  have table : Crypto.BlsFpSub.RISCV64.readLimbs (addEntry s).mem
      (Crypto.BlsFpAdd.RISCV64.constantAddr (addEntry s).pc) = modulusWords := by
    change readWords (addEntry s).mem (Crypto.BlsFpAdd.RISCV64.constantAddr (addEntry s).pc) = _
    have same : Crypto.BlsFpAdd.RISCV64.constantAddr (addEntry s).pc = (constants s).base := by
      change (addEntry s).pc + BitVec.ofNat 64 Crypto.BlsFpAdd.riscvModulusOffset = _
      rw [show (addEntry s).pc = CallSite.callee .sum s.pc from entry, constants,
        CallSite.callee, CallSite.callee, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    rw [same]
    exact modulus_words s b _ clean
  have lo : readWords (addEntry s).mem (input s) = readWords s.mem (input s) := by
    simpa only [BitVec.add_zero] using original_words s b _ clean 0 (by decide)
  have hi : readWords (addEntry s).mem (input s + 48#64) = readWords s.mem (input s + 48#64) :=
    original_words s b _ clean 48 (by decide)
  have left : (Crypto.BlsFpSub.RISCV64.readLimbs (addEntry s).mem ((addEntry s).reg 11#5)).value < Crypto.BlsFpNeg.modulus := by
    change (readWords (addEntry s).mem ((addEntry s).reg 11#5)).value < _
    rw [lhs, lo]
    exact b.canonical.1
  have right : (Crypto.BlsFpSub.RISCV64.readLimbs (addEntry s).mem ((addEntry s).reg 12#5)).value < Crypto.BlsFpNeg.modulus := by
    change (readWords (addEntry s).mem ((addEntry s).reg 12#5)).value < _
    rw [rhs, hi]
    exact b.canonical.2
  obtain ⟨written, returns, stk⟩ := Crypto.BlsFpAdd.RISCV64.serial _ table left right
  have resume : (addEntry s).reg 1#5 = s.pc + 58#64 := by
    change (CallSite.sum.op.step (addArgs s)).reg 1#5 = _
    rw [link, addSite, BitVec.add_assoc]
    rfl
  constructor
  · unfold afterAdd
    rw [written, target, lhs, rhs]
    change writeWords (addEntry s).mem (output s + 48#64)
      (Crypto.BlsFpAdd.addResidues (readWords (addEntry s).mem (input s)) (readWords (addEntry s).mem (input s + 48#64))) = _
    rw [lo, hi, mem, f.memory]
    rfl
  · unfold afterAdd
    rw [returns, resume]
    exact aligned_link _ (even_plus s.pc 58 b.evenPC (by decide))
  · exact stk.trans ((call_register .sum _ _ (by decide)).trans (p.stack.trans f.stack))
  · have preserved : (addArgs s).reg 9#5 = (afterSub s).reg 9#5 :=
      run_keeps_register beforeAdd (afterSub s) 9#5 (by decide +kernel)
    exact (run_keeps_register Crypto.BlsFpAdd.RISCV64.code (addEntry s) 9#5 (by decide +kernel)).trans
      ((call_register .sum _ _ (by decide)).trans (preserved.trans f.savedDst))

end Crypto.BlsFp2MulNr.RISCV64
