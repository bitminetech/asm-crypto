import Proofs.BlsFp2MulNr.ARMPrepare
import Proofs.BlsFp2MulNr.Limbs
import Proofs.BlsFp12Conjugate.Fp6Memory
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFp2MulNr.ARM64

open Crypto.X25519.Add (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpSub (subtractResidues)
open Crypto.BlsFpAdd (addResidues)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside words_agree)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.ARM64.Imported (caller_outside_delta)

set_option maxRecDepth 18000

def field (addr : Word) : Region := ⟨addr, 48⟩
def extension (addr : Word) : Region := ⟨addr, 96⟩
def stack (s : Arm64.State) : Region := ⟨temporary s, 144⟩
def frame (s : Arm64.State) : Region := slice (stack s) 48 96

def pool (base : Word) : Word := base + BitVec.ofInt 64 (arm64SubDelta + Crypto.BlsFpSub.arm64ModulusOffset)

def readCoefficients (m : Arm64.Memory) (addr : Word) : Coefficients :=
  ⟨readWords m addr, readWords m (addr + 48#64)⟩

structure Boundary (s : Arm64.State) : Prop where
  inputs : (extension (input s)).Valid
  outputs : (extension (output s)).Valid
  stackValid : (stack s).Valid
  poolValid : (field (pool s.pc)).Valid
  stackInput : (stack s).Disjoint (extension (input s))
  stackOutput : (stack s).Disjoint (extension (output s))
  stackPool : (stack s).Disjoint (field (pool s.pc))
  outputPool : (extension (output s)).Disjoint (field (pool s.pc))
  readLow : Reads s.mem (input s)
  readHigh : Reads s.mem (input s + 48#64)
  readPool : Reads s.mem (pool s.pc)
  writeScratch : Writes s.mem (temporary s)
  writeHigh : Writes s.mem (output s + 48#64)
  canonical : (readCoefficients s.mem (input s)).canonical
  poolValue : readWords s.mem (pool s.pc) = modulusWords

theorem frame_base (s : Arm64.State) : (frame s).base = s.sp - 96#64 := by
  simp only [frame, slice, stack, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -144#64 + 48#64 = -96#64 by decide]

private theorem read_after_frame (s : Arm64.State) (b : Boundary s) (r : Region)
    (extent : r.bytes = 48) (valid : r.Valid) (apart : (stack s).Disjoint r) :
    readWords (frameMem s 96#64) r.base = readWords s.mem r.base := by
  have field_eq : field r.base = r := by cases r; simp [field] at extent ⊢; omega
  apply words_agree _ _ (field_eq.symm ▸ valid)
  intro addr inside
  have validFrame : (frame s).Valid :=
    slice_valid _ 48 96 b.stackValid (by change 48+96 ≤ 144; decide) (by decide)
  have held (h : (frame s).Contains addr) : (stack s).Contains addr :=
    slice_inside _ 48 96 b.stackValid (by change 48+96 ≤ 144; decide) (by decide) _ h
  have distance := caller_outside_delta _ validFrame addr (fun h => apart addr ⟨held h, field_eq ▸ inside⟩)
  rw [frame_base] at distance
  exact writeWords_outside _ _ _ 12 addr distance

private theorem coeff_window (base : Word) (valid : (extension base).Valid) (high : Bool) :
    (field (if high then base + 48#64 else base)).Valid ∧
    ∀ addr, (field (if high then base + 48#64 else base)).Contains addr → (extension base).Contains addr := by
  cases high
  · have eq : slice (extension base) 0 48 = field base := by simp [slice, extension, field]
    change (field base).Valid ∧ (∀ addr, (field base).Contains addr → (extension base).Contains addr)
    rw [← eq]
    exact ⟨slice_valid _ _ _ valid (by change 0+48 ≤ 96; decide) (by decide),
      slice_inside _ _ _ valid (by change 0+48 ≤ 96; decide) (by decide)⟩
  · exact ⟨slice_valid (extension base) 48 48 valid (by change 48+48 ≤ 96; decide) (by decide),
      slice_inside (extension base) 48 48 valid (by change 48+48 ≤ 96; decide) (by decide)⟩

private theorem input_after_frame (s : Arm64.State) (b : Boundary s) (high : Bool) :
    readWords (frameMem s 96#64) (if high then input s + 48#64 else input s) =
      readWords s.mem (if high then input s + 48#64 else input s) := by
  obtain ⟨valid, held⟩ := coeff_window _ b.inputs high
  exact read_after_frame s b (field _) rfl valid (fun p hit => b.stackInput p ⟨hit.1, held p hit.2⟩)

private theorem same_pool_sub (s : Arm64.State) (p : Prepared s (subArgs s)) :
    Crypto.BlsFpSub.ARM64.constantAddr (subEntry s) = pool s.pc := by
  rw [Crypto.BlsFpSub.ARM64.constantAddr, (subtract_branch s).target, p.cursor, pool,
    BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem same_pool_add (s : Arm64.State) (pc : (addArgs s).pc = s.pc + 68#64) :
    Crypto.BlsFpAdd.ARM64.constantAddr (addEntry s) = pool s.pc := by
  rw [Crypto.BlsFpAdd.ARM64.constantAddr, (addition_branch s).target, pc, pool,
    BitVec.add_assoc, BitVec.add_assoc]
  rfl

def difference (s : Arm64.State) := subtractResidues (readWords s.mem (input s)) (readWords s.mem (input s + 48#64))
def total (s : Arm64.State) := addResidues (readWords s.mem (input s)) (readWords s.mem (input s + 48#64))

structure Subtracted (s : Arm64.State) : Prop where
  memory : (afterSub s).mem = writeWords (frameMem s 96#64) (temporary s) (difference s)
  cursor : (afterSub s).pc = s.pc + 56#64
  stack : (afterSub s).sp = temporary s
  live : (afterSub s).status = s.status
  savedDst : (afterSub s).readReg64 .x19 = output s
  savedSrc : (afterSub s).readReg64 .x20 = input s

set_option maxHeartbeats 2800000 in
theorem subtract_effect (s : Arm64.State) (b : Boundary s) (p : Prepared s (subArgs s)) : Subtracted s := by
  have branch := subtract_branch s
  have mem : (subEntry s).mem = frameMem s 96#64 := branch.mem.trans p.memory
  have target : (subEntry s).readReg64 .x0 = temporary s := (branch.registers .x0 (by decide)).trans p.target
  have lo : (subEntry s).readReg64 .x1 = input s := (branch.registers .x1 (by decide)).trans p.left
  have hi : (subEntry s).readReg64 .x2 = input s + 48#64 := (branch.registers .x2 (by decide)).trans p.right
  have poolEq := same_pool_sub s p
  have ops : Crypto.BlsFpSub.ARM64.Operands (subEntry s) := by
    constructor
    · rw [mem, lo]
      exact fun i => writeWords_canRead _ _ _ _ _ _ (b.readLow i)
    · rw [mem, hi]
      exact fun i => writeWords_canRead _ _ _ _ _ _ (b.readHigh i)
    · rw [mem, poolEq]
      exact fun i => writeWords_canRead _ _ _ _ _ _ (b.readPool i)
    · rw [mem, poolEq]
      exact (read_after_frame s b (field (pool s.pc)) rfl b.poolValid b.stackPool).trans b.poolValue
    · intro i
      rw [mem, target, frameMem, writeWords_canWrite]
      exact b.writeScratch i
  obtain ⟨store, returned, sp, live⟩ := Crypto.BlsFpSub.ARM64.serial _ ops
  have registers := sub_registers (subEntry s)
  refine ⟨?_, ?_, sp.trans (branch.sp.trans p.sp), live.trans (branch.live.trans p.live), ?_, ?_⟩
  · unfold afterSub
    rw [store, mem, target, lo, hi]
    exact congrArg (writeWords (frameMem s 96#64) (temporary s))
      (congrArg₂ subtractResidues (input_after_frame s b false) (input_after_frame s b true))
  · rw [afterSub, returned, branch.link, p.cursor, BitVec.add_assoc]
    rfl
  · exact (registers.regs 19#5 (by decide)).trans ((branch.registers .x19 (by decide)).trans p.savedDst)
  · exact (registers.regs 20#5 (by decide)).trans ((branch.registers .x20 (by decide)).trans p.savedSrc)

private theorem scratch_unchanged (s : Arm64.State) (b : Boundary s) (p : Subtracted s)
    (r : Region) (extent : r.bytes = 48) (valid : r.Valid) (apart : (stack s).Disjoint r) :
    readWords (afterSub s).mem r.base = readWords s.mem r.base := by
  have field_eq : field r.base = r := by cases r; simp [field] at extent ⊢; omega
  apply Eq.trans _ (read_after_frame s b r extent valid apart)
  apply words_agree _ _ (field_eq.symm ▸ valid)
  intro addr inside
  have scratch : slice (stack s) 0 48 = field (temporary s) := by simp [slice, stack, field]
  have validScratch : (field (temporary s)).Valid := scratch ▸
    slice_valid _ 0 48 b.stackValid (by change 0+48 ≤ 144; decide) (by decide)
  have outside : ¬(field (temporary s)).Contains addr := by
    intro written
    have held : (stack s).Contains addr := slice_inside _ 0 48 b.stackValid
      (by change 0+48 ≤ 144; decide) (by decide) addr (scratch.symm ▸ written)
    exact apart addr ⟨held, field_eq ▸ inside⟩
  rw [p.memory]
  exact writeWords_outside _ _ _ 6 _ (caller_outside_delta (field (temporary s)) validScratch _ outside)

private theorem original_operand (s : Arm64.State) (b : Boundary s) (p : Subtracted s) (high : Bool) :
    readWords (afterSub s).mem (if high then input s + 48#64 else input s) =
      readWords s.mem (if high then input s + 48#64 else input s) := by
  obtain ⟨valid, held⟩ := coeff_window _ b.inputs high
  exact scratch_unchanged s b p (field _) rfl valid (fun addr hit => b.stackInput addr ⟨hit.1, held addr hit.2⟩)

structure Added (s : Arm64.State) : Prop where
  memory : (afterAdd s).mem = writeWords (writeWords (frameMem s 96#64) (temporary s) (difference s))
    (output s + 48#64) (total s)
  cursor : (afterAdd s).pc = s.pc + 72#64
  stack : (afterAdd s).sp = temporary s
  live : (afterAdd s).status = s.status
  savedDst : (afterAdd s).readReg64 .x19 = output s

set_option maxHeartbeats 3500000 in
theorem add_effect (s : Arm64.State) (b : Boundary s) (p : Subtracted s) : Added s := by
  have args : AdditionArgs (afterSub s) (addArgs s) := addition_args _
  have branch := addition_branch s
  have mem : (addEntry s).mem = (afterSub s).mem := branch.mem.trans args.memory
  have target : (addEntry s).readReg64 .x0 = output s + 48#64 :=
    (branch.registers .x0 (by decide)).trans (args.target.trans (congrArg (· + 48#64) p.savedDst))
  have lo : (addEntry s).readReg64 .x1 = input s :=
    (branch.registers .x1 (by decide)).trans (args.left.trans p.savedSrc)
  have hi : (addEntry s).readReg64 .x2 = input s + 48#64 :=
    (branch.registers .x2 (by decide)).trans (args.right.trans (congrArg (· + 48#64) p.savedSrc))
  have pc : (addArgs s).pc = s.pc + 68#64 := by
    rw [args.cursor, p.cursor, BitVec.add_assoc]; rfl
  have poolEq := same_pool_add s pc
  have left : readWords (afterSub s).mem (input s) = readWords s.mem (input s) :=
    original_operand s b p false
  have right : readWords (afterSub s).mem (input s + 48#64) = readWords s.mem (input s + 48#64) :=
    original_operand s b p true
  have ops : Crypto.BlsFpAdd.ARM64.Operands (addEntry s) := by
    constructor
    · rw [mem, lo, p.memory]
      exact fun i => writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (b.readLow i))
    · rw [mem, hi, p.memory]
      exact fun i => writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (b.readHigh i))
    · rw [mem, poolEq, p.memory]
      exact fun i => writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (b.readPool i))
    · rw [mem, poolEq]
      exact (scratch_unchanged s b p (field (pool s.pc)) rfl b.poolValid b.stackPool).trans b.poolValue
    · intro i
      rw [mem, target, p.memory, writeWords, writeWords_canWrite, frameMem, writeWords_canWrite]
      exact b.writeHigh i
    · rw [mem, lo, left]
      exact b.canonical.1
    · rw [mem, hi, right]
      exact b.canonical.2
  obtain ⟨store, cursor, sp, live⟩ := Crypto.BlsFpAdd.ARM64.serial _ ops
  have stable := add_registers (addEntry s)
  refine ⟨?_, ?_, sp.trans (branch.sp.trans (args.sp.trans p.stack)),
    live.trans (branch.live.trans (args.live.trans p.live)), ?_⟩
  · unfold afterAdd
    rw [store, target, lo, hi, mem, left, right, p.memory]
    rfl
  · rw [afterAdd, cursor, branch.link, pc, BitVec.add_assoc]
    rfl
  · have argReg : (addArgs s).readReg64 .x19 = (afterSub s).readReg64 .x19 :=
      (Crypto.AES128CTR.ARM64.decoded_register_frame saved beforeAdd (afterSub s) (by decide +kernel)).regs 19#5 (by decide)
    exact (stable.regs 19#5 (by decide)).trans ((branch.registers .x19 (by decide)).trans (argReg.trans p.savedDst))

end Crypto.BlsFp2MulNr.ARM64
