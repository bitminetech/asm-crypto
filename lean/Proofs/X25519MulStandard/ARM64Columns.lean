import Proofs.X25519MulStandard.ARM64Program
import Proofs.X25519Mul.Columns
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word)
open Crypto.Poly1305 (mulWords addWord radix)
open Crypto.Poly1305.ARM64 (mul mulHigh adc addWithCarry64_word)

theorem low_product (a b : Word) : a * b = (mulWords a b).1 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, mulWords]

theorem high_product (a b : Word) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> (64 : Nat)).truncate 64) = (mulWords a b).2 := by
  have aFit := a.isLt
  have bFit := b.isLt
  have bound : a.toNat * b.toNat < 2 ^ 128 := by
    have p := Nat.mul_lt_mul_of_lt_of_lt aFit bFit
    exact p.trans_eq (by decide)
  have hav : (a.zeroExtend 128).toNat = a.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hbv : (b.zeroExtend 128).toNat = b.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, hav, hbv, Nat.mod_eq_of_lt bound, mulWords, BitVec.toNat_ofNat, radix]

def readAccumulator (s : Arm64.State) : Accumulator :=
  ⟨s.readReg64 .x11, s.readReg64 .x12, s.readReg64 .x13⟩

def leftRegisters : List Arm64.Reg := [.x3, .x4, .x5, .x6]
def rightRegisters : List Arm64.Reg := [.x7, .x8, .x9, .x10]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem multiply_accumulate_effect (s : Arm64.State) (a b : Arm64.Reg)
    (left : a ∈ leftRegisters) (right : b ∈ rightRegisters) :
    readAccumulator (runDecoded (multiplyAccumulate a b) s) =
      (accumulate (readAccumulator s) (s.readReg64 a) (s.readReg64 b)).1 := by
  have res (x y : Word) (c : Bool) := (addWithCarry64_word x y c).1
  have carry (x y : Word) (c : Bool) := (addWithCarry64_word x y c).2
  have high (x y : Word) :
      BitVec.setWidth 64 ((x.setWidth 128 * y.setWidth 128) >>> (64 : Nat)) = (mulWords x y).2 :=
    high_product x y
  simp only [leftRegisters, rightRegisters, List.mem_cons, List.not_mem_nil, or_false] at left right
  rcases left with rfl | rfl | rfl | rfl <;> rcases right with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [multiplyAccumulate, readAccumulator, accumulate, runDecoded,
      mul, mulHigh, adds, adcs, adc, Arm64.execInstWithSvc, Arm64.execDataProc3, Arm64.execAddSubShift,
      Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15,
      res, carry, low_product, high]

set_option maxRecDepth 8192 in
theorem emit_column_effect (s : Arm64.State) (off : BitVec 64) (align : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + off) 8 = true) :
    let out := runDecoded (emitColumn off) s
    readAccumulator out = nextColumn (readAccumulator s) ∧
      out.mem = s.mem.write64 (s.sp + off) (readAccumulator s).low ∧
      out.sp = s.sp ∧ out.status = s.status := by
  have write' : s.mem.canWrite (off + s.sp) 8 = true := by
    simpa only [BitVec.add_comm] using writable
  simp (config := {decide := true}) [emitColumn, runDecoded, mov, movz, readAccumulator,
    nextColumn, Arm64.execInstWithSvc, Arm64.execStr, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.execMoveWide, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Memory.writeSized,
    Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
    align, write', BitVec.add_comm]

open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.Poly1305.ARM64 (run_append)

def keepInput (r : Nat) : Bool := decide (r ≤ 10 ∨ r = 30)

structure ColumnsFrame (before after : Arm64.State) : Prop where
  regs : RegisterFrame keepInput before after
  stack : after.sp = before.sp
  status : after.status = before.status

theorem ColumnsFrame.trans {s t u : Arm64.State} (st : ColumnsFrame s t) (tu : ColumnsFrame t u) :
    ColumnsFrame s u := ⟨st.regs.trans tu.regs, tu.stack.trans st.stack, tu.status.trans st.status⟩

theorem left_unchanged {s t : Arm64.State} (f : ColumnsFrame s t) (a : Arm64.Reg)
    (has : a ∈ leftRegisters) : t.readReg64 a = s.readReg64 a := by
  simp only [leftRegisters, List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl | rfl | rfl <;> exact f.regs.regs _ (by decide)

theorem right_unchanged {s t : Arm64.State} (f : ColumnsFrame s t) (b : Arm64.Reg)
    (has : b ∈ rightRegisters) : t.readReg64 b = s.readReg64 b := by
  simp only [rightRegisters, List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl | rfl | rfl <;> exact f.regs.regs _ (by decide)

set_option maxRecDepth 8192 in
theorem multiply_accumulate_frame (s : Arm64.State) (a b : Arm64.Reg) :
    let t := runDecoded (multiplyAccumulate a b) s
    ColumnsFrame s t ∧ t.mem = s.mem := by
  refine ⟨⟨decoded_register_frame _ _ _ (by rfl), ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [multiplyAccumulate, runDecoded, mul, mulHigh, adds, adcs, adc,
      Arm64.execInstWithSvc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPState, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x15]

theorem emit_column_frame (s : Arm64.State) (off : BitVec 64) (align : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + off) 8 = true) :
    ColumnsFrame s (runDecoded (emitColumn off) s) :=
  ⟨decoded_register_frame _ _ _ (by rfl),
    (emit_column_effect s off align writable).2.2.1, (emit_column_effect s off align writable).2.2.2⟩

def columnValue (s : Arm64.State) (pairs : List (Arm64.Reg × Arm64.Reg)) : Nat :=
  pairs.foldr (fun (a, b) n => (s.readReg64 a).toNat * (s.readReg64 b).toNat + n) 0

theorem columnValue_frame {s t : Arm64.State} (frame : ColumnsFrame s t)
    {pairs : List (Arm64.Reg × Arm64.Reg)}
    (regular : ∀ p ∈ pairs, p.1 ∈ leftRegisters ∧ p.2 ∈ rightRegisters) :
    columnValue t pairs = columnValue s pairs := by
  induction pairs with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨ha, hb⟩ := regular (a,b) (by simp)
    have keep := ih (fun p hit => regular p (List.mem_cons_of_mem _ hit))
    simp only [columnValue, List.foldr_cons]
    simp only [columnValue] at keep
    rw [left_unchanged frame a ha, right_unchanged frame b hb, keep]

set_option maxRecDepth 8192 in
theorem accumulate_column (s : Arm64.State) (pairs : List (Arm64.Reg × Arm64.Reg))
    (regular : ∀ p ∈ pairs, p.1 ∈ leftRegisters ∧ p.2 ∈ rightRegisters)
    (fit : (readAccumulator s).value + columnValue s pairs < Crypto.X25519.Add.B ^ 3) :
    let out := runDecoded (pairs.flatMap (fun (a,b) => multiplyAccumulate a b)) s
    (readAccumulator out).value = (readAccumulator s).value + columnValue s pairs ∧
      ColumnsFrame s out ∧ out.mem = s.mem := by
  induction pairs generalizing s with
  | nil =>
    exact ⟨by simp [columnValue, runDecoded], ⟨RegisterFrame.refl _ _, rfl, rfl⟩, rfl⟩
  | cons pair tail ih =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨ha, hb⟩ := regular (a,b) (by simp)
    let mid := runDecoded (multiplyAccumulate a b) s
    have physical : (readAccumulator mid).value =
        (readAccumulator s).value + (s.readReg64 a).toNat * (s.readReg64 b).toNat := by
      have formula := multiply_accumulate_effect s a b ha hb
      rw [formula]
      apply accumulate_no_wrap
      simp only [columnValue, List.foldr_cons] at fit
      omega
    obtain ⟨frames, mem⟩ := multiply_accumulate_frame s a b
    have good : ∀ p ∈ tail, p.1 ∈ leftRegisters ∧ p.2 ∈ rightRegisters :=
      fun p hit => regular p (List.mem_cons_of_mem _ hit)
    have same := columnValue_frame frames good
    have bound : (readAccumulator mid).value + columnValue mid tail < Crypto.X25519.Add.B ^ 3 := by
      rw [physical, same]
      simpa [columnValue, Nat.add_assoc] using fit
    obtain ⟨value, more, mem'⟩ := ih mid good bound
    rw [List.flatMap_cons, run_append]
    dsimp only
    refine ⟨?_, frames.trans more, mem'.trans mem⟩
    rw [value, physical, same]
    simp [columnValue, Nat.add_assoc]

end Crypto.X25519.Mul.Standard.ARM64
