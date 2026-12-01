import Proofs.Poly1305.ARM64Emit
import Proofs.Poly1305.Multiply

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported

def mul (dst a b : Arm64.Reg) := Arm64.Instr.dataProc3 .W64 .MADD dst a b .xzr
def mulHigh (dst a b : Arm64.Reg) := Arm64.Instr.dataProc3 .W64 .UMULH dst a b .xzr
def adds (dst a b : Arm64.Reg) := Arm64.Instr.addSubShift .W64 .ADDS dst a b .LSL 0
def adc (dst a b : Arm64.Reg) := Arm64.Instr.addSubCarry .W64 .ADD dst a b

def blockAdd : List Arm64.Instr :=
  [adds .x4 .x4 .x9,
   .addSubCarry .W64 .ADDS .x5 .x5 .x10,
   adc .x6 .x6 .x15]

def blockMultiply : List Arm64.Instr :=
  [mul .x9 .x4 .x7, mulHigh .x10 .x4 .x7,
   mul .x11 .x5 .x13, mulHigh .x12 .x5 .x13,
   adds .x9 .x9 .x11, adc .x10 .x10 .x12,
   mul .x11 .x4 .x8, mulHigh .x12 .x4 .x8,
   mul .x14 .x5 .x7, mulHigh .x16 .x5 .x7,
   adds .x11 .x11 .x14, adc .x12 .x12 .x16,
   mul .x14 .x6 .x13, adds .x11 .x11 .x14, adc .x12 .x12 .xzr,
   mul .x14 .x6 .x7, adds .x11 .x11 .x10, adc .x12 .x12 .xzr,
   .addSubShift .W64 .ADD .x14 .x14 .x12 .LSL 0]

def blockFold : List Arm64.Instr :=
  [.logicalImm .W64 .AND .x16 .x14 0xfffffffffffffffc#64,
   .addSubShift .W64 .ADD .x16 .x16 .x14 .LSR 2,
   .logicalImm .W64 .AND .x6 .x14 3#64,
   adds .x4 .x9 .x16,
   .addSubCarry .W64 .ADDS .x5 .x11 .xzr,
   adc .x6 .x6 .xzr]

theorem block_arithmetic_decoded :
    ((blocksInstructions.drop 22).take 28).mapM Crypto.Keccak256.ARM64.decodeChunk =
      some (blockAdd ++ blockMultiply ++ blockFold) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6800000 in
theorem block_add (s : Arm64.State) (pad : Bool) (inputPad : s.readReg64 .x15 = BitVec.ofNat 64 pad.toNat) :
    let out := runDecoded blockAdd s
    let next := addBlock (s.readReg64 .x4) (s.readReg64 .x5) (s.readReg64 .x6)
      (s.readReg64 .x9) (s.readReg64 .x10) pad
    out.readReg64 .x4 = next.1 ∧ out.readReg64 .x5 = next.2.1 ∧ out.readReg64 .x6 = next.2.2 ∧
      out.readReg64 .x7 = s.readReg64 .x7 ∧ out.readReg64 .x8 = s.readReg64 .x8 ∧
      out.readReg64 .x13 = s.readReg64 .x13 := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  simp (config := {decide := true}) [blockAdd, runDecoded, adds, adc, Arm64.execInstWithSvc,
    Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x13, Arm64.Reg.x15, addBlock, result, carry] at inputPad ⊢
  rw [inputPad]

private theorem low_product (a b : Word) : a * b = mulLow a b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, mulLow, mulWords]

private theorem high_product (a b : Word) :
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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 11000000 in
theorem block_multiply (s : Arm64.State) :
    let out := runDecoded blockMultiply s
    let product := columns (s.readReg64 .x4) (s.readReg64 .x5) (s.readReg64 .x6)
      (s.readReg64 .x7) (s.readReg64 .x8) (s.readReg64 .x13)
    out.readReg64 .x9 = product.1 ∧ out.readReg64 .x11 = product.2.1 ∧ out.readReg64 .x14 = product.2.2 := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  have noncarry (a b : Word) : (addWord a b false).1 = a + b := by simp [word_add_result]
  simp (config := {decide := true}) [blockMultiply, runDecoded, mul, mulHigh, adds, adc, Arm64.execInstWithSvc,
    Arm64.execDataProc3, Arm64.execAddSubCarry, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
    Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
    Arm64.Reg.x16, result, carry, noncarry, low_product, high_product, columns, addPair, mulLow]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_fold (s : Arm64.State) :
    let out := runDecoded blockFold s
    let reduced := foldColumn (s.readReg64 .x9) (s.readReg64 .x11) (s.readReg64 .x14)
    out.readReg64 .x4 = reduced.1 ∧ out.readReg64 .x5 = reduced.2.1 ∧ out.readReg64 .x6 = reduced.2.2 := by
  have result (a b : Word) (c : Bool) := (addWithCarry64_word a b c).1
  have carry (a b : Word) (c : Bool) := (addWithCarry64_word a b c).2
  have noncarry (a b : Word) : (addWord a b false).1 = a + b := by simp [word_add_result]
  have top (a : Word) (c : Bool) : (addWord a 0#64 c).1 = a + BitVec.ofNat 64 c.toNat := by
    rw [word_add_result, BitVec.add_zero]
  simp (config := {decide := true}) [blockFold, runDecoded, adds, adc, Arm64.execInstWithSvc,
    Arm64.execAddSubCarry, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x9, Arm64.Reg.x11, Arm64.Reg.x14, Arm64.Reg.x16,
    result, carry, noncarry, top, foldColumn]

theorem block_arithmetic (s : Arm64.State) (pad : Bool) (inputPad : s.readReg64 .x15 = BitVec.ofNat 64 pad.toNat)
    (r0 : (s.readReg64 .x7).toNat < 2 ^ 60) (r1 : (s.readReg64 .x8).toNat < 2 ^ 60)
    (scale : (s.readReg64 .x13).toNat = (s.readReg64 .x8).toNat + (s.readReg64 .x8).toNat / 4)
    (bounded : accValue (s.readReg64 .x4) (s.readReg64 .x5) (s.readReg64 .x6) < 4 * radix ^ 2 + radix) :
    let out := runDecoded (blockAdd ++ blockMultiply ++ blockFold) s
    accValue (out.readReg64 .x4) (out.readReg64 .x5) (out.readReg64 .x6) =
      foldedStep (s.readReg64 .x7).toNat (s.readReg64 .x8).toNat
        (accValue (s.readReg64 .x4) (s.readReg64 .x5) (s.readReg64 .x6))
        (packWords (s.readReg64 .x9) (s.readReg64 .x10)) pad := by
  let h0 := s.readReg64 .x4
  let h1 := s.readReg64 .x5
  let h2 := s.readReg64 .x6
  let m0 := s.readReg64 .x9
  let m1 := s.readReg64 .x10
  change accValue h0 h1 h2 < 4 * radix ^ 2 + radix at bounded
  let added := addBlock h0 h1 h2 m0 m1 pad
  let first := runDecoded blockAdd s
  let second := runDecoded blockMultiply first
  obtain ⟨a0, a1, a2, key0, key1, scaled⟩ := block_add s pad inputPad
  obtain ⟨c0, c1, c2⟩ := block_multiply first
  obtain ⟨f0, f1, f2⟩ := block_fold second
  obtain ⟨_, _, high⟩ := accValue_split h0 h1 h2
  have fit : h2.toNat < 5 := by
    rw [← high]
    exact Nat.lt_succ_of_le (folded_high_limb bounded)
  have addedValue := addBlock_value h0 h1 h2 m0 m1 pad fit
  have top : added.2.2.toNat < 7 := by
    obtain ⟨_, _, highAdd⟩ := accValue_split added.1 added.2.1 added.2.2
    rw [← highAdd, addedValue]
    have text := packWords_lt m0 m1
    have bit : pad.toNat ≤ 1 := by cases pad <;> decide
    have padding := Nat.mul_le_mul_left (radix ^ 2) bit
    rw [Nat.mul_one] at padding
    unfold radix at bounded text padding ⊢
    omega
  have fits := product_bounds (show added.1.toNat < radix from added.1.isLt)
    (show added.2.1.toNat < radix from added.2.1.isLt) top r0 r1
  have multiply := multiplyFold_words added.1 added.2.1 added.2.2 _ _ _ scale fits
  have padTerm : radix ^ 2 * pad.toNat = if pad then radix ^ 2 else 0 := by cases pad <;> simp
  have cuts := accValue_split added.1 added.2.1 added.2.2
  rw [addedValue, padTerm] at cuts
  obtain ⟨x0, x1, x2⟩ := cuts
  simp only [run_append]
  change accValue (runDecoded blockFold second |>.readReg64 .x4) (runDecoded blockFold second |>.readReg64 .x5)
    (runDecoded blockFold second |>.readReg64 .x6) = _
  rw [f0, f1, f2, c0, c1, c2, a0, a1, a2, key0, key1, scaled]
  change accValue _ _ _ = _
  rw [multiply]
  simp only [foldedStep]
  change _ = multiplyFold ((accValue h0 h1 h2 + packWords m0 m1 + if pad then radix ^ 2 else 0) % radix)
    _ _ _ _
  rw [x0, x1, x2]

def blockKept : List Arm64.Reg := [.x0, .x1, .x2, .x3, .x7, .x8, .x13, .x15, .lr]

@[local simp] private theorem sp_flags (s : Arm64.State) (p : Arm64.PState) :
    (s.setPState p).sp = s.sp := by cases s; rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem block_arithmetic_frame (s : Arm64.State) :
    let out := runDecoded (blockAdd ++ blockMultiply ++ blockFold) s
    out.pc = s.pc + 112#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      ∀ r ∈ blockKept, out.readReg64 r = s.readReg64 r := by
  simp only [blockAdd, blockMultiply, blockFold, List.cons_append, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [runDecoded, mul, mulHigh, adds, adc, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.execAddSubCarry, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddSub,
      Arm64.State.writeReg, BitVec.add_assoc]
  · simp [runDecoded, mul, mulHigh, adds, adc, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.execAddSubCarry, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddSub, Arm64.State.writeReg]
  · simp [runDecoded, mul, mulHigh, adds, adc, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.execAddSubCarry, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddSub, Arm64.State.writeReg,
      Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      Arm64.Reg.x14, Arm64.Reg.x16]
  · simp [runDecoded, mul, mulHigh, adds, adc, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.execAddSubCarry, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddSub, Arm64.State.writeReg]
  · intro r member
    simp only [blockKept, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [runDecoded, mul, mulHigh, adds, adc, Arm64.execInstWithSvc,
        Arm64.execDataProc3, Arm64.execAddSubCarry, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddSub,
        Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
        Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
        Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15,
        Arm64.Reg.x16, Arm64.Reg.lr]

end Crypto.Poly1305.ARM64
