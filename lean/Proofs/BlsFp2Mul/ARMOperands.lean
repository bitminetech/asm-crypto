import Proofs.BlsFp2Mul.ARMStores

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64 addWithCarry64_add)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (adc adds run_append addWithCarry64_word)
open Crypto.Kzg.FrMul (pack addWords addWords_no_wrap)
open Crypto.Kzg.FrMul.ARM64 (adcs)
open Crypto.BlsFpMul (radix wordRadix)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul.ARM64 (pstate_write pstate_after_advance pstate_after_set)

private def mov (d a : Arm64.Reg) : Arm64.Instr := .logicalShift .W64 .ORR d .xzr a .LSL 0
def addPtr (d a : Arm64.Reg) (n : BitVec 12) : Arm64.Instr := .addSubImm .W64 .ADD d a n false

private def loadSix (base : Arm64.Reg) (off : Nat) (reg : Nat → Arm64.Reg) : List Arm64.Instr :=
  [ldp (reg 0) (reg 1) base off, ldp (reg 2) (reg 3) base (off+16), ldp (reg 4) (reg 5) base (off+32)]

private def sumSix (a b : Nat → Arm64.Reg) : List Arm64.Instr :=
  indices.map (fun i => if i == 0 then adds (a i) (a i) (b i)
    else if i == 5 then adc (a i) (a i) (b i) else adcs (a i) (a i) (b i))

def firstOperands : List Arm64.Instr :=
  [mov .x26 .x1, mov .x28 .x2] ++ loadSix .x26 0 multiplicandRegister ++ [mov .x25 .x28]

def secondOperands : List Arm64.Instr :=
  loadSix .x26 48 multiplicandRegister ++ [addPtr .x25 .x28 48]

def leftSum : List Arm64.Instr :=
  loadSix .x26 0 multiplicandRegister ++ loadSix .x26 48 lane ++ sumSix multiplicandRegister lane

def rightSum : List Arm64.Instr :=
  loadSix .x28 0 lane ++ loadSix .x28 48 (fun i => lane (i+6)) ++ sumSix lane (fun i => lane (i+6))

def crossRight : List Arm64.Instr :=
  [stp .x9 .x10 .sp 192, stp .x11 .x12 .sp 208, stp .x13 .x14 .sp 224, addPtr .x25 .sp 192]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 22000000 in
theorem exact_operands :
    window 6 12 = firstOperands ∧ window 167 171 = secondOperands ∧ window 326 338 = leftSum ∧
    window 338 350 = rightSum ∧ window 350 354 = crossRight := by
  decide +kernel

structure OperandFrame (s t : Arm64.State) : Prop extends Stable s t where
  left : t.readReg64 .x26 = s.readReg64 .x26
  right : t.readReg64 .x28 = s.readReg64 .x28

theorem range_six : List.range 6 = [0,1,2,3,4,5] := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem load_first (s : Arm64.State) (reads : ReadWords s.mem (s.readReg64 .x1) 6) :
    let out := runDecoded firstOperands s
    multiplicand out = readWords s.mem (s.readReg64 .x1) 6 ∧
    out.readReg64 .x25 = s.readReg64 .x2 ∧
    out.readReg64 .x26 = s.readReg64 .x1 ∧ out.readReg64 .x28 = s.readReg64 .x2 ∧ Stable s out := by
  have h0 := reads 0 (by decide)
  have h1 := reads 1 (by decide)
  have h2 := reads 2 (by decide)
  have h3 := reads 3 (by decide)
  have h4 := reads 4 (by decide)
  have h5 := reads 5 (by decide)
  simp [Arm64.Reg.x1, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [firstOperands, loadSix, sumSix, indices, lane, wideRegisters, rowWords,
      multiplicand, multiplicandRegister, multiplicandRegisters, runDecoded, readWords, range_six,
      ldp, mov, addPtr, adds, adcs, adc, addWords, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem load_second (s : Arm64.State) (reads : ReadWords s.mem (s.readReg64 .x26 + 48#64) 6) :
    let out := runDecoded secondOperands s
    multiplicand out = readWords s.mem (s.readReg64 .x26 + 48#64) 6 ∧
    out.readReg64 .x25 = s.readReg64 .x28 + 48#64 ∧ OperandFrame s out := by
  have h0 := reads 0 (by decide)
  have h1 := reads 1 (by decide)
  have h2 := reads 2 (by decide)
  have h3 := reads 3 (by decide)
  have h4 := reads 4 (by decide)
  have h5 := reads 5 (by decide)
  simp [Arm64.Reg.x26, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [secondOperands, loadSix, sumSix, indices, lane, wideRegisters, rowWords,
      multiplicand, multiplicandRegister, multiplicandRegisters, runDecoded, readWords, range_six,
      ldp, mov, addPtr, adds, adcs, adc, addWords, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem left_sum (s : Arm64.State) (reads : ReadWords s.mem (s.readReg64 .x26) 12) :
    let out := runDecoded leftSum s
    multiplicand out = (addWords (readWords s.mem (s.readReg64 .x26) 6)
      (readWords s.mem (s.readReg64 .x26 + 48#64) 6) false).1 ∧ OperandFrame s out := by
  have h0 := reads 0 (by decide)
  have h1 := reads 1 (by decide)
  have h2 := reads 2 (by decide)
  have h3 := reads 3 (by decide)
  have h4 := reads 4 (by decide)
  have h5 := reads 5 (by decide)
  have h6 := reads 6 (by decide)
  have h7 := reads 7 (by decide)
  have h8 := reads 8 (by decide)
  have h9 := reads 9 (by decide)
  have h10 := reads 10 (by decide)
  have h11 := reads 11 (by decide)
  simp [Arm64.Reg.x26, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  refine ⟨?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [leftSum, loadSix, sumSix, indices, lane, wideRegisters, rowWords,
      multiplicand, multiplicandRegister, multiplicandRegisters, runDecoded, readWords, range_six,
      ldp, mov, addPtr, adds, adcs, adc, addWords, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set, addWithCarry64_add,
      BitVec.add_assoc, BitVec.ofNat_add, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, result, cf,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
      Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27,
      Arm64.Reg.x28, Arm64.Reg.xzr, Arm64.Reg.lr]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem right_sum (s : Arm64.State) (reads : ReadWords s.mem (s.readReg64 .x28) 12) :
    let out := runDecoded rightSum s
    rowWords out 0 6 = (addWords (readWords s.mem (s.readReg64 .x28) 6)
      (readWords s.mem (s.readReg64 .x28 + 48#64) 6) false).1 ∧
    multiplicand out = multiplicand s ∧ OperandFrame s out := by
  have h0 := reads 0 (by decide)
  have h1 := reads 1 (by decide)
  have h2 := reads 2 (by decide)
  have h3 := reads 3 (by decide)
  have h4 := reads 4 (by decide)
  have h5 := reads 5 (by decide)
  have h6 := reads 6 (by decide)
  have h7 := reads 7 (by decide)
  have h8 := reads 8 (by decide)
  have h9 := reads 9 (by decide)
  have h10 := reads 10 (by decide)
  have h11 := reads 11 (by decide)
  simp [Arm64.Reg.x28, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  refine ⟨?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [rightSum, loadSix, sumSix, indices, lane, wideRegisters, rowWords,
      multiplicand, multiplicandRegister, multiplicandRegisters, runDecoded, readWords, range_six,
      ldp, mov, addPtr, adds, adcs, adc, addWords, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set, addWithCarry64_add,
      BitVec.add_assoc, BitVec.ofNat_add, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, result, cf,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
      Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27,
      Arm64.Reg.x28, Arm64.Reg.xzr, Arm64.Reg.lr]

theorem sum_value (a b : List Word) (sa : a.length = 6) (sb : b.length = 6)
    (ha : pack a < modulus) (hb : pack b < modulus) :
    pack (addWords a b false).1 = pack a + pack b := by
  have below : 2 * modulus < radix := by decide +kernel
  have fits : pack a + pack b + false.toNat < wordRadix ^ a.length := by
    rw [sa]
    change pack a + pack b + 0 < radix
    omega
  simpa using addWords_no_wrap a b false (sa.trans sb.symm) fits

end Crypto.BlsFp2Mul.ARM64
