import Proofs.BlsFpMul.ARMProducts

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word mulWords addWord)
open Crypto.Poly1305.ARM64 (mul mulHigh adc adds addWithCarry64_word)
open Crypto.X25519.Mul.ARM64 (low_product)
open Crypto.Kzg.FrMul (addWords lowProducts highProducts)
open Crypto.Kzg.FrMul.ARM64 (adcs load)

private theorem mulWords_comm (a b : Word) : mulWords a b = mulWords b a := by
  simp [mulWords, Nat.mul_comm]

def tableWords (s : Arm64.State) : List Word :=
  let base := s.readReg64 .x20
  [s.mem.read64 base, s.mem.read64 (base + 8#64), s.mem.read64 (base + 16#64), s.mem.read64 (base + 24#64),
   s.mem.read64 (base + 32#64), s.mem.read64 (base + 40#64)]

structure TableReads (memory : Arm64.Memory) (base : Word) : Prop where
  first : memory.canRead base 8 = true
  second : memory.canRead (base + 8#64) 8 = true
  third : memory.canRead (base + 16#64) 8 = true
  fourth : memory.canRead (base + 24#64) 8 = true
  fifth : memory.canRead (base + 32#64) 8 = true
  sixth : memory.canRead (base + 40#64) 8 = true

theorem factor_effect (s : Arm64.State) (read : s.mem.canRead (s.readReg64 .x20 + 48#64) 8 = true) :
    let out := runDecoded factor s
    let inverse := s.mem.read64 (s.readReg64 .x20 + 48#64)
    out.readReg64 .x17 = (mulWords (s.readReg64 .x9) inverse).1 ∧
      accumulator out = accumulator s ∧ out.mem = s.mem ∧ out.status = s.status := by
  simp only [Arm64.Reg.x20] at read
  simp (config := {decide := true}) [factor, load, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.execDataProc3, Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, trace_read_write_reg64,
    mul, accumulator, upperAccumulator, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
    Arm64.Reg.x16, Arm64.Reg.x20, Arm64.Reg.x17, low_product, read]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 26000000 in
theorem low_correction_effect (s : Arm64.State) (read : TableReads s.mem (s.readReg64 .x20)) :
    let out := runDecoded addLowCorrection s
    let low := lowProducts (tableWords s) (s.readReg64 .x17)
    lowAccumulator out = (addWords (accumulator s) (low ++ [0, 0]) false).1.drop 1 ∧
      out.readReg64 .x17 = s.readReg64 .x17 ∧ out.mem = s.mem ∧ out.status = s.status := by
  have h0 := read.first
  have h1 := read.second
  have h2 := read.third
  have h3 := read.fourth
  have h4 := read.fifth
  have h5 := read.sixth
  simp only [Arm64.Reg.x20] at h0 h1 h2 h3 h4 h5
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  simp (config := {decide := true}) [addLowCorrection, load, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Reg.x20, Arm64.Reg.x17, Arm64.Reg.x21,
    accumulator, lowAccumulator, upperAccumulator, tableWords, addWords, lowProducts,
    mul, adds, adcs, adc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16,
    Arm64.Reg.x19, result, cf, low_product, mulWords_comm, h0, h1, h2, h3, h4, h5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 26000000 in
theorem high_correction_effect (s : Arm64.State) (read : TableReads s.mem (s.readReg64 .x20)) :
    let out := runDecoded addHighCorrection s
    let high := highProducts (tableWords s) (s.readReg64 .x17)
    lowAccumulator out = (addWords (lowAccumulator s) (high ++ [0]) false).1 ∧
      out.mem = s.mem ∧ out.status = s.status := by
  have h0 := read.first
  have h1 := read.second
  have h2 := read.third
  have h3 := read.fourth
  have h4 := read.fifth
  have h5 := read.sixth
  simp only [Arm64.Reg.x20] at h0 h1 h2 h3 h4 h5
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  simp (config := {decide := true}) [addHighCorrection, load, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Reg.x20, Arm64.Reg.x17, Arm64.Reg.x21,
    accumulator, lowAccumulator, upperAccumulator, tableWords, addWords, highProducts,
    mulHigh, adds, adcs, adc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16,
    Arm64.Reg.x19, result, cf, upper_half, mulWords_comm, h0, h1, h2, h3, h4, h5]

end Crypto.BlsFpMul.ARM64
