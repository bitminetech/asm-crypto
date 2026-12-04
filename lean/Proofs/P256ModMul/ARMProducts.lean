import Proofs.P256ModMul.ARMCode
import Proofs.KzgFrMul.ARMProducts

namespace Crypto.P256.ModMul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word addWord)
open Crypto.Poly1305.ARM64 (mul mulHigh adc adds addWithCarry64_word)
open Crypto.X25519.Mul.ARM64 (low_product)
open Crypto.Kzg.FrMul (addWords lowProducts highProducts)
open Crypto.Kzg.FrMul.ARM64 (adcs load upper_half pstate_write pstate_after_advance pstate_after_set)

def multiplicand (s : Arm64.State) : List Word :=
  [s.readReg64 .x4, s.readReg64 .x5, s.readReg64 .x6, s.readReg64 .x7]

def lowAccumulator (s : Arm64.State) : List Word :=
  [s.readReg64 .x8, s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12]

def upperAccumulator (s : Arm64.State) : List Word :=
  [s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12, s.readReg64 .x13]

def accumulator (s : Arm64.State) : List Word := s.readReg64 .x8 :: upperAccumulator s

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem low_effect (s : Arm64.State) (offset : Word)
    (read : s.mem.canRead (s.readReg64 .x2 + offset) 8 = true) :
    let digit := s.mem.read64 (s.readReg64 .x2 + offset)
    let out := runDecoded (addLowProducts offset) s
    accumulator out = (addWords (lowAccumulator s ++ [0]) (lowProducts (multiplicand s) digit ++ [0, 0]) false).1 ∧
      out.readReg64 .x14 = digit ∧ out.mem = s.mem ∧ out.status = s.status := by
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  simp (config := {decide := true}) [addLowProducts, load, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Reg.x14, Arm64.Reg.x2,
    accumulator, lowAccumulator, upperAccumulator, multiplicand, addWords, lowProducts,
    mul, adds, adcs, adc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x16,
    result, cf, low_product, read]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem high_effect (s : Arm64.State) :
    let digit := s.readReg64 .x14
    let out := runDecoded addHighProducts s
    accumulator out = s.readReg64 .x8 ::
      (addWords (upperAccumulator s) (highProducts (multiplicand s) digit ++ [0]) false).1 ∧
      out.mem = s.mem ∧ out.status = s.status := by
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  simp (config := {decide := true}) [addHighProducts, runDecoded, Arm64.execInstWithSvc,
    accumulator, upperAccumulator, multiplicand, addWords, highProducts,
    mulHigh, adds, adcs, adc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set,
    Arm64.Reg.x14, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x16, result, cf, upper_half]

end Crypto.P256.ModMul.ARM64
