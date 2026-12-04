import Proofs.ARM64.ImportedTraceRelation
import Proofs.BlsFpMul.ARMCode
import Proofs.KzgFrMul.LimbArithmetic
import Proofs.X25519Mul.ARM64Columns

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word mulWords addWord)
open Crypto.Poly1305.ARM64 (mul mulHigh adc adds addWithCarry64_word)
open Crypto.X25519.Mul.ARM64 (low_product high_product)
open Crypto.Kzg.FrMul (addWords lowProducts highProducts)
open Crypto.Kzg.FrMul.ARM64 (adcs load)

theorem upper_half (x y : Word) :
    BitVec.setWidth 64 ((x.setWidth 128 * y.setWidth 128) >>> (64 : Nat)) = (mulWords x y).2 :=
  high_product x y

theorem pstate_write (s : Arm64.State) (r : Arm64.Reg) (word : Word) :
    (s.writeReg64 r word).pstate = s.pstate := rfl

theorem pstate_after_advance (s : Arm64.State) : s.advancePC.pstate = s.pstate := rfl

theorem pstate_after_set (s : Arm64.State) (flags : Arm64.PState) :
    (s.setPState flags).pstate = flags := rfl

def multiplicand (s : Arm64.State) : List Word :=
  [s.readReg64 .x3, s.readReg64 .x4, s.readReg64 .x5, s.readReg64 .x6, s.readReg64 .x7, s.readReg64 .x8]

def lowAccumulator (s : Arm64.State) : List Word :=
  [s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12, s.readReg64 .x13, s.readReg64 .x14, s.readReg64 .x15]

def upperAccumulator (s : Arm64.State) : List Word :=
  [s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12, s.readReg64 .x13, s.readReg64 .x14, s.readReg64 .x15, s.readReg64 .x16]

def accumulator (s : Arm64.State) : List Word := s.readReg64 .x9 :: upperAccumulator s

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem low_effect (s : Arm64.State) (offset : Word)
    (read : s.mem.canRead (s.readReg64 .x2 + offset) 8 = true) :
    let digit := s.mem.read64 (s.readReg64 .x2 + offset)
    let out := runDecoded (addLowProducts offset) s
    accumulator out = (addWords (lowAccumulator s ++ [0]) (lowProducts (multiplicand s) digit ++ [0, 0]) false).1 ∧
      out.readReg64 .x1 = digit ∧ out.mem = s.mem ∧ out.status = s.status := by
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  simp (config := {decide := true}) [addLowProducts, load, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Reg.x1, Arm64.Reg.x2,
    accumulator, lowAccumulator, upperAccumulator, multiplicand, addWords, lowProducts,
    mul, adds, adcs, adc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set,
    Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x19,
    result, cf, low_product, read]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
theorem high_effect (s : Arm64.State) :
    let digit := s.readReg64 .x1
    let out := runDecoded addHighProducts s
    accumulator out = s.readReg64 .x9 ::
      (addWords (upperAccumulator s) (highProducts (multiplicand s) digit ++ [0]) false).1 ∧
      out.mem = s.mem ∧ out.status = s.status := by
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  simp (config := {decide := true}) [addHighProducts, runDecoded, Arm64.execInstWithSvc,
    accumulator, upperAccumulator, multiplicand, addWords, highProducts,
    mulHigh, adds, adcs, adc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
    Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set,
    Arm64.Reg.x1, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x19, result, cf, upper_half]

end Crypto.BlsFpMul.ARM64
