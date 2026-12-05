import Proofs.BlsFp2Mul.ARMProductCode
import Proofs.BlsFp2Mul.ARMRedcValue
import Proofs.BlsFp2Mul.ProductCarry

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Poly1305 (Word mulWords)
open Crypto.Poly1305.ARM64 (adc adds mul mulHigh addWithCarry64_word)
open Crypto.X25519.Mul.ARM64 (low_product high_product)
open Crypto.Kzg.FrMul (addWords lowProducts highProducts)
open Crypto.Kzg.FrMul.ARM64 (adcs load)
open Crypto.BlsFpMul.ARM64 (pstate_write pstate_after_advance pstate_after_set)

def multiplicand (s : Arm64.State) : List Word :=
  multiplicandRegisters.map s.readReg64

def rowWords (s : Arm64.State) (start count : Nat) : List Word :=
  ((wideRegisters.drop start).take count).map s.readReg64

structure ProductFrame (s t : Arm64.State) : Prop extends Stable s t where
  multiplicand : multiplicand t = multiplicand s
  source : t.readReg64 .x25 = s.readReg64 .x25
  inputA : t.readReg64 .x26 = s.readReg64 .x26
  inputB : t.readReg64 .x28 = s.readReg64 .x28

theorem ProductFrame.trans {s t u : Arm64.State} (first : ProductFrame s t) (last : ProductFrame t u) :
    ProductFrame s u :=
  ⟨first.toStable.trans last.toStable, last.multiplicand.trans first.multiplicand,
    last.source.trans first.source, last.inputA.trans first.inputA, last.inputB.trans first.inputB⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 22000000 in
theorem low_row (s : Arm64.State) (i : Nat) (positive : 0 < i) (range : i ≤ 5) :
    let out := runDecoded (productLow i) s
    rowWords out i 7 = (addWords (rowWords s i 6 ++ [0])
      (lowProducts (multiplicand s) (s.readReg64 .x22) ++ [0]) false).1 ∧
    rowWords out 0 i = rowWords s 0 i ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧ ProductFrame s out := by
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  interval_cases i <;>
    refine ⟨?_, ?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [productLow, indices, lane, wideRegisters,
      multiplicand, multiplicandRegister, multiplicandRegisters, rowWords, runDecoded,
      List.flatMap_cons, List.flatMap_nil, addWords, lowProducts,
      Arm64.execInstWithSvc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set, mul, adds, adcs, adc,
      result, cf, low_product, Arm64.Reg.xzr, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
      Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x25,
      Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.lr]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 22000000 in
theorem high_row (s : Arm64.State) (i : Nat) (positive : 0 < i) (range : i ≤ 5) :
    let out := runDecoded (productHigh i) s
    rowWords out (i + 1) 6 = (addWords (rowWords s (i + 1) 6)
      (highProducts (multiplicand s) (s.readReg64 .x22)) false).1 ∧
    rowWords out 0 (i + 1) = rowWords s 0 (i + 1) ∧ ProductFrame s out := by
  have result (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).1
  have cf (a b : Word) (carry : Bool) := (addWithCarry64_word a b carry).2
  interval_cases i <;>
    refine ⟨?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [productHigh, indices, lane, wideRegisters,
      multiplicand, multiplicandRegister, multiplicandRegisters, rowWords, runDecoded,
      List.flatMap_cons, List.flatMap_nil, addWords, highProducts,
      Arm64.execInstWithSvc, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execAddSubCarry,
      Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      trace_read_write_reg64, pstate_write, pstate_after_advance, pstate_after_set, mulHigh, adds, adcs,
      result, cf, high_product, Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
      Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x25,
      Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.lr]

end Crypto.BlsFp2Mul.ARM64
