import Proofs.BlsFp2Mul.ARMFinish

namespace Crypto.BlsFp6Mul.ARM64.LeafMul

open Crypto.BlsFp2Mul Crypto.BlsFp2Mul.ARM64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (modulus)
open Crypto.Kzg.FrMul (pack)

/-- Local bounds and grants for the linked scalar core when a containing caller
    owns the borrow and supplies its own ranging execution permissions. -/
structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  running : cpu.status = .Running
  codeLoaded : (image base).CodeLoaded cpu.mem
  codeValid : (codeRegion base).Valid
  constantsValid : (constants base).Valid
  squaredValid : (squared base).Valid
  leftValid : (left cpu).Valid
  rightValid : (right cpu).Valid
  resultValid : (result cpu).Valid
  stackValid : (stackRegion cpu).Valid
  leftAlias : (result cpu).base = (left cpu).base ∨ (result cpu).Disjoint (left cpu)
  rightAlias : (result cpu).base = (right cpu).base ∨ (result cpu).Disjoint (right cpu)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  stackConstant : (stackRegion cpu).Disjoint (constants base)
  stackSquared : (stackRegion cpu).Disjoint (squared base)
  stackLeft : (stackRegion cpu).Disjoint (left cpu)
  stackRight : (stackRegion cpu).Disjoint (right cpu)
  stackOutput : (stackRegion cpu).Disjoint (result cpu)
  outputCode : (result cpu).Disjoint (codeRegion base)
  outputConstants : (result cpu).Disjoint (constants base)
  outputSquared : (result cpu).Disjoint (squared base)
  stackAlignment : allocated cpu &&& 15#64 = 0#64
  resultAlignment : (result cpu).base.toNat % 8 = 0
  leftAlignment : (left cpu).base.toNat % 8 = 0
  rightAlignment : (right cpu).base.toNat % 8 = 0
  linkAlignment : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (left cpu).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (right cpu).Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (constants base).Contains p → cpu.mem.canRead p 1 = true
  readSquare : ∀ p, (squared base).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (result cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  leftLow : pack (readWords cpu.mem (left cpu).base 6) < modulus
  leftHigh : pack (readWords cpu.mem ((left cpu).base + 48#64) 6) < modulus
  rightLow : pack (readWords cpu.mem (right cpu).base 6) < modulus
  rightHigh : pack (readWords cpu.mem ((right cpu).base + 48#64) 6) < modulus
  modulusValue : pack (readWords cpu.mem (constants base).base 6) = modulus
  inverseValue : cpu.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squareValue : pack (readWords cpu.mem (squared base).base 12) = modulus * modulus

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  answer : values out.mem (result c.cpu).base =
    Crypto.BlsFp2Mul.reference (encoded c.cpu.mem (left c.cpu).base) (encoded c.cpu.mem (right c.cpu).base)
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, ¬ (result c.cpu).Contains p → ¬ (stackRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

end Crypto.BlsFp6Mul.ARM64.LeafMul
