import Proofs.BlsFp2Mul.ARMFrame
import Proofs.BlsFp2MulStandard.ARMReplay
import Proofs.BlsFp2MulStandard.EthLibAdapter
import Proofs.BlsFp2Mul.Karatsuba
import Proofs.BlsFp2Mul.WideReduction
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2MulStandard.ARM64

open Image
open Crypto.BlsFp2Mul.ARM64 (wordRegion allocated frameBytes readWords readWords_length ReadWords WriteWords)
open Crypto.BlsFp2Mul (reference finishWide realWide imaginaryWide wide_reference)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack pack_lt)
open Crypto.BlsFpNeg (modulus)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open EthLib.Base.ByteOrder (ofLE toLE)

def codeRegion (base : Address) : Region := ⟨base, 4720⟩

def stackRegion (s : Arm64.State) : Region := ⟨allocated s, frameBytes⟩

def result (s : Arm64.State) : Region := wordRegion (s.readReg64 .x2) 12

def left (s : Arm64.State) : Region := wordRegion (s.readReg64 .x0) 12

def right (s : Arm64.State) : Region := wordRegion (s.readReg64 .x1) 12

def constants (base : Address) : Region := wordRegion (base + BitVec.ofNat 64 arm64ModulusOffset) 7

def squared (base : Address) : Region := wordRegion (base + BitVec.ofNat 64 arm64ModulusSquaredOffset) 12

def scope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (constants base).Contains p ∨ (squared base).Contains p ∨
    ((left s).Contains p ∨ (right s).Contains p)
  exclusive p := (result s).Contains p ∨ (stackRegion s).Contains p

def encodeCoefficient (m : Arm64.Memory) (p : Address) : Crypto.BlsFpNeg.FieldElement :=
  toLE 48 (pack (readWords m p 6))

def encoded (m : Arm64.Memory) (p : Address) : Crypto.BlsFp2Add.Element :=
  ⟨encodeCoefficient m p, encodeCoefficient m (p + 48#64)⟩

theorem decode_coefficient (m : Arm64.Memory) (p : Address) :
    ofLE (encodeCoefficient m p) = pack (readWords m p 6) := by
  rw [encodeCoefficient, EthLib.Base.ByteOrder.ofLE_toLE]
  apply Nat.mod_eq_of_lt
  have fit := pack_lt (readWords m p 6)
  rw [readWords_length] at fit
  exact fit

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
  leftAlias : (result cpu).Disjoint (left cpu)
  rightAlias : (result cpu).Disjoint (right cpu)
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

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

theorem region_read (m : Arm64.Memory) (p : Word) (n : Nat)
    (valid : (wordRegion p n).Valid) (read : ∀ q, (wordRegion p n).Contains q → m.canRead q 1 = true) :
    ReadWords m p n := by
  intro i hi
  exact caller_region_read m _ valid read (8*i) 8 (by change 8*i + 8 ≤ 8*n; omega)

theorem region_write (m : Arm64.Memory) (p : Word) (n : Nat)
    (valid : (wordRegion p n).Valid) (write : ∀ q, (wordRegion p n).Contains q → m.canWrite q 1 = true) :
    WriteWords m p n := by
  intro i hi
  exact caller_region_write m _ valid write (8*i) 8 (by change 8*i + 8 ≤ 8*n; omega)

set_option maxRecDepth 14000 in
theorem reference_from_products (m : Arm64.Memory) (a b : Address)
    (ha0 : pack (readWords m a 6) < modulus) (ha1 : pack (readWords m (a+48#64) 6) < modulus)
    (hb0 : pack (readWords m b 6) < modulus) (hb1 : pack (readWords m (b+48#64) 6) < modulus) :
    reference (encoded m a) (encoded m b) =
      (finishWide (realWide (pack (readWords m a 6)) (pack (readWords m (a+48#64) 6))
          (pack (readWords m b 6)) (pack (readWords m (b+48#64) 6))),
       finishWide (imaginaryWide (pack (readWords m a 6)) (pack (readWords m (a+48#64) 6))
          (pack (readWords m b 6)) (pack (readWords m (b+48#64) 6)))) := by
  obtain ⟨first, last⟩ := wide_reference _ _ _ _ ha0 ha1 hb0 hb1
  simp only [reference, encoded, decode_coefficient]
  exact Prod.ext first.symm last.symm

end Crypto.BlsFp2MulStandard.ARM64
