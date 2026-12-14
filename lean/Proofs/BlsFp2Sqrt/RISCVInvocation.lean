import Proofs.BlsFp2Sqrt.RISCVCalls
import Proofs.BlsFp2Sqrt.RISCVSail
import Proofs.BlsFpInverse.RISCVStandardEqual
import Proofs.BlsFpAdd.RISCVStandardPath
import Proofs.BlsFp2Sqrt.Montgomery

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded CheckedSailImage)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.Keccak256 (byteLength)

def inputArea (s : CPU) : Region := ⟨s.reg 10, 96⟩
def outputArea (s : CPU) : Region := ⟨s.reg 11, 96⟩
def frame (s : CPU) : Region := stackRegion (s.reg 2) 1424
def workArea (s : CPU) : Region := regionSlice (frame s) 1120 192
def slot (s : CPU) (i : Fin 4) : Region := regionSlice (frame s) (1120 + 48 * Fin.val i : Nat) 48
def savedArea (s : CPU) : Region := regionSlice (frame s) 1312 112

def inverseAt (base : Addr) : Addr := base + BitVec.ofInt 64 riscvInverseDelta
def powerAt (base : Addr) : Addr := base + BitVec.ofInt 64 riscvPowerDelta
def multiplyAt (base : Addr) : Addr := base + BitVec.ofInt 64 riscvMulDelta
def additionAt (base : Addr) : Addr := base + BitVec.ofInt 64 riscvAddDelta
def exponentArea (base : Addr) : Region := ⟨base + BitVec.ofInt 64 riscvExponentDelta, 48⟩
def halfArea (base : Addr) : Region := ⟨base + BitVec.ofInt 64 riscvHalfDelta, 48⟩
def inverseExponent (base : Addr) := BlsFpInverse.RISCV64.Standard.exponentArea (inverseAt base)
def oneArea (base : Addr) := BlsFpPow.RISCV64.Standard.oneArea (powerAt base)
def poolArea (base : Addr) := BlsFpPow.RISCV64.Standard.poolArea (powerAt base)

abbrev nestedMulAt := multiplyAt
def directPool (base : Addr) : Region := ⟨additionAt base + BitVec.ofNat 64 BlsFpAdd.StandardImage.riscvModulusOffset, 48⟩

inductive Image where
  | wrapper | multiply | addition | power | inverse

def codeBytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .multiply => BlsFpMul.Standard.riscvInstructions
  | .addition => BlsFpAdd.StandardImage.riscvInstructions
  | .power => BlsFpPow.Standard.riscvInstructions
  | .inverse => BlsFpInverse.Standard.riscvInstructions

def codeBase (base : Addr) : Image → Addr
  | .wrapper => base
  | .multiply => multiplyAt base
  | .addition => additionAt base
  | .power => powerAt base
  | .inverse => inverseAt base

def codeArea (base : Addr) (i : Image) : Region := ⟨codeBase base i, byteLength (codeBytes i) + 2⟩

def constants (base p : Addr) : Prop :=
  (exponentArea base).Contains p ∨ (halfArea base).Contains p ∨ (inverseExponent base).Contains p ∨
    (oneArea base).Contains p ∨ (poolArea base).Contains p ∨ (directPool base).Contains p

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ i, (codeArea base i).Contains p) ∨ constants base p ∨
    ((inputArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (frame s).Contains p ∨ (outputArea s).Contains p

def inputValue (s : CPU) : BlsFp2Add.Element :=
  ⟨(readLimbs s.mem (inputArea s).base).bytes, (readLimbs s.mem ((inputArea s).base+48#64)).bytes⟩

def accepted (s : CPU) : Bool := (reference (inputValue s)).isSome

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  encoded : ∀ i, Loaded (codeBytes i) (codeBase base i) cpu.mem
  placed : ∀ i, ChunkCodePlacement (codeBytes i) (codeBase base i) cpu.mem
  alignedCode : ∀ i, (codeBase base i).toNat % 2 = 0
  alignedReturn : (cpu.reg 1).toNat % 2 = 0
  stackAvailable : 1424 ≤ (cpu.reg 2).toNat
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  stackRAM : RAMWindow (frame cpu).base 1424
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  exponent : Window (exponentArea base)
  half : Window (halfArea base)
  inverseLiteral : Window (inverseExponent base)
  one : Window (oneArea base)
  direct : Window (directPool base)
  pool : Window (poolArea base)
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  readInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : accepted cpu = true → ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constants base p → cpu.mem.canRead p 1 = true
  canonicalInput : (readLimbs cpu.mem (inputArea cpu).base).value < modulus ∧
    (readLimbs cpu.mem ((inputArea cpu).base + 48#64)).value < modulus
  exponentValue : (readLimbs cpu.mem (exponentArea base).base).value = BlsFpSqrt.exponent
  halfValue : (readLimbs cpu.mem (halfArea base).base).value = BlsFp6Mul.fromFp ((EthLib.Cryptography.Bls.Fp.ofNat 2).inverse)
  inversePower : (readLimbs cpu.mem (inverseExponent base).base).value = modulus - 2
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = BlsFpPow.montgomeryOne
  directModulus : readLimbs cpu.mem (directPool base).base = modulusWords
  modulusValue : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverseValue : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

structure Invocation (base : Addr) extends Resources base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem frame_valid {base : Addr} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_address (s : CPU) : (workArea s).base = s.reg 2 - 304#64 := by
  change s.reg 2 - 1424#64 + 1120#64 = s.reg 2 - 304#64
  bv_omega

theorem power_product (base : Addr) : BlsFpPow.RISCV64.Standard.calleeBase (powerAt base) = nestedMulAt base := by
  unfold BlsFpPow.RISCV64.Standard.calleeBase powerAt nestedMulAt multiplyAt
  rw [BitVec.add_assoc]
  rfl

theorem inverse_power (base : Addr) : BlsFpInverse.RISCV64.Standard.powAt (inverseAt base) = powerAt base := by
  unfold BlsFpInverse.RISCV64.Standard.powAt inverseAt powerAt
  rw [BitVec.add_assoc]
  rfl

end Crypto.BlsFp2Sqrt.RISCV64
