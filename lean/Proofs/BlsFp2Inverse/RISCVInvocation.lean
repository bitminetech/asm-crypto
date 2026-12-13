import Proofs.BlsFp2Inverse.RISCVWrapper
import Proofs.BlsFpInverse.RISCVStandardEqual
import Proofs.BlsFpAdd.RISCVStandardEntryPath
import Proofs.BlsFpNeg.RISCV64StandardSailImage
import Proofs.BlsFpMul.RISCVStandardEqual

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper | multiply | add | inverse | power | negate

def codeBytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .multiply => Crypto.BlsFpMul.Standard.riscvInstructions
  | .add => Crypto.BlsFpAdd.StandardImage.riscvInstructions
  | .inverse => Crypto.BlsFpInverse.Standard.riscvInstructions
  | .power => Crypto.BlsFpPow.Standard.riscvInstructions
  | .negate => Crypto.BlsFpNeg.StandardImage.riscvInstructions

def inverseAt (base : Addr) := base + BitVec.ofInt 64 riscvInverseDelta

def codeBase (base : Addr) : Image → Addr
  | .wrapper => base
  | .multiply => base + BitVec.ofInt 64 riscvMulDelta
  | .add => base + BitVec.ofInt 64 riscvAddDelta
  | .inverse => inverseAt base
  | .power => Crypto.BlsFpInverse.RISCV64.Standard.powAt (inverseAt base)
  | .negate => base + BitVec.ofInt 64 riscvNegDelta

def codeArea (base : Addr) (image : Image) : Region :=
  ⟨codeBase base image, byteLength (codeBytes image) + 2⟩

def exponentArea (base : Addr) := Crypto.BlsFpInverse.RISCV64.Standard.exponentArea (inverseAt base)
def oneArea (base : Addr) := Crypto.BlsFpInverse.RISCV64.Standard.oneArea (inverseAt base)
def poolArea (base : Addr) := Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseAt base)

def addArea (base : Addr) : Region :=
  ⟨codeBase base .add + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset, 48⟩
def negArea (base : Addr) : Region :=
  ⟨codeBase base .negate + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset, 48⟩

def constants (base : Addr) (p : Addr) : Prop :=
  (exponentArea base).Contains p ∨ (oneArea base).Contains p ∨ ((poolArea base).Contains p ∨ (addArea base).Contains p ∨ (negArea base).Contains p)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ i, (codeArea base i).Contains p) ∨ constants base p ∨ (inputArea (layout s)).Contains p
  exclusive p := (outputArea (layout s)).Contains p ∨ (frame s).Contains p

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  encoded : ∀ i, Loaded (codeBytes i) (codeBase base i) cpu.mem
  placement : ∀ i, ChunkCodePlacement (codeBytes i) (codeBase base i) cpu.mem
  alignedCode : ∀ i, (codeBase base i).toNat % 2 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  stackAvailable : stackBytes ≤ (cpu.reg 2).toNat
  stackRAM : RAMWindow (frame cpu).base stackBytes
  input : Window (inputArea (layout cpu))
  output : Window (outputArea (layout cpu))
  exponent : Window (exponentArea base)
  pool : Window (poolArea base)
  one : Window (oneArea base)
  addPool : Window (addArea base)
  negPool : Window (negArea base)
  inputOutput : (inputArea (layout cpu)).Disjoint (outputArea (layout cpu))
  inputStack : (inputArea (layout cpu)).Disjoint (frame cpu)
  outputStack : (outputArea (layout cpu)).Disjoint (frame cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  readInput : ∀ p, (inputArea (layout cpu)).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (outputArea (layout cpu)).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (outputArea (layout cpu)).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constants base p → cpu.mem.canRead p 1 = true
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (poolArea base).base = modulusWords
  addMatch : readLimbs cpu.mem (addArea base).base = modulusWords
  negMatch : readLimbs cpu.mem (negArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputReduced : (readLimbs cpu.mem (layout cpu).input).value < modulus ∧
    (readLimbs cpu.mem ((layout cpu).input + 48#64)).value < modulus

structure Invocation (base : Addr) extends Resources base where
  ambient : BorrowScope
  ambientIncludes : ∀ p, (scope base cpu).protected p → ambient.protected p
  ambientConstantReadOnly : ∀ p, constants base p → ¬ambient.exclusive p
  permissions : ScopedPermissions ambient cpu.mem

/-- Standalone callers use precisely the Fp2 inverse borrow. A containing native call
    composes the same exact retirement under its wider borrow. -/
structure ClosedInvocation (base : Addr) extends Invocation base where
  exactScope : ambient = scope base cpu

theorem frame_valid {base : Addr} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem temp_inside {base : Addr} (c : Invocation base) (p : Addr)
    (hit : (temporaryArea (layout c.cpu)).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1120 + 96 ≤ 1248; decide) p (temporary_slice c.cpu ▸ hit)

theorem valid_layout {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.input.extent, c.output.extent, ?_, c.inputOutput, ?_, ?_⟩
  · rw [temporary_slice]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1120 + 96 ≤ 1248; decide)
  · exact fun p h => c.inputStack p ⟨h.1, temp_inside c p h.2⟩
  · exact fun p h => c.outputStack p ⟨h.1, temp_inside c p h.2⟩

theorem child_target (site : Site) (base : Addr) : target site base = codeBase base
    (match site.operation with | .multiply => .multiply | .add => .add | .inverse => .inverse | .negate => .negate) := by
  cases site <;> rfl

theorem inverse_product (base : Addr) :
    Crypto.BlsFpInverse.RISCV64.Standard.productAt (inverseAt base) = codeBase base .multiply := by
  change inverseAt base + BitVec.ofInt 64 Crypto.BlsFpInverse.Standard.riscvPowDelta +
      BitVec.ofInt 64 Crypto.BlsFpPow.Standard.riscvMulDelta = _
  rw [inverseAt, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Crypto.BlsFp2Inverse.RISCV64
