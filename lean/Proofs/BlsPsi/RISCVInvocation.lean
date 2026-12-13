import Proofs.BlsPsi.RISCVDispatch
import Proofs.BlsG2Affine.RISCVNative
import Proofs.BlsFp2MulStandard.RISCVEqual
import Models.BlsFpNegImage
import Proofs.BlsPsi.Arithmetic
import Proofs.BlsPsi2.Layout

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2 (stateArea readCoordinate montgomeryOne)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpPow.RISCV64 (Window)

def withCode (s : CPU) (base : Addr) : CPU := {s with pc := base}

inductive Image where
  | wrapper
  | affine (i : Crypto.BlsG2Affine.RISCV64.Image)
  | multiply (i : Crypto.BlsFp2MulStandard.RISCV64.Image)
  | negate

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .affine i => i.bytes
  | .multiply i => i.bytes
  | .negate => BlsFpNeg.StandardImage.riscvInstructions

def Image.address (i : Image) (s : CPU) (base : Addr) : Addr :=
  match i with
  | .wrapper => base
  | .affine i => i.address (withCode s (Child.affine.base base))
  | .multiply i => i.addr (withCode s (Child.mulX.base base))
  | .negate => Child.negX.base base

def Image.extent (i : Image) (s : CPU) (base : Addr) : Region :=
  ⟨i.address s base,byteLength i.bytes+2⟩

structure Mapped (base : Addr) (origin now : CPU) : Prop where
  loaded : ∀ i : Image, Loaded i.bytes (i.address origin base) now.mem
  grants : ∀ i : Image, CodeGrants i.bytes (i.address origin base) now
  sail : ∀ i : Image, ChunkCodePlacement i.bytes (i.address origin base) now.mem

def stackBytes : Nat := 2048

def pointArea (s : CPU) : Region := stateArea (s.reg 10)
def resultArea (s : CPU) : Region := stateArea (s.reg 11)
def frame (s : CPU) : Region := stackRegion (s.reg 2) stackBytes
def affineFrame (s : CPU) : Region := regionSlice (frame s) 0 1648
def ownFrame (s : CPU) : Region := regionSlice (frame s) 1648 400
def scratch (s : CPU) : Region := regionSlice (frame s) 1648 288
def saved (s : CPU) : Region := regionSlice (frame s) 1936 104

def codeMember (base : Addr) (s : CPU) (p : Addr) : Prop :=
  ∃ i : Image, (i.extent s base).Contains p

def multipliersArea (base : Addr) : Region := ⟨base+BitVec.ofInt 64 riscvMultipliersDelta,192⟩
def oneArea (base : Addr) : Region := ⟨base+BitVec.ofInt 64 riscvOneDelta+56#64,48⟩
def mulPool (base : Addr) (s : CPU) (op : Crypto.BlsFp2MulStandard.Operation) : Region :=
  Crypto.BlsFp2MulStandard.RISCV64.constants (withCode s (Child.mulX.base base)) op
def negatePool (base : Addr) : Region :=
  ⟨Child.negX.base base + BitVec.ofNat 64 BlsFpNeg.StandardImage.riscvModulusOffset,48⟩
def affineInverseBase (base : Addr) (s : CPU) : Addr :=
  Crypto.BlsG2Affine.RISCV64.inverseBase (withCode s (Child.affine.base base))

def affineMultiplyPool (base : Addr) (s : CPU) (op : Crypto.BlsFp2MulStandard.Operation) : Region :=
  Crypto.BlsG2Affine.RISCV64.multiplyPool (withCode s (Child.affine.base base)) op

def affineSquarePool (base : Addr) (s : CPU) (op : Crypto.BlsFp2SquareStandard.Operation) : Region :=
  Crypto.BlsG2Affine.RISCV64.squarePool (withCode s (Child.affine.base base)) op

def constantMember (base : Addr) (s : CPU) (p : Addr) : Prop :=
  (multipliersArea base).Contains p ∨ (oneArea base).Contains p ∨
    (∃ op : Crypto.BlsFp2MulStandard.Operation, (mulPool base s op).Contains p) ∨ (negatePool base).Contains p ∨
    Crypto.BlsG2Affine.RISCV64.constants (withCode s (Child.affine.base base)) p

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := codeMember base s p ∨ constantMember base s p ∨ (pointArea s).Contains p
  exclusive p := (resultArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  mapped : Mapped base cpu cpu
  permissions : ScopedPermissions (scope base cpu) cpu.mem
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  stackAvailable : stackBytes ≤ (cpu.reg 2).toNat
  stackRAM : RAMWindow (frame cpu).base stackBytes
  point : Window (pointArea cpu)
  pointStack : (pointArea cpu).Disjoint (frame cpu)
  result : Window (resultArea cpu)
  resultStack : (resultArea cpu).Disjoint (frame cpu)
  resultPoint : (resultArea cpu).Disjoint (pointArea cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  readPoint : ∀ p, (pointArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (resultArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base cpu p → cpu.mem.canRead p 1 = true
  canonical : BlsG2Neg.Valid (Crypto.BlsPsi2.readPoint cpu.mem (pointArea cpu).base)
  multipliersInput : Window (multipliersArea base)
  oneInput : Window (oneArea base)
  xMultiplierValue : readCoordinate cpu.mem (multipliersArea base).base = xMultiplier
  yMultiplierValue : readCoordinate cpu.mem ((multipliersArea base).base+96#64) = yMultiplier
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  mulPoolWindow : ∀ op, Window (mulPool base cpu op)
  mulModulus : ∀ op, readLimbs cpu.mem (mulPool base cpu op).base = modulusWords
  mulInverse : cpu.mem.read64 ((mulPool base cpu .multiply).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolWindow : Window (negatePool base)
  negateModulus : readLimbs cpu.mem (negatePool base).base = modulusWords
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (affineInverseBase base cpu))
  affinePool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu))
  affineOne : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (affineInverseBase base cpu))
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAdd : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (affineInverseBase base cpu))
  inverseNegate : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (affineInverseBase base cpu))
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolWindow : ∀ op, Window (affineMultiplyPool base cpu op)
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.read64 ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolWindow : ∀ op, Window (affineSquarePool base cpu op)
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.read64 ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Caller (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  mapped : Mapped base cpu cpu
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  stackAvailable : stackBytes ≤ (cpu.reg 2).toNat
  stackRAM : RAMWindow (frame cpu).base stackBytes
  point : Window (pointArea cpu)
  pointStack : (pointArea cpu).Disjoint (frame cpu)
  result : Window (resultArea cpu)
  resultStack : (resultArea cpu).Disjoint (frame cpu)
  resultPoint : (resultArea cpu).Disjoint (pointArea cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  readPoint : ∀ p, (pointArea cpu).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (resultArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantMember base cpu p → cpu.mem.canRead p 1 = true
  canonical : BlsG2Neg.Valid (Crypto.BlsPsi2.readPoint cpu.mem (pointArea cpu).base)
  multipliersInput : Window (multipliersArea base)
  oneInput : Window (oneArea base)
  xMultiplierValue : readCoordinate cpu.mem (multipliersArea base).base = xMultiplier
  yMultiplierValue : readCoordinate cpu.mem ((multipliersArea base).base+96#64) = yMultiplier
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  mulPoolWindow : ∀ op, Window (mulPool base cpu op)
  mulModulus : ∀ op, readLimbs cpu.mem (mulPool base cpu op).base = modulusWords
  mulInverse : cpu.mem.read64 ((mulPool base cpu .multiply).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolWindow : Window (negatePool base)
  negateModulus : readLimbs cpu.mem (negatePool base).base = modulusWords
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (affineInverseBase base cpu))
  affinePool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu))
  affineOne : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (affineInverseBase base cpu))
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAdd : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (affineInverseBase base cpu))
  inverseNegate : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (affineInverseBase base cpu))
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolWindow : ∀ op, Window (affineMultiplyPool base cpu op)
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.read64 ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolWindow : ∀ op, Window (affineSquarePool base cpu op)
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.read64 ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

def SamePublic (s t : CPU) : Prop :=
  s.pc = t.pc ∧ s.reg 2 = t.reg 2 ∧ s.reg 10 = t.reg 10 ∧ s.reg 11 = t.reg 11 ∧ s.reg 1 = t.reg 1

theorem frame_valid {base : Addr} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem scratch_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (scratch c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1648+288 ≤ 2048; decide) p

theorem scratch_shape (s : CPU) : scratch s = stateArea (s.reg 2-400#64) := by
  unfold scratch frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem affine_frame_shape (s : CPU) :
    affineFrame s = stackRegion (s.reg 2-400#64) Crypto.BlsG2Affine.RISCV64.stackBytes := by
  change (⟨s.reg 2-2048#64+0#64,1648⟩ : Region) = ⟨s.reg 2-400#64-1648#64,1648⟩
  congr 1
  bv_omega

end Crypto.BlsPsi.RISCV64
