import Proofs.BlsG2Compress.RISCVDispatch
import Proofs.BlsG2Compress.ChildEncoding
import Proofs.BlsG2Affine.RISCVEqual
import Proofs.BlsFpToBytes.RISCVStandardEqual
import Proofs.BlsFp2SignBit.RISCVStandardEqual

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard RAMWindow ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper
  | affine (r : Crypto.BlsG2Affine.RISCV64.Image)
  | toBytes (r : Crypto.BlsFpToBytes.RISCV64.StandardCall.Image)
  | sign (r : Crypto.BlsFp2SignBit.RISCV64.StandardCall.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .affine r => r.bytes
  | .toBytes r => r.bytes
  | .sign r => r.bytes

def affineAnchor (base : Addr) (s : CPU) : CPU := {s with pc := Callee.affine.base base}

def Image.address (base : Addr) (s : CPU) : Image → Addr
  | .wrapper => base
  | .affine r => r.address (affineAnchor base s)
  | .toBytes r => r.address (Callee.toHigh.base base)
  | .sign r => r.address (Callee.signBit.base base)

def codeArea (base : Addr) (s : CPU) (r : Image) : Region := ⟨r.address base s, byteLength r.bytes + 2⟩
def codeMember (base : Addr) (s : CPU) (p : Addr) : Prop := ∃ i, (codeArea base s i).Contains p

def signConstantArea (base : Addr) : Region :=
  Crypto.BlsFp2SignBit.RISCV64.StandardCall.constantPool (Callee.signBit.base base)

def constantsMember (base : Addr) (s : CPU) (p : Addr) : Prop :=
  Crypto.BlsG2Affine.RISCV64.constants (affineAnchor base s) p ∨
    (Crypto.BlsFpToBytes.RISCV64.StandardCall.constantsRegion (Callee.toHigh.base base)).Contains p ∨
    (signConstantArea base).Contains p ∨
    (Crypto.BlsFp2SignBit.RISCV64.StandardCall.childPool (Callee.signBit.base base)).Contains p

def input (s : CPU) : Region := ⟨s.reg 10#5, 288⟩
def output (s : CPU) : Region := ⟨s.reg 11#5, 96⟩
def frame (s : CPU) : Region := stackRegion (s.reg 2#5) 1968

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := codeMember base s p ∨ constantsMember base s p ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

def readCoordinate (s : CPU) (address : Addr) : Crypto.BlsFp2Add.Element :=
  ⟨(readLimbs s.mem address).bytes, (readLimbs s.mem (address + 48#64)).bytes⟩

def point (s : CPU) : Crypto.BlsG2Neg.Point :=
  Crypto.BlsG2Affine.coordinatePoint (Crypto.BlsFp6Neg.readFp6 s.mem (input s).base).bytes

def inverseAddress (base : Addr) : Addr := Callee.affine.base base + BitVec.ofInt 64 Crypto.BlsG2Affine.riscvInverseDelta
def exponentArea (base : Addr) : Region := Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseAddress base)
def oneArea (base : Addr) : Region := Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseAddress base)
def modulusArea (base : Addr) : Region := Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseAddress base)

def inverseAddArea (base : Addr) : Region := Crypto.BlsFp2Inverse.RISCV64.addArea (inverseAddress base)
def inverseNegateArea (base : Addr) : Region := Crypto.BlsFp2Inverse.RISCV64.negArea (inverseAddress base)
def affineMultiplyPool (base : Addr) (op : Crypto.BlsFp2MulStandard.Operation) : Region :=
  Crypto.BlsG2Affine.RISCV64.multiplyPool ⟨Callee.affine.base base, Vector.replicate 32 0, default⟩ op
def affineSquarePool (base : Addr) (op : Crypto.BlsFp2SquareStandard.Operation) : Region :=
  Crypto.BlsG2Affine.RISCV64.squarePool ⟨Callee.affine.base base, Vector.replicate 32 0, default⟩ op

structure AffineConstants (base : Addr) (s : CPU) : Prop where
  signWindow : Window (signConstantArea base)
  signModulus : readLimbs s.mem (signConstantArea base).base = Crypto.BlsFpNeg.modulusWords
  signInverse : s.mem.read64 ((signConstantArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponent : Window (exponentArea base)
  one : Window (oneArea base)
  modulus : Window (modulusArea base)
  exponentValue : (readLimbs s.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readLimbs s.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  modulusValue : readLimbs s.mem (modulusArea base).base = Crypto.BlsFpNeg.modulusWords
  inverseValue : s.mem.read64 ((modulusArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAdd : Window (inverseAddArea base)
  inverseNegate : Window (inverseNegateArea base)
  inverseAddMatch : readLimbs s.mem (inverseAddArea base).base = Crypto.BlsFpNeg.modulusWords
  inverseNegateMatch : readLimbs s.mem (inverseNegateArea base).base = Crypto.BlsFpNeg.modulusWords
  multiplyPoolWindow : ∀ op, Window (affineMultiplyPool base op)
  multiplyModulus : ∀ op, readLimbs s.mem (affineMultiplyPool base op).base = Crypto.BlsFpNeg.modulusWords
  multiplyInverse : s.mem.read64 ((affineMultiplyPool base .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolWindow : ∀ op, Window (affineSquarePool base op)
  squareModulus : ∀ op, readLimbs s.mem (affineSquarePool base op).base = Crypto.BlsFpNeg.modulusWords
  squareInverse : s.mem.read64 ((affineSquarePool base .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (base : Addr) where
  cpu : CPU
  atEntry : cpu.pc = base
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1968 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (frame cpu).base 1968
  inputWindow : Window (input cpu)
  outputWindow : Window (output cpu)
  disjoint : (input cpu).Disjoint (output cpu)
  stackInput : (frame cpu).Disjoint (input cpu)
  stackOutput : (frame cpu).Disjoint (output cpu)
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base cpu p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantsMember base cpu p
  validCode : ∀ i, (codeArea base cpu i).Valid
  loaded : ∀ i : Image, Loaded i.bytes (i.address base cpu) cpu.mem
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base cpu) cpu.mem
  codeAligned : ∀ i : Image, (i.address base cpu).toNat % 2 = 0
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (output cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantsMember base cpu p → cpu.mem.canRead p 1 = true
  canonical : Crypto.BlsG2Neg.Valid (point cpu)
  affineConstants : AffineConstants base cpu
  permissions : ScopedPermissions (scope base cpu) cpu.mem

structure Caller (base : Addr) where
  cpu : CPU
  atEntry : cpu.pc = base
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1968 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (frame cpu).base 1968
  inputWindow : Window (input cpu)
  outputWindow : Window (output cpu)
  disjoint : (input cpu).Disjoint (output cpu)
  stackInput : (frame cpu).Disjoint (input cpu)
  stackOutput : (frame cpu).Disjoint (output cpu)
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base cpu p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantsMember base cpu p
  validCode : ∀ i, (codeArea base cpu i).Valid
  loaded : ∀ i : Image, Loaded i.bytes (i.address base cpu) cpu.mem
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base cpu) cpu.mem
  codeAligned : ∀ i : Image, (i.address base cpu).toNat % 2 = 0
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (output cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, constantsMember base cpu p → cpu.mem.canRead p 1 = true
  canonical : Crypto.BlsG2Neg.Valid (point cpu)
  affineConstants : AffineConstants base cpu
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base c.cpu) (event tick s)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  executable : ∀ (i : Image) tick s, s.mem.canExec (i.address base c.cpu) (byteLength i.bytes+2) = true →
    (schedule.advance tick s).canExec (i.address base c.cpu) (byteLength i.bytes+2) = true
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

theorem frame_valid {base : Addr} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem code_grant {base : Addr} (c : Invocation base) (i : Image) : CodeGrants i.bytes (i.address base c.cpu) c.cpu := by
  refine ⟨c.codeAligned i, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  exact fun j fit => (allPerm_true_iff _ _ _ _).mp (c.placement i).executable j (by omega)

theorem code_held {base : Addr} (c : Invocation base) (i : Image) (off : Nat) (fits : off < byteLength i.bytes + 2) :
    (scope base c.cpu).protected (i.address base c.cpu + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨i, caller_region_contains_offset _ (c.validCode i) off fits⟩)

def affineArea (s : CPU) : Region := regionSlice (frame s) 1648 192
def affineX0 (s : CPU) : Region := regionSlice (frame s) 1648 48
def affineX1 (s : CPU) : Region := regionSlice (frame s) 1696 48
def affineY (s : CPU) : Region := regionSlice (frame s) 1744 96
def signArea (s : CPU) : Region := regionSlice (frame s) 1840 8
def savedArea (s : CPU) : Region := regionSlice (frame s) 1856 104

theorem affine_area_eq (s : CPU) : affineArea s = ⟨s.reg 2#5 - 320#64, 192⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_x0_eq (s : CPU) : affineX0 s = ⟨s.reg 2#5 - 320#64, 48⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_x1_eq (s : CPU) : affineX1 s = ⟨s.reg 2#5 - 320#64 + 48#64, 48⟩ := by
  unfold affineX1 frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem affine_y_eq (s : CPU) : affineY s = ⟨s.reg 2#5 - 320#64 + 96#64, 96⟩ := by
  unfold affineY frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem sign_area_eq (s : CPU) : signArea s = ⟨s.reg 2#5 - 320#64 + 192#64, 8⟩ := by
  unfold signArea frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem saved_area_eq (s : CPU) : savedArea s = ⟨s.reg 2#5 - 112#64, 104⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

structure Cursor (base : Addr) (origin current : CPU) (offset : Nat) : Prop where
  pc : current.pc = base + BitVec.ofNat 64 offset
  stack : current.reg 2#5 = origin.reg 2#5 - 320#64
  input : current.reg 9#5 = (input origin).base
  output : current.reg 18#5 = (output origin).base

end Crypto.BlsG2Compress.RISCV64
