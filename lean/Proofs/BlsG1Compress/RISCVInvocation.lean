import Proofs.BlsG1Compress.RISCVDispatch
import Proofs.BlsG1Compress.RISCVHead
import Proofs.BlsG1Compress.ChildEncoding
import Proofs.BlsG1Affine.RISCVEqual
import Proofs.BlsFpToBytes.RISCVEqual
import Proofs.BlsFpSignBit.RISCVEqual

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule)
open Crypto.RISCV64.SailPort (Machine StateAgrees ScalarBoard RAMWindow ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper
  | affine (r : Crypto.BlsG1Affine.RISCV64.Image)
  | toBytes (r : Crypto.BlsFpToBytes.RISCV64.Image)
  | signBit (r : Crypto.BlsFpSignBit.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .affine r => r.bytes
  | .toBytes r => r.bytes
  | .signBit r => r.bytes

def affineAnchor (base : Addr) (s : CPU) : CPU := {s with pc := Callee.affine.base base}

def Image.address (base : Addr) (s : CPU) : Image → Addr
  | .wrapper => base
  | .affine r => r.address (affineAnchor base s)
  | .toBytes r => r.address (Callee.toBytes.base base)
  | .signBit r => r.address (Callee.signBit.base base)

def codeArea (base : Addr) (s : CPU) (r : Image) : Region := ⟨r.address base s, byteLength r.bytes + 2⟩

def codeMember (base : Addr) (s : CPU) (p : Addr) : Prop := ∃ i, (codeArea base s i).Contains p

def constantsMember (base : Addr) (s : CPU) (p : Addr) : Prop :=
  Crypto.BlsG1Affine.RISCV64.constants (affineAnchor base s) p ∨
    (Crypto.BlsFpToBytes.RISCV64.constantsRegion (Callee.toBytes.base base)).Contains p ∨
    (Crypto.BlsFpSignBit.RISCV64.constantsRegion (Callee.signBit.base base)).Contains p

def input (s : CPU) : Region := ⟨s.reg 10#5, 144⟩
def output (s : CPU) : Region := ⟨s.reg 11#5, 48⟩
def frame (s : CPU) : Region := stackRegion (s.reg 2#5) 1600

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := codeMember base s p ∨ constantsMember base s p ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

def point (s : CPU) : Crypto.BlsG1Neg.Point :=
  let x := (input s).base
  ⟨(readLimbs s.mem x).bytes, (readLimbs s.mem (x + 48#64)).bytes, (readLimbs s.mem (x + 96#64)).bytes⟩

def inverseAddress (base : Addr) : Addr := Crypto.BlsG1Affine.RISCV64.inverseAt (Callee.affine.base base)
def exponentArea (base : Addr) : Region := Crypto.BlsFpInverse.RISCV64.exponentArea (inverseAddress base)
def oneArea (base : Addr) : Region := Crypto.BlsFpInverse.RISCV64.oneArea (inverseAddress base)
def modulusArea (base : Addr) : Region := Crypto.BlsFpInverse.RISCV64.poolArea (inverseAddress base)

structure AffineConstants (base : Addr) (s : CPU) : Prop where
  exponent : Window (exponentArea base)
  one : Window (oneArea base)
  modulus : Window (modulusArea base)
  exponentValue : (readLimbs s.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readLimbs s.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  modulusValue : readLimbs s.mem (modulusArea base).base = Crypto.BlsFpNeg.modulusWords
  inverseValue : s.mem.read64 ((modulusArea base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (base : Addr) where
  cpu : CPU
  atEntry : cpu.pc = base
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1600 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (frame cpu).base 1600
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
  canonical : Crypto.BlsG1Neg.Valid (point cpu)
  affineConstants : AffineConstants base cpu
  permissions : ScopedPermissions (scope base cpu) cpu.mem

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

def affineArea (s : CPU) : Region := regionSlice (frame s) 1376 96
def affineX (s : CPU) : Region := regionSlice (frame s) 1376 48
def affineY (s : CPU) : Region := regionSlice (frame s) 1424 48
def signArea (s : CPU) : Region := regionSlice (frame s) 1472 8
def savedArea (s : CPU) : Region := regionSlice (frame s) 1488 104

theorem affine_area_eq (s : CPU) : affineArea s = ⟨s.reg 2#5 - 224#64, 96⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_x_eq (s : CPU) : affineX s = ⟨s.reg 2#5 - 224#64, 48⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_y_eq (s : CPU) : affineY s = ⟨s.reg 2#5 - 224#64 + 48#64, 48⟩ := by
  unfold affineY frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem sign_area_eq (s : CPU) : signArea s = ⟨s.reg 2#5 - 224#64 + 96#64, 8⟩ := by
  unfold signArea frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem saved_area_eq (s : CPU) : savedArea s = ⟨s.reg 2#5 - 112#64, 104⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

structure Cursor (base : Addr) (origin current : CPU) (offset : Nat) : Prop where
  pc : current.pc = base + BitVec.ofNat 64 offset
  stack : current.reg 2#5 = origin.reg 2#5 - 224#64
  input : current.reg 9#5 = (input origin).base
  output : current.reg 18#5 = (output origin).base

end Crypto.BlsG1Compress.RISCV64
