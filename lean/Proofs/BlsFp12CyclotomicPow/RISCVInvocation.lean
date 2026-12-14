import Proofs.BlsFp12CyclotomicPow.Exponent
import Proofs.BlsFp12CyclotomicPow.RISCVNativePath

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp12Mul (whole)

inductive Image where
  | wrapper
  | square (i : BlsFp12CyclotomicSquareStandard.RISCV64.Image)
  | multiply (i : BlsFp12MulStandard.RISCV64.Image)

def Image.address (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .square i => i.address (squareAnchor s)
  | .multiply i => i.address (multiplyAnchor s)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .square i => i.bytes
  | .multiply i => i.bytes

def text (s : CPU) (i : Image) : Region := ⟨i.address s, byteLength i.bytes + 2⟩
def stack (s : CPU) : Region := ⟨s.reg 2#5 - 3728#64, 3728⟩
def scratch (s : CPU) : Region := slice (stack s) 3104 576
def savedArea (s : CPU) : Region := slice (stack s) 3680 48
def resultRegion (s : CPU) : Region := whole (s.reg 12#5)
def baseRegion (s : CPU) : Region := whole (s.reg 10#5)
def exponentRegion (s : CPU) : Region := ⟨s.reg 11#5, 8⟩
def exponent (s : CPU) : Addr := s.mem.read64 (exponentRegion s).base

inductive Constant where
  | one
  | squarePool (op : BlsFp2MulStandard.Operation)
  | multiplyPool (op : BlsFp2MulStandard.Operation)
  | localPool (op : BlsFp12MulStandard.RISCV64.LocalPool)

def constantRegion (s : CPU) : Constant → Region
  | .one => ⟨s.pc + BitVec.ofInt 64 riscvOneDelta, 48⟩
  | .squarePool op => BlsFp12CyclotomicSquareStandard.RISCV64.arithmeticPool (squareAnchor s) op
  | .multiplyPool op => BlsFp12MulStandard.RISCV64.arithmeticPool (multiplyAnchor s) op
  | .localPool op => BlsFp12MulStandard.RISCV64.localPool (multiplyAnchor s) op

def parameters (s : CPU) : BorrowScope where
  shared p := (∃ i, (text s i).Contains p) ∨ (∃ k, (constantRegion s k).Contains p) ∨
    (baseRegion s).Contains p ∨ (exponentRegion s).Contains p
  exclusive p := (resultRegion s).Contains p ∨ (stack s).Contains p

abbrev ReadWindow (r : Region) (mem : Crypto.RISCV64.Memory) :=
  ∀ off, off % 8 = 0 → off + 8 ≤ r.bytes → (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted mem = true

abbrev WriteWindow (r : Region) (mem : Crypto.RISCV64.Memory) :=
  ∀ off, off % 8 = 0 → off + 8 ≤ r.bytes → (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted mem = true

structure Placed (start now : CPU) : Prop where
  image : ∀ i : Image, Crypto.P256.ModAdd.RISCV64.Linked.Loaded i.bytes (i.address start) now.mem
  execute : ∀ i : Image, now.mem.canExec (i.address start) (byteLength i.bytes + 2) = true
  suffix : ∀ rotate j, (fits : j < (BlsFp12MulStandard.RISCV64.fetchSuffix rotate).size) →
    now.mem.read8 ((BlsFp12MulStandard.RISCV64.fetchImage rotate).address (multiplyAnchor start) +
      BitVec.ofNat 64 (byteLength (BlsFp12MulStandard.RISCV64.fetchImage rotate).bytes + j)) =
      (BlsFp12MulStandard.RISCV64.fetchSuffix rotate)[j].toBitVec
  even : ∀ i : Image, (i.address start).toNat % 2 = 0

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address cpu) cpu.mem
  stackAvailable : 3728 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (stack cpu).base 3728
  resultRAM : RAMWindow (resultRegion cpu).base 576
  baseRAM : RAMWindow (baseRegion cpu).base 576
  exponentRAM : RAMWindow (exponentRegion cpu).base 8
  constantsRAM : ∀ i, RAMWindow (constantRegion cpu i).base (constantRegion cpu i).bytes
  constantsAligned : ∀ i, (constantRegion cpu i).base.toNat % 8 = 0
  permissions : ScopedPermissions (parameters cpu) cpu.mem
  codeValid : ∀ i, (text cpu i).Valid
  constantsValid : ∀ i, (constantRegion cpu i).Valid
  stackValid : (stack cpu).Valid
  resultValid : (resultRegion cpu).Valid
  baseValid : (baseRegion cpu).Valid
  exponentValid : (exponentRegion cpu).Valid
  stackCode : ∀ i, (stack cpu).Disjoint (text cpu i)
  stackConstants : ∀ i, (stack cpu).Disjoint (constantRegion cpu i)
  stackResult : (stack cpu).Disjoint (resultRegion cpu)
  stackBase : (stack cpu).Disjoint (baseRegion cpu)
  stackExponent : (stack cpu).Disjoint (exponentRegion cpu)
  resultCode : ∀ i, (resultRegion cpu).Disjoint (text cpu i)
  resultConstants : ∀ i, (resultRegion cpu).Disjoint (constantRegion cpu i)
  resultExponent : (resultRegion cpu).Disjoint (exponentRegion cpu)
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  resultBase : (resultRegion cpu).Disjoint (baseRegion cpu)
  readBase : ReadWindow (baseRegion cpu) cpu.mem
  readResult : ReadWindow (resultRegion cpu) cpu.mem
  readExponent : (Access.read (exponentRegion cpu).base .double).permitted cpu.mem = true
  readStack : ReadWindow (stack cpu) cpu.mem
  readConstants : ∀ i, ReadWindow (constantRegion cpu i) cpu.mem
  writeStack : WriteWindow (stack cpu) cpu.mem
  writeResult : WriteWindow (resultRegion cpu) cpu.mem
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedBase : (baseRegion cpu).base.toNat % 8 = 0
  alignedResult : (resultRegion cpu).base.toNat % 8 = 0
  baseCanonical : BlsFp12Mul.isCanonical cpu.mem (baseRegion cpu).base
  subgroup : ValidBase (BlsFp12Mul.toFp12 (BlsFp12Mul.element cpu.mem (baseRegion cpu).base))
  identity : (BlsFpNeg.ARM64.readWords cpu.mem (constantRegion cpu .one).base).value =
    2 ^ 384 % BlsFpNeg.modulus
  modulus : ∀ square : Bool, ∀ op, BlsFpMul.RISCV64.readLimbs cpu.mem
    (constantRegion cpu (if square then .squarePool op else .multiplyPool op)).base = BlsFpNeg.modulusWords
  localMatch : ∀ op, BlsFpMul.RISCV64.readLimbs cpu.mem (constantRegion cpu (.localPool op)).base = BlsFpNeg.modulusWords
  localAligned : ∀ op, (constantRegion cpu (.localPool op)).base.toNat % 8 = 0
  inverse : ∀ square : Bool,
    cpu.mem.read64 ((constantRegion cpu (if square then .squarePool .multiply else .multiplyPool .multiply)).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  link : a.reg 1#5 = b.reg 1#5
  result : (resultRegion a).base = (resultRegion b).base
  operand : (baseRegion a).base = (baseRegion b).base
  exponentPtr : (exponentRegion a).base = (exponentRegion b).base
  exponentValue : exponent a = exponent b

theorem savedArea_base (s : CPU) : (savedArea s).base = s.reg 2#5 - 48#64 := by
  change s.reg 2#5 - 3728#64 + 3680#64 = _
  bv_omega

theorem scratch_base (s : CPU) : (scratch s).base = s.reg 2#5 - 624#64 := by
  change s.reg 2#5 - 3728#64 + 3104#64 = _
  bv_omega

theorem squareStack_slice {start child : CPU} (sp : child.reg 2#5 = (scratch start).base) :
    BlsFp12CyclotomicSquareStandard.RISCV64.frame child = slice (stack start) 1264 1840 := by
  change (⟨child.reg 2#5 - 1840#64, 1840⟩ : Region) = ⟨start.reg 2#5 - 3728#64 + 1264#64, 1840⟩
  rw [sp, scratch_base]
  congr 1
  bv_omega

theorem multiplyStack_slice {start child : CPU} (sp : child.reg 2#5 = (scratch start).base) :
    BlsFp12MulStandard.RISCV64.frame child = slice (stack start) 0 3104 := by
  change (⟨child.reg 2#5 - 3104#64, 3104⟩ : Region) = ⟨start.reg 2#5 - 3728#64 + 0#64, 3104⟩
  rw [sp, scratch_base]
  congr 1
  bv_omega

end Crypto.BlsFp12CyclotomicPow.RISCV64
