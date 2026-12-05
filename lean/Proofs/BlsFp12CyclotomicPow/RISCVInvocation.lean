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
  | square (i : BlsFp12CyclotomicSquare.RISCV64.Image)
  | multiply (i : BlsFp12Mul.RISCV64.Image)

def Image.address (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .square i => i.addr (squareAnchor s)
  | .multiply i => i.addr (multiplyAnchor s)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .square i => i.bytes
  | .multiply i => i.bytes

def text (s : CPU) (i : Image) : Region := ⟨i.address s, byteLength i.bytes + 2⟩
def stack (s : CPU) : Region := ⟨s.reg 2#5 - 2640#64, 2640⟩
def savedArea (s : CPU) : Region := slice (stack s) 2528 112
def resultRegion (s : CPU) : Region := whole (s.reg 10#5)
def baseRegion (s : CPU) : Region := whole (s.reg 11#5)
def exponentRegion (s : CPU) : Region := ⟨s.reg 12#5, 8⟩
def exponent (s : CPU) : Addr := s.mem.read64 (exponentRegion s).base

inductive Constant where
  | one | squarePool | multiplyPool

def constantRegion (s : CPU) : Constant → Region
  | .one => ⟨s.pc + BitVec.ofInt 64 riscvOneDelta, 48⟩
  | .squarePool => BlsFp12CyclotomicSquare.RISCV64.constants (squareAnchor s)
  | .multiplyPool => BlsFp12Mul.RISCV64.constants (multiplyAnchor s)

def parameters (s : CPU) : BorrowScope where
  shared p := (∃ i, (text s i).Contains p) ∨ (∃ k, (constantRegion s k).Contains p) ∨
    (baseRegion s).Contains p ∨ ((exponentRegion s).Contains p ∧ ¬(resultRegion s).Contains p)
  exclusive p := (resultRegion s).Contains p ∨ (stack s).Contains p

abbrev ReadWindow := BlsFp12Mul.RISCV64.ReadWindow
abbrev WriteWindow := BlsFp12Mul.RISCV64.WriteWindow

structure Placed (start now : CPU) : Prop where
  image : ∀ i : Image, Crypto.P256.ModAdd.RISCV64.Linked.Loaded i.bytes (i.address start) now.mem
  execute : ∀ i : Image, now.mem.canExec (i.address start) (byteLength i.bytes + 2) = true
  even : ∀ i : Image, (i.address start).toNat % 2 = 0

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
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
  subgroup : BlsFp12CyclotomicSquare.InSubgroup (BlsFp12Mul.toFp12 (BlsFp12Mul.element cpu.mem (baseRegion cpu).base))
  identity : (BlsFpNeg.ARM64.readWords cpu.mem (constantRegion cpu .one).base).value =
    2 ^ 384 % BlsFpNeg.modulus
  modulus : ∀ square : Bool, BlsFpNeg.ARM64.readWords cpu.mem
    (constantRegion cpu (if square then .squarePool else .multiplyPool)).base = BlsFpNeg.modulusWords
  inverse : ∀ square : Bool,
    cpu.mem.read64 ((constantRegion cpu (if square then .squarePool else .multiplyPool)).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  link : a.reg 1#5 = b.reg 1#5
  result : (resultRegion a).base = (resultRegion b).base
  operand : (baseRegion a).base = (baseRegion b).base
  exponentPtr : (exponentRegion a).base = (exponentRegion b).base
  exponentValue : exponent a = exponent b

theorem savedArea_base (s : CPU) : (savedArea s).base = s.reg 2#5 - 112#64 := by
  change s.reg 2#5 - 2640#64 + 2528#64 = _
  bv_omega

theorem squareStack_slice {start child : CPU} (sp : child.reg 2#5 = (savedArea start).base) :
    BlsFp12CyclotomicSquare.RISCV64.stack child = slice (stack start) 1264 1264 := by
  change (⟨child.reg 2#5 - 1264#64, 1264⟩ : Region) = ⟨start.reg 2#5 - 2640#64 + 1264#64, 1264⟩
  rw [sp, savedArea_base]
  congr 1
  bv_omega

theorem multiplyStack_slice {start child : CPU} (sp : child.reg 2#5 = (savedArea start).base) :
    BlsFp12Mul.RISCV64.stack child = slice (stack start) 0 2528 := by
  change (⟨child.reg 2#5 - 2528#64, 2528⟩ : Region) = ⟨start.reg 2#5 - 2640#64 + 0#64, 2528⟩
  rw [sp, savedArea_base]
  congr 1
  bv_omega

end Crypto.BlsFp12CyclotomicPow.RISCV64
