import Proofs.BlsFp12CyclotomicPow.Exponent
import Proofs.X86_64.LinkedExecution
import Proofs.BlsFp12CyclotomicPow.X86Control
import Proofs.BlsFp12CyclotomicSquareStandard.X86Equal
import Proofs.BlsFp12MulStandard.X86Equal

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

abbrev FeatureProfile := BlsFp12MulStandard.X86_64.FeatureProfile

variable [FeatureProfile]

instance squareProfile : BlsFp12CyclotomicSquareStandard.X86_64.FeatureProfile :=
  ⟨BlsFp12MulStandard.X86_64.hasADX⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp12Mul (whole isCanonical element toFp12)

inductive Image where
  | wrapper
  | square (i : BlsFp12CyclotomicSquareStandard.X86_64.Image)
  | multiply (i : BlsFp12MulStandard.X86_64.Image)

def squareAnchor (s : Cpu) : Cpu := {s with rip := s.rip + BitVec.ofInt 64 x86SquareDelta}
def multiplyAnchor (s : Cpu) : Cpu := {s with rip := s.rip + BitVec.ofInt 64 x86MultiplyDelta}

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .square i => i.bytes
  | .multiply i => i.bytes

def Image.address (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .square i => i.address (squareAnchor s)
  | .multiply i => i.address (multiplyAnchor s)

def text (s : Cpu) (i : Image) : Region := ⟨i.address s, Crypto.Keccak256.byteLength i.bytes⟩

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 3560#64, 3560⟩
def parentFrame (s : Cpu) : Region := slice (stack s) 2920 640
def scratch (s : Cpu) : Region := slice (stack s) 2928 576
def savedArea (s : Cpu) : Region := slice (stack s) 3512 48
def callLink (s : Cpu) : Region := slice (stack s) 2920 8
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def resultRegion (s : Cpu) : Region := whole (s.regs.get .rdx)
def baseRegion (s : Cpu) : Region := whole (s.regs.get .rdi)
def exponentRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩

inductive Constant where
  | one
  | squarePool (op : BlsFp2MulStandard.Operation)
  | multiplyPool (op : BlsFp2MulStandard.Operation)
  | localPool (op : BlsFp12MulStandard.X86_64.LocalPool)

def constantRegion (s : Cpu) : Constant → Region
  | .one => ⟨s.rip + BitVec.ofInt 64 x86OneDelta, 48⟩
  | .squarePool op => BlsFp12CyclotomicSquareStandard.X86_64.arithmeticPool (squareAnchor s) op
  | .multiplyPool op => BlsFp12MulStandard.X86_64.arithmeticPool (multiplyAnchor s) op
  | .localPool op => BlsFp12MulStandard.X86_64.localPool (multiplyAnchor s) op

def parameters (s : Cpu) : BorrowScope where
  shared p := (∃ i, (text s i).Contains p) ∨ (∃ k, (constantRegion s k).Contains p) ∨
    (link s).Contains p ∨ (baseRegion s).Contains p ∨
    (exponentRegion s).Contains p
  exclusive p := (resultRegion s).Contains p ∨ (stack s).Contains p

structure Placed (start now : Cpu) (auth : Authority) : Prop where
  image : ∀ i : Image, loaded i.bytes (i.address start) now
  execute : ∀ i : Image, CodeAuthority i.bytes (i.address start) auth

abbrev Read (r : Region) (a : Authority) : Prop :=
  ∀ p, r.Contains p → X86.canonical p = true ∧ a.readable p
abbrev Write (r : Region) (a : Authority) : Prop :=
  ∀ p, r.Contains p → X86.canonical p = true ∧ a.writable p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  placed : Placed cpu cpu authority
  permissions : ScopedAuthority (parameters cpu) authority
  wx : ∀ p, authority.executable p → ¬ authority.writable p
  codeValid : ∀ i, (text cpu i).Valid
  constantsValid : ∀ i, (constantRegion cpu i).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  baseValid : (baseRegion cpu).Valid
  resultValid : (resultRegion cpu).Valid
  exponentValid : (exponentRegion cpu).Valid
  stackCode : ∀ i, (stack cpu).Disjoint (text cpu i)
  stackConstants : ∀ i, (stack cpu).Disjoint (constantRegion cpu i)
  stackLink : (stack cpu).Disjoint (link cpu)
  stackBase : (stack cpu).Disjoint (baseRegion cpu)
  stackResult : (stack cpu).Disjoint (resultRegion cpu)
  stackExponent : (stack cpu).Disjoint (exponentRegion cpu)
  resultCode : ∀ i, (resultRegion cpu).Disjoint (text cpu i)
  resultConstants : ∀ i, (resultRegion cpu).Disjoint (constantRegion cpu i)
  resultLink : (resultRegion cpu).Disjoint (link cpu)
  resultExponent : (resultRegion cpu).Disjoint (exponentRegion cpu)
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  resultBase : (resultRegion cpu).Disjoint (baseRegion cpu)
  readBase : Read (baseRegion cpu) authority
  readResult : Read (resultRegion cpu) authority
  readExponent : Read (exponentRegion cpu) authority
  readStack : Read (stack cpu) authority
  readLink : Read (link cpu) authority
  readConstants : ∀ i, Read (constantRegion cpu i) authority
  writeStack : Write (stack cpu) authority
  writeResult : Write (resultRegion cpu) authority
  stackAvailable : 3560 ≤ (cpu.regs.get .rsp).toNat
  squareTargets : ∀ stage ∈ BlsFp12CyclotomicSquareStandard.X86_64.stages,
    canonical (BlsFp12CyclotomicSquareStandard.X86_64.callee stage.1 (squareAnchor cpu).rip) = true
  squareLinks : ∀ stage ∈ BlsFp12CyclotomicSquareStandard.X86_64.stages,
    canonical (BlsFp12CyclotomicSquareStandard.X86_64.resume stage.2 (squareAnchor cpu).rip) = true
  multiplyTargets : ∀ stage ∈ BlsFp12MulStandard.X86_64.stages,
    canonical (BlsFp12MulStandard.X86_64.callee stage.1 (multiplyAnchor cpu).rip) = true
  multiplyLinks : ∀ stage ∈ BlsFp12MulStandard.X86_64.stages,
    canonical (BlsFp12MulStandard.X86_64.resume stage.2 (multiplyAnchor cpu).rip) = true
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : X86.canonical (cpu.mem.readSize .q (link cpu).base) = true
  baseAligned : (baseRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  baseCanonical : isCanonical (byteView cpu.mem) (baseRegion cpu).base
  subgroup : ValidBase (toFp12 (element (byteView cpu.mem) (baseRegion cpu).base))
  identity : (BlsFpNeg.ARM64.readWords (byteView cpu.mem) (constantRegion cpu .one).base).value =
    2 ^ 384 % BlsFpNeg.modulus
  modulus : ∀ square : Bool, ∀ op, BlsFpMul.X86_64.readLimbs cpu.mem
    (constantRegion cpu (if square then .squarePool op else .multiplyPool op)).base = BlsFpNeg.modulusWords
  localMatch : ∀ op, BlsFpMul.X86_64.readLimbs cpu.mem (constantRegion cpu (.localPool op)).base = BlsFpNeg.modulusWords
  localAligned : ∀ op, (constantRegion cpu (.localPool op)).base.toNat % 8 = 0
  inverse : ∀ square : Bool,
    cpu.mem.readSize .q ((constantRegion cpu (if square then .squarePool .multiply else .multiplyPool .multiply)).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse

def exponent (s : Cpu) : Val := s.mem.readSize .q (exponentRegion s).base

structure SamePublic (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  stack : a.regs.get .rsp = b.regs.get .rsp
  result : (resultRegion a).base = (resultRegion b).base
  operand : (baseRegion a).base = (baseRegion b).base
  exponentPtr : (exponentRegion a).base = (exponentRegion b).base
  exponentValue : exponent a = exponent b
  returnPC : a.mem.readSize .q (link a).base = b.mem.readSize .q (link b).base

theorem call_link_addr (s : Cpu) : (callLink s).base = s.regs.get .rsp - 640#64 := by
  change s.regs.get .rsp - 3560#64 + 2920#64 = _
  bv_omega

theorem square_stack_slice {initial child : Cpu} (sp : child.regs.get .rsp = (callLink initial).base) :
    BlsFp12CyclotomicSquareStandard.X86_64.frame child = slice (stack initial) 1216 1704 := by
  unfold BlsFp12CyclotomicSquareStandard.X86_64.frame
  rw [sp, call_link_addr]
  apply congrArg (fun a => Region.mk a 1704)
  change initial.regs.get .rsp - 640#64 - 1704#64 =
    initial.regs.get .rsp - 3560#64 + 1216#64
  bv_omega

theorem multiply_stack_slice {initial child : Cpu} (sp : child.regs.get .rsp = (callLink initial).base) :
    BlsFp12MulStandard.X86_64.frame child = slice (stack initial) 0 2920 := by
  unfold BlsFp12MulStandard.X86_64.frame
  rw [sp, call_link_addr]
  apply congrArg (fun a => Region.mk a 2920)
  change initial.regs.get .rsp - 640#64 - 2920#64 =
    initial.regs.get .rsp - 3560#64 + 0#64
  bv_omega

end Crypto.BlsFp12CyclotomicPow.X86_64
