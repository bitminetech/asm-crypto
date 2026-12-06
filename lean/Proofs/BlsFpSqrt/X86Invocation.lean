import Proofs.BlsFpSqrt.X86Code
import Proofs.BlsFpSqrt.Words
import Proofs.BlsFpPow.X86Invocation

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)

def powerAt (base : Val) : Val := base + BitVec.ofInt 64 x86PowDelta
def multiplyAt (base : Val) : Val := base + BitVec.ofInt 64 x86MulDelta
def exponentArea (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86ExponentDelta, 48⟩
def oneArea (base : Val) : Region := Crypto.BlsFpPow.X86_64.oneArea (powerAt base)
def poolArea (base : Val) : Region := Crypto.BlsFpMul.X86_64.poolRegion (multiplyAt base)

def inputArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def returnArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 1096
def candidateArea (s : Cpu) : Region := regionSlice (frame s) 944 48
def squareArea (s : Cpu) : Region := regionSlice (frame s) 992 48
def savedArea (s : Cpu) : Region := regionSlice (frame s) 1048 48

inductive Image
  | sqrt | power | multiply

def instructions : Image → List (Array UInt8)
  | .sqrt => x86Instructions
  | .power => Crypto.BlsFpPow.x86Instructions
  | .multiply => Crypto.BlsFpMul.x86Instructions

def imageBase (base : Val) : Image → Val
  | .sqrt => base
  | .power => powerAt base
  | .multiply => multiplyAt base

def codeArea (base : Val) (i : Image) : Region :=
  ⟨imageBase base i, byteLength (instructions i)⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ i, (codeArea base i).Contains p) ∨
    (exponentArea base).Contains p ∨ (oneArea base).Contains p ∨ (poolArea base).Contains p ∨
    (returnArea s).Contains p ∨ ((inputArea s).Contains p ∧ ¬ (outputArea s).Contains p)
  exclusive p := (frame s).Contains p ∨ (outputArea s).Contains p

def inputValue (s : Cpu) : Nat := (readLimbs s.mem (inputArea s).base).value
def accepted (s : Cpu) : Bool := (reference (inputValue s)).isSome

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  active : cpu.ms = none
  loaded : ∀ i, Crypto.X86_64.FieldReplay.loaded (instructions i) (imageBase base i) cpu
  codeRights : ∀ i, CodeAuthority (instructions i) (imageBase base i) authority
  codeValid : ∀ i, (codeArea base i).Valid
  canonicalPower : canonical (powerAt base) = true
  canonicalMultiply : canonical (multiplyAt base) = true
  canonicalAfterPow : canonical (base + 36#64) = true
  canonicalAfterMul : canonical (base + 54#64) = true
  canonicalFailure : canonical (base + 283#64) = true
  canonicalReturn : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 1096 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  input : Readable (inputArea cpu) authority
  returnSlot : Readable (returnArea cpu) authority
  literal : Readable (exponentArea base) authority
  montgomeryOne : Readable (oneArea base) authority
  constants : Readable (poolArea base) authority
  stackRead : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  outputValid : (outputArea cpu).Valid
  outputWrite : ∀ p, accepted cpu = true → (outputArea cpu).Contains p →
    canonical p = true ∧ authority.writable p
  aliases : (outputArea cpu).base = (inputArea cpu).base ∨ (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  exclusiveShared : ∀ p, (scope base cpu).exclusive p → ¬
    ((∃ i, (codeArea base i).Contains p) ∨ (exponentArea base).Contains p ∨
      (oneArea base).Contains p ∨ (poolArea base).Contains p ∨ (returnArea cpu).Contains p)
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  poolAligned : (poolArea base).base.toNat % 8 = 0
  inputReduced : inputValue cpu < modulus
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value = exponent
  oneMatch : (readLimbs cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : Crypto.BlsFpMul.X86_64.modulusWords cpu (multiplyAt base) = modulusWords
  inverseMatch : Crypto.BlsFpMul.X86_64.constantWord cpu (multiplyAt base) 48 =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  permissions : ScopedAuthority (scope base cpu) authority

theorem Invocation.frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem product_base (base : Val) : Crypto.BlsFpPow.X86_64.calleeBase (powerAt base) = multiplyAt base := by
  unfold powerAt multiplyAt Crypto.BlsFpPow.X86_64.calleeBase
  rw [BitVec.add_assoc]
  rfl

theorem candidate_address (s : Cpu) : (candidateArea s).base = s.regs.get .rsp - 152#64 := by
  change s.regs.get .rsp - 1096#64 + 944#64 = s.regs.get .rsp - 152#64
  bv_omega

theorem square_address (s : Cpu) : (squareArea s).base = s.regs.get .rsp - 152#64 + 48#64 := by
  change s.regs.get .rsp - 1096#64 + 992#64 = s.regs.get .rsp - 152#64 + 48#64
  bv_omega

end Crypto.BlsFpSqrt.X86_64
