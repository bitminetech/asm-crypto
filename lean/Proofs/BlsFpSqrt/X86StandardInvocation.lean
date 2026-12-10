import Proofs.BlsFpSqrt.X86StandardCalls
import Proofs.BlsFpPow.X86StandardInvocation
import Proofs.BlsFpSqrt.StandardReference

namespace Crypto.BlsFpSqrt.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)


def powerAt (fast : Bool) (base : Val) : Val := calleeBase fast base 0
def multiplyAt (fast : Bool) (base : Val) : Val := calleeBase fast base 1
def exponentArea (base : Val) : Region := ⟨base + 70104#64, 48⟩
def oneArea (fast : Bool) (base : Val) : Region := Crypto.BlsFpPow.X86_64.Standard.oneArea fast (powerAt fast base)
def poolArea (fast : Bool) (base : Val) : Region := Crypto.BlsFpPow.X86_64.Standard.poolArea fast (powerAt fast base)

def inputArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def returnArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 1096
def candidateArea (s : Cpu) : Region := regionSlice (frame s) 944 48
def squareArea (s : Cpu) : Region := regionSlice (frame s) 992 48
def savedArea (s : Cpu) : Region := regionSlice (frame s) 1048 48

inductive Image | sqrt | power | multiply

def imageInstructions (fast : Bool) : Image → List (Array UInt8)
  | .sqrt => instructions fast
  | .power => Crypto.BlsFpPow.X86_64.Standard.instructions fast
  | .multiply => if fast then Crypto.BlsFpMul.Standard.x86ADXInstructions else Crypto.BlsFpMul.Standard.x86Instructions

def imageBase (fast : Bool) (base : Val) : Image → Val
  | .sqrt => base
  | .power => powerAt fast base
  | .multiply => multiplyAt fast base

def codeArea (fast : Bool) (base : Val) (i : Image) : Region :=
  ⟨imageBase fast base i, byteLength (imageInstructions fast i)⟩

def scope (fast : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ i, (codeArea fast base i).Contains p) ∨
    (exponentArea base).Contains p ∨ (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p ∨
    (returnArea s).Contains p ∨ (inputArea s).Contains p
  exclusive p := (frame s).Contains p ∨ (outputArea s).Contains p

def inputValue (s : Cpu) : Nat := (readLimbs s.mem (inputArea s).base).value

structure Invocation (fast : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  active : cpu.ms = none
  loaded : ∀ i, Crypto.X86_64.FieldReplay.loaded (imageInstructions fast i) (imageBase fast base i) cpu
  codeRights : ∀ i, CodeAuthority (imageInstructions fast i) (imageBase fast base i) authority
  codeValid : ∀ i, (codeArea fast base i).Valid
  canonicalPower : canonical (powerAt fast base) = true
  canonicalMultiply : canonical (multiplyAt fast base) = true
  canonicalAfterPow : canonical (base + 39#64) = true
  canonicalAfterMul : canonical (base + 57#64) = true
  canonicalFailure : canonical (base + 286#64) = true
  canonicalReturn : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 1096 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  input : Readable (inputArea cpu) authority
  returnSlot : Readable (returnArea cpu) authority
  literal : Readable (exponentArea base) authority
  montgomeryOne : Readable (oneArea fast base) authority
  constants : Readable (poolArea fast base) authority
  stackRead : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  outputValid : (outputArea cpu).Valid
  outputWrite : ∀ p, (outputArea cpu).Contains p → canonical p = true ∧ authority.writable p
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  exclusiveShared : ∀ p, (scope fast base cpu).exclusive p → ¬
    ((∃ i, (codeArea fast base i).Contains p) ∨ (exponentArea base).Contains p ∨
      (oneArea fast base).Contains p ∨ (poolArea fast base).Contains p ∨ (returnArea cpu).Contains p)
  inputAligned : (inputArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  poolAligned : (poolArea fast base).base.toNat % 8 = 0
  inputReduced : inputValue cpu < modulus
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value = Crypto.BlsFpSqrt.exponent
  oneMatch : (readLimbs cpu.mem (oneArea fast base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : if fast then Crypto.BlsFpMul.X86_64.ADX.modulusWords cpu (multiplyAt fast base) = modulusWords
    else Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (multiplyAt fast base) = modulusWords
  inverseMatch : if fast then Crypto.BlsFpMul.X86_64.ADX.constantWord cpu (multiplyAt fast base) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
    else Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (multiplyAt fast base) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  permissions : ScopedAuthority (scope fast base cpu) authority

theorem Invocation.frame_valid {fast : Bool} {base : Val} (c : Invocation fast base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem product_base (fast : Bool) (base : Val) :
    Crypto.BlsFpPow.X86_64.Standard.calleeBase fast (powerAt fast base) = multiplyAt fast base := by
  cases fast <;> simp [powerAt, multiplyAt, calleeBase, targetDelta,
    Crypto.BlsFpPow.X86_64.Standard.calleeBase, Crypto.BlsFpPow.X86_64.Standard.mulDelta,
    Crypto.BlsFpSqrt.Standard.x86PowDelta, Crypto.BlsFpSqrt.Standard.x86MulDelta,
    Crypto.BlsFpSqrt.Standard.x86ADXPowDelta, Crypto.BlsFpSqrt.Standard.x86ADXMulDelta,
    Crypto.BlsFpPow.Standard.x86MulDelta, Crypto.BlsFpPow.Standard.x86ADXMulDelta, BitVec.add_assoc]

theorem candidate_address (s : Cpu) : (candidateArea s).base = s.regs.get .rsp - 152#64 := by
  change s.regs.get .rsp - 1096#64 + 944#64 = s.regs.get .rsp - 152#64
  bv_omega

theorem square_address (s : Cpu) : (squareArea s).base = s.regs.get .rsp - 152#64 + 48#64 := by
  change s.regs.get .rsp - 1096#64 + 992#64 = s.regs.get .rsp - 152#64 + 48#64
  bv_omega

end Crypto.BlsFpSqrt.X86_64.Standard
