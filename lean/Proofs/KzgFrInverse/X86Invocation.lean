import Proofs.KzgFrInverse.X86RoundResources
import Proofs.KzgFrInverse.X86Return

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrMul.X86_64 (poolRegion correctionConstants constantWord)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)

/-- The inverse reserves 56 bytes below the incoming stack pointer. The
call to FrPow pushes an eight-byte link, FrPow reserves 120 bytes, and a
FrMul invocation uses 48 more bytes including its call link. The incoming
return slot is a separate read-only region. -/
def totalStack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 232
def linkedReturn (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def inverseSaved (s : Cpu) : Region := regionSlice (totalStack s) 184 48
def powerSaved (s : Cpu) : Region := regionSlice (totalStack s) 120 56
def innerFrame (s : Cpu) : Region := regionSlice (totalStack s) 0 112
def accumulatorSlot (s : Cpu) : Region := regionSlice (totalStack s) 48 32
def copySlot (s : Cpu) : Region := regionSlice (totalStack s) 80 32

def inputArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def codeArea (w : Wrapper) (base : Val) : Region := ⟨w.address base, byteLength w.bytes⟩
def multiplyArea (base : Val) : Region := ⟨multiplyAddress base, byteLength mulInstructions⟩
def linkedOne (base : Val) : Region := ⟨powerBase base + BitVec.ofNat 64 x86OneOffset, 32⟩
def linkedExponent (base : Val) : Region := ⟨exponentAddress base, 32⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ w : Wrapper, (codeArea w base).Contains p) ∨ (multiplyArea base).Contains p ∨
    (linkedReturn s).Contains p ∨ (linkedOne base).Contains p ∨ (linkedExponent base).Contains p ∨
    (poolRegion (multiplyAddress base)).Contains p ∨ ((inputArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (totalStack s).Contains p ∨ (outputArea s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ w : Wrapper, loaded w.bytes (w.address base) cpu
  codeExtent : ∀ w : Wrapper, (codeArea w base).Valid
  codeAccess : ∀ w : Wrapper, CodeAuthority w.bytes (w.address base) authority
  product : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) cpu
  productExtent : (multiplyArea base).Valid
  productAccess : CodeAuthority mulInstructions (multiplyAddress base) authority
  stackAvailable : 232 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  stackRead : ∀ p, (totalStack cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (totalStack cpu).Contains p → canonical p = true ∧ authority.writable p
  returnExtent : (linkedReturn cpu).Valid
  returnRead : ∀ p, (linkedReturn cpu).Contains p → canonical p = true ∧ authority.readable p
  returnTarget : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  returnSeparate : (totalStack cpu).Disjoint (linkedReturn cpu)
  outputReturn : (outputArea cpu).Disjoint (linkedReturn cpu)
  inputExtent : (inputArea cpu).Valid
  inputRead : ∀ p, (inputArea cpu).Contains p → canonical p = true ∧ authority.readable p
  outputExtent : (outputArea cpu).Valid
  outputWrite : ∀ p, (outputArea cpu).Contains p → canonical p = true ∧ authority.writable p
  stackInput : (totalStack cpu).Disjoint (inputArea cpu)
  stackOutput : (totalStack cpu).Disjoint (outputArea cpu)
  oneExtent : (linkedOne base).Valid
  oneRead : ∀ p, (linkedOne base).Contains p → canonical p = true ∧ authority.readable p
  oneMatch : readLimbs cpu.mem (linkedOne base).base = oneWords
  stackOne : (totalStack cpu).Disjoint (linkedOne base)
  expExtent : (linkedExponent base).Valid
  expRead : ∀ p, (linkedExponent base).Contains p → canonical p = true ∧ authority.readable p
  expMatch : ∀ i : Fin 4,
    cpu.mem.readSize .q ((linkedExponent base).base + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val
  stackExp : (totalStack cpu).Disjoint (linkedExponent base)
  poolExtent : (poolRegion (multiplyAddress base)).Valid
  poolRead : ∀ p, (poolRegion (multiplyAddress base)).Contains p → canonical p = true ∧ authority.readable p
  modulusMatches : pack (correctionConstants cpu (multiplyAddress base)) = modulus
  inverseMatches : constantWord cpu (multiplyAddress base) 32 = BitVec.ofNat 64 negInverse
  stackPool : (totalStack cpu).Disjoint (poolRegion (multiplyAddress base))
  canonicalInput : (readLimbs cpu.mem (inputArea cpu).base).value < modulus
  permissions : ScopedAuthority (scope base cpu) authority

theorem Invocation.stack_extent {base : Val} (c : Invocation base) : (totalStack c.cpu).Valid :=
  Crypto.HMACSHA256.stackRegion_valid (c.cpu.regs.get .rsp) 232 c.stackAvailable

theorem Invocation.wrapper_held {base : Val} (c : Invocation base) (w : Wrapper) (i : Nat) (inside : i < byteLength w.bytes) :
    (scope base c.cpu).protected (w.address base + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨w, Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeExtent w) i inside⟩)

theorem Invocation.multiply_held {base : Val} (c : Invocation base) (i : Nat) (inside : i < byteLength mulInstructions) :
    (scope base c.cpu).protected (multiplyAddress base + BitVec.ofNat 64 i) :=
  .inl (.inr (.inl (Crypto.ARM64.Imported.caller_region_contains_offset _ c.productExtent i inside)))

end Crypto.Kzg.FrInverse.X86_64
