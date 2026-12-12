import Proofs.KzgFrPow.X86RoundResources
import Proofs.KzgFrPow.X86InitializePath
import Proofs.KzgFrInverse.Literals

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrMul.X86_64 (poolRegion correctionConstants constantWord)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)

def totalStack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 200
def linkedReturn (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def powerSaved (s : Cpu) : Region := regionSlice (totalStack s) 152 48
def innerFrame (s : Cpu) : Region := regionSlice (totalStack s) 0 144
def accumulatorSlot (s : Cpu) : Region := regionSlice (totalStack s) 48 32
def copySlot (s : Cpu) : Region := regionSlice (totalStack s) 80 32
def temporarySlot (s : Cpu) : Region := regionSlice (totalStack s) 112 32

def inputArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def exponentInput (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rdx, 32⟩
def codeArea (w : Wrapper) (base : Val) : Region := ⟨w.address base, byteLength w.bytes⟩
def multiplyArea (base : Val) : Region := ⟨multiplyAddress base, byteLength mulInstructions⟩
def linkedOne (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86OneOffset, 32⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ w : Wrapper, (codeArea w base).Contains p) ∨ (multiplyArea base).Contains p ∨
    (linkedReturn s).Contains p ∨ (linkedOne base).Contains p ∨ (exponentInput s).Contains p ∨
    (poolRegion (multiplyAddress base)).Contains p ∨ (inputArea s).Contains p
  exclusive p := (totalStack s).Contains p ∨ (outputArea s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ w : Wrapper, loaded w.bytes (w.address base) cpu
  codeExtent : ∀ w : Wrapper, (codeArea w base).Valid
  codeAccess : ∀ (w : Wrapper) i, i < byteLength w.bytes →
    canonical (w.address base + BitVec.ofNat 64 i) = true ∧ authority.executable (w.address base + BitVec.ofNat 64 i)
  product : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) cpu
  productExtent : (multiplyArea base).Valid
  productAccess : ∀ i, i < byteLength mulInstructions →
    canonical (multiplyAddress base + BitVec.ofNat 64 i) = true ∧ authority.executable (multiplyAddress base + BitVec.ofNat 64 i)
  stackAvailable : 200 ≤ (cpu.regs.get .rsp).toNat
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
  expExtent : (exponentInput cpu).Valid
  expRead : ∀ p, (exponentInput cpu).Contains p → canonical p = true ∧ authority.readable p
  stackExp : (totalStack cpu).Disjoint (exponentInput cpu)
  poolExtent : (poolRegion (multiplyAddress base)).Valid
  poolRead : ∀ p, (poolRegion (multiplyAddress base)).Contains p → canonical p = true ∧ authority.readable p
  modulusMatches : pack (correctionConstants cpu (multiplyAddress base)) = modulus
  inverseMatches : constantWord cpu (multiplyAddress base) 32 = BitVec.ofNat 64 negInverse
  stackPool : (totalStack cpu).Disjoint (poolRegion (multiplyAddress base))
  canonicalInput : (readLimbs cpu.mem (inputArea cpu).base).value < modulus
  partition : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p

theorem Invocation.stack_extent {base : Val} (c : Invocation base) : (totalStack c.cpu).Valid :=
  Crypto.HMACSHA256.stackRegion_valid (c.cpu.regs.get .rsp) 200 c.stackAvailable

theorem Invocation.wrapper_held {base : Val} (c : Invocation base) (w : Wrapper) (i : Nat) (inside : i < byteLength w.bytes) :
    (scope base c.cpu).protected (w.address base + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨w, Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeExtent w) i inside⟩)

theorem Invocation.multiply_held {base : Val} (c : Invocation base) (i : Nat) (inside : i < byteLength mulInstructions) :
    (scope base c.cpu).protected (multiplyAddress base + BitVec.ofNat 64 i) :=
  .inl (.inr (.inl (Crypto.ARM64.Imported.caller_region_contains_offset _ c.productExtent i inside)))

end Crypto.Kzg.FrPow.X86_64
