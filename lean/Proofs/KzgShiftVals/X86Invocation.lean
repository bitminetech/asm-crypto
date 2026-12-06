import Proofs.KzgShiftVals.X86Control
import Proofs.KzgShiftVals.Regions
import Proofs.KzgShiftVals.Arithmetic
import Proofs.KzgFrMul.X86Equal

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (oneWords)

def stackArea (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 136

def linkArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def factorArea (s : Cpu) : Region := ⟨s.regs.get .rdx, 32⟩

def codeArea (base : Val) : Region := ⟨base, byteLength x86Instructions⟩

def powerArea (s : Cpu) : Region := ⟨s.regs.get .rsp - 88#64, 32⟩

def literalArea (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86OneOffset, 32⟩

def fixedRegions (base : Val) (s : Cpu) : List Region :=
  [linkArea s, factorArea s, codeArea base, Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base),
   Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyBase base), literalArea base]

def scope (base : Val) (s : Cpu) (n : Nat) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (stackArea s).Contains p ∨ (valuesArea (s.regs.get .rdi) n).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  n : Nat
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  count : cpu.regs.get .rsi = BitVec.ofNat 64 n
  image : loaded x86Instructions base cpu
  code : CodeAuthority x86Instructions base authority
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  multiplyCode : CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) authority
  stackRoom : 136 ≤ (cpu.regs.get .rsp).toNat
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  valuesAlign : (cpu.regs.get .rdi).toNat % 8 = 0
  factorAlign : (factorArea cpu).base.toNat % 8 = 0
  poolAlign : (Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyBase base)).base.toNat % 8 = 0
  linkCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  valuesValid : (valuesArea (cpu.regs.get .rdi) n).Valid
  fixedValid : ∀ r ∈ fixedRegions base cpu, r.Valid
  stackFixed : ∀ r ∈ fixedRegions base cpu, (stackArea cpu).Disjoint r
  valuesFixed : ∀ r ∈ fixedRegions base cpu, (valuesArea (cpu.regs.get .rdi) n).Disjoint r
  stackValues : (stackArea cpu).Disjoint (valuesArea (cpu.regs.get .rdi) n)
  readable : ∀ p, (scope base cpu n).protected p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope base cpu n).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope base cpu n) authority
  factorCanonical : (readLimbs cpu.mem (factorArea cpu).base).value < modulus
  valuesCanonical : ∀ i < n, (readLimbs cpu.mem (valueArea (cpu.regs.get .rdi) n i).base).value < modulus
  oneBytes : readLimbs cpu.mem (literalArea base).base = oneWords
  modulusBytes : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 negInverse

theorem Invocation.stack_valid {base : Val} (c : Invocation base) : (stackArea c.cpu).Valid :=
  stackRegion_valid _ _ c.stackRoom

end Crypto.Kzg.ShiftVals.X86_64
