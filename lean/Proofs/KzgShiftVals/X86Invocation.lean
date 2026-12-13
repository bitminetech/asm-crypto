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

def stackArea (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 168

def linkArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def countArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩

def factorArea (s : Cpu) : Region := ⟨s.regs.get .rdx, 32⟩

def codeArea (base : Val) : Region := ⟨base, byteLength x86Instructions⟩

def powerArea (s : Cpu) : Region := ⟨s.regs.get .rsp - 120#64, 32⟩

def literalArea (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86OneOffset, 32⟩

def fixedRegions (base : Val) (s : Cpu) : List Region :=
  [linkArea s, factorArea s, codeArea base, Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base),
   Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyBase base), literalArea base, countArea s]

def scope (base : Val) (s : Cpu) (n : Nat) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (stackArea s).Contains p ∨ (valuesArea (s.regs.get .rdi) n).Contains p

structure Entry (base : Val) where
  cpu : Cpu
  n : Nat
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  count : cpu.mem.readSize .q (countArea cpu).base = BitVec.ofNat 64 n
  countAlign : (countArea cpu).base.toNat % 8 = 0
  image : loaded x86Instructions base cpu
  codeGrant : ∀ i < byteLength x86Instructions,
    canonical (base + BitVec.ofNat 64 i) = true ∧ authority.executable (base + BitVec.ofNat 64 i)
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  multiplyCodeGrant : ∀ i < byteLength Crypto.Kzg.FrMul.x86Instructions,
    canonical (multiplyBase base + BitVec.ofNat 64 i) = true ∧
      authority.executable (multiplyBase base + BitVec.ofNat 64 i)
  stackRoom : 168 ≤ (cpu.regs.get .rsp).toNat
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
  factorCanonical : (readLimbs cpu.mem (factorArea cpu).base).value < modulus
  valuesCanonical : ∀ i < n, (readLimbs cpu.mem (valueArea (cpu.regs.get .rdi) n i).base).value < modulus
  oneBytes : readLimbs cpu.mem (literalArea base).base = oneWords
  modulusBytes : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 negInverse

structure Invocation (base : Val) extends Entry base where
  permissions : ScopedAuthority (scope base cpu n) authority
  executeShared : ∀ p, authority.executable p → (scope base cpu n).shared p

def restrict (grants : Authority) (borrow : BorrowScope) : Authority where
  readable p := grants.readable p ∧ borrow.protected p
  writable p := grants.writable p ∧ borrow.exclusive p
  executable p := grants.executable p ∧ borrow.shared p

private theorem Entry.shared_exclusive {base : Val} (c : Entry base) (p : Val)
    (shared : (scope base c.cpu c.n).shared p) (exclusive : (scope base c.cpu c.n).exclusive p) : False := by
  obtain ⟨r, member, inside⟩ := shared
  exact exclusive.elim (fun hit => c.stackFixed r member p ⟨hit, inside⟩)
    (fun hit => c.valuesFixed r member p ⟨hit, inside⟩)

private theorem Invocation.code_separation {base : Val} (c : Invocation base) :
    ∀ p, c.authority.executable p → ¬c.authority.writable p :=
  fun p x w => c.shared_exclusive p (c.executeShared p x) (c.permissions.write p w)

def Invocation.code {base : Val} (c : Invocation base) : CodeAuthority x86Instructions base c.authority :=
  ⟨c.codeGrant, c.code_separation⟩

def Invocation.multiplyCode {base : Val} (c : Invocation base) :
    CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) c.authority :=
  ⟨c.multiplyCodeGrant, c.code_separation⟩

open Crypto.ARM64.Imported (caller_region_contains_offset)

def Entry.borrowed {base : Val} (c : Entry base) : Invocation base where
  toEntry :=
    { c with
      authority := restrict c.authority (scope base c.cpu c.n)
      readable := fun p h => ⟨(c.readable p h).1, (c.readable p h).2, h⟩
      writable := fun p h => ⟨(c.writable p h).1, (c.writable p h).2, h⟩
      codeGrant := fun j h => by
        have listed : codeArea base ∈ fixedRegions base c.cpu := by simp [fixedRegions]
        exact ⟨(c.codeGrant j h).1, (c.codeGrant j h).2, _, listed,
          caller_region_contains_offset _ (c.fixedValid _ listed) j h⟩
      multiplyCodeGrant := fun j h => by
        have listed : Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base) ∈ fixedRegions base c.cpu := by
          simp [fixedRegions]
        exact ⟨(c.multiplyCodeGrant j h).1, (c.multiplyCodeGrant j h).2, _, listed,
          caller_region_contains_offset _ (c.fixedValid _ listed) j h⟩ }
  permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2⟩
  executeShared := fun _ h => h.2

theorem Invocation.stack_valid {base : Val} (c : Invocation base) : (stackArea c.cpu).Valid :=
  stackRegion_valid _ _ c.stackRoom

end Crypto.Kzg.ShiftVals.X86_64
