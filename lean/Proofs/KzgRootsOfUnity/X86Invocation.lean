import Proofs.KzgRootsOfUnity.X86Fragments
import Proofs.KzgRootsOfUnity.X86Generator
import Proofs.KzgRootsOfUnity.X86Authority
import Proofs.KzgRootsOfUnity.Output
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow (limb)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrSub (modulus)

def stackArea (s : Cpu) := stackRegion (s.regs.get .rsp) 296
def linkArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def tableArea (s : Cpu) (order : Nat) : Region := outputRegion (s.regs.get .rdi) order
def wrapperArea (base : Val) (r : Wrapper) : Region := ⟨r.address base, byteLength r.bytes⟩
def exponentPool (base : Val) : Region := ⟨poolAddress base, 32⟩
def tableOnePool (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86OneOffset, 32⟩

def fixedRegions (base : Val) (s : Cpu) : List Region :=
  [linkArea s, wrapperArea base .roots, wrapperArea base .generator, wrapperArea base .inverse, wrapperArea base .power,
   Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base), Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyBase base),
   Crypto.Kzg.FrFromU64.X86_64.radixRegion (fromU64Base base),
   Crypto.Kzg.FrInverse.X86_64.linkedOne (powerAnchor base), exponentPool base, tableOnePool base]

def scope (base : Val) (s : Cpu) (order : Nat) : BorrowScope where
  shared p := ∃ region ∈ fixedRegions base s, region.Contains p
  exclusive p := (stackArea s).Contains p ∨ (tableArea s order).Contains p

structure Invocation (base : Val) (s : Cpu) (order : Nat) where
  authority : Authority
  pc : s.rip = base
  live : s.ms = none
  validOrder : ValidOrder order
  input : s.regs.get .rsi = BitVec.ofNat 64 order
  image : ∀ r : Wrapper, loaded r.bytes (r.address base) s
  code : ∀ r : Wrapper, CodeAuthority r.bytes (r.address base) authority
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) s
  multiplyCode : CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) authority
  stackSpace : 296 ≤ (s.regs.get .rsp).toNat
  align : (s.regs.get .rsp).toNat % 16 = 8
  tableAlign : (s.regs.get .rdi).toNat % 8 = 0
  imageAlign : base.toNat % 8 = 0
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  tableValid : (tableArea s order).Valid
  fixedValid : ∀ r ∈ fixedRegions base s, r.Valid
  stackFixed : ∀ r ∈ fixedRegions base s, (stackArea s).Disjoint r
  tableFixed : ∀ r ∈ fixedRegions base s, (tableArea s order).Disjoint r
  stackTable : (stackArea s).Disjoint (tableArea s order)
  readable : ∀ p, (scope base s order).protected p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope base s order).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope base s order) authority
  radix : (readLimbs s.mem (Crypto.Kzg.FrFromU64.X86_64.radixRegion (fromU64Base base)).base).value =
    Crypto.Kzg.FrFromU64.radixSquared
  modulusBytes : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s (multiplyBase base)) = modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord s (multiplyBase base) 32 = BitVec.ofNat 64 negInverse
  exponentBytes : ∀ i : Fin 4,
    s.mem.readSize .q (poolAddress base + BitVec.ofNat 64 (8 * i.val)) = limb modulusMinusOne i.val
  oneBytes : readLimbs s.mem (tableOnePool base).base = oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrInverse.X86_64.linkedOne (powerAnchor base)).base = oneWords

def locals (s : Cpu) : Val := s.regs.get .rsp - 120#64

theorem Invocation.stackValid {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    (stackArea s).Valid := stackRegion_valid _ _ c.stackSpace

end Crypto.Kzg.RootsOfUnity.X86_64
