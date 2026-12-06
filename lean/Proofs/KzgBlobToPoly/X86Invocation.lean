import Proofs.KzgBlobToPoly.X86Parser
import Proofs.KzgBlobToPoly.Regions

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrFromDigest (radixSquared)

namespace Child
export Crypto.Kzg.FrFromBytes.X86_64 (codeRegion multiplyCodeRegion constantsRegion radixRegion multiplyBase)
end Child

def stackArea (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 200

def linkArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def inputArea (s : Cpu) (n : Nat) : Region := valuesArea (s.regs.get .rsi) n

def outputArea (s : Cpu) (n : Nat) : Region := valuesArea (s.regs.get .rdi) n

def codeArea (base : Val) : Region := ⟨base, byteLength x86Instructions⟩

def fixedRegions (base : Val) (s : Cpu) : List Region :=
  [linkArea s, codeArea base, Child.codeRegion (parserBase base), Child.multiplyCodeRegion (parserBase base),
   Child.constantsRegion (parserBase base), Child.radixRegion (parserBase base)]

def scope (base : Val) (s : Cpu) (n : Nat) : BorrowScope where
  shared p := (inputArea s n).Contains p ∨ ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (stackArea s).Contains p ∨ (outputArea s n).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  n : Nat
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  count : cpu.regs.get .rdx = BitVec.ofNat 64 n
  image : ∀ (r : Image), loaded r.bytes (r.address base) cpu
  code : ∀ (r : Image), CodeAuthority r.bytes (r.address base) authority
  stackRoom : 200 ≤ (cpu.regs.get .rsp).toNat
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  outputAlign : (cpu.regs.get .rdi).toNat % 8 = 0
  radixAlign : (Child.radixRegion (parserBase base)).base.toNat % 8 = 0
  poolAlign : (Child.constantsRegion (parserBase base)).base.toNat % 8 = 0
  linkCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  inputValid : (inputArea cpu n).Valid
  outputValid : (outputArea cpu n).Valid
  fixedValid : ∀ r ∈ fixedRegions base cpu, r.Valid
  stackFixed : ∀ r ∈ fixedRegions base cpu, (stackArea cpu).Disjoint r
  outputFixed : ∀ r ∈ fixedRegions base cpu, (outputArea cpu n).Disjoint r
  stackOutput : (stackArea cpu).Disjoint (outputArea cpu n)
  stackInput : (stackArea cpu).Disjoint (inputArea cpu n)
  outputInput : (outputArea cpu n).Disjoint (inputArea cpu n)
  readable : ∀ p, (scope base cpu n).protected p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope base cpu n).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope base cpu n) authority
  radixImage : (readLimbs cpu.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  modulusImage : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (Child.multiplyBase (parserBase base))) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (Child.multiplyBase (parserBase base)) 32 =
    BitVec.ofNat 64 negInverse

theorem Invocation.stack_valid {base : Val} (c : Invocation base) : (stackArea c.cpu).Valid :=
  stackRegion_valid _ _ c.stackRoom

theorem Invocation.count_fits {base : Val} (c : Invocation base) : c.n < 2 ^ 64 :=
  BlobToPoly.count_fits c.outputValid

end Crypto.Kzg.BlobToPoly.X86_64
