import Proofs.KzgBlobToPoly.X86Parser
import Proofs.KzgBlobToPoly.Regions
import Proofs.KzgRootsOfUnity.Qualified.X86Authority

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
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict restrict_scoped)
open Crypto.ARM64.Imported (caller_region_contains_offset)

namespace Child
export Crypto.Kzg.FrFromBytes.X86_64 (codeRegion multiplyCodeRegion constantsRegion radixRegion multiplyBase)
end Child

def stackArea (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 200

def linkArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def inputArea (s : Cpu) (n : Nat) : Region := valuesArea (s.regs.get .rdi) n

def outputArea (s : Cpu) (n : Nat) : Region := valuesArea (s.regs.get .rdx) n

def countArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩

def countWord (s : Cpu) : Val := s.mem.readSize .q (countArea s).base

def codeArea (base : Val) : Region := ⟨base, byteLength x86Instructions⟩

def fixedRegions (base : Val) (s : Cpu) : List Region :=
  [linkArea s, codeArea base, Child.codeRegion (parserBase base), Child.multiplyCodeRegion (parserBase base),
   Child.constantsRegion (parserBase base), Child.radixRegion (parserBase base), countArea s]

def scope (base : Val) (s : Cpu) (n : Nat) : BorrowScope where
  shared p := (inputArea s n).Contains p ∨ ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (stackArea s).Contains p ∨ (outputArea s n).Contains p

structure PhysicalInvocation (base : Val) where
  cpu : Cpu
  n : Nat
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  count : countWord cpu = BitVec.ofNat 64 n
  countAlign : (countArea cpu).base.toNat % 8 = 0
  image : ∀ (r : Image), loaded r.bytes (r.address base) cpu
  codeExec : ∀ (r : Image) (i : Nat), i < byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 i) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 i)
  stackRoom : 200 ≤ (cpu.regs.get .rsp).toNat
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  outputAlign : (cpu.regs.get .rdx).toNat % 8 = 0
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
  readable : ∀ p, (scope base cpu n).shared p ∨ (stackArea cpu).Contains p →
    canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope base cpu n).exclusive p → canonical p = true ∧ authority.writable p
  radixImage : (readLimbs cpu.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  modulusImage : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (Child.multiplyBase (parserBase base))) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (Child.multiplyBase (parserBase base)) 32 =
    BitVec.ofNat 64 negInverse

structure Invocation (base : Val) extends PhysicalInvocation base where
  code : ∀ (r : Image), CodeAuthority r.bytes (r.address base) authority
  permissions : ScopedAuthority (scope base cpu n) authority

theorem PhysicalInvocation.image_shared {base : Val} (c : PhysicalInvocation base) (image : Image)
    (i : Nat) (inside : i < byteLength image.bytes) :
    (scope base c.cpu c.n).shared (image.address base + BitVec.ofNat 64 i) := by
  let region : Region := ⟨image.address base, byteLength image.bytes⟩
  have listed : region ∈ fixedRegions base c.cpu := by
    cases image with
    | wrapper => simp [region, fixedRegions, codeArea, Image.address, Image.bytes]
    | child tag =>
      cases tag with
      | wrapper =>
        change Child.codeRegion (parserBase base) ∈ fixedRegions base c.cpu
        simp [fixedRegions]
      | callee =>
        change Child.multiplyCodeRegion (parserBase base) ∈ fixedRegions base c.cpu
        simp [fixedRegions]
  exact .inr ⟨region, listed, caller_region_contains_offset _ (c.fixedValid _ listed) _ inside⟩

def PhysicalInvocation.borrowed {base : Val} (c : PhysicalInvocation base) : Invocation base where
  toPhysicalInvocation := {
    c with
    authority := restrict c.authority (scope base c.cpu c.n)
    codeExec := fun r j h => ⟨(c.codeExec r j h).1, (c.codeExec r j h).2, c.image_shared r j h⟩
    readable := fun p h => ⟨(c.readable p h).1, (c.readable p h).2, h.elim Or.inl (fun stack => .inr (.inl stack))⟩
    writable := fun p h => ⟨(c.writable p h).1, (c.writable p h).2, h⟩ }
  permissions := restrict_scoped _ _
  code r := ⟨fun j h => ⟨(c.codeExec r j h).1, (c.codeExec r j h).2, c.image_shared r j h⟩, by
    intro p exe write
    rcases exe.2 with input | ⟨region, member, held⟩
    · exact write.2.elim (fun hit => c.stackInput p ⟨hit, input⟩)
        (fun hit => c.outputInput p ⟨hit, input⟩)
    · exact write.2.elim (fun hit => c.stackFixed region member p ⟨hit, held⟩)
        (fun hit => c.outputFixed region member p ⟨hit, held⟩)⟩

theorem Invocation.stack_valid {base : Val} (c : Invocation base) : (stackArea c.cpu).Valid :=
  stackRegion_valid _ _ c.stackRoom

theorem Invocation.count_fits {base : Val} (c : Invocation base) : c.n < 2 ^ 64 :=
  BlobToPoly.count_fits c.outputValid

end Crypto.Kzg.BlobToPoly.X86_64
