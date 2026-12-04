import Proofs.BlsG2Neg.Layout
import Proofs.BlsG2Neg.X86Linked
import Proofs.BlsFp2Neg.X86Equal

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def source (s : Cpu) : Val := s.regs.get .rsi
def destination (s : Cpu) : Val := s.regs.get .rdi
def stack (s : Cpu) : Val := s.regs.get .rsp
def frameRegion (s : Cpu) : Region := ⟨stack s - 128#64, 128⟩
def returnRegion (s : Cpu) : Region := ⟨stack s, 8⟩
def codeRegion (base : Val) (r : Image) : Region := ⟨r.address base, byteLength r.bytes⟩

def fpModulus (base : Val) : Region :=
  Crypto.BlsFpNeg.X86_64.constantRegion (Image.address base .coefficient)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ r, (codeRegion base r).Contains p) ∨ (fpModulus base).Contains p ∨
    ((pointRegion (source s)).Contains p ∧ ¬(pointRegion (destination s)).Contains p) ∨
    (returnRegion s).Contains p
  exclusive p := (pointRegion (destination s)).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loadedImage : ∀ r : Image, loaded r.bytes (r.address base) cpu
  stackAligned : (stack cpu).toNat % 16 = 8
  stackRoom : 128 ≤ (stack cpu).toNat
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  sourceAligned : (source cpu).toNat % 8 = 0
  destinationAligned : (destination cpu).toNat % 8 = 0
  sourceExtent : (pointRegion (source cpu)).Valid
  destinationExtent : (pointRegion (destination cpu)).Valid
  frameExtent : (frameRegion cpu).Valid
  returnExtent : (returnRegion cpu).Valid
  codeExtent : ∀ r, (codeRegion base r).Valid
  fpModulusExtent : (fpModulus base).Valid
  point : Valid (pointAt (byteView cpu.mem) (source cpu))
  constants : Crypto.BlsFpNeg.X86_64.memoryWords cpu (fpModulus base).base = Crypto.BlsFpNeg.modulusWords
  sameOrDisjoint : source cpu = destination cpu ∨ (pointRegion (source cpu)).Disjoint (pointRegion (destination cpu))
  frameSource : (frameRegion cpu).Disjoint (pointRegion (source cpu))
  frameDestination : (frameRegion cpu).Disjoint (pointRegion (destination cpu))
  separation : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  permitsCode : ∀ p, (∃ r, (codeRegion base r).Contains p) → canonical p = true ∧ authority.executable p
  permitsRead : ∀ p, (pointRegion (source cpu)).Contains p ∨ (returnRegion cpu).Contains p ∨
    (frameRegion cpu).Contains p ∨ (fpModulus base).Contains p →
    canonical p = true ∧ authority.readable p
  permitsWrite : ∀ p, (scope base cpu).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope base cpu) authority
  nonWritableCode : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

theorem Invocation.codeRights {base : Val} (c : Invocation base) (r : Image) :
    CodeAuthority r.bytes (r.address base) c.authority :=
  ⟨fun i inside => c.permitsCode _ ⟨r, caller_region_contains_offset _ (c.codeExtent r) _ inside⟩,
    c.nonWritableCode⟩

theorem Invocation.codeHeld {base : Val} (c : Invocation base) (r : Image)
    (i : Nat) (inside : i < byteLength r.bytes) :
    (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) :=
  Or.inl (Or.inl ⟨r, caller_region_contains_offset _ (c.codeExtent r) _ inside⟩)

end Crypto.BlsG2Neg.X86_64
