import Proofs.BlsG1Neg.ARM64Layout
import Proofs.BlsG1Neg.X86Linked
import Proofs.BlsFpNeg.X86Equal

namespace Crypto.BlsG1Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def source (s : Cpu) : Val := s.regs.get .rdi
def destination (s : Cpu) : Val := s.regs.get .rsi
def stack (s : Cpu) : Val := s.regs.get .rsp
def frameRegion (s : Cpu) : Region := ⟨stack s - 64#64, 64⟩
def returnRegion (s : Cpu) : Region := ⟨stack s, 8⟩
def wrapperRegion (base : Val) : Region := ⟨base, byteLength x86Instructions⟩
def fpCode (base : Val) : Region := Crypto.BlsFpNeg.X86_64.codeRegion (calleeBase base)
def fpModulus (base : Val) : Region := Crypto.BlsFpNeg.X86_64.constantRegion (calleeBase base)

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (fpCode base).Contains p ∨ (fpModulus base).Contains p ∨
    (wholePoint (source s)).Contains p ∨ (returnRegion s).Contains p
  exclusive p := (wholePoint (destination s)).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  wrapperLoaded : loaded x86Instructions base cpu
  calleeLoaded : loaded Crypto.BlsFpNeg.x86Instructions (calleeBase base) cpu
  stackAligned : (stack cpu).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  sourceAligned : (source cpu).toNat % 8 = 0
  destinationAligned : (destination cpu).toNat % 8 = 0
  sourceExtent : (wholePoint (source cpu)).Valid
  destinationExtent : (wholePoint (destination cpu)).Valid
  frameExtent : (frameRegion cpu).Valid
  returnExtent : (returnRegion cpu).Valid
  wrapperExtent : (wrapperRegion base).Valid
  fpCodeExtent : (fpCode base).Valid
  fpModulusExtent : (fpModulus base).Valid
  point : Valid (pointAt (byteView cpu.mem) (source cpu))
  constants : Crypto.BlsFpNeg.X86_64.memoryWords cpu (fpModulus base).base = Crypto.BlsFpNeg.modulusWords
  disjoint : (wholePoint (source cpu)).Disjoint (wholePoint (destination cpu))
  frameDestination : (frameRegion cpu).Disjoint (wholePoint (destination cpu))
  separation : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  permitsCode : ∀ p, (wrapperRegion base).Contains p ∨ (fpCode base).Contains p →
    canonical p = true ∧ authority.executable p
  permitsRead : ∀ p, (wholePoint (source cpu)).Contains p ∨ (returnRegion cpu).Contains p ∨
    (frameRegion cpu).Contains p ∨ (fpModulus base).Contains p →
    canonical p = true ∧ authority.readable p
  permitsWrite : ∀ p, (scope base cpu).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope base cpu) authority
  nonWritableCode : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

theorem Invocation.wrapperRights {base : Val} (c : Invocation base) :
    CodeAuthority x86Instructions base c.authority := by
  refine ⟨fun i hi => c.permitsCode _ (.inl ?_), c.nonWritableCode⟩
  exact caller_region_contains_offset _ c.wrapperExtent _ hi

theorem Invocation.calleeRights {base : Val} (c : Invocation base) :
    CodeAuthority Crypto.BlsFpNeg.x86Instructions (calleeBase base) c.authority := by
  refine ⟨fun i hi => c.permitsCode _ (.inr ?_), c.nonWritableCode⟩
  have size : byteLength Crypto.BlsFpNeg.x86Instructions = 136 := by decide +kernel
  exact caller_region_contains_offset _ c.fpCodeExtent _ (by simpa only [size] using hi)

theorem Invocation.codeHeld {base : Val} (c : Invocation base) (r : Image)
    (i : Nat) (hi : i < byteLength r.bytes) :
    (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) := by
  apply Or.inl
  cases r with
  | wrapper => exact .inl (caller_region_contains_offset _ c.wrapperExtent _ hi)
  | callee =>
    have size : byteLength Crypto.BlsFpNeg.x86Instructions = 136 := by decide +kernel
    exact .inr (.inl (caller_region_contains_offset _ c.fpCodeExtent _
      (by simpa only [Image.bytes, size] using hi)))

end Crypto.BlsG1Neg.X86_64
