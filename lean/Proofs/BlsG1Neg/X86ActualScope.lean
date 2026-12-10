import Proofs.BlsG1Neg.X86YDomain
import Proofs.BlsFpNeg.X86StandardEqual

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def frameRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 112#64, 112⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def wrapperRegion (base : Val) : Region := ⟨base, 328⟩
def childBase (accelerated : Bool) (base : Val) : Val := base + BitVec.ofInt 64 (childDelta accelerated)
def childRegion (accelerated : Bool) (base : Val) : Region := ⟨childBase accelerated base, 147⟩
def constantRegion (accelerated : Bool) (base : Val) : Region :=
  ⟨childBase accelerated base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset, 48⟩
def scope (accelerated : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (childRegion accelerated base).Contains p ∨
    (constantRegion accelerated base).Contains p ∨ (wholePoint (xSource s)).Contains p ∨ (returnRegion s).Contains p
  exclusive p := (wholePoint (xDestination s)).Contains p ∨ (frameRegion s).Contains p

/-- Public disjoint G1-negation invocation for the exact x86 profile images. -/
structure Invocation (accelerated : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  wrapperLoaded : loaded (image accelerated) base cpu
  childLoaded : loaded Crypto.BlsFpNeg.StandardImage.x86Instructions (childBase accelerated base) cpu
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  sourceAligned : (xSource cpu).toNat % 8 = 0
  destinationAligned : (xDestination cpu).toNat % 8 = 0
  sourceExtent : (wholePoint (xSource cpu)).Valid
  destinationExtent : (wholePoint (xDestination cpu)).Valid
  frameExtent : (frameRegion cpu).Valid
  returnExtent : (returnRegion cpu).Valid
  wrapperExtent : (wrapperRegion base).Valid
  childExtent : (childRegion accelerated base).Valid
  constantExtent : (constantRegion accelerated base).Valid
  point : Crypto.BlsG1Neg.Valid (pointAt (byteView cpu.mem) (xSource cpu))
  constants : Crypto.BlsFpNeg.X86_64.Standard.memoryWords cpu (constantRegion accelerated base).base = Crypto.BlsFpNeg.modulusWords
  disjoint : (wholePoint (xSource cpu)).Disjoint (wholePoint (xDestination cpu))
  frameDestination : (frameRegion cpu).Disjoint (wholePoint (xDestination cpu))
  separation : ∀ p, (scope accelerated base cpu).shared p → ¬(scope accelerated base cpu).exclusive p
  permitsCode : ∀ p, (wrapperRegion base).Contains p ∨ (childRegion accelerated base).Contains p →
    canonical p = true ∧ authority.executable p
  permitsRead : ∀ p, (wholePoint (xSource cpu)).Contains p ∨ (returnRegion cpu).Contains p ∨
    (frameRegion cpu).Contains p ∨ (constantRegion accelerated base).Contains p →
    canonical p = true ∧ authority.readable p
  permitsWrite : ∀ p, (scope accelerated base cpu).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope accelerated base cpu) authority
  nonWritableCode : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :=
  Crypto.X86_64.Environment (scope accelerated base c.cpu)

end Crypto.BlsG1Neg.X86Profiles
