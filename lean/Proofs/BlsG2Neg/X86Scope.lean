import Proofs.BlsG2Neg.Layout
import Proofs.BlsG2Neg.X86Linked
import Proofs.BlsFp2NegStandard.X86Equal

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def source (s : Cpu) : Val := s.regs.get .rdi
def destination (s : Cpu) : Val := s.regs.get .rsi
def stack (s : Cpu) : Val := s.regs.get .rsp
def frameRegion (s : Cpu) : Region := ⟨stack s - 128#64, 128⟩
def returnRegion (s : Cpu) : Region := ⟨stack s, 8⟩
def codeRegion (base : Val) (r : Image) : Region := ⟨r.address base, byteLength r.bytes⟩

def fpModulus (base : Val) : Region :=
  ⟨Image.address base .coefficient + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset, 48⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ r, (codeRegion base r).Contains p) ∨ (fpModulus base).Contains p ∨
    ((pointRegion (source s)).Contains p ∧ ¬(pointRegion (destination s)).Contains p) ∨
    (returnRegion s).Contains p
  exclusive p := (pointRegion (destination s)).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  callerAuthority : Authority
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
  pointsDisjoint : (pointRegion (source cpu)).Disjoint (pointRegion (destination cpu))
  frameSource : (frameRegion cpu).Disjoint (pointRegion (source cpu))
  frameDestination : (frameRegion cpu).Disjoint (pointRegion (destination cpu))
  separation : ∀ p, (scope base cpu).shared p → ¬(scope base cpu).exclusive p
  callerCode : ∀ p, (∃ r, (codeRegion base r).Contains p) → canonical p = true ∧ callerAuthority.executable p
  callerRead : ∀ p, (pointRegion (source cpu)).Contains p ∨ (returnRegion cpu).Contains p ∨
    (frameRegion cpu).Contains p ∨ (fpModulus base).Contains p →
    canonical p = true ∧ callerAuthority.readable p
  callerWrite : ∀ p, (scope base cpu).exclusive p → canonical p = true ∧ callerAuthority.writable p
/-- Intersect the original caller's authority locally while retaining its CPU and memory. -/
def Invocation.authority {base : Val} (c : Invocation base) : Authority where
  readable p := c.callerAuthority.readable p ∧ (scope base c.cpu).protected p
  writable p := c.callerAuthority.writable p ∧ (scope base c.cpu).exclusive p
  executable p := c.callerAuthority.executable p ∧ ∃ r, (codeRegion base r).Contains p

theorem Invocation.permissions {base : Val} (c : Invocation base) :
    ScopedAuthority (scope base c.cpu) c.authority :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

theorem Invocation.nonWritableCode {base : Val} (c : Invocation base) :
    ∀ p, c.authority.executable p → ¬c.authority.writable p :=
  fun p executable writable => c.separation p (.inl executable.2) writable.2

theorem Invocation.permitsCode {base : Val} (c : Invocation base) (p : Val)
    (held : ∃ r, (codeRegion base r).Contains p) : canonical p = true ∧ c.authority.executable p :=
  ⟨(c.callerCode p held).1, (c.callerCode p held).2, held⟩

theorem Invocation.permitsRead {base : Val} (c : Invocation base) (p : Val)
    (held : (pointRegion (source c.cpu)).Contains p ∨ (returnRegion c.cpu).Contains p ∨
      (frameRegion c.cpu).Contains p ∨ (fpModulus base).Contains p) :
    canonical p = true ∧ c.authority.readable p := by
  obtain ⟨address, read⟩ := c.callerRead p held
  refine ⟨address, read, ?_⟩
  rcases held with h | h | h | h
  · exact .inl (.inr (.inr (.inl ⟨h, fun dst => c.pointsDisjoint p ⟨h, dst⟩⟩)))
  · exact .inl (.inr (.inr (.inr h)))
  · exact .inr (.inr h)
  · exact .inl (.inr (.inl h))

theorem Invocation.permitsWrite {base : Val} (c : Invocation base) (p : Val)
    (held : (scope base c.cpu).exclusive p) : canonical p = true ∧ c.authority.writable p :=
  ⟨(c.callerWrite p held).1, (c.callerWrite p held).2, held⟩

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

namespace Crypto.BlsG2Neg.X86_64

theorem Invocation.sameOrDisjoint {base} (c : Invocation base) :
    source c.cpu = destination c.cpu ∨ (pointRegion (source c.cpu)).Disjoint (pointRegion (destination c.cpu)) :=
  Or.inr c.pointsDisjoint

end Crypto.BlsG2Neg.X86_64
