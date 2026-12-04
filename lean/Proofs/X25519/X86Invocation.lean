import Proofs.X25519.X86AffineBody
import Proofs.X25519.X86NestedReplay
import Proofs.X25519.X86ReturnNative

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Invert.X86_64 (CodeState CodeRights TableRights exponentAddress)
open Crypto.Poly1305.X86_64 (loaded CodeAuthority)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def scalarRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def coordinateRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 32⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def allocation (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 776

def codeRegion (base : Val) (bytes : List (Array UInt8)) : Region := ⟨base, byteLength bytes⟩

def linkedAddress (base : Val) (r : Routine) : Val := base + BitVec.ofNat 64 (routineOffset r)

def linkedBytes : Routine → List (Array UInt8)
  | .add => WorkImage (.add .a .x2 .z2)
  | .sub => WorkImage (.sub .b .x2 .z2)
  | .mul => WorkImage (.mul .temp .x2 .temp)
  | .mulA24 => WorkImage (.scale .temp .e)
  | .cswap => Crypto.X25519Cswap.X86_64.instructions
  | .invert => Crypto.X25519.Invert.X86_64.instructions

def mainRegion (base : Val) : Region := codeRegion base instructions
def exponentRegion (base : Val) : Region := ⟨exponentAddress (inverseBase base), 32⟩

def scopeOf (base : Val) (s : Cpu) : BorrowScope where
  shared p := (mainRegion base).Contains p ∨
    (∃ routine, (codeRegion (linkedAddress base routine) (linkedBytes routine)).Contains p) ∨
    (exponentRegion base).Contains p ∨ (scalarRegion s).Contains p ∨ (coordinateRegion s).Contains p ∨
    (returnRegion s).Contains p
  exclusive p := (allocation s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  stackRoom : 776 ≤ (cpu.regs.get .rsp).toNat
  stackAlignment : (cpu.regs.get .rsp).toNat % 16 = 8
  scalarValid : (scalarRegion cpu).Valid
  coordinateValid : (coordinateRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  returnValid : (returnRegion cpu).Valid
  scalarApart : (allocation cpu).Disjoint (scalarRegion cpu)
  coordinateApart : (allocation cpu).Disjoint (coordinateRegion cpu)
  outputApart : (allocation cpu).Disjoint (outputRegion cpu)
  resultScalar : (outputRegion cpu).Disjoint (scalarRegion cpu)
  resultCoordinate : (outputRegion cpu).Disjoint (coordinateRegion cpu)
  resultReturn : (outputRegion cpu).Disjoint (returnRegion cpu)
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackRights : ∀ p, (allocation cpu).Contains p →
    canonical p = true ∧ authority.readable p ∧ authority.writable p
  scalarRead : ∀ p, (scalarRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  coordinateRead : ∀ p, (coordinateRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  outputAccess : ∀ p, (outputRegion cpu).Contains p →
    canonical p = true ∧ authority.writable p
  linkRead : ∀ p, (returnRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  codeValid : (mainRegion base).Valid
  linkedValid : ∀ r, (codeRegion (linkedAddress base r) (linkedBytes r)).Valid
  exponentValid : (exponentRegion base).Valid
  images : WorkImages base authority cpu
  inverseCode : CodeState (inverseBase base) cpu
  inverseRights : CodeRights (inverseBase base) authority
  tableRights : TableRights (inverseBase base) authority
  permissions : ScopedAuthority (scopeOf base cpu) authority

def Invocation.publicInputs {base : Val} (c : Invocation base) : PublicBoundary Unit where
  scalarAddress := c.cpu.regs.get .rdi
  coordinateAddress := c.cpu.regs.get .rsi
  resultAddress := c.cpu.regs.get .rdx
  stackPointer := c.cpu.regs.get .rsp
  codeBase := base
  returnAddress := c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  profile := ()

def Invocation.publiclyAgrees {base : Val} (left right : Invocation base) : Prop :=
  SamePublic left.publicInputs right.publicInputs (scalarWords left.cpu).bytes (coordinateWords left.cpu).bytes
    (scalarWords right.cpu).bytes (coordinateWords right.cpu).bytes

theorem Invocation.imageScope {base : Val} (c : Invocation base) : ImageScope base (scopeOf base c.cpu) := by
  have here {routine : Routine} (j : Nat) (inside : j < byteLength (linkedBytes routine)) :
      (scopeOf base c.cpu).protected (linkedAddress base routine + BitVec.ofNat 64 j) := by
    apply Or.inl
    apply Or.inr
    apply Or.inl
    exact ⟨routine, caller_region_contains_offset _ (c.linkedValid routine) j inside⟩
  refine ⟨fun j hi => Or.inl (Or.inl (caller_region_contains_offset _ c.codeValid j hi)), ?_, ?_, ?_⟩
  · intro work j hi
    cases work
    · exact here (routine := .add) j hi
    · exact here (routine := .sub) j hi
    · exact here (routine := .mul) j hi
    · exact here (routine := .mulA24) j hi
  · exact fun j hi => here (routine := .cswap) j hi
  · exact fun j hi => here (routine := .invert) j hi

end Crypto.X25519.Ladder.X86_64
