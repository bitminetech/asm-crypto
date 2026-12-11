import Proofs.BlsFpFromBytes64.X86Zero
import Proofs.BlsFpFromBytes64.X86Profile
import Proofs.BlsFpAdd.X86StandardEntryPath
import Proofs.X86_64.FieldReplay
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.BlsFpMul.Montgomery

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

inductive Image where
  | wrapper
  | mul
  | add

def Image.decoder : Image → Profile → Array UInt8 → Option Instr
  | .wrapper, _ => Crypto.X25519.Add.X86_64.decodeChunk
  | .mul, p => p.mulDecode
  | .add, _ => Crypto.P256.ModAdd.X86_64.decodeChunk

def Image.bytes : Image → Profile → List (Array UInt8)
  | .wrapper, _ => x86Instructions
  | .mul, p => p.mulBytes
  | .add, _ => BlsFpAdd.StandardImage.x86Instructions

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .mul => base + BitVec.ofInt 64 x86MulDelta
  | .add => base + BitVec.ofInt 64 x86AddDelta

def imageRegion (profile : Profile) (base : Val) (image : Image) : Region := ⟨image.address base, byteLength (image.bytes profile)⟩

inductive Table where
  | mulModulus
  | addModulus
  | radixSquared
  | radixCubed

def tableRegion (base : Val) (t : Table) (profile : Profile := .baseline) : Region :=
  match t with
  | .mulModulus => ⟨modulusAddress profile (Image.mul.address base), 56⟩
  | .addModulus => ⟨Image.add.address base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset, 48⟩
  | .radixSquared => ⟨base + BitVec.ofInt 64 x86RadixSquaredDelta, 48⟩
  | .radixCubed => ⟨base + BitVec.ofInt 64 x86RadixCubedDelta, 48⟩

def input (s : Cpu) : Region := ⟨s.regs.get .rdi, 64⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def stack (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 264
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def localArea (s : Cpu) : Region := regionSlice (stack s) 64 144
def saved (s : Cpu) : Region := regionSlice (stack s) 216 48

def scopeAt (profile : Profile) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion profile base image).Contains p) ∨
    (∃ table, (tableRegion base table profile).Contains p) ∨ (link s).Contains p ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (stack s).Contains p

abbrev CanRead (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.readable p
abbrev CanWrite (r : Region) (a : Authority) := ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure Caller (profile : Profile) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loaded : ∀ (i : Image), loaded (i.bytes profile) (i.address base) cpu
  imageRights : ∀ i p, (imageRegion profile base i).Contains p →
    canonical p = true ∧ authority.executable p
  inputValid : (input cpu).Valid
  outputValid : (output cpu).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  codeValid : ∀ i, (imageRegion profile base i).Valid
  tableValid : ∀ t, (tableRegion base t profile).Valid
  stackInput : (stack cpu).Disjoint (input cpu)
  stackOutput : (stack cpu).Disjoint (output cpu)
  stackLink : (stack cpu).Disjoint (link cpu)
  stackCode : ∀ i, (stack cpu).Disjoint (imageRegion profile base i)
  stackTable : ∀ t, (stack cpu).Disjoint (tableRegion base t profile)
  outputInput : (output cpu).Disjoint (input cpu)
  outputLink : (output cpu).Disjoint (link cpu)
  outputCode : ∀ i, (output cpu).Disjoint (imageRegion profile base i)
  outputTable : ∀ t, (output cpu).Disjoint (tableRegion base t profile)
  readInput : CanRead (input cpu) authority
  readOutput : CanRead (output cpu) authority
  readLink : CanRead (link cpu) authority
  readStack : CanRead (stack cpu) authority
  readTable : ∀ t, CanRead (tableRegion base t profile) authority
  writeOutput : CanWrite (output cpu) authority
  writeStack : CanWrite (stack cpu) authority
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  outputAligned : (output cpu).base.toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (link cpu).base) = true
  mulModulus : readWords (byteView cpu.mem) (tableRegion base .mulModulus profile).base = Crypto.BlsFpNeg.modulusWords
  mulInverse : cpu.mem.readSize .q ((tableRegion base .mulModulus profile).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addModulus : readWords (byteView cpu.mem) (tableRegion base .addModulus).base = Crypto.BlsFpNeg.modulusWords
  squaredValue : (readWords (byteView cpu.mem) (tableRegion base .radixSquared).base).value = radixSquared
  cubedValue : (readWords (byteView cpu.mem) (tableRegion base .radixCubed).base).value = radixCubed

structure Invocation (profile : Profile) (base : Val) extends Caller profile base where
  permissions : ScopedAuthority (scopeAt profile base cpu) authority
  codeAuthority : ∀ (i : Image), CodeAuthority (i.bytes profile) (i.address base) authority

def Caller.clippedAuthority {profile : Profile} {base : Val} (c : Caller profile base) : Authority where
  readable p := c.authority.readable p ∧ (scopeAt profile base c.cpu).protected p
  writable p := c.authority.writable p ∧ (scopeAt profile base c.cpu).exclusive p
  executable p := c.authority.executable p ∧ ∃ i, (imageRegion profile base i).Contains p

def Caller.clipped {profile : Profile} {base : Val} (c : Caller profile base) : Invocation profile base where
  toCaller := {
    c with
    authority := c.clippedAuthority
    imageRights := fun i p hit =>
      ⟨(c.imageRights i p hit).1, (c.imageRights i p hit).2, ⟨i, hit⟩⟩
    readInput := fun p hit => ⟨(c.readInput p hit).1, (c.readInput p hit).2, .inl (.inr (.inr (.inr hit)))⟩
    readOutput := fun p hit => ⟨(c.readOutput p hit).1, (c.readOutput p hit).2, .inr (.inl hit)⟩
    readLink := fun p hit => ⟨(c.readLink p hit).1, (c.readLink p hit).2, .inl (.inr (.inr (.inl hit)))⟩
    readStack := fun p hit => ⟨(c.readStack p hit).1, (c.readStack p hit).2, .inr (.inr hit)⟩
    readTable := fun t p hit => ⟨(c.readTable t p hit).1, (c.readTable t p hit).2, .inl (.inr (.inl ⟨t, hit⟩))⟩
    writeOutput := fun p hit => ⟨(c.writeOutput p hit).1, (c.writeOutput p hit).2, .inl hit⟩
    writeStack := fun p hit => ⟨(c.writeStack p hit).1, (c.writeStack p hit).2, .inr hit⟩ }
  permissions := ⟨fun _ hit => hit.2, fun _ hit => hit.2, fun _ hit => .inl (.inl hit.2)⟩
  codeAuthority i := by
    refine ⟨?_, ?_⟩
    · intro off fits
      have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid i) off fits
      exact ⟨(c.imageRights i _ hit).1, (c.imageRights i _ hit).2, i, hit⟩
    · intro p exec writing
      obtain ⟨image, code⟩ := exec.2
      rcases writing.2 with out | frame
      · exact c.outputCode image p ⟨out, code⟩
      · exact c.stackCode image p ⟨frame, code⟩

end Crypto.BlsFpFromBytes64.X86_64
