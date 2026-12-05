import Proofs.BlsFp2Square.X86Linked
import Proofs.BlsFp2Square.X86Montgomery
import Proofs.BlsFp2Square.X86AddSub
import Proofs.BlsFp2Square.Storage

namespace Crypto.BlsFp2Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

def imageRegion (s : Cpu) (image : Image) : Region := ⟨image.address s, byteLength image.bytes⟩

def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def stackRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 312#64, 312⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def poolRegion (s : Cpu) : Region := ⟨s.rip + 58544#64, 56⟩

def parameters (s : Cpu) : BorrowScope where
  shared p := (∃ image : Image, (imageRegion s image).Contains p) ∨ (poolRegion s).Contains p ∨
    (linkRegion s).Contains p ∨ ((inputRegion s).Contains p ∧
      ¬ (outputRegion s).Contains p)
  exclusive p := (outputRegion s).Contains p ∨ (stackRegion s).Contains p

def readCoefficients (m : Mem) (p : Val) : Coefficients :=
  ⟨readWords (byteView m) p, readWords (byteView m) (p + 48#64)⟩

abbrev CanRead (r : Region) (authority : Authority) : Prop :=
  ∀ p, r.Contains p → canonical p = true ∧ authority.readable p

abbrev CanWrite (r : Region) (authority : Authority) : Prop :=
  ∀ p, r.Contains p → canonical p = true ∧ authority.writable p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  placed : Placed cpu cpu authority
  scopeAuthority : ScopedAuthority (parameters cpu) authority
  wx : ∀ p, authority.executable p → ¬ authority.writable p
  codeValid : ∀ image : Image, (imageRegion cpu image).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  stackValid : (stackRegion cpu).Valid
  linkValid : (linkRegion cpu).Valid
  poolValid : (poolRegion cpu).Valid
  stackCode : ∀ image : Image, (stackRegion cpu).Disjoint (imageRegion cpu image)
  outputCode : ∀ image : Image, (outputRegion cpu).Disjoint (imageRegion cpu image)
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : (stackRegion cpu).Disjoint (poolRegion cpu)
  outputLink : (outputRegion cpu).Disjoint (linkRegion cpu)
  outputPool : (outputRegion cpu).Disjoint (poolRegion cpu)
  aliases : (outputRegion cpu).base = (inputRegion cpu).base ∨ (outputRegion cpu).Disjoint (inputRegion cpu)
  readInput : CanRead (inputRegion cpu) authority
  readStack : CanRead (stackRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  readPool : CanRead (poolRegion cpu) authority
  readLink : CanRead (linkRegion cpu) authority
  writeOutput : CanWrite (outputRegion cpu) authority
  /-- The last Fp addition reloads its own preliminary stores in coefficient one. -/
  reloadHigh : CanRead (Crypto.BlsFp2Mul.fieldRegion (cpu.regs.get .rdi + 48#64)) authority
  inputCanonical : (readCoefficients cpu.mem (inputRegion cpu).base).canonical
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true
  localCanonical : ∀ site : Site, canonical (x86Resume site cpu.rip) = true
  calleeCanonical : ∀ site : Site, canonical (x86Callee site cpu.rip) = true
  modulusValue : readWords (byteView cpu.mem) (poolRegion cpu).base = modulusWords
  inverseValue : cpu.mem.readSize .q ((poolRegion cpu).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem exact_constants (s : Cpu) :
    (poolRegion s).base = (Image.addition.address s) + BitVec.ofNat 64 Crypto.BlsFpAdd.x86ModulusOffset ∧
    (poolRegion s).base = (Image.subtract.address s) + BitVec.ofNat 64 Crypto.BlsFpSub.x86ModulusOffset ∧
    (poolRegion s).base = (Image.montgomery.address s) + BitVec.ofNat 64 Crypto.BlsFpMul.x86ModulusOffset := by
  simp only [poolRegion, Image.address, x86Callee, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

theorem image_borrowed {base : Val} (c : Invocation base) : ImageBorrow c.cpu (parameters c.cpu) := by
  refine ⟨fun image i within => Or.inl (Or.inl ⟨image, ?_⟩)⟩
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ (c.codeValid image) _ within

end Crypto.BlsFp2Square.X86_64
