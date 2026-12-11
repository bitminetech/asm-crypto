import Proofs.BlsG1Compress.X86Images
import Proofs.BlsG1Compress.X86Head
import Proofs.BlsG1Compress.Encoding
import Proofs.BlsG1Double.X86Resources

namespace Crypto.BlsG1Compress.X86_64

local instance InvocationBaselineProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨false⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.X86_64 (readLimbs)

abbrev CanRead := Crypto.BlsG1Double.X86_64.CanRead
abbrev CanWrite := Crypto.BlsG1Double.X86_64.CanWrite

def stack (s : Cpu) : Val := s.regs.get .rsp

def affineEntry (s : Cpu) : Cpu := entered .affine (headEnd s)

def input (s : Cpu) : Region := ⟨s.regs.get .rdi, 144⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def frame (s : Cpu) : Region := stackRegion (stack s) 1384
def incoming (s : Cpu) : Region := ⟨stack s, 8⟩

def imageRegion (base : Val) (s : Cpu) (r : Image) : Region := ⟨r.address base (affineEntry s), byteLength r.bytes⟩

def imageMember (base : Val) (s : Cpu) (p : Val) : Prop := ∃ i, (imageRegion base s i).Contains p

def constantsMember (base : Val) (s : Cpu) (p : Val) : Prop :=
  Crypto.BlsG1Affine.X86_64.constants (affineEntry s) p ∨
    (Crypto.BlsFpToBytes.X86_64.StandardCall.constantsRegion (Callee.toBytes.base base)).Contains p ∨
    (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).Contains p

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := imageMember base s p ∨ constantsMember base s p ∨ (incoming s).Contains p ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

def point (s : Cpu) : Crypto.BlsG1Neg.Point :=
  let x := (input s).base
  ⟨(readLimbs s.mem x).bytes, (readLimbs s.mem (x+48#64)).bytes, (readLimbs s.mem (x+96#64)).bytes⟩

def inverseAddress (base : Val) : Val := (Callee.affine.base base) + BitVec.ofInt 64 Crypto.BlsG1Affine.x86InverseDelta

def exponentArea (base : Val) : Region := Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseAddress base)
def oneArea (base : Val) : Region := Crypto.BlsFpInverse.X86_64.Standard.oneArea false (inverseAddress base)
def modulusArea (base : Val) : Region := Crypto.BlsFpInverse.X86_64.Standard.poolArea false (inverseAddress base)

structure AffineConstants (base : Val) (s : Cpu) : Prop where
  exponentValid : (exponentArea base).Valid
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  modulusValid : (modulusArea base).Valid
  modulusAligned : (modulusArea base).base.toNat % 8 = 0
  exponentValue : (readLimbs s.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readLimbs s.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  modulusValue : readLimbs s.mem (modulusArea base).base = Crypto.BlsFpNeg.modulusWords
  inverseValue : s.mem.readSize .q ((modulusArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Caller (base : Val) where
  cpu : Cpu
  authority : Authority
  atEntry : cpu.rip = base
  live : cpu.ms = none
  stackAlign : (stack cpu).toNat % 16 = 8
  alignedInput : (input cpu).base.toNat % 8 = 0
  alignedOutput : (output cpu).base.toNat % 8 = 0
  stackAvailable : 1384 ≤ (stack cpu).toNat
  validInput : (input cpu).Valid
  validOutput : (output cpu).Valid
  validReturn : (incoming cpu).Valid
  validCode : ∀ i, (imageRegion base cpu i).Valid
  inputOutput : (input cpu).Disjoint (output cpu)
  stackInput : (frame cpu).Disjoint (input cpu)
  stackOutput : (frame cpu).Disjoint (output cpu)
  returnOutput : (incoming cpu).Disjoint (output cpu)
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬imageMember base cpu p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬constantsMember base cpu p
  loaded : ∀ i : Image, loaded i.bytes (i.address base (affineEntry cpu)) cpu
  codeRights : ∀ i : Image, CodeAuthority i.bytes (i.address base (affineEntry cpu)) authority
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  childCanonical : ∀ child : Callee, canonical (child.base base) = true
  readInput : CanRead (input cpu) authority
  readOutput : CanRead (output cpu) authority
  writeOutput : CanWrite (output cpu) authority
  readFrame : CanRead (frame cpu) authority
  writeFrame : CanWrite (frame cpu) authority
  readReturn : CanRead (incoming cpu) authority
  readConstants : ∀ p, constantsMember base cpu p → canonical p = true ∧ authority.readable p
  canonical : Crypto.BlsG1Neg.Valid (point cpu)
  affineConstants : AffineConstants base cpu
  signValid : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).Valid
  signAligned : (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).base.toNat % 8 = 0
  signModulus : readLimbs cpu.mem (Crypto.BlsFpSignBit.X86_64.StandardCall.constantsRegion (Callee.signBit.base base)).base = Crypto.BlsFpNeg.modulusWords
structure Invocation (base : Val) extends Caller base where
  permissions : ScopedAuthority (scope base cpu) authority

theorem frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem code_held {base : Val} (c : Invocation base) (i : Image) (n : Nat) (fits : n < byteLength i.bytes) :
    (scope base c.cpu).protected (i.address base (affineEntry c.cpu) + BitVec.ofNat 64 n) :=
  .inl (.inl ⟨i, caller_region_contains_offset _ (c.validCode i) n fits⟩)

def affineArea (s : Cpu) : Region := regionSlice (frame s) 1216 96

def affineX (s : Cpu) : Region := regionSlice (frame s) 1216 48

def affineY (s : Cpu) : Region := regionSlice (frame s) 1264 48

def signArea (s : Cpu) : Region := regionSlice (frame s) 1312 8

def savedArea (s : Cpu) : Region := regionSlice (frame s) 1336 48

def nestedLink (s : Cpu) : Region := regionSlice (frame s) 1208 8

theorem affine_area_eq (s : Cpu) : affineArea s = ⟨stack s - 168#64, 96⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_x_eq (s : Cpu) : affineX s = ⟨stack s - 168#64, 48⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_y_eq (s : Cpu) : affineY s = ⟨stack s - 168#64 + 48#64, 48⟩ := by
  unfold affineY frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem sign_area_eq (s : Cpu) : signArea s = ⟨stack s - 168#64 + 96#64, 8⟩ := by
  unfold signArea frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem saved_area_eq (s : Cpu) : savedArea s = ⟨stack s - 48#64, 48⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem nested_link_eq (s : Cpu) : nestedLink s = ⟨stack s - 176#64, 8⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

structure Cursor (base : Val) (origin current : Cpu) (offset : Nat) : Prop where
  pc : current.rip = base + BitVec.ofNat 64 offset
  stack : stack current = stack origin - 168#64
  input : current.regs.get .rbx = (input origin).base
  output : current.regs.get .rbp = (output origin).base
  live : current.ms = none

end Crypto.BlsG1Compress.X86_64
