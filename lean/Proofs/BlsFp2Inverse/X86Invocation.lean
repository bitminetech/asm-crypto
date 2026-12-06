import Proofs.BlsFp2Inverse.X86InverseReplay
import Proofs.BlsFp2Inverse.Layout
import Proofs.BlsFp2Square.X86Invocation

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp2Square.X86_64 (CanRead CanWrite readCoefficients)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)

inductive Image where
  | wrapper | multiply | add | inverse | power | negate

def codeBase (base : Val) : Image → Val
  | .wrapper => base
  | .multiply => base + BitVec.ofInt 64 x86MulDelta
  | .add => base + BitVec.ofInt 64 x86AddDelta
  | .inverse => inverseAt base
  | .power => Crypto.BlsFpInverse.X86_64.powAt (inverseAt base)
  | .negate => base + BitVec.ofInt 64 x86NegDelta

def codeBytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .multiply => Crypto.BlsFpMul.x86Instructions
  | .add => Crypto.BlsFpAdd.x86Instructions
  | .inverse => Crypto.BlsFpInverse.x86Instructions
  | .power => Crypto.BlsFpPow.x86Instructions
  | .negate => Crypto.BlsFpNeg.x86Instructions

def codeArea (base : Val) (image : Image) : Region := ⟨codeBase base image, byteLength (codeBytes image)⟩

def codeMember (base p : Val) : Prop := ∃ image : Image, (codeArea base image).Contains p

def exponentArea (base : Val) := Crypto.BlsFpInverse.X86_64.exponentArea (inverseAt base)
def oneArea (base : Val) := Crypto.BlsFpInverse.X86_64.oneArea (inverseAt base)
def pool (base : Val) := Crypto.BlsFpInverse.X86_64.poolArea (inverseAt base)

def constants (base p : Val) : Prop :=
  (exponentArea base).Contains p ∨ (oneArea base).Contains p ∨ (pool base).Contains p

def stackBytes : Nat := 1160

def layout (s : Cpu) : Layout := ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rsp - 152#64⟩
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) stackBytes
def nestedFrame (s : Cpu) : Region := regionSlice (frame s) 0 1008
def nestedReturn (s : Cpu) : Region := regionSlice (frame s) 1000 8
def incomingReturn (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeMember base p ∨ constants base p ∨ (incomingReturn s).Contains p ∨
    (inputArea (layout s)).Contains p
  exclusive p := (outputArea (layout s)).Contains p ∨ (frame s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loadedCode : ∀ i, loaded (codeBytes i) (codeBase base i) cpu
  codeRights : ∀ i, CodeAuthority (codeBytes i) (codeBase base i) authority
  codeValid : ∀ i, (codeArea base i).Valid
  permissions : ScopedAuthority (scope base cpu) authority
  canonicalCallee : ∀ site, canonical (target site base) = true
  canonicalResume : ∀ site, canonical (resume site base) = true
  canonicalInversePower : canonical (codeBase base .power) = true
  canonicalPowerReturn : canonical (inverseAt base + 35#64) = true
  canonicalReturn : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (layout cpu).input.toNat % 8 = 0
  outputAligned : (layout cpu).output.toNat % 8 = 0
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  poolAligned : (pool base).base.toNat % 8 = 0
  inputValid : (inputArea (layout cpu)).Valid
  outputValid : (outputArea (layout cpu)).Valid
  linkValid : (incomingReturn cpu).Valid
  inputOutput : (inputArea (layout cpu)).Disjoint (outputArea (layout cpu))
  inputStack : (inputArea (layout cpu)).Disjoint (frame cpu)
  outputStack : (outputArea (layout cpu)).Disjoint (frame cpu)
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  noConstantsWrite : ∀ p, (scope base cpu).exclusive p → ¬constants base p
  noLinkWrite : ∀ p, (scope base cpu).exclusive p → ¬(incomingReturn cpu).Contains p
  readInput : CanRead (inputArea (layout cpu)) authority
  readOutput : CanRead (outputArea (layout cpu)) authority
  writeOutput : CanWrite (outputArea (layout cpu)) authority
  readStack : CanRead (frame cpu) authority
  writeStack : CanWrite (frame cpu) authority
  readLink : CanRead (incomingReturn cpu) authority
  readExponent : Crypto.BlsFpMul.X86_64.Readable (exponentArea base) authority
  readOne : Crypto.BlsFpMul.X86_64.Readable (oneArea base) authority
  readPool : Crypto.BlsFpMul.X86_64.Readable (pool base) authority
  canonical : (readCoefficients cpu.mem (layout cpu).input).canonical
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : Crypto.BlsFpMul.X86_64.modulusWords cpu (codeBase base .multiply) = modulusWords
  inverseMatch : Crypto.BlsFpMul.X86_64.constantWord cpu (codeBase base .multiply) 48 =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem temporary_slice (s : Cpu) : temporaryArea (layout s) = regionSlice (frame s) 1008 96 := by
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem temporary_inside {base : Val} (c : Invocation base) (p : Val)
    (within : (temporaryArea (layout c.cpu)).Contains p) : (frame c.cpu).Contains p := by
  rw [temporary_slice] at within
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1008 + 96 ≤ 1160; decide) p within

theorem valid_layout {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.inputValid, c.outputValid, ?_, c.inputOutput, ?_, ?_⟩
  · rw [temporary_slice]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1008 + 96 ≤ 1160; decide)
  · exact fun p h => c.inputStack p ⟨h.1, temporary_inside c p h.2⟩
  · exact fun p h => c.outputStack p ⟨h.1, temporary_inside c p h.2⟩

theorem target_image (base : Val) (site : Site) :
    target site base = codeBase base (match site.operation with
      | .multiply => .multiply
      | .add => .add
      | .inverse => .inverse
      | .negate => .negate) := by cases site <;> rfl

def map_inverse_image : Crypto.BlsFpInverse.X86_64.Image → Image
  | .inverse => .inverse
  | .power => .power
  | .multiply => .multiply

theorem inverse_image_base (base : Val) (img : Crypto.BlsFpInverse.X86_64.Image) :
    Crypto.BlsFpInverse.X86_64.imageBase (inverseAt base) img = codeBase base (map_inverse_image img) := by
  cases img
  · rfl
  · rfl
  · exact nested_product_address base

theorem inverse_image_bytes (img : Crypto.BlsFpInverse.X86_64.Image) :
    Crypto.BlsFpInverse.X86_64.instructions img = codeBytes (map_inverse_image img) := by cases img <;> rfl

end Crypto.BlsFp2Inverse.X86_64
