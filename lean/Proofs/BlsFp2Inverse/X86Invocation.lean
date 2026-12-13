import Proofs.BlsFp2Inverse.X86InverseReplay
import Proofs.BlsFp2Inverse.Layout
import Proofs.BlsFp2Square.X86Invocation
import Proofs.BlsFpAdd.X86StandardEntryPath
import Proofs.BlsFpNeg.X86StandardActualPath

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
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

def codeBase (fast : Bool) (base : Val) : Image → Val
  | .wrapper => base
  | .multiply => base + BitVec.ofInt 64 (if fast then x86ShaMulDelta else x86MulDelta)
  | .add => base + BitVec.ofInt 64 (if fast then x86ShaAddDelta else x86AddDelta)
  | .inverse => inverseAt fast base
  | .power => Crypto.BlsFpInverse.X86_64.Standard.powAt fast (inverseAt fast base)
  | .negate => base + BitVec.ofInt 64 (if fast then x86ShaNegDelta else x86NegDelta)

def codeBytes (fast : Bool) : Image → List (Array UInt8)
  | .wrapper => if fast then x86ShaInstructions else x86Instructions
  | .multiply => if fast then Crypto.BlsFpMul.Standard.x86ADXInstructions else Crypto.BlsFpMul.Standard.x86Instructions
  | .add => Crypto.BlsFpAdd.StandardImage.x86Instructions
  | .inverse => Crypto.BlsFpInverse.X86_64.Standard.instructions fast
  | .power => Crypto.BlsFpPow.X86_64.Standard.instructions fast
  | .negate => Crypto.BlsFpNeg.StandardImage.x86Instructions

def codeArea (fast : Bool) (base : Val) (image : Image) : Region := ⟨codeBase fast base image, byteLength (codeBytes fast image)⟩

def codeMember (fast : Bool) (base p : Val) : Prop := ∃ image : Image, (codeArea fast base image).Contains p

def exponentArea (fast : Bool) (base : Val) := Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseAt fast base)
def oneArea (fast : Bool) (base : Val) := Crypto.BlsFpInverse.X86_64.Standard.oneArea fast (inverseAt fast base)
def pool (fast : Bool) (base : Val) := Crypto.BlsFpInverse.X86_64.Standard.poolArea fast (inverseAt fast base)

def addPool (fast : Bool) (base : Val) : Region :=
  ⟨codeBase fast base .add + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset, 48⟩
def negPool (fast : Bool) (base : Val) : Region :=
  ⟨codeBase fast base .negate + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset, 48⟩

def constants (fast : Bool) (base p : Val) : Prop :=
  (exponentArea fast base).Contains p ∨ (oneArea fast base).Contains p ∨ ((pool fast base).Contains p ∨ (addPool fast base).Contains p ∨ (negPool fast base).Contains p)

def stackBytes : Nat := 1160

def layout (s : Cpu) : Layout := ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rsp - 152#64⟩
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) stackBytes
def nestedFrame (s : Cpu) : Region := regionSlice (frame s) 0 1008
def nestedReturn (s : Cpu) : Region := regionSlice (frame s) 1000 8
def incomingReturn (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def scope (fast : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeMember fast base p ∨ constants fast base p ∨ (incomingReturn s).Contains p ∨
    (inputArea (layout s)).Contains p
  exclusive p := (outputArea (layout s)).Contains p ∨ (frame s).Contains p

def childAuthority (authority : Authority) (scope : BorrowScope) : Authority where
  readable p := authority.readable p ∧ scope.protected p
  writable p := authority.writable p ∧ scope.exclusive p
  executable p := authority.executable p ∧ scope.protected p

structure Resources (fast : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loadedCode : ∀ i, loaded (codeBytes fast i) (codeBase fast base i) cpu
  executeCode : ∀ i, ∀ j < byteLength (codeBytes fast i),
    canonical (codeBase fast base i + BitVec.ofNat 64 j) = true ∧
      authority.executable (codeBase fast base i + BitVec.ofNat 64 j)
  codeValid : ∀ i, (codeArea fast base i).Valid
  canonicalCallee : ∀ site, canonical (target fast site base) = true
  canonicalResume : ∀ site, canonical (resume site base) = true
  canonicalInversePower : canonical (codeBase fast base .power) = true
  canonicalPowerReturn : canonical (inverseAt fast base + 35#64) = true
  canonicalReturn : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (layout cpu).input.toNat % 8 = 0
  outputAligned : (layout cpu).output.toNat % 8 = 0
  exponentAligned : (exponentArea fast base).base.toNat % 8 = 0
  poolAligned : (pool fast base).base.toNat % 8 = 0
  inputValid : (inputArea (layout cpu)).Valid
  outputValid : (outputArea (layout cpu)).Valid
  linkValid : (incomingReturn cpu).Valid
  inputOutput : (inputArea (layout cpu)).Disjoint (outputArea (layout cpu))
  inputStack : (inputArea (layout cpu)).Disjoint (frame cpu)
  outputStack : (outputArea (layout cpu)).Disjoint (frame cpu)
  noCodeWrite : ∀ p, (scope fast base cpu).exclusive p → ¬codeMember fast base p
  noConstantsWrite : ∀ p, (scope fast base cpu).exclusive p → ¬constants fast base p
  noLinkWrite : ∀ p, (scope fast base cpu).exclusive p → ¬(incomingReturn cpu).Contains p
  readInput : CanRead (inputArea (layout cpu)) authority
  readOutput : CanRead (outputArea (layout cpu)) authority
  writeOutput : CanWrite (outputArea (layout cpu)) authority
  readStack : CanRead (frame cpu) authority
  writeStack : CanWrite (frame cpu) authority
  readLink : CanRead (incomingReturn cpu) authority
  readExponent : Crypto.BlsFpMul.X86_64.Readable (exponentArea fast base) authority
  readOne : Crypto.BlsFpMul.X86_64.Readable (oneArea fast base) authority
  readPool : Crypto.BlsFpMul.X86_64.Readable (pool fast base) authority
  readAddPool : Crypto.BlsFpMul.X86_64.Readable (addPool fast base) authority
  readNegPool : Crypto.BlsFpMul.X86_64.Readable (negPool fast base) authority
  canonical : (readCoefficients cpu.mem (layout cpu).input).canonical
  exponentMatch : (readLimbs cpu.mem (exponentArea fast base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (oneArea fast base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (pool fast base).base = modulusWords
  inverseMatch : cpu.mem.readSize .q ((pool fast base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addMatch : readLimbs cpu.mem (addPool fast base).base = modulusWords
  negMatch : readLimbs cpu.mem (negPool fast base).base = modulusWords

structure Invocation (fast : Bool) (base : Val) extends Resources fast base where
  codeRights : ∀ i, CodeAuthority (codeBytes fast i) (codeBase fast base i) authority
  permissions : ScopedAuthority (scope fast base cpu) authority

theorem frame_valid {base : Val} (c : Invocation fast base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem temporary_slice (s : Cpu) : temporaryArea (layout s) = regionSlice (frame s) 1008 96 := by
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem temporary_inside {base : Val} (c : Invocation fast base) (p : Val)
    (within : (temporaryArea (layout c.cpu)).Contains p) : (frame c.cpu).Contains p := by
  rw [temporary_slice] at within
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1008 + 96 ≤ 1160; decide) p within

theorem valid_layout {base : Val} (c : Invocation fast base) : (layout c.cpu).Valid := by
  refine ⟨c.inputValid, c.outputValid, ?_, c.inputOutput, ?_, ?_⟩
  · rw [temporary_slice]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1008 + 96 ≤ 1160; decide)
  · exact fun p h => c.inputStack p ⟨h.1, temporary_inside c p h.2⟩
  · exact fun p h => c.outputStack p ⟨h.1, temporary_inside c p h.2⟩

theorem target_image (fast : Bool) (base : Val) (site : Site) :
    target fast site base = codeBase fast base (match site.operation with
      | .multiply => .multiply
      | .add => .add
      | .inverse => .inverse
      | .negate => .negate) := by cases fast <;> cases site <;> rfl

def map_inverse_image : Crypto.BlsFpInverse.X86_64.Standard.Image → Image
  | .inverse => .inverse
  | .power => .power
  | .multiply => .multiply

theorem inverse_image_base (fast : Bool) (base : Val) (img : Crypto.BlsFpInverse.X86_64.Standard.Image) :
    Crypto.BlsFpInverse.X86_64.Standard.imageBase fast (inverseAt fast base) img = codeBase fast base (map_inverse_image img) := by
  cases img
  · rfl
  · rfl
  · exact nested_product_address fast base

theorem inverse_image_bytes (fast : Bool) (img : Crypto.BlsFpInverse.X86_64.Standard.Image) :
    Crypto.BlsFpInverse.X86_64.Standard.imageInstructions fast img = codeBytes fast (map_inverse_image img) := by cases img <;> rfl

end Crypto.BlsFp2Inverse.X86_64
