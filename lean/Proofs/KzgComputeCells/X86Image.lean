import Proofs.KzgComputeCells.X86Delegation
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict restrict_scoped)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure ComputeCellsImage (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  image : ∀ (r : Image), loaded r.bytes (r.address base) cpu
  codeExec : ∀ (r : Image) (i : Nat), i < byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 i) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 i)
  radixAlign : (Child.radixRegion (parserBase base)).base.toNat % 8 = 0
  poolAlign : (Child.constantsRegion (parserBase base)).base.toNat % 8 = 0
  radixImage : (readLimbs cpu.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  modulusImage : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (Child.multiplyBase (parserBase base))) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (Child.multiplyBase (parserBase base)) 32 =
    BitVec.ofNat 64 negInverse

end Crypto.Kzg.BlobToPoly.X86_64

namespace Crypto.Kzg.EvalToCoeff.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (Wrapper linkArea restrict)

structure ComputeCellsImage (profile : Profile) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  rootsAligned : (rootsBase base).toNat % 8 = 0
  inputAligned : (inputAddress base x86RootsOrderDelta).toNat % 8 = 0
  orderAligned : (orderRegion profile base).base.toNat % 8 = 0
  strideAligned : (strideRegion profile base).base.toNat % 8 = 0
  rootOrder : s.mem.readSize .q (inputAddress base x86RootsOrderDelta) = 4096#64
  reverseOrder : s.mem.readSize .q (orderRegion profile base).base = 4096#64
  reverseStride : s.mem.readSize .q (strideRegion profile base).base = 32#64
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : (Crypto.X86_64.byteView s.mem).read64 (inverseFlag base).base = 1#64
  parentCode : loaded profile.bytes base s
  parentExecute : CodeAuthority profile.bytes base authority
  reversalCode : loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) s
  reversalExecute : CodeAuthority Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) authority
  rootsCode : ∀ r : Wrapper, loaded r.bytes (r.address (rootsBase base)) s
  rootsExecute : ∀ r : Wrapper, CodeAuthority r.bytes (r.address (rootsBase base)) authority
  multiplyCode : Crypto.Kzg.FrMul.X86_64.loaded (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) s
  multiplyExecute : CodeAuthority Crypto.Kzg.FrMul.x86Instructions
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) authority
  generator : s.mem.readSize .q (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.generatorLiteral (rootsBase base)).base = 7#64
  radix : (Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.FrFromU64.X86_64.radixRegion (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fromU64Base (rootsBase base))).base).value =
    Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base))) = Crypto.Kzg.FrSub.modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord s (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  rootExponent : ∀ i : Fin 4, s.mem.readSize .q
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.poolAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
    Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableOnePool (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem (Crypto.Kzg.FrPow.X86_64.linkedOne
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.powerBase (rootsBase base))).base = Crypto.Kzg.FrInverse.oneWords

open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus)
structure ComputeCellsFft (profile : Profile) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  target : canonical (fftBase base) = true
  main : loaded (Fft.X86_64.instructions profile.adx) (fftBase base) s
  mul : FrMul.X86_64.loaded (transformBase base Fft.Image.x86MulDelta) s
  add : loaded FrAdd.x86Instructions (transformBase base Fft.Image.x86AddDelta) s
  sub : loaded FrSub.x86Instructions (transformBase base Fft.Image.x86SubDelta) s
  mainExec : CodeAuthority (Fft.X86_64.instructions profile.adx) (fftBase base) authority
  mulExec : CodeAuthority FrMul.x86Instructions (transformBase base Fft.Image.x86MulDelta) authority
  addExec : CodeAuthority FrAdd.x86Instructions (transformBase base Fft.Image.x86AddDelta) authority
  subExec : CodeAuthority FrSub.x86Instructions (transformBase base Fft.Image.x86SubDelta) authority
  aligned : (poolText base).base.toNat % 8 = 0
  modulusMatches : FrMul.pack (correctionConstants s (transformBase base Fft.Image.x86MulDelta)) = modulus
  inverseMatches : constantWord s (transformBase base Fft.Image.x86MulDelta) 32 = BitVec.ofNat 64 negInverse
  targets : ∀ k, canonical (Fft.X86_64.receiver profile.adx (fftBase base) k) = true
  resumes : ∀ k, canonical (Fft.X86_64.link (fftBase base) k) = true

theorem ComputeCellsFft.apply {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s)
    (h : ComputeCellsFft profile base c.authority s) : FftImage c :=
  ⟨h.target, h.main, h.mul, h.add, h.sub, h.mainExec, h.mulExec, h.addExec, h.subExec, h.aligned, h.modulusMatches, h.inverseMatches, h.targets, h.resumes⟩

end Crypto.Kzg.EvalToCoeff.X86_64

namespace Crypto.Kzg.ExtendedCells.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (Wrapper linkArea restrict)

structure ComputeCellsImage (profile : Profile) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  rootsAligned : (rootsBase base).toNat % 8 = 0
  inputAligned : (inputAddress base x86RootsOrderDelta).toNat % 8 = 0
  orderAligned : (orderRegion profile base).base.toNat % 8 = 0
  strideAligned : (strideRegion profile base).base.toNat % 8 = 0
  rootOrder : s.mem.readSize .q (inputAddress base x86RootsOrderDelta) = 8192#64
  reverseOrder : s.mem.readSize .q (orderRegion profile base).base = 8192#64
  reverseStride : s.mem.readSize .q (strideRegion profile base).base = 32#64
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : (Crypto.X86_64.byteView s.mem).read64 (inverseFlag base).base = 0#64
  encoderCode : ∀ r : Crypto.Kzg.FrToBytes.X86_64.Image, loaded r.bytes (r.address (encodeBase base)) s
  encoderExecute : ∀ r : Crypto.Kzg.FrToBytes.X86_64.Image, CodeAuthority r.bytes (r.address (encodeBase base)) authority
  parentCode : loaded profile.bytes base s
  parentExecute : CodeAuthority profile.bytes base authority
  reversalCode : loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) s
  reversalExecute : CodeAuthority Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) authority
  rootsCode : ∀ r : Wrapper, loaded r.bytes (r.address (rootsBase base)) s
  rootsExecute : ∀ r : Wrapper, CodeAuthority r.bytes (r.address (rootsBase base)) authority
  multiplyCode : Crypto.Kzg.FrMul.X86_64.loaded (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) s
  multiplyExecute : CodeAuthority Crypto.Kzg.FrMul.x86Instructions
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) authority
  generator : s.mem.readSize .q (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.generatorLiteral (rootsBase base)).base = 7#64
  radix : (Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.FrFromU64.X86_64.radixRegion (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fromU64Base (rootsBase base))).base).value =
    Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base))) = Crypto.Kzg.FrSub.modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord s (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyBase (rootsBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  rootExponent : ∀ i : Fin 4, s.mem.readSize .q
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.poolAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
    Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.tableOnePool (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.X86_64.readLimbs s.mem (Crypto.Kzg.FrPow.X86_64.linkedOne
    (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.powerBase (rootsBase base))).base = Crypto.Kzg.FrInverse.oneWords
  encoder : EncoderImage base s

open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus)
structure ComputeCellsFft (profile : Profile) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  target : canonical (fftBase base) = true
  main : loaded (Fft.X86_64.instructions profile.adx) (fftBase base) s
  mul : FrMul.X86_64.loaded (transformBase base Fft.Image.x86MulDelta) s
  add : loaded FrAdd.x86Instructions (transformBase base Fft.Image.x86AddDelta) s
  sub : loaded FrSub.x86Instructions (transformBase base Fft.Image.x86SubDelta) s
  mainExec : CodeAuthority (Fft.X86_64.instructions profile.adx) (fftBase base) authority
  mulExec : CodeAuthority FrMul.x86Instructions (transformBase base Fft.Image.x86MulDelta) authority
  addExec : CodeAuthority FrAdd.x86Instructions (transformBase base Fft.Image.x86AddDelta) authority
  subExec : CodeAuthority FrSub.x86Instructions (transformBase base Fft.Image.x86SubDelta) authority
  aligned : (poolText base).base.toNat % 8 = 0
  modulusMatches : FrMul.pack (correctionConstants s (transformBase base Fft.Image.x86MulDelta)) = modulus
  inverseMatches : constantWord s (transformBase base Fft.Image.x86MulDelta) 32 = BitVec.ofNat 64 negInverse
  targets : ∀ k, canonical (Fft.X86_64.receiver profile.adx (fftBase base) k) = true
  resumes : ∀ k, canonical (Fft.X86_64.link (fftBase base) k) = true

theorem ComputeCellsFft.apply {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s)
    (h : ComputeCellsFft profile base c.authority s) : FftImage c :=
  ⟨h.target, h.main, h.mul, h.add, h.sub, h.mainExec, h.mulExec, h.addExec, h.subExec, h.aligned, h.modulusMatches, h.inverseMatches, h.targets, h.resumes⟩

end Crypto.Kzg.ExtendedCells.X86_64

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def SameImage (profile : Profile) (base : Val) (s u : Cpu) : Prop :=
  ∀ r, Fixed profile base s r → ∀ p, r.Contains p → u.mem.read p = s.mem.read p

/-- The linker and loader supply only immutable code, literal pools and execution permissions.
The image predicates leave the workspace, stack contents and caller registers unconstrained. -/
structure LoadedImage (profile : Profile) (base : Val) (authority : Crypto.Baseline.Authority) (s : Cpu) : Prop where
  countAlign : (countAddress base).toNat % 8 = 0
  wrapper : Crypto.X86_64.FieldReplay.loaded profile.bytes base s
  rights : Crypto.X86_64.Linked.CodeAuthority profile.bytes base authority
  count : s.mem.readSize .q (countAddress base) = 4096
  parseImage : ∀ u, SameImage profile base s u →
    Crypto.Kzg.BlobToPoly.X86_64.ComputeCellsImage (parseBase base) authority u
  coeffImage : ∀ u, SameImage profile base s u →
    Crypto.Kzg.EvalToCoeff.X86_64.ComputeCellsImage profile.coeff (coeffBase base) (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict authority (Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u)) u
  coeffFft : ∀ u, SameImage profile base s u →
    Crypto.Kzg.EvalToCoeff.X86_64.ComputeCellsFft profile.coeff (coeffBase base) (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict authority (Crypto.Kzg.EvalToCoeff.X86_64.scope profile.coeff (coeffBase base) u)) u
  extendImage : ∀ u, SameImage profile base s u →
    Crypto.Kzg.ExtendedCells.X86_64.ComputeCellsImage profile.extend (extendBase base) (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict authority (Crypto.Kzg.ExtendedCells.X86_64.scope profile.extend (extendBase base) u)) u
  extendFft : ∀ u, SameImage profile base s u →
    Crypto.Kzg.ExtendedCells.X86_64.ComputeCellsFft profile.extend (extendBase base) (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict authority (Crypto.Kzg.ExtendedCells.X86_64.scope profile.extend (extendBase base) u)) u

end Crypto.Kzg.ComputeCells.X86_64
