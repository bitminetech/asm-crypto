import Proofs.BlsSkToPk.X86MulMemory
import Proofs.BlsG1Mul.X86ADXAmbientCall

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace work_slice saved_slice owned_slice link_slice
  work_inside_owned saved_inside_owned capture_frame loaded_from_cells pool_words_from_cells pool_inverse_from_cells
  clippedAuthority clipped_code_authority clipped_scoped clipped_readable clipped_writable)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000


structure SkStatic (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  loaded : ∀ i, loaded ((family base).bytes i) ((family base).address i) cpu
  imageValid : ∀ i, (imageRegion base i).Valid
  codeAccess : ∀ i j, j < byteLength ((family base).bytes i) →
    canonical ((family base).address i+BitVec.ofNat 64 j) = true ∧
      authority.executable ((family base).address i+BitVec.ofNat 64 j)
  doublePoolValid : ∀ op, (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).Valid
  addPoolValid : ∀ op, (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).Valid
  oneValid : (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).Valid
  literalRead : ∀ p, literalAt base p → canonical p = true ∧ authority.readable p
  doubleModulus : ∀ op, readWords (byteView cpu.mem) (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).base = modulusWords
  addModulus : ∀ op, readWords (byteView cpu.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).base = modulusWords
  doubleInverse : cpu.mem.readSize .q ((Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addInverse : cpu.mem.readSize .q ((Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  one : (readWords (byteView cpu.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).base).value = 2^384 % modulus
  doubleTarget : canonical (doubleBase base) = true
  addTarget : canonical (addBase base) = true
  doubleCallee : ∀ stage ∈ Crypto.BlsG1Double.Standard.stages, canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.callee (doubleBase base) stage) = true
  doubleResume : ∀ off ∈ Crypto.BlsG1Double.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.resume (doubleBase base) off) = true
  addCallee : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.callee (addBase base) stage) = true
  addResume : ∀ off ∈ Crypto.BlsG1Add.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) off) = true
  addDouble : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .double) = true
  addSelector : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .selector) = true
  doubleReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 792) = true
  selectorReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 806) = true

end Crypto.BlsG1Mul.Standard.X86_64.ADX
