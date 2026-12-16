import Proofs.KzgComputeChallenge.X86EncodeSpace

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.FrToBytes.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.FrCanonical.X86_64 (stack locals nestedEntry)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulus)

structure ComputeImage (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  images : ∀ r : Image, loaded r.bytes (r.address base) cpu
  constantAlign : (constantsRegion base).base.toNat % 8 = 0
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ authority.executable p
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu
    (Crypto.Kzg.FrCanonical.X86_64.multiplyBase (canonicalBase base))) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (Crypto.Kzg.FrCanonical.X86_64.multiplyBase (canonicalBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

end Crypto.Kzg.FrToBytes.X86_64

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

structure EncodeLoad (c : Invocation rom profile base s size) : Prop where
  covered : CoversEncode rom base
  placed : ∀ u, SameImage rom profile base s u → Crypto.Kzg.FrToBytes.X86_64.ComputeImage (encodeBase base) u c.authority
  entry : X86.canonical (encodeBase base) = true

def encodeInput (load : EncodeLoad c) (h : AtCall c u) (a : EncodeArgs base s u size) :
    Crypto.Kzg.FrToBytes.X86_64.Invocation (encodeBase base) := by
  have img := load.placed u h.fixed
  have cov := load.covered
  refine {
    cpu := u
    pc := a.pc
    inputValid := by rw [a.input_area]; exact h.ready.digest_valid
    outputValid := by rw [a.dest_area]; exact c.mapping.output
    constantsValid := c.mapping.constantsValid _ (rom_listed cov.constants)
    stackValid := a.stack_valid h
    stackInput := a.stack_input h
    stackOutput := a.stack_dest h
    outputInput := a.dest_input h
    inputAlign := by rw [a.input_area]; exact h.ready.digest_aligned
    images := img.images
    constantAlign := img.constantAlign
    imageRights := img.imageRights
    modulusImage := img.modulusImage
    inverseImage := img.inverseImage
    live := h.live
    stackConstants := a.stack_off h cov.constants
    outputConstants := a.dest_off h cov.constants
    imageValid := fun r => c.mapping.constantsValid _ (rom_listed (cov.image r))
    stackAlign := h.align
    authority := c.authority
    stackImages := fun r => a.stack_off h (cov.image r)
    outputImages := fun r => a.dest_off h (cov.image r)
    returnCanonical := h.link
    readInput := by
      rw [a.input_area]
      exact fun p hp => c.readable p (.inr (.inr (.inl (h.ready.digest_inside p hp))))
    readConstants := fun p hp => c.readable p (.inl (.inr ⟨_,rom_listed cov.constants,hp⟩))
    readStack := fun p hp => c.readable p (.inr (.inl (a.stack_inside h p hp)))
    writeStack := fun p hp => c.writable p (.inl (a.inside h.parent p hp))
    writeOutput := by
      rw [a.dest_area]
      exact fun p hp => c.writable p (.inr (.inr hp))
  }

#print axioms encodeInput
end Crypto.Kzg.ComputeChallenge.X86_64
