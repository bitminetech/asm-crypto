import Proofs.KzgComputeChallenge.ARMEncodeSpace

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.FrToBytes.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem writeWords_canRead writeWords_canWrite writeWords_outside
  read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)

structure ComputeImage (base : Word) (cpu : State) : Prop where
  image : (codeImage base).CodeLoaded cpu.mem
  canonicalImage : (Crypto.Kzg.FrCanonical.ARM64.codeImage (canonicalBase base)).CodeLoaded cpu.mem
  multiplyImage : (Crypto.Kzg.FrMul.ARM64.program (Crypto.Kzg.FrCanonical.ARM64.multiplyBase (canonicalBase base))).CodeLoaded cpu.mem
  constantAligned : (constantsRegion base).base.toNat % 8 = 0
  constantsMatch : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

end Crypto.Kzg.FrToBytes.ARM64

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

structure EncodeLoad (c : Invocation rom base s size) : Prop where
  covered : CoversEncode rom base
  placed : ∀ u, SameImage rom base s u → Crypto.Kzg.FrToBytes.ARM64.ComputeImage (encodeBase base) u

def encodeInput (load : EncodeLoad c) (h : AtCall c u) (a : EncodeArgs base s u size) :
    Crypto.Kzg.FrToBytes.ARM64.Invocation (encodeBase base) := by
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
    inputAligned := by rw [a.input_area]; exact h.ready.digest_aligned
    image := img.image
    canonicalImage := img.canonicalImage
    multiplyImage := img.multiplyImage
    constantAligned := img.constantAligned
    constantsMatch := img.constantsMatch
    inverseMatch := img.inverseMatch
    live := h.live
    stackConstants := a.stack_off h cov.constants
    outputConstants := a.dest_off h cov.constants
    returnAligned := h.link
    stackAligned := by simp [Arm64.State.spAligned,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align]
    codeValid := c.mapping.constantsValid _ (rom_listed cov.code)
    stackCode := a.stack_off h cov.code
    outputCode := a.dest_off h cov.code
    canonicalValid := c.mapping.constantsValid _ (rom_listed cov.canonical)
    stackCanonical := a.stack_off h cov.canonical
    outputCanonical := a.dest_off h cov.canonical
    multiplyValid := c.mapping.constantsValid _ (rom_listed cov.multiply)
    stackMultiply := a.stack_off h cov.multiply
    outputMultiply := a.dest_off h cov.multiply
    readInput := by
      rw [a.input_area]
      exact fun p hp => h.read p (.inr (.inr (.inl (h.ready.digest_inside p hp))))
    readConstants := fun p hp => h.read p (.inl (.inr ⟨_,rom_listed cov.constants,hp⟩))
    readStack := fun p hp => h.read p (.inr (.inl (a.stack_inside h p hp)))
    writeStack := fun p hp => h.write p (.inl (a.inside h.parent p hp))
    writeOutput := by
      rw [a.dest_area]
      exact fun p hp => h.write p (.inr (.inr hp))
  }

#print axioms encodeInput
end Crypto.Kzg.ComputeChallenge.ARM64
